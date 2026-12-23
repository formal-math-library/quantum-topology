/-
The maps of the 0-handle and the 2-handles of a 2-handlebody, with any number of handles.
-/
import Canon.Lasagna.Cable
import Canon.Lemmas.Kirby.SurgeryFilling
import Canon.Lemmas.Kirby.Trace
import Canon.Lemmas.Kirby.ZeroTrace.Seam
import Canon.Lemmas.Knot.TubeTopology
import Canon.Lemmas.Manifold.OpenExtension

/-!
# The maps of the handles of a 2-handlebody

Elementary properties of maps `g`, `η i` that exhibit a manifold as the 2-handlebody of a tube
`T`: they are injective and continuous, they overlap exactly along the attaching regions, whose
open parts consist of interior points, and the map of each handle extends across the attaching
region to an open embedding.

## Main results

* `Lasagna.IsHandleMaps.ball_eq_handle_iff`, `Lasagna.IsHandleMaps.handle_eq_handle_iff`: the
  overlaps.
* `Lasagna.IsHandleMaps.isInteriorPoint_seam`: the open attaching regions are interior.
* `Lasagna.IsHandleMaps.exists_handleExtension`: the extended handle.
-/

open Set Metric Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Lasagna.IsHandleMaps

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {o : Manifold.Orientation (𝓡∂ 4) W}
  {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W}

/-- A 2-handlebody is compact. -/
theorem compactSpace (h : IsHandleMaps o T g η) : CompactSpace W := by
  obtain ⟨φ, -⟩ := h
  have : CompactSpace (Kirby.Trace (Kirby.attachingMap T)) := ⟨by
    rw [← (Kirby.Trace.surjective_mk (Kirby.attachingMap T)).range_eq]
    exact isCompact_range (Kirby.Trace.continuous_mk _)⟩
  exact φ.compactSpace

/-- A 2-handlebody is Hausdorff. -/
theorem t2Space (h : IsHandleMaps o T g η) : T2Space W := by
  obtain ⟨φ, -⟩ := h
  have := Kirby.Trace.t2Space (Kirby.attachingMap T) (Kirby.continuous_attachingMap T)
  exact φ.t2Space

/-- The map of the 0-handle is injective on the closed ball. -/
theorem injOn_ball (h : IsHandleMaps o T g η) : InjOn g (closedBall 0 1) := by
  obtain ⟨φ, hg, -⟩ := h
  intro p hp p' hp' e
  rw [hg ⟨p, hp⟩, hg ⟨p', hp'⟩] at e
  exact congrArg Subtype.val (Kirby.Trace.ball_injective _ (φ.injective e))

/-- The map of the 0-handle is continuous on the closed ball. -/
theorem continuousOn_ball (h : IsHandleMaps o T g η) : ContinuousOn g (closedBall 0 1) := by
  obtain ⟨φ, hg, -⟩ := h
  rw [continuousOn_iff_continuous_domRestrict]
  exact (φ.continuous.comp (Kirby.Trace.continuous_ball _)).congr fun p => (hg p).symm

/-- Two points of handles have the same image only if they are equal. -/
theorem handle_eq_handle_iff (h : IsHandleMaps o T g η) {i j : Fin m} {q q' : ℂ × ℂ}
    (hq : q ∈ (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1)) (hq' : q' ∈ (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1)) : η i q = η j q' ↔ i = j ∧ q = q' := by
  refine ⟨fun e => ?_, fun ⟨hi, he⟩ => by rw [hi, he]⟩
  obtain ⟨φ, -, hη, -⟩ := h
  have e1 := hη i (⟨q.1, hq.1⟩, ⟨q.2, hq.2⟩)
  have e2 := hη j (⟨q'.1, hq'.1⟩, ⟨q'.2, hq'.2⟩)
  obtain ⟨hij, hqq⟩ := Kirby.Trace.handle_injective (Kirby.attachingMap T)
    (Kirby.attachingMap_injective T) (φ.injective (e1.symm.trans (e.trans e2)))
  exact ⟨hij, Prod.ext (congrArg (fun z => (z.1 : ℂ)) hqq) (congrArg (fun z => (z.2 : ℂ)) hqq)⟩

/-- The map of a handle is injective on the closed bidisc. -/
theorem injOn_handle (h : IsHandleMaps o T g η) (i : Fin m) : InjOn (η i) (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1) :=
  fun _ hq _ hq' e => ((h.handle_eq_handle_iff hq hq').1 e).2

/-- The map of a handle is continuous on the closed bidisc. -/
theorem continuousOn_handle (h : IsHandleMaps o T g η) (i : Fin m) : ContinuousOn (η i) (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1) := by
  obtain ⟨φ, -, hη, -⟩ := h
  rw [continuousOn_iff_continuous_domRestrict]
  have hc : Continuous fun q : ↥(closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1 : Set (ℂ × ℂ)) =>
      φ (Kirby.Trace.handle (Kirby.attachingMap T) i
        (⟨(q : ℂ × ℂ).1, q.2.1⟩, ⟨(q : ℂ × ℂ).2, q.2.2⟩)) :=
    φ.continuous.comp ((Kirby.Trace.continuous_handle _ i).comp (by fun_prop))
  exact hc.congr fun q => (hη i (⟨(q : ℂ × ℂ).1, q.2.1⟩, ⟨(q : ℂ × ℂ).2, q.2.2⟩)).symm

/-- A point of the 0-handle is a point of the `i`-th handle exactly along the attaching region:
the point at the angle `t` and the disc coordinate `b` is `T i (t, b)`. -/
theorem ball_eq_handle_iff (h : IsHandleMaps o T g η) {p : EuclideanSpace ℝ (Fin 4)}
    (hp : ‖p‖ ≤ 1) {i : Fin m} {q : ℂ × ℂ} (hq : q ∈ (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1)) :
    g p = η i q ↔ ‖q.1‖ = 1 ∧ p = T i (Complex.arg q.1, q.2) := by
  obtain ⟨φ, hg, hη, -⟩ := h
  rw [hg ⟨p, mem_closedBall_zero_iff.2 hp⟩, hη i (⟨q.1, hq.1⟩, ⟨q.2, hq.2⟩), φ.injective.eq_iff,
    Kirby.Trace.ball_eq_handle_iff]
  refine and_congr_right fun hn => ?_
  rw [Kirby.Trace.attach_of_norm_eq_one _ (q := (i, ⟨q.1, hq.1⟩, ⟨q.2, hq.2⟩)) hn, Subtype.ext_iff]
  rfl

/-- The gluing of the `i`-th handle to the 0-handle. -/
theorem ball_tube (h : IsHandleMaps o T g η) (i : Fin m) (t : ℝ) {b : ℂ} (hb : ‖b‖ ≤ 1) :
    g (T i (t, b)) = η i (Circle.exp t, b) := by
  refine (h.ball_eq_handle_iff (mem_sphere_zero_iff_norm.1 (T i (t, b)).2).le
    ⟨mem_closedBall_zero_iff.2 (Circle.exp t).norm_coe.le, mem_closedBall_zero_iff.2 hb⟩).2
    ⟨(Circle.exp t).norm_coe, ?_⟩
  rw [T.apply_arg_exp]

/-- A point of a handle with first coordinate inside the disc is not in the 0-handle. -/
theorem ball_ne_handle (h : IsHandleMaps o T g η) {p : EuclideanSpace ℝ (Fin 4)} (hp : ‖p‖ ≤ 1)
    {i : Fin m} {q : ℂ × ℂ} (hq : q ∈ (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1)) (h1 : ‖q.1‖ < 1) : g p ≠ η i q := fun e =>
  h1.ne ((h.ball_eq_handle_iff hp hq).1 e).1

/-- Near the open attaching regions the map of the 0-handle is a local diffeomorphism up to the
sphere. -/
theorem eventually_ball_diffeo (h : IsHandleMaps o T g η) (i : Fin m) (t : ℝ) {b : ℂ}
    (hb : ‖b‖ < 1) :
    ∀ᶠ y in 𝓝 (T i (t, b) : EuclideanSpace ℝ (Fin 4)), y ∈ closedBall 0 1 →
      Kirby.IsLocalDiffeomorphWithinAt (𝓡∂ 4) g (closedBall 0 1) y := by
  obtain ⟨φ, -, -, hgd, -⟩ := h
  have hclosed : IsClosed (⋃ j, Subtype.val '' T.boundaryTorus j :
      Set (EuclideanSpace ℝ (Fin 4))) := by
    refine isClosed_iUnion_of_finite fun j => ?_
    have e : Subtype.val '' T.boundaryTorus j = (fun x : Circle × ℂ =>
        (T j (Complex.arg (x.1 : ℂ), x.2) : EuclideanSpace ℝ (Fin 4))) ''
          (univ ×ˢ sphere (0 : ℂ) 1) := by
      ext p
      constructor
      · rintro ⟨_, ⟨⟨s, w⟩, ⟨-, hw⟩, rfl⟩, rfl⟩
        exact ⟨(Circle.exp s, w), ⟨mem_univ _, hw⟩, congrArg Subtype.val (T.apply_arg_exp j s w)⟩
      · rintro ⟨⟨x, w⟩, ⟨-, hw⟩, rfl⟩
        exact ⟨_, ⟨(Complex.arg (x : ℂ), w), ⟨mem_univ _, hw⟩, rfl⟩, rfl⟩
    rw [e]
    refine ((isCompact_univ.prod (isCompact_sphere (0 : ℂ) 1)).image ?_).isClosed
    have hc := T.continuous_apply_int_mul_arg j 1
    simp only [Int.cast_one, one_mul] at hc
    exact continuous_subtype_val.comp hc
  have hmem : (T i (t, b) : EuclideanSpace ℝ (Fin 4)) ∉
      ⋃ j, Subtype.val '' T.boundaryTorus j := by
    simp only [mem_iUnion, not_exists]
    rintro j ⟨_, ⟨⟨s, w⟩, ⟨-, hw⟩, rfl⟩, e⟩
    exact hb.ne ((congrArg norm (T.injective (Subtype.ext e)).2.1).symm.trans
      (mem_sphere_zero_iff_norm.1 hw))
  filter_upwards [hclosed.isOpen_compl.mem_nhds hmem] with y hy hys using hgd y ⟨hys, hy⟩

/-- Near the bidisc minus its corner the map of a handle is a local diffeomorphism up to the
boundary. -/
theorem eventually_handle_diffeo (h : IsHandleMaps o T g η) (i : Fin m) {q : ℂ × ℂ}
    (hb : ‖q.2‖ < 1) :
    ∀ᶠ y in 𝓝 q, y ∈ (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1) → Kirby.IsLocalDiffeomorphWithinAt (𝓡∂ 4) (η i) (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1) y := by
  obtain ⟨φ, -, -, -, hηd, -⟩ := h
  filter_upwards [(continuous_snd.norm.continuousAt.eventually_lt continuousAt_const hb :
    ∀ᶠ y : ℂ × ℂ in 𝓝 q, ‖y.2‖ < 1)] with y hy hys
  exact hηd i y ⟨hys, fun hh => hy.ne (mem_sphere_zero_iff_norm.1 hh.2)⟩

/-- The bidisc has unique derivatives. -/
theorem uniqueDiffOn_bidisc : UniqueDiffOn ℝ (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1 : Set (ℂ × ℂ)) :=
  uniqueDiffOn_convex ((convex_closedBall _ _).prod (convex_closedBall _ _))
    (by
      rw [interior_prod_eq, interior_closedBall _ one_ne_zero]
      exact ⟨0, mem_ball_self one_pos, mem_ball_self one_pos⟩)

/-- The function `1 - ‖q.1‖²` cuts out the bidisc near a point off its corner. -/
theorem eventually_mem_bidisc_iff {q : ℂ × ℂ} (hb : ‖q.2‖ < 1) :
    ∀ᶠ y in 𝓝 q, y ∈ (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1) ↔ 0 ≤ 1 - ‖y.1‖ ^ 2 := by
  filter_upwards [(continuous_snd.norm.continuousAt.eventually_lt continuousAt_const hb :
    ∀ᶠ y : ℂ × ℂ in 𝓝 q, ‖y.2‖ < 1)] with y hy
  simp [sq_le_one_iff₀ (norm_nonneg y.1), hy.le]

/-- The derivative of `1 - ‖y.1‖²` in the radial direction of the first disc. -/
theorem fderiv_one_sub_norm_fst_sq (q : ℂ × ℂ) :
    fderiv ℝ (fun y : ℂ × ℂ => 1 - ‖y.1‖ ^ 2) q (q.1, 0) = -2 * ‖q.1‖ ^ 2 := by
  have hd : HasFDerivAt (fun y : ℂ × ℂ => 1 - ‖y.1‖ ^ 2)
      (-((2 • innerSL ℝ q.1).comp (ContinuousLinearMap.fst ℝ ℂ ℂ))) q :=
    ((hasStrictFDerivAt_norm_sq q.1).hasFDerivAt.comp q
      (hasFDerivAt_fst (𝕜 := ℝ))).const_sub 1
  rw [hd.fderiv]
  simp

/-- The open attaching regions have no boundary points. -/
theorem isInteriorPoint_seam (h : IsHandleMaps o T g η) (i : Fin m) (t : ℝ) {b : ℂ}
    (hb : ‖b‖ < 1) : (𝓡∂ 4).IsInteriorPoint (g (T i (t, b))) := by
  set p : EuclideanSpace ℝ (Fin 4) := ↑(T i (t, b)) with hp
  by_contra hI
  have hbd : (𝓡∂ 4).IsBoundaryPoint (g p) :=
    ((𝓡∂ 4).isBoundaryPoint_iff_not_isInteriorPoint _).2 hI
  have hp1 : ‖p‖ = 1 := mem_sphere_zero_iff_norm.1 (T i (t, b)).2
  have hpc : p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 := mem_closedBall_zero_iff.2 hp1.le
  have hg := h.eventually_ball_diffeo i t hb
  have h1 := Kirby.eventually_mem_image_of_isBoundaryPoint (v := p)
    (contDiff_const.sub (contDiff_norm_sq ℝ))
    (by rw [Kirby.TraceGluing.fderiv_one_sub_norm_sq, hp1]; norm_num) (by simp [hp1])
    (Kirby.TraceGluing.eventually_ball_iff p) hpc
    (uniqueDiffOn_convex (convex_closedBall _ _) (by simp [interior_closedBall]) p hpc)
    (hg.mono fun y hy hys => (hy hys).1) (hg.self_of_nhds hpc) hbd univ_mem
  set q : ℂ × ℂ := ((Circle.exp t : ℂ), b)
  have hqe : η i q = g p := (h.ball_tube i t hb.le).symm
  have hqD : q ∈ (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1) := ⟨mem_closedBall_zero_iff.2 (Circle.exp t).norm_coe.le,
    mem_closedBall_zero_iff.2 hb.le⟩
  have hη := h.eventually_handle_diffeo i (q := q) hb
  have h2 := Kirby.eventually_mem_image_of_isBoundaryPoint (f := η i) (s := (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1))
    (ρ := fun y : ℂ × ℂ => 1 - ‖y.1‖ ^ 2) (v := (q.1, 0))
    (contDiff_const.sub ((contDiff_norm_sq ℝ).comp contDiff_fst))
    (by rw [fderiv_one_sub_norm_fst_sq]; simp [q])
    (by show 1 - ‖((Circle.exp t : ℂ))‖ ^ 2 = 0; rw [(Circle.exp t).norm_coe]; norm_num)
    (eventually_mem_bidisc_iff hb) hqD (uniqueDiffOn_bidisc q hqD)
    (hη.mono fun y hy hys => (hy hys).1) (hη.self_of_nhds hqD) (hqe ▸ hbd) univ_mem
  rw [hqe] at h2
  obtain ⟨s, ⟨y, -, hy, hyρ, e1⟩, ⟨z, -, hz, hzρ, e2⟩⟩ := (h1.and h2).exists
  refine h.ball_ne_handle (mem_closedBall_zero_iff.1 hy) hz ?_ (e1.trans e2.symm)
  have : ‖z.1‖ ^ 2 < 1 := by linarith
  exact (sq_lt_one_iff₀ (norm_nonneg _)).1 this

/-- The map of a handle sends the product of the closed disc and the open disc to interior
points. -/
theorem isInteriorPoint_handle (h : IsHandleMaps o T g η) (i : Fin m) {q : ℂ × ℂ}
    (h1 : ‖q.1‖ ≤ 1) (h2 : ‖q.2‖ < 1) : (𝓡∂ 4).IsInteriorPoint (η i q) := by
  rcases h1.lt_or_eq with hlt | heq
  · have hqD : q ∈ (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1) := ⟨mem_closedBall_zero_iff.2 h1, mem_closedBall_zero_iff.2 h2.le⟩
    have hn : (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1 : Set (ℂ × ℂ)) ∈ 𝓝 q := prod_mem_nhds
      (mem_of_superset (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hlt)) ball_subset_closedBall)
      (mem_of_superset (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 h2)) ball_subset_closedBall)
    obtain ⟨hs, A, hA, hAb⟩ := (h.eventually_handle_diffeo i h2).self_of_nhds hqD
    refine (hs.contMDiffAt hn).mdifferentiableAt (by simp)
      |>.isInteriorPoint_of_surjective_mfderiv ?_ BoundarylessManifold.isInteriorPoint
    rw [(hA.hasMFDerivAt hn).mfderiv]
    exact hAb.2
  · have e : q = ((Circle.exp (Complex.arg q.1) : ℂ), q.2) := by
      refine Prod.ext ?_ rfl
      have := Complex.norm_mul_exp_arg_mul_I q.1
      rw [heq] at this
      simpa [Circle.coe_exp] using this.symm
    have hI := h.isInteriorPoint_seam i (Complex.arg q.1) h2
    rwa [h.ball_tube i _ h2.le, ← e] at hI

/-- **The extended handle.**  For `r < 1` the map of the `i`-th handle agrees, near the product of
the closed disc and the closed disc of radius `r`, with an injective local diffeomorphism of an
open set around that product into the interior, whose values outside the bidisc are not values of
the handle. -/
theorem exists_handleExtension (h : IsHandleMaps o T g η) (i : Fin m) {r : ℝ} (hr : r < 1) :
    ∃ (U : Set (ℂ × ℂ)) (Γ : ℂ × ℂ → W), IsOpen U ∧
      closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) r ⊆ U ∧
      (∀ y ∈ U, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ Γ y) ∧ InjOn Γ U ∧
      MapsTo Γ U ((𝓡∂ 4).interior W) ∧ EqOn Γ (η i) (U ∩ (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1)) ∧
      ∀ y ∈ U, ∀ x ∈ (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1), Γ y = η i x → y = x := by
  have := h.compactSpace
  have := h.t2Space
  have hb : ∀ q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) r, ‖q.2‖ < 1 := fun q hq =>
    (mem_closedBall_zero_iff.1 hq.2).trans_lt hr
  refine Manifold.exists_openExtension ((isCompact_closedBall 0 1).prod (isCompact_closedBall 0 1))
    (h.continuousOn_handle i) (h.injOn_handle i)
    ((isCompact_closedBall 0 1).prod (isCompact_closedBall 0 r))
    (fun q hq => ⟨hq.1, mem_closedBall_zero_iff.2 (hb q hq).le⟩)
    (fun q hq => h.isInteriorPoint_handle i (mem_closedBall_zero_iff.1 hq.1) (hb q hq))
    uniqueDiffOn_bidisc (fun q hq => ?_) fun q hq => h.eventually_handle_diffeo i (hb q hq)
  by_cases hq1 : q.1 = 0
  · -- in the interior any regular function that is positive nearby will do
    refine ⟨fun y => 1 + y.1.re, ((1 : ℂ), 0),
      contDiff_const.add (Complex.reCLM.contDiff.comp contDiff_fst), ?_, ?_⟩
    · have hd : HasFDerivAt (fun y : ℂ × ℂ => 1 + y.1.re)
          (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) q :=
        (Complex.reCLM.hasFDerivAt.comp q hasFDerivAt_fst).const_add 1
      rw [hd.fderiv]
      simp
    · filter_upwards [(continuous_fst.norm.continuousAt.eventually_lt continuousAt_const
        (by simp [hq1] : ‖q.1‖ < 1) : ∀ᶠ y : ℂ × ℂ in 𝓝 q, ‖y.1‖ < 1),
        (continuous_snd.norm.continuousAt.eventually_lt continuousAt_const (hb q hq) :
        ∀ᶠ y : ℂ × ℂ in 𝓝 q, ‖y.2‖ < 1)] with y hy1 hy2
      have h0 : -1 < y.1.re := lt_of_lt_of_le (by linarith)
        (abs_le.1 (Complex.abs_re_le_norm y.1)).1
      simp [hy1.le, hy2.le]
      linarith
  · exact ⟨fun y => 1 - ‖y.1‖ ^ 2, (q.1, 0),
      contDiff_const.sub ((contDiff_norm_sq ℝ).comp contDiff_fst),
      by rw [fderiv_one_sub_norm_fst_sq]; simpa using hq1, eventually_mem_bidisc_iff (hb q hq)⟩

end Lasagna.IsHandleMaps

end
