/-
The maps of a 2-handlebody to the sphere which read one handle.
-/
import Canon.Lemmas.Lasagna.CoreFilling.HandleMaps
import Canon.Lemmas.Lasagna.HandleClass.PlaneCollapse

/-!
# Reading one handle of a 2-handlebody on the sphere

For maps `g`, `η` exhibiting `W` as the 2-handlebody of a tube `T`, a handle `i` and a real number
`c`, the map `Lasagna.handleReading T g η i c` sends the point `η i (w, ζ)` of the handle to the
collapse of `(1 + |ζ|) w`, shrinks the cone on the `i`-th solid torus by `c` and collapses all
other points to the north pole.  It is continuous, jointly in `c` and the point, and so of one
homotopy class for all `c`; for large `c` only a thin shell of the 0-handle is not collapsed.

## Main results

* `Lasagna.IsHandleMaps.handleReading_handle`, `handleReading_handle_of_ne`, `handleReading_ball`:
  the values.
* `Lasagna.IsHandleMaps.handleReading_cone`: the values on the cone of the tube, by the collapse.
* `Lasagna.IsHandleMaps.handleReadingMap`, `homotopic_handleReadingMap`: continuity and homotopy.
-/

open Set Metric Function Filter Topology
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace Lasagna

/-- The collapse in the coordinate which vanishes on the outside of the disc: the collapse
followed and preceded by reflections. -/
def gapMap : C(ℂ, S2) where
  toFun v := ⟨!₂[collapseVec (conj v) 0, -collapseVec (conj v) 1, -collapseVec (conj v) 2],
    mem_sphere_zero_iff_norm.2 <| by
      have h := norm_collapseVec (conj v)
      rw [EuclideanSpace.norm_eq] at h ⊢
      simpa [Fin.sum_univ_three] using h⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    have h : ∀ j, Continuous fun v : ℂ => collapseVec (conj v) j := fun j =>
      (PiLp.continuous_apply 2 _ j).comp (continuous_collapseVec.comp Complex.continuous_conj)
    fin_cases i <;> simp <;> first | exact h _ | exact (h _).neg

/-- The two coordinates of the collapse. -/
theorem gapMap_smul {e : ℂ} (he : ‖e‖ = 1) {s : ℝ} (h0 : 0 ≤ s) (h2 : s ≤ 2) :
    gapMap (s • e) = planeCollapse ((2 - s) • e) := by
  have hs : 0 ≤ 2 - s := sub_nonneg.2 h2
  have n1 : ‖conj (s • e)‖ = s := by
    rw [RCLike.norm_conj, norm_smul, he, Real.norm_of_nonneg h0, mul_one]
  have n2 : ‖(2 - s) • e‖ = 2 - s := by
    rw [norm_smul, he, Real.norm_of_nonneg hs, mul_one]
  have g1 : collapseGap (conj (s • e)) = 2 - s := by rw [collapseGap, n1, max_eq_left hs]
  have g2 : collapseGap ((2 - s) • e) = s := by
    rw [collapseGap, n2, sub_sub_cancel, max_eq_left h0]
  apply Subtype.ext
  show !₂[collapseVec (conj (s • e)) 0, -collapseVec (conj (s • e)) 1,
    -collapseVec (conj (s • e)) 2] = collapseVec ((2 - s) • e)
  ext i
  simp only [collapseVec, n1, n2, g1, g2]
  fin_cases i <;> simp <;> ring

/-- The zero of the gap coordinate goes to the north pole. -/
theorem gapMap_zero : gapMap 0 = northPole := by
  have h := gapMap_smul (e := 1) norm_one le_rfl zero_le_two
  rw [zero_smul, sub_zero] at h
  exact h.trans (planeCollapse_of_two_le (by simp))

/-- A vector shortened by `|a|`, and `0` if it is no longer than that. -/
def shrink (p : ℝ × ℂ) : ℂ := (max (‖p.2‖ - |p.1|) 0 / ‖p.2‖) • p.2

theorem shrink_zero_right (a : ℝ) : shrink (a, 0) = 0 := smul_zero _

theorem norm_shrink_le (p : ℝ × ℂ) : ‖shrink p‖ ≤ ‖p.2‖ := by
  rcases eq_or_ne p.2 0 with h | h
  · simp [shrink, h]
  · rw [shrink, norm_smul, norm_div, norm_norm, div_mul_cancel₀ _ (norm_ne_zero_iff.2 h),
      Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (sub_le_self _ (abs_nonneg _)) (norm_nonneg _)

theorem continuous_shrink : Continuous shrink := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  rcases eq_or_ne p.2 0 with h | h
  · have hz : shrink p = 0 := by simp [shrink, h]
    rw [ContinuousAt, hz]
    refine squeeze_zero_norm norm_shrink_le ?_
    have := (continuous_snd.norm : Continuous fun q : ℝ × ℂ => ‖q.2‖).tendsto p
    rwa [h, norm_zero] at this
  · exact (((continuous_snd.norm.sub continuous_fst.abs).max continuous_const).continuousAt.div
      continuous_snd.norm.continuousAt (norm_ne_zero_iff.2 h)).smul continuous_snd.continuousAt

/-- Shortening a multiple of a unit vector. -/
theorem shrink_smul {a s : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) {e : ℂ} (he : ‖e‖ = 1) :
    shrink (a, s • e) = max (s - a) 0 • e := by
  rcases hs.eq_or_lt with rfl | hs
  · simp [shrink, max_eq_right (neg_nonpos.2 ha)]
  · rw [shrink, norm_smul, he, mul_one, Real.norm_of_nonneg hs.le, abs_of_nonneg ha, smul_smul,
      div_mul_cancel₀ _ hs.ne']

/-- The shrunk gap coordinate in terms of the collapse. -/
theorem gapMap_shrink_smul {a s : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) (h2 : s ≤ 2) {e : ℂ}
    (he : ‖e‖ = 1) : gapMap (shrink (a, s • e)) = planeCollapse ((2 - s + a) • e) := by
  rw [shrink_smul ha hs he]
  rcases le_or_gt s a with h | h
  · rw [max_eq_right (by linarith), zero_smul, gapMap_zero, planeCollapse_of_two_le]
    rw [norm_smul, he, mul_one, Real.norm_of_nonneg (by linarith)]
    linarith
  · rw [max_eq_left (by linarith), gapMap_smul he (by linarith) (by linarith),
      show 2 - (s - a) = 2 - s + a by ring]

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}

open scoped Classical in
/-- On the `i`-th solid torus of the tube the distance to its edge times the angle, and `0`
outside. -/
def tubeGap (T : Knot.Tube L) (i : Fin m) (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : ℂ :=
  if h : ∃ q : ℝ × ℂ, ‖q.2‖ ≤ 1 ∧ T i q = y then
    (1 - ‖h.choose.2‖) • (Circle.exp h.choose.1 : ℂ)
  else 0

theorem tubeGap_apply (T : Knot.Tube L) (i : Fin m) {t : ℝ} {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) :
    tubeGap T i (T i (t, ζ)) = (1 - ‖ζ‖) • (Circle.exp t : ℂ) := by
  have h : ∃ q : ℝ × ℂ, ‖q.2‖ ≤ 1 ∧ T i q = T i (t, ζ) := ⟨(t, ζ), hζ, rfl⟩
  rw [tubeGap, dif_pos h]
  obtain ⟨-, h2, k, hk⟩ := T.injective
    (show T i (h.choose.1, h.choose.2) = T i (t, ζ) from h.choose_spec.2)
  rw [h2, Circle.exp_eq_exp.2 ⟨k, sub_eq_iff_eq_add'.1 hk⟩]

theorem tubeGap_eq_zero (T : Knot.Tube L) (i : Fin m)
    {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hy : y ∉ T i '' (univ ×ˢ ball (0 : ℂ) 1)) :
    tubeGap T i y = 0 := by
  rw [tubeGap]
  split_ifs with h
  · have h1 : ‖h.choose.2‖ = 1 := le_antisymm h.choose_spec.1 <| not_lt.1 fun hlt =>
      hy ⟨h.choose, ⟨mem_univ _, mem_ball_zero_iff.2 hlt⟩, h.choose_spec.2⟩
    rw [h1, sub_self, zero_smul]
  · rfl

theorem tubeGap_apply_of_ne (T : Knot.Tube L) {i j : Fin m} (hij : j ≠ i) (q : ℝ × ℂ) :
    tubeGap T i (T j q) = 0 :=
  tubeGap_eq_zero T i fun ⟨_, _, e⟩ => hij (T.injective e).1.symm

theorem continuous_tubeGap (T : Knot.Tube L) (i : Fin m) : Continuous (tubeGap T i) := by
  have hK : IsClosed (T i '' (univ ×ˢ ball (0 : ℂ) 1))ᶜ :=
    (T.isOpenMap i _ (isOpen_univ.prod isOpen_ball)).isClosed_compl
  have : CompactSpace ↥(T i '' (univ ×ˢ ball (0 : ℂ) 1))ᶜ :=
    isCompact_iff_compactSpace.1 hK.isCompact
  have hc : Continuous (Sum.elim (T.solidTorusMap i)
      (Subtype.val : ↥(T i '' (univ ×ˢ ball (0 : ℂ) 1))ᶜ → _)) :=
    (T.continuous_solidTorusMap i).sumElim continuous_subtype_val
  have hsurj : Surjective (Sum.elim (T.solidTorusMap i)
      (Subtype.val : ↥(T i '' (univ ×ˢ ball (0 : ℂ) 1))ᶜ → _)) := by
    intro y
    by_cases hy : y ∈ T i '' (univ ×ˢ ball (0 : ℂ) 1)
    · obtain ⟨⟨t, ζ⟩, ⟨-, hζ⟩, rfl⟩ := hy
      exact ⟨Sum.inl (⟨ζ, ball_subset_closedBall hζ⟩, Circle.exp t),
        T.solidTorusMap_exp i ⟨ζ, ball_subset_closedBall hζ⟩ t⟩
    · exact ⟨Sum.inr ⟨y, hy⟩, rfl⟩
  rw [(hc.isClosedMap.isQuotientMap hc hsurj).continuous_iff]
  refine Continuous.congr (f := Sum.elim
    (fun x : closedBall (0 : ℂ) 1 × Circle => (1 - ‖(x.1 : ℂ)‖) • (x.2 : ℂ)) fun _ => 0)
    (Continuous.sumElim (by fun_prop) continuous_const) ?_
  rintro (⟨w, v⟩ | y)
  · show _ = tubeGap T i (T i (Complex.arg (v : ℂ), (w : ℂ)))
    rw [tubeGap_apply T i (mem_closedBall_zero_iff.1 w.2), Circle.exp_arg]
    rfl
  · exact (tubeGap_eq_zero T i y.2).symm

variable {W : Type} {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W}

open scoped Classical in
/-- The map to the sphere which reads the `i`-th handle, with the cone of its solid torus
shrunk by `c`. -/
def handleReading (T : Knot.Tube L) (g : EuclideanSpace ℝ (Fin 4) → W) (η : Fin m → ℂ × ℂ → W)
    (i : Fin m) (c : ℝ) (x : W) : S2 :=
  if h : ∃ q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1, η i q = x then
    planeCollapse ((1 + ‖h.choose.2‖) • h.choose.1)
  else if h : ∃ p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      p.1 ∈ Icc (0 : ℝ) 1 ∧ g (p.1 • (p.2 : EuclideanSpace ℝ (Fin 4))) = x then
    gapMap (shrink (c * (1 - h.choose.1), h.choose.1 • tubeGap T i h.choose.2))
  else northPole

namespace IsHandleMaps

variable [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {o : Manifold.Orientation (𝓡∂ 4) W} {T : Knot.Tube L}

/-- A multiple at most `1` of a unit vector is in the closed ball. -/
theorem norm_smul_le_one {ρ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1)
    (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ‖ρ • (y : EuclideanSpace ℝ (Fin 4))‖ ≤ 1 := by
  rw [norm_smul, mem_sphere_zero_iff_norm.1 y.2, mul_one, Real.norm_of_nonneg hρ.1]
  exact hρ.2

/-- A point of the unit sphere scaled to be a point of the sphere. -/
theorem eq_of_smul_eq_coe {ρ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1)
    {y z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (h : ρ • (y : EuclideanSpace ℝ (Fin 4)) = z) : ρ = 1 ∧ y = z := by
  have h1 := congrArg norm h
  rw [norm_smul, mem_sphere_zero_iff_norm.1 y.2, mem_sphere_zero_iff_norm.1 z.2, mul_one,
    Real.norm_of_nonneg hρ.1] at h1
  exact ⟨h1, Subtype.ext (by rwa [h1, one_smul] at h)⟩

theorem handleReading_handle (h : IsHandleMaps o T g η) (i : Fin m) (c : ℝ) {q : ℂ × ℂ}
    (hq : q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1) :
    handleReading T g η i c (η i q) = planeCollapse ((1 + ‖q.2‖) • q.1) := by
  have he : ∃ q' ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1, η i q' = η i q := ⟨q, hq, rfl⟩
  rw [handleReading, dif_pos he]
  rw [((h.handle_eq_handle_iff he.choose_spec.1 hq).1 he.choose_spec.2).2]

theorem handleReading_ball (h : IsHandleMaps o T g η) (i : Fin m) (c : ℝ) {ρ : ℝ}
    (hρ : ρ ∈ Icc (0 : ℝ) 1) (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    handleReading T g η i c (g (ρ • (y : EuclideanSpace ℝ (Fin 4)))) =
      gapMap (shrink (c * (1 - ρ), ρ • tubeGap T i y)) := by
  rw [handleReading]
  split_ifs with he he'
  · obtain ⟨hqm, hqe⟩ := he.choose_spec
    generalize he.choose = q at hqm hqe ⊢
    clear he
    obtain ⟨hn, hp⟩ := (h.ball_eq_handle_iff (norm_smul_le_one hρ y) hqm).1 hqe.symm
    obtain ⟨rfl, hy⟩ := eq_of_smul_eq_coe hρ hp
    have hz : ‖q.2‖ ≤ 1 := mem_closedBall_zero_iff.1 hqm.2
    have he1 : (Circle.exp (Complex.arg q.1) : ℂ) = q.1 := by
      rw [Circle.coe_exp]
      simpa [hn] using Complex.norm_mul_exp_arg_mul_I q.1
    rw [sub_self, mul_zero, one_smul, hy, tubeGap_apply T i hz,
      gapMap_shrink_smul le_rfl (sub_nonneg.2 hz) (by linarith [norm_nonneg q.2])
      (Circle.norm_coe _), he1]
    congr 2
    ring
  · obtain ⟨hp1, hp2⟩ := he'.choose_spec
    generalize he'.choose = p at hp1 hp2 ⊢
    have e := h.injOn_ball (mem_closedBall_zero_iff.2 (norm_smul_le_one hp1 _))
      (mem_closedBall_zero_iff.2 (norm_smul_le_one hρ y)) hp2
    have hr : p.1 = ρ := by
      have := congrArg norm e
      rwa [norm_smul, norm_smul, mem_sphere_zero_iff_norm.1 y.2,
        mem_sphere_zero_iff_norm.1 p.2.2, mul_one, mul_one, Real.norm_of_nonneg hp1.1,
        Real.norm_of_nonneg hρ.1] at this
    rw [hr] at e ⊢
    rcases eq_or_ne ρ 0 with h0 | h0
    · simp [h0]
    · rw [Subtype.ext (smul_right_injective _ h0 e)]
  · exact absurd ⟨(ρ, y), hρ, rfl⟩ he'

theorem handleReading_handle_of_ne (h : IsHandleMaps o T g η) {i j : Fin m} (hij : j ≠ i)
    (c : ℝ) {q : ℂ × ℂ} (hq : q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1) :
    handleReading T g η i c (η j q) = northPole := by
  rw [handleReading]
  split_ifs with he he'
  · exact absurd ((h.handle_eq_handle_iff he.choose_spec.1 hq).1 he.choose_spec.2).1 hij.symm
  · obtain ⟨hp1, hp2⟩ := he'.choose_spec
    generalize he'.choose = p at hp1 hp2 ⊢
    obtain ⟨-, hy⟩ := eq_of_smul_eq_coe hp1
      ((h.ball_eq_handle_iff (norm_smul_le_one hp1 _) hq).1 hp2).2
    rw [hy, tubeGap_apply_of_ne T hij, smul_zero, shrink_zero_right, gapMap_zero]
  · rfl

/-- The values on the cone of the `i`-th solid torus. -/
theorem handleReading_cone (h : IsHandleMaps o T g η) (i : Fin m) {c : ℝ} (hc : 0 ≤ c) {ρ : ℝ}
    (hρ : ρ ∈ Icc (0 : ℝ) 1) {t : ℝ} {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) :
    handleReading T g η i c (g (ρ • (T i (t, ζ) : EuclideanSpace ℝ (Fin 4)))) =
      planeCollapse ((2 - ρ * (1 - ‖ζ‖) + c * (1 - ρ)) • (Circle.exp t : ℂ)) := by
  rw [h.handleReading_ball i c hρ, tubeGap_apply T i hζ, smul_smul,
    gapMap_shrink_smul (mul_nonneg hc (sub_nonneg.2 hρ.2))
      (mul_nonneg hρ.1 (sub_nonneg.2 hζ))
      (by nlinarith [norm_nonneg ζ, hρ.1, hρ.2]) (Circle.norm_coe _)]

/-- The reading of a handle is continuous, jointly with a continuous choice of `c`. -/
theorem continuous_handleReading (h : IsHandleMaps o T g η) (i : Fin m) {c : unitInterval → ℝ}
    (hc : Continuous c) :
    Continuous fun p : unitInterval × W => handleReading T g η i (c p.1) p.2 := by
  have := h.t2Space
  have hg : Continuous fun x : Icc (0 : ℝ) 1 × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      g ((x.1 : ℝ) • (x.2 : EuclideanSpace ℝ (Fin 4))) :=
    h.continuousOn_ball.comp_continuous (by fun_prop) fun x =>
      mem_closedBall_zero_iff.2 (norm_smul_le_one x.1.2 x.2)
  have hη : Continuous fun x : Fin m × closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1 =>
      η x.1 ((x.2.1 : ℂ), (x.2.2 : ℂ)) :=
    continuous_prod_of_discrete_left.2 fun j =>
      (h.continuousOn_handle j).comp_continuous (by fun_prop) fun x => ⟨x.1.2, x.2.2⟩
  set π : (unitInterval × Fin m × closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1) ⊕
      (unitInterval × Icc (0 : ℝ) 1 × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) →
      unitInterval × W :=
    Sum.elim (fun x => (x.1, η x.2.1 ((x.2.2.1 : ℂ), (x.2.2.2 : ℂ))))
      fun x => (x.1, g ((x.2.1 : ℝ) • (x.2.2 : EuclideanSpace ℝ (Fin 4))))
  have hπ : Continuous π :=
    (continuous_fst.prodMk (hη.comp continuous_snd)).sumElim
      (continuous_fst.prodMk (hg.comp continuous_snd))
  have hsurj : Surjective π := by
    rintro ⟨τ, x⟩
    obtain ⟨φ, hgφ, hηφ, -⟩ := h
    rcases Kirby.Trace.exists_ball_or_handle (Kirby.attachingMap T) (φ.symm x) with
      ⟨p, hp⟩ | ⟨j, q, hq⟩
    · rcases eq_or_ne (p : EuclideanSpace ℝ (Fin 4)) 0 with h0 | h0
      · refine ⟨Sum.inr (τ, ⟨0, le_rfl, zero_le_one⟩,
          ⟨EuclideanSpace.single 0 1, by simp⟩), ?_⟩
        show (τ, g ((0 : ℝ) • _)) = _
        rw [zero_smul, ← h0, hgφ p, hp, φ.apply_symm_apply]
      · refine ⟨Sum.inr (τ, ⟨‖(p : EuclideanSpace ℝ (Fin 4))‖, norm_nonneg _,
          mem_closedBall_zero_iff.1 p.2⟩,
          ⟨‖(p : EuclideanSpace ℝ (Fin 4))‖⁻¹ • (p : EuclideanSpace ℝ (Fin 4)), by
            simp [norm_smul, h0]⟩), ?_⟩
        show (τ, g (‖(p : EuclideanSpace ℝ (Fin 4))‖ • _)) = _
        rw [smul_inv_smul₀ (norm_ne_zero_iff.2 h0), hgφ p, hp, φ.apply_symm_apply]
    · refine ⟨Sum.inl (τ, j, q.1, q.2), ?_⟩
      show (τ, η j ((q.1 : ℂ), (q.2 : ℂ))) = _
      rw [hηφ j q, hq, φ.apply_symm_apply]
  rw [(hπ.isClosedMap.isQuotientMap hπ hsurj).continuous_iff]
  refine Continuous.congr (f := Sum.elim
    (fun x : unitInterval × Fin m × closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1 =>
      if x.2.1 = i then planeCollapse ((1 + ‖(x.2.2.2 : ℂ)‖) • (x.2.2.1 : ℂ)) else northPole)
    fun x : unitInterval × Icc (0 : ℝ) 1 × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      gapMap (shrink (c x.1 * (1 - x.2.1), (x.2.1 : ℝ) • tubeGap T i x.2.2))) ?_ ?_
  · refine Continuous.sumElim ?_ (gapMap.continuous.comp (continuous_shrink.comp ?_))
    · have hcomp : Continuous fun y : Fin m × closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1 =>
          if y.1 = i then planeCollapse ((1 + ‖(y.2.2 : ℂ)‖) • (y.2.1 : ℂ)) else northPole :=
        continuous_prod_of_discrete_left.2 fun j => by
          by_cases hj : j = i
          · simp only [hj, if_true]
            exact planeCollapse.continuous.comp (by fun_prop)
          · simp only [hj, if_false]
            exact continuous_const
      exact hcomp.comp continuous_snd
    · have := continuous_tubeGap T i
      fun_prop
  · rintro (⟨τ, j, w, ζ⟩ | ⟨τ, ρ, y⟩)
    · show (if j = i then _ else _) = handleReading T g η i (c τ) (η j ((w : ℂ), (ζ : ℂ)))
      split_ifs with hji
      · subst hji
        rw [h.handleReading_handle j _ ⟨w.2, ζ.2⟩]
      · rw [h.handleReading_handle_of_ne hji _ ⟨w.2, ζ.2⟩]
    · exact (h.handleReading_ball i (c τ) ρ.2 y).symm

/-- The reading of a handle as a continuous map. -/
def handleReadingMap (h : IsHandleMaps o T g η) (i : Fin m) (c : ℝ) : C(W, S2) :=
  ⟨handleReading T g η i c, by
    have hj := h.continuous_handleReading i (c := fun _ => c) continuous_const
    have hp : Continuous fun x : W => ((0 : unitInterval), x) :=
      continuous_const.prodMk continuous_id
    exact Continuous.comp (g := fun p : unitInterval × W => handleReading T g η i c p.2) hj hp⟩

/-- The readings of a handle for different `c` are homotopic. -/
theorem homotopic_handleReadingMap (h : IsHandleMaps o T g η) (i : Fin m) (c c' : ℝ) :
    (h.handleReadingMap i c).Homotopic (h.handleReadingMap i c') :=
  ⟨{ toFun := fun p => handleReading T g η i (c + (p.1 : ℝ) * (c' - c)) p.2
     continuous_toFun := h.continuous_handleReading i
       (c := fun τ : unitInterval => c + (τ : ℝ) * (c' - c)) (by fun_prop)
     map_zero_left := fun x => by
       show handleReading T g η i (c + ((0 : unitInterval) : ℝ) * (c' - c)) x = _
       rw [Icc.coe_zero, zero_mul, add_zero]
       rfl
     map_one_left := fun x => by
       show handleReading T g η i (c + ((1 : unitInterval) : ℝ) * (c' - c)) x = _
       rw [Icc.coe_one, one_mul, add_sub_cancel]
       rfl }⟩

end IsHandleMaps

end Lasagna

end
