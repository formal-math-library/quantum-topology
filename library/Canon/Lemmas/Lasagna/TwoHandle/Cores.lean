/-
The fillings by flat cores of a handle chart.
-/
import Canon.Lemmas.Lasagna.CoreFilling.EmptyBoundary
import Canon.Lemmas.Lasagna.CoreFilling.HandleMaps
import Canon.Lemmas.Lasagna.FlatDisc
import Canon.Lemmas.Lasagna.HandleBall
import Canon.Lemmas.Lasagna.TwoHandle.ChartExists
import Canon.Lemmas.Lasagna.TwoHandle.InnerBall
import Canon.Lemmas.Lasagna.TwoHandle.Standard
import Canon.Lemmas.Manifold.DiscreteCopies
import Canon.Lemmas.Manifold.Orientation.PlaneFrames

/-!
# Fillings by flat cores

In a handle chart the flat discs `w ↦ H (a.1) (w, a.point)`, `‖w‖ ≤ 2 - r`, of the strands of a
cable make with the ball `g (r B)` a filling, the one described by
`Lasagna.HandleChart.IsCores`.  It is a filling by parallel copies of the cores as soon as the
parts of the discs over `‖w‖ ≤ 1` are graphs of a core profile in the handles.

## Main results

* `Lasagna.HandleChart.exists_isCores`: the filling exists for every cable and every radius.
* `Lasagna.HandleChart.IsCores.isCoreFilling`: when it is a filling by cores.
* `Lasagna.IsHandleMaps.exists_isCoreFilling`: every cable has a filling by cores, flat in some
  handle chart.
-/

open scoped Manifold ContDiff Topology
open Metric Module Set Filter
open Kirby.UnknotZeroTrace (Disc)

noncomputable section

namespace Lasagna

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L}

/-- Some positive number separates the strands of a cable. -/
theorem Strand.exists_separation (k : (Fin m → ℕ) × (Fin m → ℕ)) : ∃ δ, IsSeparating k δ := by
  have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ a : Strand k, ‖a.point‖ + δ ≤ 1 :=
    eventually_all.2 fun a => by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.2 a.norm_point_lt))] with δ hδ
      rw [mem_Iio] at hδ
      linarith
  have h2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ a b : Strand k, a.1 = b.1 → a ≠ b →
      2 * δ ≤ ‖a.point - b.point‖ :=
    eventually_all.2 fun a => eventually_all.2 fun b => by
      by_cases hab : a.1 = b.1 ∧ a ≠ b
      · have h : 0 < ‖a.point - b.point‖ / 2 := half_pos (norm_pos_iff.2
          (sub_ne_zero.2 fun e => hab.2 (Strand.point_injective hab.1 e)))
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds h)] with δ hδ _ _
        rw [mem_Iio] at hδ
        linarith
      · exact Eventually.of_forall fun δ hi hn => absurd ⟨hi, hn⟩ hab
  have h0 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ, hδ, hδ', hδ''⟩ := (h0.and (h1.and h2)).exists
  exact ⟨δ, hδ, hδ', hδ''⟩

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {o : Manifold.Orientation (𝓡∂ 4) W}
  {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W}

namespace HandleChart

variable (H : HandleChart o g η T) {k : (Fin m → ℕ) × (Fin m → ℕ)} {r : ℝ}

theorem isOpen_handleDomain : IsOpen handleDomain := isOpen_ball.prod isOpen_ball

theorem mem_handleDomain {w z : ℂ} (hw : ‖w‖ < 2) (hz : ‖z‖ < 1) : (w, z) ∈ handleDomain :=
  ⟨mem_ball_zero_iff.2 hw, mem_ball_zero_iff.2 hz⟩

/-- The charts are smooth. -/
theorem contMDiffOn (i : Fin m) : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ (H i) handleDomain :=
  fun q hq => (H.isLocalDiffeomorphAt' i q hq).contMDiffAt.contMDiffWithinAt

theorem mdifferentiableAt (i : Fin m) {q : ℂ × ℂ} (hq : q ∈ handleDomain) :
    MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (H i) q :=
  (H.isLocalDiffeomorphAt' i q hq).mdifferentiableAt (by simp)

theorem mfderiv_injective (i : Fin m) {q : ℂ × ℂ} (hq : q ∈ handleDomain) :
    Function.Injective (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (H i) q) := by
  have hd := H.isLocalDiffeomorphAt' i q hq
  exact (hd.mfderivToContinuousLinearEquiv (by simp)).injective

/-- The flat discs, as far as `g (r B)`, consist of the rays outside the ball and of the parts over
the closed unit disc. -/
theorem coreCarrier_eq (hr : r ∈ Ioo (0 : ℝ) 1) :
    H.coreCarrier k r =
      {x | ∃ (a : Strand k) (t : ℝ), ∃ ρ ∈ Icc r 1,
          x = g (ρ • (T a.1 (t, a.point) : EuclideanSpace ℝ (Fin 4)))} ∪
        {x | ∃ a : Strand k, x ∈ (fun w => H a.1 (w, a.point)) '' closedBall (0 : ℂ) 1} := by
  ext x
  constructor
  · rintro ⟨a, w, hw, rfl⟩
    rcases le_or_gt ‖w‖ 1 with h | h
    · exact Or.inr ⟨a, w, mem_closedBall_zero_iff.2 h, rfl⟩
    · exact Or.inl ⟨a, w.arg, 2 - ‖w‖, ⟨by linarith, by linarith⟩,
        H.eq_radial' _ _ _ h.le (by linarith [hr.1]) a.norm_point_lt⟩
  · rintro (⟨a, t, ρ, ⟨h1, h2⟩, rfl⟩ | ⟨a, w, hw, rfl⟩)
    · refine ⟨a, ((2 - ρ : ℝ) : ℂ) * Circle.exp t, ?_, ?_⟩
      · rw [norm_mul, (Circle.exp t).norm_coe, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (by linarith)]
        linarith
      · rw [Circle.coe_exp, H.apply_polar _ t (by linarith) (by linarith [hr.1])
          a.norm_point_lt, sub_sub_cancel]
    · exact ⟨a, w, by linarith [mem_closedBall_zero_iff.1 hw, hr.2], rfl⟩

/-- The discs meet the closed ball `g (r B)` exactly in the cable on its sphere. -/
theorem coreCarrier_inter_ball (h : IsHandleMaps o T g η) (hr : r ∈ Ioo (0 : ℝ) 1) :
    H.coreCarrier k r ∩ (fun p => g (r • p)) '' closedBall 0 1 =
      {x | ∃ (a : Strand k) (t : ℝ),
        x = g (r • (T a.1 (t, a.point) : EuclideanSpace ℝ (Fin 4)))} := by
  ext x
  constructor
  · rintro ⟨hx, p, hp, rfl⟩
    obtain ⟨q, hq, rfl⟩ := H.mem_cable_of_mem_coreCarrier h hr hp hx
    obtain ⟨a, t, rfl⟩ := mem_carrier_cable.1 hq
    exact ⟨a, t, rfl⟩
  · rintro ⟨a, t, rfl⟩
    refine ⟨?_, _, mem_closedBall_zero_iff.2
      (mem_sphere_zero_iff_norm.1 (T a.1 (t, a.point)).2).le, rfl⟩
    rw [H.coreCarrier_eq hr]
    exact Or.inl ⟨a, t, r, ⟨le_rfl, hr.2.le⟩, rfl⟩

/-- The discs have no boundary points of the manifold. -/
theorem coreCarrier_inter_boundary (hr : r ∈ Ioo (0 : ℝ) 1) :
    H.coreCarrier k r ∩ (𝓡∂ 4).boundary W = ∅ := by
  refine eq_empty_iff_forall_notMem.2 ?_
  rintro _ ⟨⟨a, w, hw, rfl⟩, hb⟩
  exact ((𝓡∂ 4).isBoundaryPoint_iff_not_isInteriorPoint _).1 hb
    (H.isInteriorPoint' _ _ (mem_handleDomain (by linarith [hr.1]) a.norm_point_lt))

/-- The coordinate of the plane of the parameter disc in the first coordinate of the chart: it
turns against the direction of the strand, so that the outer circle runs along it. -/
def coreLift (r : ℝ) (a : Strand k) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
  (EuclideanSpace.proj (0 : Fin 2)).smulRight ((2 - r : ℝ) : ℂ) +
    (EuclideanSpace.proj (1 : Fin 2)).smulRight (((-(a.direction * (2 - r)) : ℝ) : ℂ) * Complex.I)

theorem re_coreLift (a : Strand k) (y : EuclideanSpace ℝ (Fin 2)) :
    (coreLift r a y).re = (2 - r) * y 0 := by
  simp [coreLift, mul_comm]

theorem im_coreLift (a : Strand k) (y : EuclideanSpace ℝ (Fin 2)) :
    (coreLift r a y).im = -(a.direction * (2 - r)) * y 1 := by
  simp [coreLift, mul_comm]

theorem norm_coreLift (hr : r < 2) (a : Strand k) (y : EuclideanSpace ℝ (Fin 2)) :
    ‖coreLift r a y‖ = (2 - r) * ‖y‖ := by
  have hd : a.direction ^ 2 = 1 := by rcases a.direction_eq with h | h <;> simp [h]
  refine (pow_left_inj₀ (norm_nonneg _) (mul_nonneg (by linarith) (norm_nonneg _))
    two_ne_zero).1 ?_
  rw [Complex.sq_norm, Complex.normSq_apply, re_coreLift, im_coreLift, mul_pow,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  linear_combination ((2 - r) ^ 2 * (y 1) ^ 2) * hd

theorem det_coreLift (a : Strand k) (u v : EuclideanSpace ℝ (Fin 2)) :
    a.direction * ((coreLift r a u).re * (coreLift r a v).im -
      (coreLift r a u).im * (coreLift r a v).re) =
      -((2 - r) ^ 2 * (u 0 * v 1 - u 1 * v 0)) := by
  have hd : a.direction ^ 2 = 1 := by rcases a.direction_eq with h | h <;> simp [h]
  simp only [re_coreLift, im_coreLift]
  linear_combination -((2 - r) ^ 2 * (u 0 * v 1 - u 1 * v 0)) * hd

theorem exists_coreLift_eq (hr : r < 2) (a : Strand k) (w : ℂ) :
    ∃ y, coreLift r a y = w := by
  have h2 : 2 - r ≠ 0 := by linarith
  refine ⟨!₂[w.re / (2 - r), -(a.direction * w.im) / (2 - r)], Complex.ext ?_ ?_⟩
  · rw [re_coreLift]
    simp
    field_simp
  · rw [im_coreLift]
    rcases a.direction_eq with h | h <;> simp [h] <;> field_simp
    all_goals ring

variable [T2Space W]

/-- The flat discs of a cable form a surface. -/
theorem exists_coreSurface (k : (Fin m → ℕ) × (Fin m → ℕ)) (hr : r ∈ Ioo (0 : ℝ) 1) :
    ∃ S : Surface (𝓡∂ 4) W, S.carrier = H.coreCarrier k r ∧ S.frames = H.coreFrames k r ∧
      S.normal = H.coreNormal k r ∧
      S.boundary =
        {x | ∃ (a : Strand k) (t : ℝ),
          x = g (r • (T a.1 (t, a.point) : EuclideanSpace ℝ (Fin 4)))} := by
  let P := Strand k × Disc
  let _ : ChartedSpace (EuclideanHalfSpace 2) P :=
    Manifold.copiesChartedSpace (Strand k) (EuclideanHalfSpace 2) Disc
  have _ : IsManifold (𝓡∂ 2) ∞ P := Manifold.isManifold_copies
  have _ : IsManifold (𝓡∂ 2) 1 P := IsManifold.of_le (n := ∞) (by simp)
  have hr2 : r < 2 := by linarith [hr.2]
  -- maps given on each copy
  have hfst : ∀ s : P, ∀ᶠ s' in 𝓝 s, s'.1 = s.1 := fun s =>
    ((isOpen_discrete ({s.1} : Set (Strand k))).preimage continuous_fst).mem_nhds rfl
  let φ : P → EuclideanSpace ℝ (Fin 2) := fun s => s.2.val
  have hφ : ContMDiff (𝓡∂ 2) (𝓡 2) ∞ φ := Disc.contMDiff_val.comp Manifold.contMDiff_snd_copies
  have hφ' : ∀ s, Function.Bijective (mfderiv (𝓡∂ 2) (𝓡 2) φ s) := fun s => by
    have hs := Manifold.isLocalDiffeomorphAt_snd_copies (I := 𝓡∂ 2) (k := ∞) s
    have e : mfderiv (𝓡∂ 2) (𝓡 2) φ s =
        (mfderiv (𝓡∂ 2) (𝓡 2) Disc.val s.2).comp (mfderiv (𝓡∂ 2) (𝓡∂ 2) Prod.snd s) :=
      mfderiv_comp s (Disc.contMDiff_val.mdifferentiable (by simp) _)
        (hs.mdifferentiableAt (by simp))
    rw [e]
    exact (FlatDisc.bijective_mvfderiv_val s.2).comp
      (hs.mfderivToContinuousLinearEquiv (by simp)).bijective
  let G : Strand k → EuclideanSpace ℝ (Fin 2) → ℂ × ℂ := fun a y => (coreLift r a y, a.point)
  let D : Strand k → Set (EuclideanSpace ℝ (Fin 2)) := fun a => {y | ‖coreLift r a y‖ < 2}
  have hD : ∀ a, IsOpen (D a) := fun a =>
    isOpen_lt (coreLift r a).continuous.norm continuous_const
  have hG : ∀ (a : Strand k) (y), y ∈ D a → G a y ∈ handleDomain := fun a y hy =>
    mem_handleDomain hy a.norm_point_lt
  have hval : ∀ s : P, φ s ∈ D s.1 := fun s => by
    show ‖_‖ < 2
    rw [norm_coreLift hr2]
    calc (2 - r) * ‖s.2.val‖ ≤ (2 - r) * 1 :=
          mul_le_mul_of_nonneg_left s.2.norm_val_le (by linarith)
      _ < 2 := by linarith [hr.1]
  have hGs : ∀ a, ContDiff ℝ ∞ (G a) := fun a => (coreLift r a).contDiff.prodMk contDiff_const
  let ι : P → W := fun s => H s.1.1 (G s.1 (φ s))
  let ν : P → TangentBundle (𝓡∂ 4) W := fun s => H.push s.1.1 (G s.1 (φ s)) (0, Complex.I)
  have hι : ∀ a, ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 4) ∞
      (fun y => H a.1 (G a y)) (D a) := fun a =>
    (H.contMDiffOn a.1).comp (hGs a).contMDiff.contMDiffOn (hG a)
  have hιs : ContMDiff (𝓡∂ 2) (𝓡∂ 4) ∞ ι := fun s => by
    refine (((hι s.1).contMDiffAt ((hD s.1).mem_nhds (hval s))).comp s
      (hφ s)).congr_of_eventuallyEq ?_
    filter_upwards [hfst s] with s' hs'
    show H s'.1.1 (G s'.1 _) = _
    rw [hs']
    rfl
  have hdι : ∀ s (v : TangentSpace (𝓡∂ 2) s), mfderiv (𝓡∂ 2) (𝓡∂ 4) ι s v =
      mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (H s.1.1) (G s.1 (φ s))
        (coreLift r s.1 (mvfderiv (𝓡∂ 2) φ s v), (0 : ℂ)) := fun s v => by
    have e : ι =ᶠ[𝓝 s] (H s.1.1 ∘ G s.1) ∘ φ := by
      filter_upwards [hfst s] with s' hs'
      show H s'.1.1 (G s'.1 _) = _
      rw [hs']
      rfl
    have hG' : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℂ × ℂ) (G s.1) (φ s)
        ((coreLift r s.1).prod 0) :=
      ((coreLift r s.1).hasFDerivAt.prodMk (hasFDerivAt_const s.1.point (φ s))).hasMFDerivAt
    have hH := (H.mdifferentiableAt s.1.1 (hG _ _ (hval s))).hasMFDerivAt
    rw [((((hH.comp (φ s) hG').comp s ((hφ.mdifferentiable (by simp)) s).hasMFDerivAt)
      ).congr_of_eventuallyEq e).mfderiv]
    rfl
  have hνs : ContMDiff (𝓡∂ 2) (𝓡∂ 4).tangent ∞ ν := fun s => by
    have hσ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℂ × ℂ).tangent ∞
        fun y => (⟨G s.1 y, ((0 : ℂ), Complex.I)⟩ : TangentBundle 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ)) := by
      intro y
      rw [Bundle.contMDiffAt_totalSpace]
      refine ⟨(hGs s.1).contMDiff y, ?_⟩
      exact contMDiffAt_const (c := ((0 : ℂ), Complex.I)) |>.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x => by simp)
    have ht : ContMDiffOn 𝓘(ℝ, ℂ × ℂ).tangent (𝓡∂ 4).tangent ∞
        (tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (H s.1.1)) (Bundle.TotalSpace.proj ⁻¹' handleDomain) :=
      ((H.contMDiffOn s.1.1).contMDiffOn_tangentMapWithin (m := ∞) (by simp)
        isOpen_handleDomain.uniqueMDiffOn).congr fun q hq =>
          (tangentMapWithin_eq_tangentMap (isOpen_handleDomain.uniqueMDiffOn _ hq)
            (H.mdifferentiableAt _ hq)).symm
    have h := (ht.comp hσ.contMDiffOn fun y (hy : y ∈ D s.1) => hG _ _ hy).contMDiffAt
      ((hD s.1).mem_nhds (hval s))
    refine (h.comp s (hφ s)).congr_of_eventuallyEq ?_
    filter_upwards [hfst s] with s' hs'
    show H.push s'.1.1 (G s'.1 _) _ = _
    rw [hs']
    rfl
  have hinj : Function.Injective ι := fun s s' e => by
    obtain ⟨h1, h2⟩ := H.injective' _ _ _ (hG _ _ (hval s)) _ (hG _ _ (hval s')) e
    obtain ⟨a, x⟩ := s
    obtain ⟨a', x'⟩ := s'
    obtain rfl : a = a' := Strand.point_injective h1 (congrArg Prod.snd h2)
    refine Prod.ext rfl (Disc.ext ?_)
    have h3 : coreLift r a (x.val - x'.val) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact congrArg Prod.fst h2
    have h4 := congrArg norm h3
    rw [norm_coreLift hr2, norm_zero, mul_eq_zero, norm_eq_zero] at h4
    exact sub_eq_zero.1 (h4.resolve_left (by linarith))
  have hd : ∀ s, Function.Injective (mfderiv (𝓡∂ 2) (𝓡∂ 4) ι s) := fun s u v e => by
    rw [hdι, hdι] at e
    have e1 : coreLift r s.1 (mvfderiv (𝓡∂ 2) φ s u) = coreLift r s.1 (mvfderiv (𝓡∂ 2) φ s v) :=
      congrArg Prod.fst (H.mfderiv_injective _ (hG _ _ (hval s)) e)
    refine (hφ' s).1 (sub_eq_zero.1 ?_)
    have h4 := congrArg norm (show coreLift r s.1
      (mvfderiv (𝓡∂ 2) φ s u - mvfderiv (𝓡∂ 2) φ s v) = 0 by rw [map_sub, e1, sub_self])
    rw [norm_coreLift hr2, norm_zero, mul_eq_zero, norm_eq_zero] at h4
    exact h4.resolve_left (by linarith)
  have hne : ∀ s (w : TangentSpace (𝓡∂ 2) s),
      ν s ≠ ⟨ι s, mfderiv (𝓡∂ 2) (𝓡∂ 4) ι s w⟩ := fun s w e => by
    have e' := eq_of_heq ((Bundle.TotalSpace.mk.injEq _ _ _ _).mp e).2
    rw [hdι] at e'
    have := congrArg Prod.snd (H.mfderiv_injective _ (hG _ _ (hval s)) e')
    exact Complex.I_ne_zero this
  have hφ1 : ContMDiff (𝓡∂ 2) (𝓡 2) 1 φ := hφ.of_le (by simp)
  have hball : ∀ (a : Strand k) (w : ℂ), ‖w‖ ≤ 2 - r →
      ∃ x : Disc, coreLift r a x.val = w := fun a w hw => by
    obtain ⟨y, rfl⟩ := exists_coreLift_eq hr2 a w
    rw [norm_coreLift hr2] at hw
    have hy : ‖y‖ ≤ 1 := by nlinarith [norm_nonneg y]
    exact ⟨Disc.mk y hy, by rw [Disc.val_mk]⟩
  have hle : ∀ s : P, ‖coreLift r s.1 (φ s)‖ ≤ 2 - r := fun s => by
    rw [norm_coreLift hr2]
    exact mul_le_of_le_one_right (by linarith) s.2.norm_val_le
  have hcar : H.coreCarrier k r = range ι := by
    ext x
    constructor
    · rintro ⟨a, w, hw, rfl⟩
      obtain ⟨y, rfl⟩ := hball a w hw
      exact ⟨(a, y), rfl⟩
    · rintro ⟨s, rfl⟩
      exact ⟨s.1, _, hle s, rfl⟩
  have hnor : H.coreNormal k r = range ν := by
    ext x
    constructor
    · rintro ⟨a, w, hw, rfl⟩
      obtain ⟨y, rfl⟩ := hball a w hw
      exact ⟨(a, y), rfl⟩
    · rintro ⟨s, rfl⟩
      exact ⟨s.1, _, hle s, rfl⟩
  have hfr : H.coreFrames k r =
      {p | ∃ (s : P) (b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s)),
        b.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s)
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)))
          (((Manifold.Orientation.euclidean 2).comap φ hφ1 hφ').toFun s) ∧
        p = (⟨ι s, mfderiv (𝓡∂ 2) (𝓡∂ 4) ι s (b 0)⟩,
          ⟨ι s, mfderiv (𝓡∂ 2) (𝓡∂ 4) ι s (b 1)⟩)} := by
    have h2 : 0 < (2 - r) ^ 2 := by nlinarith
    ext p
    constructor
    · rintro ⟨a, w, u, v, hw, hneg, rfl⟩
      obtain ⟨y, rfl⟩ := hball a w hw
      obtain ⟨u', rfl⟩ := exists_coreLift_eq hr2 a u
      obtain ⟨v', rfl⟩ := exists_coreLift_eq hr2 a v
      rw [det_coreLift, neg_lt_zero, mul_pos_iff_of_pos_left h2] at hneg
      obtain ⟨b, hb, hb0, hb1⟩ :=
        Manifold.Orientation.exists_comap_plane_basis hφ1 hφ' ((a, y) : P) hneg
      refine ⟨(a, y), b, hb, ?_⟩
      rw [hdι, hdι, hb0, hb1]
      rfl
    · rintro ⟨s, b, hb, rfl⟩
      refine ⟨s.1, _, _, _, hle s, ?_, by rw [hdι, hdι]; rfl⟩
      rw [det_coreLift, neg_lt_zero, mul_pos_iff_of_pos_left h2]
      exact (Manifold.Orientation.comap_plane_basis_iff hφ1 hφ' s b).1 hb
  refine ⟨⟨H.coreCarrier k r, ι '' (𝓡∂ 2).boundary P, H.coreFrames k r, H.coreNormal k r,
    ⟨P, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      (Manifold.Orientation.euclidean 2).comap φ hφ1 hφ', ι, ν, hιs, hinj, hd, hνs,
      fun _ => rfl, hne, hcar, rfl, hfr, hnor⟩⟩, rfl, rfl, rfl, ?_⟩
  have hbd : ∀ s : P, s ∈ (𝓡∂ 2).boundary P ↔ ‖φ s‖ = 1 := fun s => by
    rw [show ‖φ s‖ = 1 ↔ s.2 ∈ (𝓡∂ 2).boundary Disc from Disc.norm_val_eq_one_iff s.2]
    show (𝓡∂ 2).IsBoundaryPoint s ↔ (𝓡∂ 2).IsBoundaryPoint s.2
    rw [ModelWithCorners.isBoundaryPoint_iff, ModelWithCorners.isBoundaryPoint_iff]
    have hc : chartAt (EuclideanHalfSpace 2) s =
        (chartAt (EuclideanHalfSpace 2) s.2).lift_openEmbedding
          (Manifold.isOpenEmbedding_copy s.1) := rfl
    have hx : extChartAt (𝓡∂ 2) s s = extChartAt (𝓡∂ 2) s.2 s.2 := by
      have e := (Prod.mk_right_injective s.1).extend_apply (chartAt (EuclideanHalfSpace 2) s.2)
        (fun _ => Classical.arbitrary (EuclideanHalfSpace 2)) s.2
      simp only [Prod.mk.eta] at e
      show (𝓡∂ 2) (Function.extend _ _ _ _) = (𝓡∂ 2) _
      exact congrArg (𝓡∂ 2) e
    rw [hx]
  ext x
  constructor
  · rintro ⟨s, hs, rfl⟩
    rw [hbd] at hs
    set w := coreLift r s.1 (φ s)
    have hw : ‖w‖ = 2 - r := by rw [norm_coreLift hr2, hs, mul_one]
    refine ⟨s.1, w.arg, ?_⟩
    show H s.1.1 (w, s.1.point) = _
    rw [H.eq_radial' _ _ _ (by linarith [hr.2]) (by linarith [hr.1]) s.1.norm_point_lt, hw,
      sub_sub_cancel]
  · rintro ⟨a, t, rfl⟩
    have hn : ‖((2 - r : ℝ) : ℂ) * Circle.exp t‖ = 2 - r := by
      rw [norm_mul, (Circle.exp t).norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
    obtain ⟨y, hy⟩ := hball a _ hn.le
    refine ⟨(a, y), (hbd _).2 ?_, ?_⟩
    · show ‖y.val‖ = 1
      rw [← hy, norm_coreLift hr2] at hn
      exact (mul_eq_left₀ (by linarith)).1 hn
    · show H a.1 (coreLift r a y.val, a.point) = _
      rw [hy, Circle.coe_exp, H.apply_polar _ t (by linarith [hr.2]) (by linarith [hr.1])
          a.norm_point_lt,
        sub_sub_cancel]

/-- The discs cross the sphere of the ball `g (r B)` along the cable, with its direction and
framing. -/
theorem crosses_core (h : IsHandleMaps o T g η) (hr : r ∈ Ioo (0 : ℝ) 1) {S : Surface (𝓡∂ 4) W}
    (hS : S.carrier = H.coreCarrier k r) (hF : S.frames = H.coreFrames k r)
    (hN : S.normal = H.coreNormal k r) {b : Ball o} (hb : ∀ p, b.toFun p = g (r • p)) :
    S.carrier ∩ b.image = b.sphereMap '' (cable T k).carrier ∧ S.Crosses b (cable T k) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hbf : b.toFun = fun p => g (r • p) := funext hb
  have hs : b.sphereMap '' (cable T k).carrier =
      {x | ∃ (a : Strand k) (t : ℝ),
        x = g (r • (T a.1 (t, a.point) : EuclideanSpace ℝ (Fin 4)))} := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨a, t, rfl⟩ := mem_carrier_cable.1 hp
      exact ⟨a, t, hb _⟩
    · rintro ⟨a, t, rfl⟩
      exact ⟨_, mem_carrier_cable.2 ⟨a, t, rfl⟩, hb _⟩
  have hinter : S.carrier ∩ b.image = b.sphereMap '' (cable T k).carrier := by
    rw [hs, hS, Ball.image, hbf, H.coreCarrier_inter_ball h hr]
  obtain ⟨U, hU, hcU, hsm, -⟩ := b.exists_open'
  have hbd : ∀ p : EuclideanSpace ℝ (Fin 4), ‖p‖ ≤ 1 →
      MDifferentiableAt (𝓡 4) (𝓡∂ 4) b.toFun p := fun p hp =>
    (hsm.contMDiffAt (hU.mem_nhds (hcU (mem_closedBall_zero_iff.2 hp)))).mdifferentiableAt
      (by simp)
  have hsd : ∀ p, MDifferentiableAt (𝓡 3) (𝓡∂ 4) b.sphereMap p := fun p =>
    (hbd _ (mem_sphere_zero_iff_norm.1 p.2).le).comp p
      (((contMDiff_coe_sphere (m := ∞)).mdifferentiable (by simp)) p)
  -- the point of the chart over a point of the outer circle
  let W' : ℝ → ℂ := fun θ => ((2 - r : ℝ) : ℂ) * Circle.exp θ
  have hW : ∀ θ, ‖W' θ‖ = 2 - r := fun θ => by
    rw [norm_mul, (Circle.exp θ).norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [hr.2])]
  have hHW : ∀ (i : Fin m) (θ : ℝ) (z : ℂ), ‖z‖ < 1 →
      H i (W' θ, z) = g (r • (T i (θ, z) : EuclideanSpace ℝ (Fin 4))) := fun i θ z hz => by
    simp only [W', Circle.coe_exp]
    rw [H.apply_polar i θ (by linarith [hr.2]) (by linarith [hr.1]) hz, sub_sub_cancel]
  have hdom : ∀ θ (a : Strand k), (W' θ, a.point) ∈ handleDomain := fun θ a =>
    mem_handleDomain (by rw [hW]; linarith [hr.1]) a.norm_point_lt
  have hTd : ∀ (i : Fin m) (q : ℝ × ℂ),
      MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) q :=
    fun i q => ((T.contMDiff i).mdifferentiable (by simp)) q
  refine ⟨hinter, ?_, ?_, ?_⟩
  · refine Subset.antisymm (fun x hx => hinter.subset ⟨hx.1, ?_⟩) fun x hx =>
      ⟨(hinter.symm.subset hx).1, image_subset_range _ _ hx⟩
    obtain ⟨p, rfl⟩ := hx.2
    exact ⟨p, sphere_subset_closedBall p.2, rfl⟩
  · rintro v ⟨a, t, c, hc, rfl⟩
    set θ := a.direction * t
    set p : EuclideanSpace ℝ (Fin 4) := (strandCurve T a t : EuclideanSpace ℝ (Fin 4)) with hp
    have hpT : p = T a.1 (θ, a.point) := rfl
    have hp1 : ‖p‖ = 1 := mem_sphere_zero_iff_norm.1 (strandCurve T a t).2
    refine ⟨r⁻¹ • p, ?_, ?_⟩
    · show 0 < inner ℝ (r⁻¹ • p) p
      rw [inner_smul_left, real_inner_self_eq_norm_sq, hp1]
      simpa using hr.1
    rw [hF]
    refine ⟨a, W' θ, -(Circle.exp θ : ℂ),
      ((2 - r) * (a.direction * c) : ℝ) * ((Circle.exp θ : ℂ) * Complex.I), (hW θ).le, ?_,
      Prod.ext ?_ ?_⟩
    · have hn := Complex.normSq_eq_norm_sq (Circle.exp θ : ℂ)
      rw [(Circle.exp θ).norm_coe, one_pow, Complex.normSq_apply] at hn
      have hd : a.direction ^ 2 = 1 := by rcases a.direction_eq with h | h <;> simp [h]
      have h0 : 0 < (2 - r) * c := mul_pos (by linarith [hr.2]) hc
      refine lt_of_eq_of_lt (b := -((2 - r) * c)) ?_ (neg_neg_of_pos h0)
      simp only [Complex.neg_re, Complex.neg_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
        Complex.mul_I_re, Complex.mul_I_im]
      linear_combination -(2 - r) * c * hd * ((Circle.exp θ : ℂ).re * (Circle.exp θ : ℂ).re +
        (Circle.exp θ : ℂ).im * (Circle.exp θ : ℂ).im) - (2 - r) * c * hn
    · -- along the ray
      have h1 : HasDerivAt (fun s : ℝ => p + s • (r⁻¹ • p)) (r⁻¹ • p) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (r⁻¹ • p)).const_add p
      have h2 : HasDerivAt
          (fun s : ℝ => ((((2 - r - s : ℝ) : ℂ) * Circle.exp θ, a.point) : ℂ × ℂ))
          (-(Circle.exp θ : ℂ), 0) 0 := by
        refine (HasDerivAt.prodMk ?_ (hasDerivAt_const (0 : ℝ) a.point))
        simpa using (((hasDerivAt_id (0 : ℝ)).const_sub (2 - r)).ofReal_comp.mul_const
          (Circle.exp θ : ℂ))
      have e := H.push_eq_of_curve (f := b.toFun) a.1 h2
        h1.hasFDerivAt.hasMFDerivAt (by simpa using hbd p hp1.le)
        (by simpa [W'] using hdom θ a) (by
          filter_upwards [Ioo_mem_nhds (neg_lt_zero.2 hr.1) (sub_pos.2 hr.2)] with s hs
          show H a.1 _ = b.toFun _
          rw [hb, Circle.coe_exp, H.apply_polar a.1 θ (by linarith [hs.2]) (by linarith [hs.1])
            a.norm_point_lt, ← hpT, smul_add, smul_smul, smul_smul]
          refine congrArg g ?_
          rw [← add_smul]
          congr 1
          field_simp [hr.1.ne']
          ring)
      simp only [sub_zero] at e
      refine Eq.trans ?_ e.symm
      show tangentMap (𝓡 4) (𝓡∂ 4) b.toFun
        (⟨p, r⁻¹ • p⟩ : TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4))) = _
      refine congrArg (tangentMap (𝓡 4) (𝓡∂ 4) b.toFun) (Bundle.TotalSpace.ext ?_ ?_)
      · show p = p + (0 : ℝ) • (r⁻¹ • p)
        simp
      exact heq_of_eq (one_smul ℝ (r⁻¹ • p)).symm
    · -- along the strand
      have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (strandCurve T a) t :=
        (Knot.Tube.contMDiff_comp_curve (c₁ := fun s => a.direction * s) (T.contMDiff _)
          (contDiff_const.mul contDiff_id) contDiff_const).mdifferentiableAt (by simp)
      have hl : HasDerivAt (fun s : ℝ => t + c * s) c 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul c).const_add t
      have h2 : HasDerivAt
          (fun s : ℝ => ((W' (a.direction * (t + c * s)), a.point) : ℂ × ℂ))
          (((2 - r) * (a.direction * c) : ℝ) * ((Circle.exp θ : ℂ) * Complex.I), 0) 0 := by
        refine (HasDerivAt.prodMk ?_ (hasDerivAt_const (0 : ℝ) a.point))
        have h3 := (((hl.const_mul a.direction).ofReal_comp.mul_const Complex.I).cexp).const_mul
          ((2 - r : ℝ) : ℂ)
        simp only [W', Circle.coe_exp]
        refine h3.congr_deriv ?_
        simp [θ]
        ring
      have hγ' : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (fun s => strandCurve T a (t + c * s)) 0 :=
        MDifferentiableAt.comp (g := strandCurve T a) (0 : ℝ) (by rw [mul_zero, add_zero]; exact hγ)
          hl.differentiableAt.mdifferentiableAt
      have e := H.push_eq_of_curve (f := b.sphereMap) a.1 h2 hγ'.hasMFDerivAt (hsd _)
        (by simpa [θ] using hdom θ a) (Filter.Eventually.of_forall fun s => by
          show H a.1 _ = b.sphereMap _
          rw [hHW _ _ _ a.norm_point_lt, Ball.sphereMap, hb]
          rfl)
      rw [show ((W' (a.direction * (t + c * 0)), a.point) : ℂ × ℂ) = (W' θ, a.point) by simp [θ]]
        at e
      refine Eq.trans ?_ e.symm
      refine congrArg (tangentMap (𝓡 3) (𝓡∂ 4) b.sphereMap)
        (Bundle.TotalSpace.ext (by simp) ?_)
      have e1 := mfderiv_comp (g := strandCurve T a) (f := fun s : ℝ => t + c * s) (0 : ℝ)
        (by rw [mul_zero, add_zero]; exact hγ) hl.differentiableAt.mdifferentiableAt
      have key : ∀ τ, τ = t → HEq (c • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (strandCurve T a) t (1 : ℝ))
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (strandCurve T a) τ c) := by
        rintro τ rfl
        exact heq_of_eq ((map_smul (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (strandCurve T a) τ) c
          (1 : ℝ)).symm.trans (congrArg _ (mul_one c)))
      refine (key (t + c * 0) (by simp)).trans (heq_of_eq ?_)
      refine Eq.symm ((congrArg (fun D => D (1 : ℝ)) e1).trans ?_)
      refine congrArg (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (strandCurve T a) (t + c * 0)) ?_
      exact (congrArg (fun D => D (1 : ℝ)) hl.hasFDerivAt.hasMFDerivAt.mfderiv).trans
        (one_smul ℝ c)
  · rintro _ ⟨v, ⟨a, t, rfl⟩, rfl⟩
    rw [hN]
    refine ⟨a, W' t, (hW t).le, ?_⟩
    have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))
        (fun s : ℝ => (t, a.point + s • Complex.I)) 0
        ((0 : ℝ →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I)) :=
      (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) t (0 : ℝ)).prodMk
        ((((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I).hasFDerivAt).const_add
          a.point).hasMFDerivAt
    have hl : HasDerivAt (fun s : ℝ => a.point + s • Complex.I) Complex.I 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const Complex.I).const_add a.point
    have h2 : HasDerivAt (fun s : ℝ => ((W' t, a.point + s • Complex.I) : ℂ × ℂ))
        (0, Complex.I) 0 := (hasDerivAt_const (0 : ℝ) (W' t)).prodMk hl
    have e := H.push_eq_of_curve (f := b.sphereMap) a.1 h2
      ((hTd a.1 _).hasMFDerivAt.comp (0 : ℝ) h1) (hsd _) (by simpa using hdom t a) (by
        filter_upwards [(hl.continuousAt.norm.eventually_lt continuousAt_const
          (by simpa using a.norm_point_lt) :
          ∀ᶠ s : ℝ in 𝓝 0, ‖a.point + s • Complex.I‖ < 1)] with s hs
        show H a.1 _ = b.sphereMap _
        rw [hHW _ _ _ hs, Ball.sphereMap, hb]
        rfl)
    rw [show ((W' t, a.point + (0 : ℝ) • Complex.I) : ℂ × ℂ) = (W' t, a.point) by simp] at e
    refine Eq.trans ?_ e.symm
    refine congrArg (tangentMap (𝓡 3) (𝓡∂ 4) b.sphereMap) ?_
    have key : ∀ x : ℝ × ℂ, x = (t, a.point) →
        (⟨T a.1 x, mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T a.1) x
          ((0 : ℝ), (1 : ℝ) • Complex.I)⟩ :
            TangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) =
          T.parallelField a.point Complex.I a.1 t := by
      rintro x rfl
      rw [one_smul]
      rfl
    exact (key _ (by simp)).symm

/-- **Fillings by flat cores exist**, for every cable and every radius. -/
theorem exists_isCores (h : IsHandleMaps o T g η) (k : (Fin m → ℕ) × (Fin m → ℕ))
    (hr : r ∈ Ioo (0 : ℝ) 1) :
    ∃ C : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) fun _ : Fin 1 => cable T k,
      H.IsCores r C := by
  obtain ⟨b, hb⟩ := exists_ball_smul h hr.1 hr.2
  obtain ⟨S, hS, hF, hN, hB⟩ := H.exists_coreSurface k hr
  obtain ⟨hinter, hcr⟩ := H.crosses_core h hr hS hF hN hb
  have he : (OrientedFramedLink.empty (𝓡∂ 4) W).carrier = ∅ := by
    simp [OrientedFramedLink.empty, OrientedFramedLink.carrier]
  refine ⟨{
    ball := fun _ => b
    surface := S
    disjoint' := fun i j hij => absurd (Subsingleton.elim i j) hij
    inter_image' := fun _ => hinter
    crosses' := fun _ => hcr
    inter_boundary' := by rw [hS, H.coreCarrier_inter_boundary hr, he]
    crosses_boundary' := fun v hv => hv.elim
    framing_boundary' := empty_subset _
    boundary_eq' := by
      rw [he, empty_union, iUnion_const, hB]
      ext x
      constructor
      · rintro ⟨a, t, rfl⟩
        exact ⟨_, mem_carrier_cable.2 ⟨a, t, rfl⟩, hb _⟩
      · rintro ⟨p, hp, rfl⟩
        obtain ⟨a, t, rfl⟩ := mem_carrier_cable.1 hp
        exact ⟨a, t, hb _⟩ }, hr, fun p _ => hb p, hS, hF, hN⟩

variable {H}

/-- A filling by flat cores is one by parallel copies of the cores if in the handles its discs are
the graphs of a core profile. -/
theorem IsCores.isCoreFilling (h : IsHandleMaps o T g η)
    {C : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) fun _ : Fin 1 => cable T k}
    (hC : H.IsCores r C) {z : Strand k → ℂ → ℂ} (hz : IsCoreProfile k z)
    (he : ∀ a : Strand k, (fun w => H a.1 (w, a.point)) '' closedBall 0 1 =
      (fun w => η a.1 (w, z a w)) '' closedBall 0 1) :
    IsCoreFilling g η T C := by
  refine isCoreFilling_iff_of_empty.2 ⟨h, r, hC.1, hC.2.1, z, hz, ?_⟩
  rw [hC.2.2.1, H.coreCarrier_eq hC.1]
  congr 1
  ext x
  refine exists_congr fun a => ?_
  rw [he a]
  exact ⟨fun ⟨w, hw, e⟩ => ⟨w, hw, e.symm⟩, fun ⟨w, hw, e⟩ => ⟨w, hw, e.symm⟩⟩

end HandleChart

variable [T2Space W]

/-- **Every cable has a filling by parallel copies of the cores**, flat in some handle chart and
with a ball of any radius. -/
theorem IsHandleMaps.exists_isCoreFilling (h : IsHandleMaps o T g η)
    (k : (Fin m → ℕ) × (Fin m → ℕ)) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    ∃ (H : HandleChart o g η T)
      (C : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) fun _ : Fin 1 => cable T k),
      H.IsCores r C ∧ IsCoreFilling g η T C := by
  obtain ⟨δ, hδ⟩ := Strand.exists_separation k
  obtain ⟨H, z, hz, he⟩ := h.exists_handleChart_isCoreProfile hδ
  obtain ⟨C, hC⟩ := H.exists_isCores h k hr
  exact ⟨H, C, hC, hC.isCoreFilling h hz he⟩

end Lasagna

end
