/-
Lifts of radial vector fields to the quotient of space by sign changes.
-/
import Canon.Lemmas.FurtherProofs.ConicalBifolds.Fold
import Canon.Lemmas.FurtherProofs.ConicalBifolds.RadialCoordinates

/-!
# Lifts of radial fields along a seam

Along a seam a bifold is the quotient of space-time by the even sign changes of three axes.  The
lift of a radial vector field is half of a radial vector field.  The coordinates in which the two
fields are linear correspond to each other under the quotient map, because this map carries
dilations by a number to dilations by its square.

## Main results

* `FoamBifolds.isRadialAt_lift`: the lift of a radial field.
* `FoamBifolds.exists_isLinearisationAt_lift`: coordinates in which the field and its lift are
  linear.
* `FoamBifolds.eventually_mem_rays_iff`: diffeomorphisms which lift keep the rays.
-/

open scoped ContDiff Topology Manifold RealInnerProductSpace
open Set Filter Function InstantonWeb GaugeAnalysis.WebAtlas

noncomputable section

namespace FoamBifolds

section Dilation

variable {P Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y]

/-- Dilations of the second factor. -/
def dilation (t : ℝ) : P × Y →L[ℝ] P × Y :=
  (ContinuousLinearMap.fst ℝ P Y).prod (t • ContinuousLinearMap.snd ℝ P Y)

theorem dilation_apply (t : ℝ) (q : P × Y) : dilation t q = (q.1, t • q.2) := rfl

theorem dilation_dilation (t u : ℝ) (q : P × Y) :
    dilation t (dilation u q) = dilation (t * u) q := by
  simp [dilation_apply, mul_smul]

theorem dilation_one (q : P × Y) : dilation 1 q = q := by
  simp [dilation_apply]

/-- Maps that are the identity to first order in the second factor, seen through small dilations. -/
theorem tendsto_dilation {f : P × Y → P × Y} {s : P} {y : Y} (hf : ContDiffAt ℝ ∞ f (s, 0))
    (h0 : ∀ᶠ s' in 𝓝 s, (f (s', 0)).2 = 0) (h1 : (fderiv ℝ f (s, 0) (0, y)).2 = y) {ι : Type*}
    {l : Filter ι} {t : ι → ℝ} {z : ι → P × Y} (ht : Tendsto t l (𝓝[≠] 0))
    (hz : Tendsto z l (𝓝 (s, y))) :
    Tendsto (fun i => dilation (t i)⁻¹ (f (dilation (t i) (z i)))) l (𝓝 ((f (s, 0)).1, y)) := by
  have ht0 : Tendsto t l (𝓝 0) := ht.mono_right nhdsWithin_le_nhds
  have hz1 : Tendsto (fun i => (z i).1) l (𝓝 s) := (continuous_fst.tendsto (s, y)).comp hz
  have hz2 : Tendsto (fun i => (z i).2) l (𝓝 y) := (continuous_snd.tendsto (s, y)).comp hz
  have h2 : Tendsto (fun i => dilation (t i) (z i)) l (𝓝 (s, 0)) := by
    have := hz1.prodMk_nhds (ht0.smul hz2)
    rwa [zero_smul] at this
  have h3 : Tendsto (fun i => ((z i).1, (0 : Y))) l (𝓝 (s, 0)) := hz1.prodMk_nhds tendsto_const_nhds
  refine ((continuous_fst.tendsto _).comp (hf.continuousAt.tendsto.comp h2)).prodMk_nhds ?_
  have h4 := ((hf.hasStrictFDerivAt (by simp)).isLittleO).comp_tendsto (h2.prodMk_nhds h3)
  have h5 (i : ι) : dilation (t i) (z i) - ((z i).1, (0 : Y)) = t i • ((0 : P), (z i).2) := by
    simp [dilation_apply]
  simp only [comp_def, h5] at h4
  have h6 : (fun i => t i • ((0 : P), (z i).2)) =O[l] t := by
    have h7 := (Asymptotics.isBigO_refl t l).smul (Filter.Tendsto.isBigO_one ℝ
      ((tendsto_const_nhds (x := (0 : P))).prodMk_nhds hz2))
    simpa using h7
  have h7 := (h4.trans_isBigO h6).tendsto_inv_smul_nhds_zero
  simp only [map_smul] at h7
  have h8 := ((continuous_snd.tendsto _).comp h7).add ((continuous_snd.tendsto _).comp
    ((fderiv ℝ f (s, 0)).continuous.tendsto _ |>.comp
      ((tendsto_const_nhds (x := (0 : P))).prodMk_nhds hz2)))
  rw [h1] at h8
  simp only [Prod.snd_zero, zero_add] at h8
  refine h8.congr' ?_
  filter_upwards [hz1.eventually h0, ht.eventually self_mem_nhdsWithin] with i h9 h10
  simp [h9, smul_sub, smul_smul, inv_mul_cancel₀ (show t i ≠ 0 from h10)]

/-- A path on which `u h' = (0, 2 h₂)` consists of dilations by `u ^ 2`. -/
theorem dilation_eq_of_smul_deriv {h h' : ℝ → P × Y}
    (hd : ∀ u ∈ Ioo (0 : ℝ) 2, HasDerivAt h (h' u) u)
    (hr : ∀ u ∈ Ioo (0 : ℝ) 2, u • h' u = (0, (2 : ℝ) • (h u).2)) :
    ∀ u ∈ Ioo (0 : ℝ) 2, dilation (u ^ 2)⁻¹ (h u) = h 1 := by
  have hg (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 2) :
      HasDerivAt (fun u => dilation (u ^ 2)⁻¹ (h u)) 0 u := by
    have h2 := hd u hu
    have h3 := hr u hu
    have h0 : u ≠ 0 := hu.1.ne'
    have h4 : (h' u).1 = 0 := (smul_eq_zero.1 (congrArg Prod.fst h3)).resolve_left h0
    have h5 : (h u).2 = (u / 2) • (h' u).2 := by
      rw [div_eq_inv_mul, mul_smul, ← Prod.smul_snd u, h3, smul_smul, inv_mul_cancel₀ two_ne_zero,
        one_smul]
    refine ((ContinuousLinearMap.fst ℝ P Y).hasFDerivAt.comp_hasDerivAt u h2 |>.prodMk
      (((hasDerivAt_pow 2 u).fun_inv (pow_ne_zero 2 h0)).smul
        ((ContinuousLinearMap.snd ℝ P Y).hasFDerivAt.comp_hasDerivAt u h2))).congr_deriv
      (Prod.ext h4 ?_)
    simp only [comp_apply, ContinuousLinearMap.coe_snd', h5, Prod.snd_zero, smul_smul]
    rw [← add_smul]
    convert zero_smul ℝ _
    field_simp
    ring
  intro u hu
  have h1 := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun u hu => (hg u hu).differentiableAt.differentiableWithinAt) (fun u hu => (hg u hu).deriv)
      hu (show (1 : ℝ) ∈ Ioo (0 : ℝ) 2 from ⟨one_pos, one_lt_two⟩)
  simpa [dilation_one] using h1

/-- Linearisations keep the points of the line. -/
theorem IsLinearisationAt.eventually_snd_eq_zero_iff [FiniteDimensional ℝ P] [FiniteDimensional ℝ Y]
    {X e : P × Y → P × Y} {p : P} (h : IsLinearisationAt X e p) :
    ∀ᶠ q in 𝓝 (p, 0), (e q).2 = 0 ↔ q.2 = 0 := by
  obtain ⟨k, hk, -, hk0⟩ := h.exists_inverse
  have h1 : Tendsto (fun q : P × Y => q.1) (𝓝 (p, 0)) (𝓝 p) := continuous_fst.tendsto _
  have h2 : Tendsto e (𝓝 (p, 0)) (𝓝 (p, 0)) := by
    have h3 := h.1.self_of_nhds.1.continuousAt.tendsto
    rwa [h.2.self_of_nhds.1] at h3
  filter_upwards [hk, h2.eventually (h1.eventually hk0), h1.eventually h.2] with q h3 h4 h5
  refine ⟨fun h6 => ?_, fun h6 => ?_⟩
  · rw [← Prod.eta (e q), h6, h4.1] at h3
    exact (congrArg Prod.snd h3).symm
  · rw [← Prod.eta q, h6, h5.1]

end Dilation

/-- Small squares. -/
theorem tendsto_sq : Tendsto (fun u : ℝ => u ^ 2) (𝓝[>] 0) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · exact ((continuous_pow 2).tendsto' (0 : ℝ) 0 (by simp)).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u) using (pow_pos hu 2).ne'

section Quotient

variable {m : ℝ → Fin 3 → Space} {s u : ℝ} {v : Space}

/-- The quotient map carries dilations by `u` to dilations by `u ^ 2`. -/
theorem seamChart_dilation (hu : 0 ≤ u) (q : SpaceTime) :
    seamChart id m (dilation u q) = dilation (u ^ 2) (seamChart id m q) :=
  Prod.ext rfl (fold_smul hu q.2)

theorem ne_zero_of_isFree (hv : IsFree (Finset.univ : Finset (Fin 3)) v) : v ≠ 0 := by
  rintro rfl
  exact absurd (isFree_iff.1 hv 0 (Finset.mem_univ _) 1 (Finset.mem_univ _) rfl rfl) (by decide)

theorem isFree_smul_iff (hu : u ≠ 0) : IsFree (Finset.univ : Finset (Fin 3)) (u • v) ↔
    IsFree (Finset.univ : Finset (Fin 3)) v := by
  simp [isFree_iff, hu]

variable (hm : ContDiffAt ℝ ∞ m s ∧ (∀ i, ‖m s i‖ = 1) ∧ ∀ i j, i ≠ j → m s i ≠ m s j)
include hm

/-- The quotient map is smooth off the seam. -/
theorem contDiffAt_seamChart (hv : v ≠ 0) : ContDiffAt ℝ ∞ (seamChart id m) (s, v) :=
  contDiffAt_fst.prodMk (ContDiffAt.comp (f := fun q : SpaceTime => (m q.1, q.2)) (s, v)
    (contDiffAt_fold hm.2.1 hm.2.2 hv) ((hm.1.comp (s, v) contDiffAt_fst).prodMk contDiffAt_snd))

/-- At free points its derivative is injective. -/
theorem injective_fderiv_seamChart (hv : IsFree (Finset.univ : Finset (Fin 3)) v) :
    Injective (fderiv ℝ (seamChart id m) (s, v)) := by
  have h1 := ((contDiffAt_seamChart hm (ne_zero_of_isFree hv)).differentiableAt
    (by simp)).hasFDerivAt
  obtain ⟨k, hk, -⟩ := exists_inverse_of_isLocalDiffeomorphAt (isLocalDiffeomorphAt_fold hm.2.1
    hm.2.2 hv)
  obtain ⟨h2, -, -, h3⟩ := hk.self_of_nhds
  refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
  have h4 : w.1 = 0 := by
    have h5 := ((ContinuousLinearMap.fst ℝ ℝ Space).hasFDerivAt.comp (s, v) h1).unique
      (show HasFDerivAt (⇑(ContinuousLinearMap.fst ℝ ℝ Space) ∘ seamChart id m) _ (s, v) from
        (ContinuousLinearMap.fst ℝ ℝ Space).hasFDerivAt)
    have h6 := DFunLike.congr_fun h5 w
    rw [ContinuousLinearMap.comp_apply, hw, map_zero] at h6
    exact h6.symm
  have h5 : fderiv ℝ (seamChart id m) (s, v) (0, w.2) = (0, fderiv ℝ (fold (m s)) v w.2) := by
    have h6 := HasFDerivAt.comp (f := fun y : Space => (s, y)) v h1 (hasFDerivAt_prodMk_right s v)
    have h7 := h6.unique ((hasFDerivAt_const s v).prodMk
      (h2.differentiableAt (by simp)).hasFDerivAt)
    exact DFunLike.congr_fun h7 w.2
  rw [show ((0 : ℝ), w.2) = w from Prod.ext h4.symm rfl, hw] at h5
  have h6 : fderiv ℝ (fold (m s)) v w.2 = 0 := (congrArg Prod.snd h5).symm
  have h7 := h3 w.2
  rw [h6, map_zero] at h7
  exact Prod.ext h4 h7.symm

/-- The free points are those at which the quotient map is regular. -/
theorem isFree_iff_injective (hv : v ≠ 0) : IsFree (Finset.univ : Finset (Fin 3)) v ↔
    Injective (fderiv ℝ (seamChart id m) (s, v)) := by
  refine ⟨injective_fderiv_seamChart hm, fun h σ hσ hv' => ?_⟩
  obtain ⟨w, hw⟩ := (dense_isFree Finset.univ).nonempty
  refine hw σ hσ (congrArg Prod.snd (h (a₁ := ((0 : ℝ), signAct σ w)) (a₂ := ((0 : ℝ), w)) ?_))
  have h1 := ((contDiffAt_seamChart hm hv).differentiableAt (by simp)).hasFDerivAt
  have h2 (w : Space) : HasDerivAt (fun t : ℝ => seamChart id m (s, v + t • w))
      (fderiv ℝ (seamChart id m) (s, v) (0, w)) 0 := by
    have h3 : HasDerivAt (fun t : ℝ => (s, v + t • w)) (0, w) 0 :=
      (hasDerivAt_const (0 : ℝ) s).prodMk
        (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add v)
    rw [show (s, v) = (s, v + (0 : ℝ) • w) by simp] at h1
    have h4 := h1.comp_hasDerivAt (0 : ℝ) h3
    rwa [zero_smul, add_zero] at h4
  refine (h2 _).unique ((h2 w).congr_of_eventuallyEq (.of_forall fun t => Prod.ext rfl ?_))
  refine ((fold_eq_iff hm.2.1 hm.2.2 _ _).2 ⟨σ, hσ, ?_⟩).symm
  conv_lhs => rw [← hv']
  ext k
  simp [signAct]
  ring

/-- The derivatives of the quotient map at the points of a ray. -/
theorem fderiv_seamChart_dilation (hv : v ≠ 0) (hu : 0 < u) (w : SpaceTime) :
    fderiv ℝ (seamChart id m) (dilation u (s, v)) (dilation u w) =
      dilation (u ^ 2) (fderiv ℝ (seamChart id m) (s, v) w) := by
  have h6 := ((contDiffAt_seamChart hm hv).differentiableAt (by simp)).hasFDerivAt
  have h7 := ((contDiffAt_seamChart hm (v := u • v) (smul_ne_zero hu.ne' hv)).differentiableAt
    (by simp)).hasFDerivAt
  let δ (t : ℝ) : SpaceTime →L[ℝ] SpaceTime := dilation t
  exact DFunLike.congr_fun ((HasFDerivAt.comp (f := δ u) (s, v) h7 (δ u).hasFDerivAt).unique
    (((δ (u ^ 2)).hasFDerivAt.comp (s, v) h6).congr_of_eventuallyEq
      (.of_forall fun q => seamChart_dilation hu.le q))) w

/-- The quotient map carries the radial field to twice the radial field. -/
theorem fderiv_seamChart_radial (hv : v ≠ 0) :
    fderiv ℝ (seamChart id m) (s, v) (0, v) = (0, (2 : ℝ) • fold (m s) v) := by
  have h6 := ((contDiffAt_seamChart hm hv).differentiableAt (by simp)).hasFDerivAt
  have h1 : HasDerivAt (fun u : ℝ => (s, u • v)) (0, v) 1 :=
    (hasDerivAt_const (1 : ℝ) s).prodMk (by simpa using (hasDerivAt_id (1 : ℝ)).smul_const v)
  have h2 : HasDerivAt (fun u : ℝ => (s, u ^ 2 • fold (m s) v)) (0, (2 : ℝ) • fold (m s) v) 1 :=
    (hasDerivAt_const (1 : ℝ) s).prodMk (by
      simpa using (hasDerivAt_pow 2 (1 : ℝ)).smul_const (fold (m s) v))
  rw [show (s, v) = (s, (1 : ℝ) • v) by rw [one_smul]] at h6
  have h3 := (h6.comp_hasDerivAt (1 : ℝ) h1).unique (h2.congr_of_eventuallyEq (by
    filter_upwards [lt_mem_nhds one_pos] with u hu
    exact Prod.ext rfl (fold_smul hu.le v)))
  rwa [one_smul] at h3

end Quotient

section Lift

variable {m : ℝ → Fin 3 → Space} {X X' : SpaceTime → SpaceTime}
  (hm : ∀ᶠ s in 𝓝 0, ContDiffAt ℝ ∞ m s ∧ (∀ i, ‖m s i‖ = 1) ∧ ∀ i j, i ≠ j → m s i ≠ m s j)
include hm

/-- The quotient map is continuous at the origin. -/
theorem tendsto_seamChart : Tendsto (seamChart id m) (𝓝 0) (𝓝 0) := by
  have h1 : Tendsto (fun q : SpaceTime => q.1) (𝓝 0) (𝓝 0) := continuous_fst.tendsto' _ _ rfl
  refine h1.prodMk_nhds (squeeze_zero_norm' (a := fun q => ‖q.2‖ ^ 2) ?_ ?_)
  · filter_upwards [h1.eventually hm] with q hq
    exact (norm_fold hq.2.1 hq.2.2 _).le
  · have h2 : Continuous fun q : SpaceTime => ‖q.2‖ ^ 2 := by fun_prop
    exact h2.tendsto' _ _ (by simp)

/-- Points near the seam lie under points near it. -/
theorem exists_tendsto_seamChart_eq : ∃ r : SpaceTime → SpaceTime, Tendsto r (𝓝 0) (𝓝 0) ∧
    ∀ᶠ x in 𝓝 0, seamChart id m (r x) = x := by
  have h1 : Tendsto (fun q : SpaceTime => q.1) (𝓝 0) (𝓝 0) := continuous_fst.tendsto' _ _ rfl
  obtain ⟨r, hr⟩ := Eventually.choice ((h1.eventually hm).mono fun x hx =>
    surjective_fold hx.2.1 hx.2.2 x.2)
  refine ⟨fun x => (x.1, r x), h1.prodMk_nhds ?_, hr.mono fun x hx => Prod.ext rfl hx⟩
  have h2 : Continuous fun x : SpaceTime => √‖x.2‖ := by fun_prop
  refine squeeze_zero_norm' ?_ (h2.tendsto' 0 0 (by simp))
  filter_upwards [hr, h1.eventually hm] with x hx h3
  rw [← hx, norm_fold h3.2.1 h3.2.2, Real.sqrt_sq (norm_nonneg _)]

/-- Diffeomorphisms which lift keep the free points. -/
theorem eventually_isFree_iff {e e' : SpaceTime → SpaceTime}
    (he : IsLocalDiffeomorphAt 𝓘(ℝ, SpaceTime) 𝓘(ℝ, SpaceTime) ∞ e 0)
    (he' : IsLocalDiffeomorphAt 𝓘(ℝ, SpaceTime) 𝓘(ℝ, SpaceTime) ∞ e' 0) (h0 : e' 0 = 0)
    (h : ∀ᶠ q in 𝓝 0, e (seamChart id m q) = seamChart id m (e' q))
    (hz : ∀ᶠ q in 𝓝 0, (e' q).2 = 0 ↔ q.2 = 0) :
    ∀ᶠ q in 𝓝 0, IsFree (Finset.univ : Finset (Fin 3)) (e' q).2 ↔
      IsFree (Finset.univ : Finset (Fin 3)) q.2 := by
  obtain ⟨k, hk, -⟩ := exists_inverse_of_isLocalDiffeomorphAt he
  obtain ⟨k', hk', -⟩ := exists_inverse_of_isLocalDiffeomorphAt he'
  have he't : Tendsto e' (𝓝 0) (𝓝 0) := by
    have h1 := hk'.self_of_nhds.1.continuousAt.tendsto
    rwa [h0] at h1
  have h1 : Tendsto (fun q : SpaceTime => q.1) (𝓝 0) (𝓝 0) := continuous_fst.tendsto' _ _ rfl
  filter_upwards [(tendsto_seamChart hm).eventually hk, hk', h.eventually_nhds, hz,
    h1.eventually hm, he't.eventually (h1.eventually hm)] with q h2 h3 h4 h5 h6 h7
  obtain hq | hq := eq_or_ne q.2 0
  · rw [hq, h5.2 hq]
  have hq' : (e' q).2 ≠ 0 := mt h5.1 hq
  have h8 := ((contDiffAt_seamChart h6 hq).differentiableAt (by simp)).hasFDerivAt
  have h9 := ((contDiffAt_seamChart h7 hq').differentiableAt (by simp)).hasFDerivAt
  have h10 := ((h2.1.differentiableAt (by simp)).hasFDerivAt.comp q h8).unique
    ((HasFDerivAt.comp (g := seamChart id m) q h9
      (h3.1.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq h4)
  have h11 : Injective (fderiv ℝ e' q) := LeftInverse.injective h3.2.2.2
  have h12 : Injective (fderiv ℝ e (seamChart id m q)) := LeftInverse.injective h2.2.2.2
  have h13 : Bijective (fderiv ℝ e' q) := ⟨h11, LinearMap.injective_iff_surjective.1 h11⟩
  refine (isFree_iff_injective h7 hq').trans (Iff.trans ?_ (isFree_iff_injective h6 hq).symm)
  refine (Injective.of_comp_iff' _ h13).symm.trans (Iff.trans ?_ (Injective.of_comp_iff h12 _))
  exact iff_of_eq (congrArg Injective (congrArg DFunLike.coe h10).symm)

/-- Diffeomorphisms which lift keep the rays. -/
theorem eventually_mem_rays_iff {e e' : SpaceTime → SpaceTime}
    (he : IsLocalDiffeomorphAt 𝓘(ℝ, SpaceTime) 𝓘(ℝ, SpaceTime) ∞ e 0)
    (he' : IsLocalDiffeomorphAt 𝓘(ℝ, SpaceTime) 𝓘(ℝ, SpaceTime) ∞ e' 0) (h0 : e' 0 = 0)
    (h : ∀ᶠ q in 𝓝 0, e (seamChart id m q) = seamChart id m (e' q))
    (hz : ∀ᶠ q in 𝓝 0, (e' q).2 = 0 ↔ q.2 = 0) :
    ∀ᶠ x in 𝓝 0, (e x).2 ∈ rays (m (e x).1) ↔ x.2 ∈ rays (m x.1) := by
  obtain ⟨r, hr, hr'⟩ := exists_tendsto_seamChart_eq hm
  have h1 : Tendsto (fun q : SpaceTime => q.1) (𝓝 0) (𝓝 0) := continuous_fst.tendsto' _ _ rfl
  have he't : Tendsto e' (𝓝 0) (𝓝 0) := by
    have h1 := he'.contMDiffAt.continuousAt.tendsto
    rwa [h0] at h1
  filter_upwards [hr', hr.eventually h, hr.eventually (eventually_isFree_iff hm he he' h0 h hz),
    hr.eventually (h1.eventually hm), hr.eventually (he't.eventually (h1.eventually hm))]
    with x h2 h3 h4 h5 h6
  rw [← h2, h3]
  exact (fold_mem_rays_iff h6.2.1 h6.2.2 _).trans
    ((not_congr h4).trans (fold_mem_rays_iff h5.2.1 h5.2.2 _).symm)

variable (hX : IsRadialAt X (0 : ℝ)) (hX' : ∀ᶠ q in 𝓝 0, ContDiffAt ℝ ∞ X' q)
  (hl : ∀ᶠ q in 𝓝 0, IsFree (Finset.univ : Finset (Fin 3)) q.2 →
    fderiv ℝ (seamChart id m) q (X' q) = X (seamChart id m q))
include hX hX' hl

/-- The lift of a radial field is half of a radial field. -/
theorem isRadialAt_lift : IsRadialAt (fun q => (2 : ℝ) • X' q) (0 : ℝ) := by
  have hs : Tendsto (fun s : ℝ => (s, (0 : Space))) (𝓝 0) (𝓝 0) :=
    (Continuous.prodMk_left (0 : Space)).tendsto' _ _ rfl
  refine ⟨hX'.mono fun q hq => hq.const_smul 2, ?_⟩
  filter_upwards [hm, hX.2.eventually_nhds, hs.eventually hX.1, hs.eventually hX',
    hs.eventually hl.eventually_nhds] with s h1 h2 h3 h4 h5
  have ht (v : Space) : Tendsto (fun u : ℝ => dilation u (s, v)) (𝓝[>] 0) (𝓝 (s, 0)) := by
    have hc : Continuous fun u : ℝ => dilation u (s, v) := by
      simp only [dilation_apply]
      fun_prop
    exact (hc.tendsto' 0 (s, 0) (by simp [dilation_apply])).mono_left nhdsWithin_le_nhds
  have key (v : Space) (hv : IsFree (Finset.univ : Finset (Fin 3)) v) : Tendsto
      (fun u : ℝ => dilation u⁻¹ (X' (dilation u (s, v)))) (𝓝[>] 0) (𝓝 (0, (1 / 2 : ℝ) • v)) := by
    have hv0 := ne_zero_of_isFree hv
    have hi := injective_fderiv_seamChart h1 hv
    obtain ⟨K, hK⟩ := (fderiv ℝ (seamChart id m) (s, v) :
      SpaceTime →ₗ[ℝ] SpaceTime).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hi)
    have hK' (w : SpaceTime) : K (fderiv ℝ (seamChart id m) (s, v) w) = w := DFunLike.congr_fun hK w
    have h7 := tendsto_dilation (y := fold (m s) v) h3 (h2.mono fun s hs => by rw [hs.1]; rfl)
      (h2.self_of_nhds.2 _) tendsto_sq (tendsto_const_nhds (x := (s, fold (m s) v)))
    have h8 := (LinearMap.continuous_of_finiteDimensional K).tendsto _ |>.comp h7
    have h9 : K ((X (s, 0)).1, fold (m s) v) = (0, (1 / 2 : ℝ) • v) := by
      rw [← hK' (0, (1 / 2 : ℝ) • v), h2.self_of_nhds.1,
        show ((0 : ℝ), (1 / 2 : ℝ) • v) = (1 / 2 : ℝ) • ((0 : ℝ), v) by simp, map_smul,
        fderiv_seamChart_radial h1 hv0]
      simp [smul_smul]
    rw [h9] at h8
    refine h8.congr' ?_
    filter_upwards [self_mem_nhdsWithin, (ht v).eventually h5] with u (hu : 0 < u) h10
    have h11 := h10 ((isFree_smul_iff hu.ne').2 hv)
    have h12 := fderiv_seamChart_dilation h1 hv0 hu (dilation u⁻¹ (X' (dilation u (s, v))))
    rw [dilation_dilation, mul_inv_cancel₀ hu.ne', dilation_one, h11, seamChart_dilation hu.le]
      at h12
    rw [comp_apply, ← hK' (dilation u⁻¹ (X' (dilation u (s, v))))]
    change K (dilation (u ^ 2)⁻¹ (X (dilation (u ^ 2) (seamChart id m (s, v))))) = _
    rw [h12, dilation_dilation, inv_mul_cancel₀ (pow_pos hu 2).ne', dilation_one]
  obtain ⟨v₀, hv₀⟩ := (dense_isFree Finset.univ).nonempty
  have h6 : X' (s, 0) = 0 := by
    have h7 := h4.continuousAt.tendsto.comp (ht v₀)
    have h8 := (key v₀ hv₀).fst_nhds.prodMk_nhds
      ((tendsto_id.mono_left nhdsWithin_le_nhds).smul (key v₀ hv₀).snd_nhds)
    refine (tendsto_nhds_unique h7 (h8.congr' ?_)).trans (by simp)
    filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
    exact Prod.ext rfl (smul_inv_smul₀ hu.ne' _)
  refine ⟨by rw [h6, smul_zero], fun v => ?_⟩
  have h7 (v : Space) (hv : v ∈ {v | IsFree (Finset.univ : Finset (Fin 3)) v}) :
      (fderiv ℝ X' (s, 0) (0, v)).2 = (1 / 2 : ℝ) • v := by
    have h8 : HasDerivAt (fun u : ℝ => (s, u • v)) (0, v) 0 :=
      (hasDerivAt_const (0 : ℝ) s).prodMk (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const v)
    have h9 := (h4.differentiableAt (by simp)).hasFDerivAt
    rw [show (s, (0 : Space)) = (s, (0 : ℝ) • v) by rw [zero_smul]] at h9
    have h10 := (h9.comp_hasDerivAt (0 : ℝ) h8).tendsto_slope_zero_right
    rw [zero_smul] at h10
    refine tendsto_nhds_unique h10.snd_nhds ((key v hv).snd_nhds.congr fun u => ?_)
    simp [dilation_apply, h6]
  have h8 := congrFun (Continuous.ext_on (dense_isFree Finset.univ)
    (f := fun v => (fderiv ℝ X' (s, 0) (0, v)).2) (by fun_prop) (by fun_prop) h7) v
  rw [fderiv_fun_const_smul (h4.differentiableAt (by simp))]
  simp [h8, smul_smul]

/-- The coordinates of a radial field and of its lift correspond. -/
theorem exists_isLinearisationAt_lift : ∃ e e', IsLinearisationAt X e (0 : ℝ) ∧
    IsLinearisationAt (fun q => (2 : ℝ) • X' q) e' (0 : ℝ) ∧
      ∀ᶠ q in 𝓝 0, e (seamChart id m q) = seamChart id m (e' q) := by
  obtain ⟨e, he⟩ := exists_isLinearisationAt (isCompact_singleton (x := (0 : ℝ)))
    (by simpa using hX)
  obtain ⟨e', he'⟩ := exists_isLinearisationAt (isCompact_singleton (x := (0 : ℝ)))
    (by simpa using isRadialAt_lift hm hX hX' hl)
  replace he := he 0 rfl
  replace he' := he' 0 rfl
  refine ⟨e, e', he, he', ?_⟩
  obtain ⟨k, -, hk, hk0⟩ := he.exists_inverse
  have he't : Tendsto e' (𝓝 0) (𝓝 0) := by
    have h1 := he'.1.self_of_nhds.1.continuousAt.tendsto
    rwa [he'.2.self_of_nhds.1] at h1
  have hQt := tendsto_seamChart hm
  have h1 : Tendsto (fun q : SpaceTime => q.1) (𝓝 0) (𝓝 0) := continuous_fst.tendsto' _ _ rfl
  -- the lift at all points off this line
  have hl' : ∀ᶠ q in 𝓝 (0 : SpaceTime), q.2 ≠ 0 →
      fderiv ℝ (seamChart id m) q (X' q) = X (seamChart id m q) := by
    let D : Set SpaceTime := {q | IsFree Finset.univ q.2}
    have h2 : Dense D := (dense_isFree Finset.univ).preimage isOpenMap_snd
    filter_upwards [hl.eventually_nhds, h1.eventually hm, hX', hQt.eventually hX.1]
      with q h3 h4 h5 h6 h7
    have := mem_closure_iff_nhdsWithin_neBot.1 (h2 q)
    have h8 : ContDiffAt ℝ ∞ (seamChart id m) q := contDiffAt_seamChart h4 h7
    have h9 := ((h8.fderiv_right (m := 0) (by simp)).clm_apply
      (h5.of_le (by simp))).continuousAt.tendsto
    refine tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[D] q) (h9.mono_left nhdsWithin_le_nhds)
      ((h6.continuousAt.comp h8.continuousAt).tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [nhdsWithin_le_nhds h3, self_mem_nhdsWithin] with x h10 h11 using h10 h11
  have hQe := hQt.comp he't
  filter_upwards [eventually_forall_smul he'.1,
    eventually_forall_smul he'.eventually_snd_eq_zero_iff,
    eventually_forall_smul (he't.eventually (h1.eventually hm)),
    eventually_forall_smul (he't.eventually hl'), eventually_forall_smul (hQe.eventually hk),
    h1.eventually he'.2.eventually_nhds, h1.eventually he.2, h1.eventually hm,
    h1.eventually hk0.eventually_nhds] with q h2 h3 h4 h5 h6 h7 h8 h9 h10
  have h0 := h7.self_of_nhds.1
  obtain hq | hq := eq_or_ne q.2 0
  · have h11 : seamChart id m q = q :=
      Prod.ext rfl ((congrArg (fold (m q.1)) hq).trans ((fold_zero _).trans hq.symm))
    have h12 : q = (q.1, 0) := Prod.ext rfl hq
    rw [h11, h12, h0, h8.1, ← h12, h11]
  let p (u : ℝ) : SpaceTime := (q.1, u • q.2)
  have h11 := dilation_eq_of_smul_deriv (h := fun u => k (seamChart id m (e' (p u))))
    (h' := fun u => fderiv ℝ k (seamChart id m (e' (p u)))
      (fderiv ℝ (seamChart id m) (e' (p u)) (fderiv ℝ e' (p u) (0, q.2)))) ?_ ?_
  · have ht : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝[≠] 0) :=
      nhdsWithin_mono _ fun u (hu : 0 < u) => hu.ne'
    have h12 : ContDiffAt ℝ ∞ e' (q.1, 0) := by simpa using (h2 0 ⟨le_rfl, two_pos.le⟩).1
    have h13 := (h6 0 ⟨le_rfl, two_pos.le⟩).1
    rw [zero_smul, comp_apply, h0, show seamChart id m (q.1, 0) = (q.1, 0) from
      Prod.ext rfl (fold_zero _)] at h13
    have h14 := tendsto_dilation h12 (h7.mono fun s hs => by rw [hs.1]) (h7.self_of_nhds.2 q.2) ht
      (tendsto_const_nhds (x := q))
    rw [h0] at h14
    have h15 := tendsto_dilation h13 (h10.mono fun s hs => by rw [hs.1])
      (h10.self_of_nhds.2 (0, fold (m q.1) q.2)) tendsto_sq
      ((contDiffAt_seamChart h9 hq).continuousAt.tendsto.comp h14)
    rw [h10.self_of_nhds.1] at h15
    have h16 : k (seamChart id m (e' (p 1))) = seamChart id m q := by
      refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) h15
      filter_upwards [Ioo_mem_nhdsGT two_pos] with u hu
      rw [← h11 u hu, comp_apply, ← seamChart_dilation hu.1.le, dilation_dilation,
        mul_inv_cancel₀ hu.1.ne', dilation_one]
      rfl
    have h17 := (h6 1 ⟨zero_le_one, one_le_two⟩).2.1
    rw [comp_apply, h16] at h17
    simpa using h17
  · intro u hu
    have hu' : u ∈ Icc (0 : ℝ) 2 := ⟨hu.1.le, hu.2.le⟩
    have h11 := ((h2 u hu').1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt u
        ((hasDerivAt_const u q.1).prodMk ((hasDerivAt_id u).smul_const q.2))
    have h12 : ContDiffAt ℝ ∞ (seamChart id m) (e' (p u)) :=
      contDiffAt_seamChart (h4 u hu') (mt (h3 u hu').1 (smul_ne_zero hu.1.ne' hq))
    have h13 := (h12.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt u h11
    exact (((h6 u hu').1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt u h13).congr_deriv
      (by simp [p])
  · intro u hu
    have hu' : u ∈ Icc (0 : ℝ) 2 := ⟨hu.1.le, hu.2.le⟩
    have h11 := (h2 u hu').2
    rw [← map_smul, ← map_smul, ← map_smul, Prod.smul_mk, smul_zero, h11, map_smul,
      h5 u hu' (mt (h3 u hu').1 (smul_ne_zero hu.1.ne' hq)), map_smul]
    exact (congrArg ((2 : ℝ) • ·) (h6 u hu').2.2).trans (Prod.ext (smul_zero _) rfl)

end Lift

end FoamBifolds
