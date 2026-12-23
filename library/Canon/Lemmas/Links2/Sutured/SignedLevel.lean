import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Functions with given signs on a side

On the compact side `0 ≤ h` of a smooth function, smooth functions that have given signs off a set
and the set as regular zeros exist once they exist near each point: a positive combination of local
ones has the same properties.

## Main definitions

* `Published2.Links.Sutured.IsRegularAlong`

## Main results

* `Published2.Links.Sutured.exists_signed`
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace Published2.Links.Sutured

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {h f g : N → ℝ} {x : N}

/-- Through each point of a manifold without boundary there is a curve with a given velocity. -/
theorem exists_curve [I.Boundaryless] (x : N) (v : E) :
    ∃ c : ℝ → N, Tendsto c (𝓝 0) (𝓝 x) ∧ c 0 = x ∧ ∀ f : N → ℝ, MDifferentiableAt I 𝓘(ℝ, ℝ) f x →
      HasDerivAt (f ∘ c) (mfderiv I 𝓘(ℝ, ℝ) f x v) 0 := by
  set e := extChartAt I x
  have hl : HasDerivAt (fun t : ℝ => e x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (e x)
  have h0 : e.symm (e x + (0 : ℝ) • v) = x := by simp [e]
  refine ⟨fun t => e.symm (e x + t • v), ?_, h0, fun f hf => ?_⟩
  · have h1 : Tendsto (fun t : ℝ => e x + t • v) (𝓝 0) (𝓝 (e x)) := by
      simpa using hl.continuousAt.tendsto
    have h2 := (continuousAt_extChartAt_symm (I := I) x).tendsto
    rw [extChartAt_to_inv x] at h2
    exact h2.comp h1
  · have hd : HasFDerivWithinAt (f ∘ e.symm) (fderivWithin ℝ (f ∘ e.symm) (range I) (e x))
        (range I) (e x) := hf.differentiableWithinAt_writtenInExtChartAt.hasFDerivWithinAt
    have hm : mfderiv I 𝓘(ℝ, ℝ) f x = fderivWithin ℝ (f ∘ e.symm) (range I) (e x) := hf.mfderiv
    rw [hm]
    exact hd.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp [I.range_eq_univ]) (by simp)

/-- A function with positive derivative is positive shortly after a zero. -/
theorem eventually_pos_of_hasDerivAt {u : ℝ → ℝ} {a : ℝ} (hu : HasDerivAt u a 0) (h0 : 0 ≤ u 0)
    (ha : 0 < a) : ∀ᶠ t in 𝓝[>] 0, 0 < u t := by
  have h1 := (hasDerivAt_iff_tendsto_slope.1 hu).eventually (lt_mem_nhds ha)
  filter_upwards [nhdsWithin_mono 0 (fun t (ht : 0 < t) => ht.ne') h1, self_mem_nhdsWithin]
    with t ht (ht0 : 0 < t)
  rw [slope_def_field, sub_zero] at ht
  have := (div_pos_iff_of_pos_right ht0).1 ht
  linarith

/-- The function `f` is regular at the point `x`, and regular along the edge `h = 0` if `x` is
there. -/
def IsRegularAlong (I : ModelWithCorners ℝ E H) (h f : N → ℝ) (x : N) : Prop :=
  ∃ v : E, (h x = 0 → mfderiv I 𝓘(ℝ, ℝ) h x v = (0 : ℝ)) ∧ mfderiv I 𝓘(ℝ, ℝ) f x v ≠ (0 : ℝ)

/-- The differential of a pair of functions is the pair of the differentials. -/
theorem mfderiv_pair_apply (hh : MDifferentiableAt I 𝓘(ℝ, ℝ) h x)
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x) (v : E) :
    mfderiv I 𝓘(ℝ, ℝ × ℝ) (fun y => (h y, f y)) x v =
      ((mfderiv I 𝓘(ℝ, ℝ) h x v : ℝ), (mfderiv I 𝓘(ℝ, ℝ) f x v : ℝ)) := by
  have hd : MDifferentiableAt I 𝓘(ℝ, ℝ × ℝ) (fun y => (h y, f y)) x := hh.prodMk_space hf
  have h1 := (HasMFDerivAt.comp x (g := Prod.fst) (f := fun y => (h y, f y))
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.hasMFDerivAt hd.hasMFDerivAt).mfderiv
  have h2 := (HasMFDerivAt.comp x (g := Prod.snd) (f := fun y => (h y, f y))
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.hasMFDerivAt hd.hasMFDerivAt).mfderiv
  exact Prod.ext (DFunLike.congr_fun h1 v).symm (DFunLike.congr_fun h2 v).symm

/-- A function is regular along the edge exactly if it forms with the height a pair of independent
functions. -/
theorem surjective_mfderiv_pair_iff (hh : MDifferentiableAt I 𝓘(ℝ, ℝ) h x)
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x) (h0 : mfderiv I 𝓘(ℝ, ℝ) h x ≠ 0) :
    Surjective (mfderiv I 𝓘(ℝ, ℝ × ℝ) (fun y => (h y, f y)) x) ↔
      ∃ v : E, mfderiv I 𝓘(ℝ, ℝ) h x v = (0 : ℝ) ∧ mfderiv I 𝓘(ℝ, ℝ) f x v ≠ (0 : ℝ) := by
  let η : E →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) h x
  let φ : E →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) f x
  constructor
  · intro hs
    obtain ⟨v, hv⟩ := hs ((0 : ℝ), (1 : ℝ))
    have h1 : (η v, φ v) = ((0 : ℝ), (1 : ℝ)) := (mfderiv_pair_apply hh hf v).symm.trans hv
    exact ⟨v, (Prod.ext_iff.1 h1).1, ((Prod.ext_iff.1 h1).2.trans_ne one_ne_zero)⟩
  · rintro ⟨v, hv, hfv⟩ ⟨a, b⟩
    obtain ⟨u, hu⟩ : ∃ u, η u ≠ 0 := by
      by_contra! h1
      exact h0 (ContinuousLinearMap.ext h1)
    refine ⟨(a / η u) • u + ((b - a / η u * φ u) / φ v) • v, (mfderiv_pair_apply hh hf _).trans ?_⟩
    have hv' : η v = 0 := hv
    have hfv' : φ v ≠ 0 := hfv
    refine Prod.ext (?_ : η _ = a) (?_ : φ _ = b)
    · rw [map_add, map_smul, map_smul, hv', smul_zero, add_zero, smul_eq_mul, div_mul_cancel₀ _ hu]
    · rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, div_mul_cancel₀ _ hfv']
      ring

/-- If the values of `g` near a common zero of `f` and `g` are at least a positive multiple of those
of `f` where these are positive, then `g` is regular where `f` is. -/
theorem IsRegularAlong.of_le [I.Boundaryless] (hf : IsRegularAlong I h f x)
    (hfd : MDifferentiableAt I 𝓘(ℝ, ℝ) f x) (hgd : MDifferentiableAt I 𝓘(ℝ, ℝ) g x)
    (hhd : MDifferentiableAt I 𝓘(ℝ, ℝ) h x) (hh : h x = 0 → mfderiv I 𝓘(ℝ, ℝ) h x ≠ 0)
    (hx : 0 ≤ h x) (hf0 : f x = 0) (hg0 : g x = 0) {a : ℝ} (ha : 0 < a)
    (hle : ∀ᶠ y in 𝓝 x, 0 ≤ h y → 0 < f y → a * f y ≤ g y) : IsRegularAlong I h g x := by
  let φ : E →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) f x
  let γ : E →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) g x
  let η : E →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) h x
  obtain ⟨v, hv, hfv⟩ : ∃ v : E, (h x = 0 → η v = 0) ∧ 0 < φ v := by
    obtain ⟨v, hv, hfv⟩ := hf
    obtain h1 | h1 := lt_or_gt_of_ne (show φ v ≠ 0 from hfv)
    · exact ⟨-v, fun h0 => by rw [map_neg, show η v = 0 from hv h0, neg_zero],
        by rwa [map_neg, neg_pos]⟩
    · exact ⟨v, hv, h1⟩
  obtain ⟨u, hu⟩ : ∃ u : E, h x = 0 → 0 < η u := by
    by_cases h0 : h x = 0
    · obtain ⟨u, hu⟩ : ∃ u, η u ≠ 0 := by
        by_contra! h1
        exact hh h0 (ContinuousLinearMap.ext h1)
      obtain h1 | h1 := lt_or_gt_of_ne hu
      · exact ⟨-u, fun _ => by rwa [map_neg, neg_pos]⟩
      · exact ⟨u, fun _ => h1⟩
    · exact ⟨0, fun h1 => absurd h1 h0⟩
  have hlin : Tendsto (fun ε : ℝ => v + ε • u) (𝓝[>] 0) (𝓝 v) := by
    have : Tendsto (fun ε : ℝ => v + ε • u) (𝓝 0) (𝓝 (v + (0 : ℝ) • u)) :=
      (tendsto_id.smul_const u).const_add v
    rw [zero_smul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have key : ∀ᶠ ε : ℝ in 𝓝[>] 0, a * φ (v + ε • u) ≤ γ (v + ε • u) := by
    filter_upwards [(φ.continuous.tendsto v |>.comp hlin).eventually (lt_mem_nhds hfv),
      self_mem_nhdsWithin] with ε hε (hε0 : 0 < ε)
    obtain ⟨c, hc, hc0, hcd⟩ := exists_curve (I := I) x (v + ε • u)
    have hc' : Tendsto c (𝓝[>] 0) (𝓝 x) := hc.mono_left nhdsWithin_le_nhds
    have h1 : ∀ᶠ t in 𝓝[>] 0, 0 < (h ∘ c) t := by
      by_cases h0 : h x = 0
      · refine eventually_pos_of_hasDerivAt (hcd h hhd) (by simp [hc0, h0]) ?_
        have : η (v + ε • u) = ε * η u := by rw [map_add, hv h0, zero_add, map_smul, smul_eq_mul]
        exact (mul_pos hε0 (hu h0)).trans_eq this.symm
      · exact (hhd.continuousAt.tendsto.comp hc').eventually
          (lt_mem_nhds (lt_of_le_of_ne hx (Ne.symm h0)))
    have h2 : ∀ᶠ t in 𝓝[>] 0, 0 < (f ∘ c) t :=
      eventually_pos_of_hasDerivAt (hcd f hfd) (by simp [hc0, hf0]) hε
    by_contra! hlt
    have h3 : ∀ᶠ t in 𝓝[>] 0, 0 < a * (f ∘ c) t - (g ∘ c) t :=
      eventually_pos_of_hasDerivAt (((hcd f hfd).const_mul a).sub (hcd g hgd))
        (by simp [hc0, hf0, hg0]) (sub_pos.2 hlt)
    obtain ⟨t, ht1, ht2, ht3, ht4⟩ := (h1.and (h2.and (h3.and (hc'.eventually hle)))).exists
    exact (sub_pos.1 ht3).not_ge (ht4 ht1.le ht2)
  have hlim := le_of_tendsto_of_tendsto ((φ.continuous.tendsto v |>.comp hlin).const_mul a)
    (γ.continuous.tendsto v |>.comp hlin) key
  exact ⟨v, hv, ((mul_pos ha hfv).trans_le hlim).ne'⟩

/-- A multiple of a function that is regular is regular. -/
theorem IsRegularAlong.const_mul (hf : IsRegularAlong I h f x)
    (hfd : MDifferentiableAt I 𝓘(ℝ, ℝ) f x) {ε : ℝ} (hε : ε ≠ 0) :
    IsRegularAlong I h (fun y => ε * f y) x := by
  obtain ⟨v, hv, hfv⟩ := hf
  refine ⟨v, hv, ?_⟩
  have h1 : mfderiv I 𝓘(ℝ, ℝ) (fun y => ε * f y) x = ε • mfderiv I 𝓘(ℝ, ℝ) f x :=
    const_smul_mfderiv hfd ε
  rw [h1]
  exact mul_ne_zero hε hfv

/-- A function that is regular at a zero in the side is positive at points of the side near it. -/
theorem IsRegularAlong.frequently_pos [I.Boundaryless] (hf : IsRegularAlong I h f x)
    (hfd : MDifferentiableAt I 𝓘(ℝ, ℝ) f x) (hhd : MDifferentiableAt I 𝓘(ℝ, ℝ) h x)
    (hh : h x = 0 → mfderiv I 𝓘(ℝ, ℝ) h x ≠ 0) (hx : 0 ≤ h x) (hf0 : f x = 0) :
    ∃ᶠ y in 𝓝 x, 0 ≤ h y ∧ 0 < f y := by
  intro hev
  obtain ⟨v, -, hv⟩ := hf.of_le (g := fun _ => 0) hfd mdifferentiableAt_const hhd hh hx hf0 rfl
    one_pos (hev.mono fun y hy h1 h2 => absurd ⟨h1, h2⟩ hy)
  exact hv (by rw [mfderiv_const]; rfl)

/-- **Functions with given signs.** If near each point of the compact side `0 ≤ h` there is a smooth
function that has the signs of `σ` off `Z` and the points of `Z` as regular zeros, then there is one
on the whole side. -/
theorem exists_signed [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space N] [IsManifold I ∞ N]
    (hhc : ContMDiff I 𝓘(ℝ, ℝ) ∞ h) (hh : ∀ y, h y = 0 → mfderiv I 𝓘(ℝ, ℝ) h y ≠ 0)
    (hK : IsCompact {y | 0 ≤ h y}) {Z : Set N} {σ : N → ℝ}
    (hloc : ∀ x, 0 ≤ h x → ∃ f : N → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f ∧ ∀ᶠ y in 𝓝 x, 0 ≤ h y →
      (y ∉ Z → 0 < σ y * f y) ∧ (y ∈ Z → f y = 0 ∧ IsRegularAlong I h f y)) :
    ∃ g : N → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ g ∧ ∀ y, 0 ≤ h y →
      (y ∉ Z → 0 < σ y * g y) ∧ (y ∈ Z → g y = 0 ∧ IsRegularAlong I h g y) := by
  choose! f hf hfx using hloc
  have hρ : ∀ x, 0 ≤ h x → ∃ ρ : SmoothBumpFunction I x, ∀ y ∈ support ρ, ∀ᶠ z in 𝓝 y, 0 ≤ h z →
      (z ∉ Z → 0 < σ z * f x z) ∧ (z ∈ Z → f x z = 0 ∧ IsRegularAlong I h (f x) z) := by
    intro x hx
    obtain ⟨ρ, hρ⟩ := (SmoothBumpFunction.nhds_basis_support (I := I)
      (eventually_eventually_nhds.2 (hfx x hx))).ex_mem
    exact ⟨ρ, fun y hy => hρ (subset_tsupport _ hy)⟩
  choose! ρ hρ using hρ
  obtain ⟨t, htK, ht⟩ := hK.elim_nhds_subcover (fun x => support (ρ x))
    fun x _ => (ρ x).support_mem_nhds
  have hterm : ∀ x ∈ t, ∀ y, 0 ≤ h y → y ∉ Z → 0 ≤ σ y * (ρ x y * f x y) := fun x hx y hy hyZ => by
    by_cases h0 : ρ x y = 0
    · simp [h0]
    · rw [mul_left_comm]
      exact mul_nonneg (ρ x).nonneg (((hρ x (htK x hx) y h0).self_of_nhds hy).1 hyZ).le
  have hex : ∀ y, 0 ≤ h y → ∃ x ∈ t, 0 < ρ x y := fun y hy => by
    obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.1 (ht hy)
    exact ⟨x, hx, lt_of_le_of_ne (ρ x).nonneg (Ne.symm hxy)⟩
  have hsmooth : ContMDiff I 𝓘(ℝ, ℝ) ∞ fun y => ∑ x ∈ t, ρ x y * f x y :=
    contMDiff_finsetSum fun x hx => (ρ x).contMDiff.smul (hf x (htK x hx))
  refine ⟨_, hsmooth, fun y hy => ⟨fun hyZ => ?_, fun hyZ => ?_⟩⟩
  · obtain ⟨x, hx, hxy⟩ := hex y hy
    rw [Finset.mul_sum]
    refine Finset.sum_pos' (fun x hx => hterm x hx y hy hyZ) ⟨x, hx, ?_⟩
    rw [mul_left_comm]
    exact mul_pos hxy (((hρ x (htK x hx) y hxy.ne').self_of_nhds hy).1 hyZ)
  · have h0 : ∑ x ∈ t, ρ x y * f x y = 0 := Finset.sum_eq_zero fun x hx => by
      by_cases h0 : ρ x y = 0
      · rw [h0, zero_mul]
      · rw [(((hρ x (htK x hx) y h0).self_of_nhds hy).2 hyZ).1, mul_zero]
    refine ⟨h0, ?_⟩
    obtain ⟨x, hx, hxy⟩ := hex y hy
    have hfy := ((hρ x (htK x hx) y hxy.ne').self_of_nhds hy).2 hyZ
    refine hfy.2.of_le ((hf x (htK x hx)).mdifferentiableAt (by simp))
      (hsmooth.mdifferentiableAt (by simp)) (hhc.mdifferentiableAt (by simp)) (hh y) hy hfy.1 h0
      (half_pos hxy) ?_
    filter_upwards [hρ x (htK x hx) y hxy.ne', (ρ x).continuous.continuousAt.eventually
      (lt_mem_nhds (half_lt_self hxy))] with z hz hz' hzK hfz
    have hzZ : z ∉ Z := fun hzZ => hfz.ne' ((hz hzK).2 hzZ).1
    have hσ : 0 < σ z := (pos_iff_pos_of_mul_pos ((hz hzK).1 hzZ)).2 hfz
    refine (mul_le_mul_of_nonneg_right hz'.le hfz.le).trans ?_
    exact Finset.single_le_sum (f := fun x => ρ x z * f x z)
      (fun x hx => nonneg_of_mul_nonneg_right (hterm x hx z hzK hzZ) hσ) hx

end Published2.Links.Sutured

end
