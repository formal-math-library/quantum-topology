/-
Complex functions adapted to the orbifold of a web.
-/
import Canon.Lemmas.FurtherProofs.WebHomology.Fold
import Canon.Lemmas.FurtherProofs.WebHomology.RootQuotient
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Adapted functions

A complex function with simple zeros along closed curves of a web can be changed near them, so that
its square root becomes a smooth function on the orbifold of the web.

## Main results

* `FurtherProofs.Orbifold.exists_eventually_proj_eq`: points of an orbifold over the same point.
* `FurtherProofs.WebHomology.IsBifold.exists_adapted`: the change of the function.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace ComplexConjugate
open Set Function Filter

namespace FurtherProofs.Orbifold

open OrbifoldSpace

/-- Points over the same point have neighbourhoods which are diffeomorphic over the orbifold. -/
theorem exists_eventually_proj_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] {y z : Cover I X} (h : proj y = proj z) :
    ∃ T : Cover I X → Cover I X, T y = z ∧
      ∀ᶠ w in 𝓝 y, IsLocalDiffeomorphAt I I ∞ T w ∧ proj (T w) = proj w := by
  have h1 := (move (base y)).map_source (lift_mem_source y)
  have h2 := (move (base y)).left_inv (lift_mem_source y)
  rw [move_base] at h1 h2
  let T := (move (base y)).symm.trans (move (base z))
  have h3 : y ∈ T.source := ⟨h1, by
    show (move (base y)).symm y ∈ (move (base z)).source
    rw [h2, h]
    exact lift_mem_source z⟩
  refine ⟨T, ?_, ?_⟩
  · show move (base z) ((move (base y)).symm y) = z
    rw [h2, h, move_base]
  · filter_upwards [T.open_source.mem_nhds h3] with w hw
    refine ⟨⟨{
      toPartialEquiv := T.toPartialEquiv
      open_source := T.open_source
      open_target := T.open_target
      contMDiffOn_toFun := (contMDiffOn_move (base z)).comp' (contMDiffOn_move_symm (base y))
      contMDiffOn_invFun := (contMDiffOn_move (base y)).comp' (contMDiffOn_move_symm (base z)) },
      hw, fun _ _ => rfl⟩, (proj_move _ hw.2).trans ?_⟩
    have h4 := proj_move (base y) ((move (base y)).map_target hw.1)
    rw [(move (base y)).right_inv hw.1] at h4
    exact h4.symm

end FurtherProofs.Orbifold

namespace FurtherProofs.WebHomology

/-- Complex numbers can be turned to negative ones by squares. -/
theorem exists_mul_sq_eq_neg (c : ℂ) : ∃ z : ℂ, ‖z‖ = 1 ∧ c * z ^ 2 = -‖c‖ := by
  rcases eq_or_ne c 0 with rfl | hc
  · exact ⟨1, by simp⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (-‖c‖ / c : ℂ) two_pos
  refine ⟨z, ?_, by rw [hz, mul_div_cancel₀ _ hc]⟩
  rw [← pow_left_inj₀ (norm_nonneg z) zero_le_one two_ne_zero, ← norm_pow, hz]
  simp [hc]

/-- A real linear map of the complex numbers has a complex linear part and a conjugate linear one.
If it is injective, then they have different sizes. -/
theorem exists_eq_mul_add_mul_conj {L : ℂ →L[ℝ] ℂ} (hL : Injective L) :
    ∃ A B : ℂ, ‖A‖ ≠ ‖B‖ ∧ ∀ z, L z = A * z + B * conj z := by
  obtain ⟨A, B, h⟩ : ∃ A B : ℂ, ∀ z, L z = A * z + B * conj z := by
    refine ⟨(L 1 - Complex.I * L Complex.I) / 2, (L 1 + Complex.I * L Complex.I) / 2, fun z => ?_⟩
    have h1 : L z = z.re * L 1 + z.im * L Complex.I := by
      rw [← Complex.real_smul, ← Complex.real_smul, ← map_smul, ← map_smul, ← map_add]
      congr 1
      apply Complex.ext <;> simp
    rw [h1]
    apply Complex.ext <;> simp <;> ring
  refine ⟨A, B, fun hAB => ?_, h⟩
  obtain ⟨z, hz, hz'⟩ := exists_mul_sq_eq_neg (A * conj B)
  have h0 : z ≠ 0 := norm_ne_zero_iff.1 (by rw [hz]; exact one_ne_zero)
  refine h0 (hL ?_)
  rw [map_zero, h]
  have h1 : z * conj z = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; simp
  rcases eq_or_ne B 0 with rfl | hB
  · rw [norm_zero, norm_eq_zero] at hAB
    simp [hAB]
  · refine mul_left_cancel₀ (mul_ne_zero h0 ((map_ne_zero (starRingEnd ℂ)).2 hB)) ?_
    have h2 : ((‖A * conj B‖ : ℝ) : ℂ) = B * conj B := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_mul, RCLike.norm_conj, hAB, sq]
    rw [h2] at hz'
    linear_combination hz' + B * conj B * h1

/-- A number which is close to the value of a linear map is on the side of the complex linear part,
if this is larger than the other one. -/
theorem sq_le_inner_of_norm_sub_le {A B w F : ℂ} (hAB : ‖B‖ < ‖A‖)
    (h : ‖F - (A * w + B * conj w)‖ ≤ (‖A‖ - ‖B‖) / 2 * ‖w‖) : (F = 0 → w = 0) ∧
      ‖F‖ ^ 2 ≤ ⟪((8 * ‖A‖ / (‖A‖ - ‖B‖) : ℝ) * A : ℂ) * w, F⟫ := by
  have h1 : ‖F - A * w‖ ≤ (‖A‖ + ‖B‖) / 2 * ‖w‖ := by
    have h2 : F - A * w = F - (A * w + B * conj w) + B * conj w := by ring
    rw [h2]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, RCLike.norm_conj]
    linarith
  have h0 := sub_pos.2 hAB
  have h2 := norm_nonneg w
  refine ⟨fun hF => ?_, ?_⟩
  · rw [hF, zero_sub, norm_neg, norm_mul] at h1
    by_contra hw
    nlinarith [norm_pos_iff.2 hw]
  · have h3 : ‖F‖ ≤ 2 * ‖A‖ * ‖w‖ := by
      have h4 : F = A * w + (F - A * w) := by ring
      rw [h4]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]
      nlinarith
    have h4 : ‖A‖ * (‖A‖ - ‖B‖) / 2 * ‖w‖ ^ 2 ≤ ⟪A * w, F⟫ := by
      have h5 : ⟪A * w, F⟫ = ‖A * w‖ ^ 2 + ⟪A * w, F - A * w⟫ := by
        rw [inner_sub_right, real_inner_self_eq_norm_sq]
        ring
      have h6 := (abs_le.1 (abs_real_inner_le_norm (A * w) (F - A * w))).1
      have h7 := mul_le_mul_of_nonneg_left h1 (norm_nonneg (A * w))
      rw [h5]
      rw [norm_mul] at h6 h7 ⊢
      nlinarith
    rw [mul_assoc, ← Complex.real_smul, real_inner_smul_left]
    calc ‖F‖ ^ 2 ≤ (2 * ‖A‖ * ‖w‖) ^ 2 := by gcongr
      _ = 8 * ‖A‖ / (‖A‖ - ‖B‖) * (‖A‖ * (‖A‖ - ‖B‖) / 2 * ‖w‖ ^ 2) := by
        field_simp
        ring
      _ ≤ _ := by gcongr

/-- If one function is on the side of another one, then the derivatives are so as well. -/
theorem sq_le_inner_of_hasFDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F G : E → ℂ} {F' G' : E →L[ℝ] ℂ} (hF : HasFDerivAt F F' 0) (hG : HasFDerivAt G G' 0)
    (hF0 : F 0 = 0) (hG0 : G 0 = 0) (h : ∀ᶠ p in 𝓝 0, ‖F p‖ ^ 2 ≤ ⟪G p, F p⟫) (v : E) :
    ‖F' v‖ ^ 2 ≤ ⟪G' v, F' v⟫ := by
  have key {F : E → ℂ} {F' : E →L[ℝ] ℂ} (hF : HasFDerivAt F F' 0) (hF0 : F 0 = 0) :
      Tendsto (fun t : ℝ => t⁻¹ • F (t • v)) (𝓝[≠] 0) (𝓝 (F' v)) := by
    have h1 := (hF.hasLineDerivAt v).tendsto_slope_zero
    simpa [hF0] using h1
  have h1 : Tendsto (fun t : ℝ => t • v) (𝓝[≠] 0) (𝓝 0) := by
    have h2 : ContinuousAt (fun t : ℝ => t • v) 0 := by fun_prop
    have h3 := h2.tendsto
    rw [zero_smul] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto ((key hF hF0).norm.pow 2) ((key hG hG0).inner (key hF hF0)) ?_
  filter_upwards [h1.eventually h] with t ht
  rw [norm_smul, mul_pow, real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
    Real.norm_eq_abs, sq_abs, sq]
  gcongr
  exact mul_self_nonneg _

/-- A function with the zeros `w = 0` is close to the part of its derivative in the direction of
`w`. -/
theorem eventually_norm_sub_le {F : ℝ × ℂ → ℂ} {F' : ℝ × ℂ →L[ℝ] ℂ} (hF : HasStrictFDerivAt F F' 0)
    (h0 : ∀ᶠ s in 𝓝 (0 : ℝ), F (s, 0) = 0) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ p in 𝓝 (0 : ℝ × ℂ), ‖F p - F' (0, p.2)‖ ≤ η * ‖p.2‖ := by
  have h1 : Tendsto (fun p : ℝ × ℂ => (p, ((p.1, 0) : ℝ × ℂ))) (𝓝 0) (𝓝 (0, 0)) :=
    (show Continuous fun p : ℝ × ℂ => (p, ((p.1, 0) : ℝ × ℂ)) by fun_prop).tendsto' _ _ rfl
  have h2 : Tendsto (fun p : ℝ × ℂ => p.1) (𝓝 0) (𝓝 0) := continuous_fst.tendsto' _ _ rfl
  filter_upwards [h1.eventually (hF.isLittleO.def hη), h2.eventually h0] with p h3 h4
  have h5 : p - (p.1, 0) = (0, p.2) := by simp [Prod.ext_iff]
  have h6 : ‖F p - F (p.1, 0) - F' (p - (p.1, 0))‖ ≤ η * ‖p - (p.1, 0)‖ := h3
  rwa [h5, h4, sub_zero, Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)] at h6

/-- The two parts of an injective map do not cancel. -/
theorem eq_zero_of_mul_add_mul_conj_eq_zero {A B w : ℂ} (hAB : ‖B‖ < ‖A‖)
    (h : A * w + B * conj w = 0) : w = 0 := by
  have h1 := sub_pos.2 hAB
  refine (sq_le_inner_of_norm_sub_le (F := 0) hAB ?_).1 rfl
  rw [h, sub_zero, norm_zero]
  positivity

/-- The derivative of a multiple of the transverse coordinate. -/
theorem hasFDerivAt_mul_snd {G e : ℝ × ℂ → ℂ} (he : DifferentiableAt ℝ e 0)
    (h : ∀ᶠ p in 𝓝 0, G p = e p * p.2) : HasFDerivAt G (e 0 • ContinuousLinearMap.snd ℝ ℝ ℂ) 0 := by
  refine ((he.hasFDerivAt.mul (hasFDerivAt_snd (p := (0 : ℝ × ℂ)))).congr_of_eventuallyEq
    h).congr_fderiv ?_
  ext <;> simp

open Orbifold Orbifold.OrbifoldSpace TightWeb

variable {N : Type*} [TopologicalSpace N] [ChartedSpace Space N] [OrbifoldSpace (𝓡 3) N]
  {K V : Set N}

/-- In the coordinates of an edge a function with simple zeros has a derivative whose complex linear
part is larger than the other one. -/
theorem IsBifold.exists_isFold_norm_lt (h : IsBifold K V) {f : N → ℂ} {y : Cover (𝓡 3) N}
    (hy : proj y ∈ K \ V) (hf : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ f (proj y))
    (h0 : ∀ᶠ x in 𝓝 (proj y), x ∈ K → f x = 0)
    (hs : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) f (proj y))) :
    ∃ (φ : ℝ × ℂ → Cover (𝓡 3) N) (β : ℝ × ℂ → N) (F' : ℝ × ℂ →L[ℝ] ℂ) (A B : ℂ), φ 0 = y ∧
      IsFold φ β ∧ HasStrictFDerivAt (f ∘ β) F' 0 ∧ (∀ᶠ s in 𝓝 (0 : ℝ), f (β (s, 0)) = 0) ∧
        ‖B‖ < ‖A‖ ∧ ∀ w, F' (0, w) = A * w + B * conj w := by
  obtain ⟨φ, β, rfl, hβ⟩ := h.exists_isFold hy
  rw [hβ.proj_zero] at hf h0 hs
  have h1 : HasStrictFDerivAt (f ∘ β) (fderiv ℝ (f ∘ β) 0) 0 :=
    (hf.comp 0 hβ.right.contMDiffAt).contDiffAt.hasStrictFDerivAt (by simp)
  have h2 : Tendsto (fun s : ℝ => ((s, 0) : ℝ × ℂ)) (𝓝 0) (𝓝 0) :=
    (by fun_prop : Continuous fun s : ℝ => ((s, 0) : ℝ × ℂ)).tendsto' _ _ rfl
  have h3 : ∀ᶠ s in 𝓝 (0 : ℝ), f (β (s, 0)) = 0 := by
    filter_upwards [hβ.eventually_mem h,
      h2.eventually (hβ.right.contMDiffAt.continuousAt.eventually h0)] with s h4 h5 using h5 h4
  have h4 (σ : ℝ) : fderiv ℝ (f ∘ β) 0 (σ, 0) = 0 := by
    refine (h1.hasFDerivAt.hasLineDerivAt (σ, 0)).unique
      ((hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq ?_)
    have h5 : Tendsto (fun t : ℝ => t * σ) (𝓝 0) (𝓝 0) :=
      (by fun_prop : Continuous fun t : ℝ => t * σ).tendsto' _ _ (zero_mul σ)
    filter_upwards [h5.eventually h3] with t ht
    simpa using ht
  have h5 : Surjective (fderiv ℝ (f ∘ β) 0) := by
    have h6 := mfderiv_comp 0 (hf.mdifferentiableAt (by simp))
      (hβ.right.contMDiffAt.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at h6
    rw [h6]
    exact hs.comp (hβ.right.mfderivToContinuousLinearEquiv (by simp)).surjective
  let L : ℂ →L[ℝ] ℂ := (fderiv ℝ (f ∘ β) 0).comp (.inr ℝ ℝ ℂ)
  have h6 : Surjective L := fun c => by
    obtain ⟨v, rfl⟩ := h5 c
    refine ⟨v.2, ?_⟩
    have h7 : v = (v.1, 0) + (0, v.2) := by simp
    rw [h7, map_add, h4, zero_add]
    simp [L]
  obtain ⟨A, B, hAB, hL⟩ := exists_eq_mul_add_mul_conj (L := L)
    ((LinearMap.injective_iff_surjective (f := L.toLinearMap)).2 h6)
  rcases hAB.lt_or_gt with hAB | hAB
  · let c : (ℝ × ℂ) ≃L[ℝ] ℝ × ℂ := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr Complex.conjCLE
    have hc : HasStrictFDerivAt (f ∘ β ∘ c)
        ((fderiv ℝ (f ∘ β) 0).comp (c : ℝ × ℂ →L[ℝ] ℝ × ℂ)) 0 := by
      have h7 := (c : ℝ × ℂ →L[ℝ] ℝ × ℂ).hasStrictFDerivAt (x := 0)
      refine HasStrictFDerivAt.comp (g := f ∘ β) 0 ?_ h7
      rwa [map_zero]
    refine ⟨_, _, _, B, A, ?_, hβ.conj, hc, ?_, hAB, fun w => ?_⟩
    · simp
      rfl
    · simpa using h3
    · refine (hL (conj w)).trans ?_
      rw [Complex.conj_conj, add_comm]
  · exact ⟨φ, β, _, A, B, rfl, hβ, h1, h3, hAB, hL⟩

/-- The function `u` is smooth at `x`, its square roots are smooth over the orbifold, and it is on
the side of `f`. -/
structure IsAdaptedAt (f u : N → ℂ) (x : N) : Prop where
  contMDiffAt : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ u x
  eq_zero : f x = 0 → u x = 0
  sq_le : ‖f x‖ ^ 2 ≤ ⟪u x, f x⟫
  exists_root {y : Cover (𝓡 3) N} : proj y = x → ∃ r : Cover (𝓡 3) N → ℂ,
    ∀ᶠ z in 𝓝 y, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ r z ∧ r z ^ 2 = u (proj z)

/-- **Adapted functions near a point.** -/
theorem IsBifold.exists_isAdaptedAt (h : IsBifold K V) {f : N → ℂ} {p : N} (hp : p ∈ K \ V)
    (hf : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ f p) (h0 : ∀ᶠ x in 𝓝 p, x ∈ K → f x = 0)
    (hs : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) f p)) : ∃ u, ∀ᶠ x in 𝓝 p, IsAdaptedAt f u x := by
  rw [← proj_lift (I := 𝓡 3) p] at hp hf h0 hs
  obtain ⟨φ, β, F', A, B, h1, hβ, hF, hF0, hAB, hF'⟩ := h.exists_isFold_norm_lt hp hf h0 hs
  have hβ0 : β 0 = p := by rw [← hβ.proj_zero, h1, proj_lift]
  obtain ⟨γ, hγ0, hγ1, hγ2⟩ := hβ.right.exists_inverse
  rw [hβ0] at hγ0 hγ2
  have hη : 0 < (‖A‖ - ‖B‖) / 2 := half_pos (sub_pos.2 hAB)
  set a : ℂ := (8 * ‖A‖ / (‖A‖ - ‖B‖) : ℝ) * A
  have hγ : ContinuousAt γ p := hγ2.self_of_nhds.1.continuousAt
  have h2 := eventually_norm_sub_le hF hF0 hη
  rw [← hγ0] at h2
  refine ⟨fun x => a * (γ x).2, ?_⟩
  have hroot : ∀ᶠ x in 𝓝 p, ∀ y : Cover (𝓡 3) N, proj y = x → ∃ r : Cover (𝓡 3) N → ℂ,
      ∀ᶠ z in 𝓝 y, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ r z ∧ r z ^ 2 = a * (γ (proj z)).2 := by
    obtain ⟨κ, hκ0, hκ1, hκ2⟩ := hβ.left.exists_inverse
    obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq a two_pos
    have h3 : ContinuousAt κ (φ 0) := hκ2.self_of_nhds.1.continuousAt
    have h4 : Tendsto (fun p : ℝ × ℂ => (p.1, p.2 ^ 2)) (𝓝 0) (𝓝 0) :=
      (by fun_prop : Continuous fun p : ℝ × ℂ => (p.1, p.2 ^ 2)).tendsto' _ _
        (by simp [Prod.ext_iff])
    have h5 : ∀ᶠ z in 𝓝 (φ 0), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ (fun z => b * (κ z).2) z ∧
        (b * (κ z).2) ^ 2 = a * (γ (proj z)).2 := by
      have h6 := hβ.proj_eq.and (h4.eventually hγ1)
      rw [← hκ0] at h6
      filter_upwards [hκ2, h3.eventually h6] with z ⟨h7, h8⟩ ⟨h9, h10⟩
      refine ⟨(contDiff_const.mul contDiff_snd).contMDiff.contMDiffAt.comp
        (g := fun q : ℝ × ℂ => b * q.2) z h7, ?_⟩
      rw [h8] at h9
      rw [h9, h10.2, mul_pow, hb]
    have h6 : 𝓝 p ≤ map proj (𝓝 (φ 0)) := by
      have h7 := (isOpenMap_proj (I := 𝓡 3) (X := N)).nhds_le (φ 0)
      rwa [hβ.proj_zero, hβ0] at h7
    have h7 : ∀ᶠ x in map (proj : Cover (𝓡 3) N → N) (𝓝 (φ 0)), ∃ z : Cover (𝓡 3) N, proj z = x ∧
        ∀ᶠ z in 𝓝 z, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ (fun z => b * (κ z).2) z ∧
          (b * (κ z).2) ^ 2 = a * (γ (proj z)).2 :=
      eventually_map.2 (h5.eventually_nhds.mono fun z hz => ⟨z, rfl, hz⟩)
    filter_upwards [h6 h7] with x ⟨z, hz, h8⟩ y hy
    obtain ⟨T, rfl, hT⟩ := exists_eventually_proj_eq (hy.trans hz.symm)
    refine ⟨fun w => b * (κ (T w)).2, ?_⟩
    filter_upwards [hT, hT.self_of_nhds.1.contMDiffAt.continuousAt.eventually h8] with w h9 h10
    exact ⟨h10.1.comp w h9.1.contMDiffAt, by rw [h10.2, h9.2]⟩
  filter_upwards [hγ2, hγ.eventually h2, hroot] with x h3 h4 h5
  rw [hF', comp_apply, h3.2] at h4
  have h6 := sq_le_inner_of_norm_sub_le hAB h4
  exact ⟨(contDiff_const.mul contDiff_snd).contMDiff.contMDiffAt.comp
    (g := fun q : ℝ × ℂ => a * q.2) x h3.1, fun h7 => by rw [h6.1 h7, mul_zero], h6.2, h5 _⟩

/-- In the coordinates of an edge adapted functions are multiples of the transverse coordinate. -/
theorem IsFold.exists_eq_mul {φ : ℝ × ℂ → Cover (𝓡 3) N} {β : ℝ × ℂ → N} (hβ : IsFold φ β)
    {f u : N → ℂ} {F' : ℝ × ℂ →L[ℝ] ℂ} {A B : ℂ} (hF : HasFDerivAt (f ∘ β) F' 0)
    (hF0 : ∀ᶠ s in 𝓝 (0 : ℝ), f (β (s, 0)) = 0) (hAB : ‖B‖ < ‖A‖)
    (hF' : ∀ w, F' (0, w) = A * w + B * conj w) (hu : ∀ᶠ x in 𝓝 (β 0), IsAdaptedAt f u x) :
    ∃ a : ℝ × ℂ → ℂ, (∀ᶠ p in 𝓝 0, ContDiffAt ℝ ∞ a p) ∧ ∀ᶠ p in 𝓝 0, u (β p) = a p * p.2 := by
  obtain ⟨κ, -, hφ, -⟩ := hβ.left.exists_inverse
  obtain ⟨γ, -, hβ1, -⟩ := hβ.right.exists_inverse
  have hβc : ContinuousAt β 0 := hβ1.self_of_nhds.1.continuousAt
  have h1 : ∀ᶠ p in 𝓝 0, ContDiffAt ℝ ∞ (u ∘ β) p := by
    filter_upwards [hβc.eventually hu, hβ1] with p h2 h3
    exact (h2.contMDiffAt.comp p h3.1).contDiffAt
  have h2 : ∀ᶠ s in 𝓝 (0 : ℝ), (u ∘ β) (s, 0) = 0 := by
    have h3 : Tendsto (fun s : ℝ => ((s, 0) : ℝ × ℂ)) (𝓝 0) (𝓝 0) :=
      (by fun_prop : Continuous fun s : ℝ => ((s, 0) : ℝ × ℂ)).tendsto' _ _ rfl
    filter_upwards [h3.eventually (hβc.eventually hu), hF0] with s h4 h5 using h4.eq_zero h5
  have hinj {w : ℂ} (hw : F' (0, w) = 0) : w = 0 :=
    eq_zero_of_mul_add_mul_conj_eq_zero hAB ((hF' w).symm.trans hw)
  have h3 : HasFDerivAt (u ∘ β) (fderiv ℝ (u ∘ β) 0) 0 :=
    (h1.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have h4 := sq_le_inner_of_hasFDerivAt hF h3 hF0.self_of_nhds h2.self_of_nhds
    ((hβc.eventually hu).mono fun p hp => hp.sq_le)
  have h5 : Surjective ((fderiv ℝ (u ∘ β) 0).comp (.inr ℝ ℝ ℂ) : ℂ →L[ℝ] ℂ).toLinearMap := by
    refine LinearMap.injective_iff_surjective.1
      ((injective_iff_map_eq_zero _).2 fun w hw => hinj ?_)
    have h6 := h4 (0, w)
    have h7 : fderiv ℝ (u ∘ β) 0 (0, w) = 0 := hw
    rw [h7, inner_zero_left] at h6
    exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 (le_antisymm h6 (sq_nonneg _)))
  obtain ⟨r, hr⟩ := hu.self_of_nhds.exists_root hβ.proj_zero
  obtain ⟨a, ha, ha0, h6⟩ := exists_eq_mul_of_sq_eq (r := r ∘ φ) h1 (by
    filter_upwards [hφ.self_of_nhds.1.continuousAt.eventually hr, hφ] with p h7 h8
    exact (h7.1.comp p h8.1).contDiffAt) (by
    filter_upwards [hφ.self_of_nhds.1.continuousAt.eventually hr, hβ.proj_eq] with p h7 h8
    exact h7.2.trans (congrArg u h8)) h2 h5
  refine ⟨a, ha, h6.resolve_right fun h7 => ?_⟩
  obtain ⟨z, hz, hz'⟩ := exists_mul_sq_eq_neg (conj (a 0) * A)
  refine one_ne_zero (hz.symm.trans (norm_eq_zero.2 (hinj (w := z) ?_)))
  have h8 : HasFDerivAt (fun p : ℝ × ℂ => conj p.2)
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (.snd ℝ ℝ ℂ)) 0 :=
    ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (.snd ℝ ℝ ℂ)).hasFDerivAt
  have h9 := ((ha.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.mul
    h8).congr_of_eventuallyEq h7
  have h10 : ‖F' (0, z)‖ ^ 2 ≤ ⟪a 0 * conj z, F' (0, z)⟫ := by
    refine (h4 (0, z)).trans_eq ?_
    rw [h9.fderiv]
    simp
  have h11 : ⟪a 0 * conj z, F' (0, z)⟫ ≤ 0 := by
    have h12 : z * conj z = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; simp
    have h13 : (A * z + B * conj z) * conj (a 0 * conj z) =
        -(‖conj (a 0) * A‖ : ℝ) + conj (a 0) * B := by
      rw [map_mul, Complex.conj_conj]
      linear_combination hz' + conj (a 0) * B * h12
    have h14 := Complex.re_le_norm (conj (a 0) * B)
    rw [hF', Complex.inner, h13, Complex.add_re, ← Complex.ofReal_neg, Complex.ofReal_re]
    rw [norm_mul] at h14 ⊢
    nlinarith [norm_nonneg (conj (a 0))]
  exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1
    (le_antisymm (h10.trans h11) (sq_nonneg _)))

variable [T2Space N] [CompactSpace N] [IsManifold (𝓡 3) ∞ N]

/-- **Adapted functions**: a function with the zeros `C` is changed in `W`. -/
theorem IsBifold.exists_adapted (h : IsBifold K V) {O C W : Set N} (hO : IsOpen O) {f : N → ℂ}
    (hf : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ f O) (hC : IsCompact C) (hCO : C ⊆ O)
    (hfC : ∀ x ∈ O, f x = 0 ↔ x ∈ C) (hs : ∀ x ∈ C, Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) f x))
    (hCV : Disjoint C V) (hW : IsOpen W) (hCW : C ⊆ W) (hKW : K ∩ W = C) :
    ∃ g : N → ℂ, ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ g O ∧ (∀ x ∉ W, g x = f x) ∧
      (∀ x ∈ O, x ∈ C ∧ g x = 0 ∨ 0 < ⟪g x, f x⟫) ∧
      (∀ x ∈ C, Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) g x)) ∧
      ∀ y : Cover (𝓡 3) N, proj y ∈ C → ∃ (D : Set (Cover (𝓡 3) N)) (r : Cover (𝓡 3) N → ℂ),
        IsOpen D ∧ y ∈ D ∧ ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ r D ∧ (∀ z ∈ D, r z ^ 2 = g (proj z)) ∧
          ∀ z ∈ D, Injective (mfderiv (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, ℂ)) (fun z => (proj z, r z)) z) := by
  have hCK {x : N} (hx : x ∈ C) : x ∈ K \ V := ⟨(hKW.superset hx).1, disjoint_left.1 hCV hx⟩
  have hloc (x : N) : ∃ (U : Set N) (u : N → ℂ), IsOpen U ∧ x ∈ U ∧
      (U ⊆ W ∩ O ∧ (∀ z ∈ U, IsAdaptedAt f u z) ∨ U ⊆ Cᶜ ∧ u = f) := by
    by_cases hx : x ∈ C
    · obtain ⟨u, hu⟩ := h.exists_isAdaptedAt (hCK hx) (hf.contMDiffAt (hO.mem_nhds (hCO hx))) (by
        filter_upwards [hW.mem_nhds (hCW hx), hO.mem_nhds (hCO hx)] with z h1 h2 h3
        exact (hfC z h2).2 (hKW.subset ⟨h3, h1⟩)) (hs x hx)
      obtain ⟨U, hU, hUo, hxU⟩ := mem_nhds_iff.1 (inter_mem hu
        (inter_mem (hW.mem_nhds (hCW hx)) (hO.mem_nhds (hCO hx))))
      exact ⟨U, u, hUo, hxU, .inl ⟨fun z hz => (hU hz).2, fun z hz => (hU hz).1⟩⟩
    · exact ⟨Cᶜ, f, hC.isClosed.isOpen_compl, hx, .inr ⟨subset_rfl, rfl⟩⟩
  choose U u hUo hxU hU using hloc
  obtain ⟨χ, hχ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡 3) isClosed_univ U hUo
    fun x _ => mem_iUnion.2 ⟨x, hxU x⟩
  let g (x : N) : ℂ := ∑ᶠ i, χ i x • u i x
  have hmem {x i : N} (hi : χ i x ≠ 0) : x ∈ U i := hχ i (subset_tsupport _ hi)
  have hconv {x : N} {t : Set ℂ} (ht : Convex ℝ t) (h : ∀ i, x ∈ U i → u i x ∈ t) : g x ∈ t :=
    χ.finsum_smul_mem_convex (mem_univ x) (fun i hi => h i (hmem hi)) ht
  have hle {x : N} (hx : x ∈ O) : ‖f x‖ ^ 2 ≤ ⟪g x, f x⟫ := by
    refine hconv (t := {v | ‖f x‖ ^ 2 ≤ ⟪v, f x⟫}) ?_ fun i hi => ?_
    · exact convex_halfSpace_ge ⟨fun _ _ => inner_add_left _ _ _,
        fun _ _ => real_inner_smul_left _ _ _⟩ _
    · rcases hU i with h1 | h1
      · exact (h1.2 x hi).sq_le
      · show ‖f x‖ ^ 2 ≤ ⟪u i x, f x⟫
        rw [h1.2, real_inner_self_eq_norm_sq]
  have hg0 {x : N} (hx : x ∈ C) : g x = 0 := by
    refine hconv (convex_singleton 0) fun i hi => ?_
    rcases hU i with h1 | h1
    · exact (h1.2 x hi).eq_zero ((hfC x (hCO hx)).2 hx)
    · exact (h1.1 hi hx).elim
  have hform (y : Cover (𝓡 3) N) (hy : proj y ∈ C) : ∃ (φ : ℝ × ℂ → Cover (𝓡 3) N) (β : ℝ × ℂ → N)
      (e : ℝ × ℂ → ℂ), φ 0 = y ∧ IsFold φ β ∧ (∀ᶠ p in 𝓝 0, ContDiffAt ℝ ∞ e p) ∧ e 0 ≠ 0 ∧
        ∀ᶠ p in 𝓝 0, g (β p) = e p * p.2 := by
    obtain ⟨φ, β, F', A, B, h1, hβ, hF, hF0, hAB, hF'⟩ := h.exists_isFold_norm_lt (hCK hy)
      (hf.contMDiffAt (hO.mem_nhds (hCO hy))) (by
        filter_upwards [hW.mem_nhds (hCW hy), hO.mem_nhds (hCO hy)] with z h1 h2 h3
        exact (hfC z h2).2 (hKW.subset ⟨h3, h1⟩)) (hs _ hy)
    have hβ0 : β 0 = proj y := by rw [← hβ.proj_zero, h1]
    obtain ⟨γ, -, hβ1, -⟩ := hβ.right.exists_inverse
    have hβc : Tendsto β (𝓝 0) (𝓝 (β 0)) := hβ1.self_of_nhds.1.continuousAt
    have h2 (i : N) : ∃ a : ℝ × ℂ → ℂ, i ∈ χ.fintsupport (β 0) →
        (∀ᶠ p in 𝓝 0, ContDiffAt ℝ ∞ a p) ∧ ∀ᶠ p in 𝓝 0, u i (β p) = a p * p.2 := by
      by_cases hi : i ∈ χ.fintsupport (β 0)
      · have h3 : β 0 ∈ U i := hχ i ((χ.mem_fintsupport_iff _ i).1 hi)
        rcases hU i with h4 | h4
        · obtain ⟨a, ha⟩ := hβ.exists_eq_mul hF.hasFDerivAt hF0 hAB hF'
            (((hUo i).eventually_mem h3).mono h4.2)
          exact ⟨a, fun _ => ha⟩
        · exact (h4.1 h3 (hβ0 ▸ hy)).elim
      · exact ⟨0, fun h => (hi h).elim⟩
    choose a ha using h2
    let e (p : ℝ × ℂ) : ℂ := ∑ i ∈ χ.fintsupport (β 0), χ i (β p) • a i p
    have he : ∀ᶠ p in 𝓝 0, ContDiffAt ℝ ∞ e p := by
      filter_upwards [(eventually_all_finset _).2 fun i hi => (ha i hi).1, hβ1] with p h2 h3
      exact ContDiffAt.sum fun i hi =>
        ((χ i).contMDiff.contMDiffAt.comp p h3.1).contDiffAt.smul (h2 i hi)
    have hg : ∀ᶠ p in 𝓝 0, g (β p) = e p * p.2 := by
      filter_upwards [(eventually_all_finset _).2 fun i hi => (ha i hi).2,
        hβc.eventually (χ.eventually_finsupport_subset (β 0))] with p h2 h3
      show ∑ᶠ i, χ i (β p) • u i (β p) = _
      rw [← χ.sum_finsupport_smul_eq_finsum, Finset.sum_mul]
      refine (Finset.sum_subset h3 fun i _ hi => ?_).trans (Finset.sum_congr rfl fun i hi => ?_)
      · rw [χ.mem_finsupport, notMem_support] at hi
        rw [hi, zero_smul]
      · rw [h2 i hi, smul_mul_assoc]
    refine ⟨φ, β, e, h1, hβ, he, fun he0 => one_ne_zero (α := ℂ) ?_, hg⟩
    have h2 := hasFDerivAt_mul_snd (he.self_of_nhds.differentiableAt (by simp)) hg
    have h3 := sq_le_inner_of_hasFDerivAt hF.hasFDerivAt h2 hF0.self_of_nhds
      (by simpa using hg.self_of_nhds) (by
        filter_upwards [hβc.eventually (hO.mem_nhds (hCO (hβ0 ▸ hy)))] with p hp using hle hp)
      (0, 1)
    refine eq_zero_of_mul_add_mul_conj_eq_zero hAB ((hF' 1).symm.trans (norm_eq_zero.1 ?_))
    refine (pow_eq_zero_iff two_ne_zero).1 (le_antisymm (h3.trans_eq ?_) (sq_nonneg _))
    simp [he0]
  have hsm {x : N} (hx : x ∈ O) : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ g x := by
    refine χ.contMDiffAt_finsum fun i hi => ?_
    rcases hU i with h1 | h1
    · exact (h1.2 x (hχ i hi)).contMDiffAt
    · rw [h1.2]
      exact hf.contMDiffAt (hO.mem_nhds hx)
  refine ⟨g, fun x hx => (hsm hx).contMDiffWithinAt, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_,
    fun y hy => ?_⟩
  · refine hconv (convex_singleton (f x)) fun i hi => ?_
    rcases hU i with h1 | h1
    · exact (hx (h1.1 hi).1).elim
    · rw [h1.2]
      rfl
  · by_cases hxC : x ∈ C
    · exact .inl ⟨hxC, hg0 hxC⟩
    · have h1 := norm_pos_iff.2 ((hfC x hx).not.2 hxC)
      exact .inr ((by positivity : 0 < ‖f x‖ ^ 2).trans_le (hle hx))
  · obtain ⟨φ, β, e, h1, hβ, he, he0, hg⟩ := hform (lift x) (by rwa [proj_lift])
    have hβ0 : β 0 = x := by rw [← hβ.proj_zero, h1, proj_lift]
    have h2 := hasFDerivAt_mul_snd (he.self_of_nhds.differentiableAt (by simp)) hg
    have h3 := mfderiv_comp 0 (g := g) (by
      rw [hβ0]
      exact (hsm (hCO hx)).mdifferentiableAt (by simp))
      (hβ.right.contMDiffAt.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv, show fderiv ℝ (g ∘ β) 0 = _ from h2.fderiv, hβ0] at h3
    intro (c : ℂ)
    refine ⟨mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) β 0 (0, c / e 0),
      (DFunLike.congr_fun h3 (0, c / e 0)).symm.trans ?_⟩
    show e 0 • (c / e 0) = c
    rw [smul_eq_mul, mul_div_cancel₀ _ he0]
  · obtain ⟨φ, β, e, rfl, hβ, he, he0, hg⟩ := hform y hy
    exact hβ.exists_root he he0 hg

end FurtherProofs.WebHomology
