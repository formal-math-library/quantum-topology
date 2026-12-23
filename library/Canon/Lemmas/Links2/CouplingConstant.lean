/-
The coupling constant does not depend on the basis.
-/
import Canon.Published2.CouplingConstant
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Independence of the coupling constant

On the standard form `L²(A, τ)` the vector of the unit gives a trace on the operators that commute
with `A`: such an operator and its adjoint take it to vectors of the same length.  So two
bases of a Hilbert module give the same sum.

## Main results

* `Published2.TracialState.norm_adjoint_toL2_one`: the trace on the commutant.
* `Published2.TracialState.IsModuleBasis.couplingConstant_eq`: every basis, with any
  index set, computes the coupling constant.
-/

open scoped ENNReal InnerProductSpace
open ContinuousLinearMap (adjoint)

namespace Published2.TracialState

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] (τ : TracialState A)
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)}

/-- The length of the vector of an element. -/
theorem norm_toL2_sq (a : A) : ‖τ.toL2 a‖ ^ 2 = (τ (star a * a)).re := by
  rw [← AdmissibleFunctional.inner_toL2]
  exact (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm

/-- The vector of the unit has length one. -/
theorem norm_toL2_one : ‖τ.toL2 1‖ = 1 := by
  have h := τ.norm_toL2_sq 1
  rw [star_one, mul_one, τ.map_one, Complex.one_re] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

/-- The involution preserves the length of the vectors of the elements. -/
private theorem norm_toL2_star (a : A) : ‖τ.toL2 (star a)‖ = ‖τ.toL2 a‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [norm_toL2_sq, norm_toL2_sq, star_star, τ.map_mul_comm]

omit [StarModule ℂ A] in
/-- The adjoint of a map of modules is a map of modules. -/
theorem adjoint_map_of_map {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} {σ : A →⋆ₐ[ℂ] (K →L[ℂ] K)} {T : H →L[ℂ] K}
    (hT : ∀ a ξ, T (π a ξ) = σ a (T ξ)) (a : A) (η : K) :
    adjoint T (σ a η) = π a (adjoint T η) := by
  refine ext_inner_left ℂ fun ξ => ?_
  have h1 : ∀ (x : K) (y : K), ⟪x, σ a y⟫_ℂ = ⟪σ (star a) x, y⟫_ℂ := fun x y => by
    rw [map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  have h2 : ∀ (x : H) (y : H), ⟪x, π a y⟫_ℂ = ⟪π (star a) x, y⟫_ℂ := fun x y => by
    rw [map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  rw [ContinuousLinearMap.adjoint_inner_right, h1, ← hT, h2,
    ContinuousLinearMap.adjoint_inner_right]

private theorem norm_adjoint_toL2_one_le {T : τ.L2 →L[ℂ] τ.L2}
    (hT : ∀ a ξ, T (τ.leftMul a ξ) = τ.leftMul a (T ξ)) :
    ‖adjoint T (τ.toL2 1)‖ ≤ ‖T (τ.toL2 1)‖ := by
  have key : ∀ w : τ.L2, ‖⟪adjoint T (τ.toL2 1), w⟫_ℂ‖ ≤ ‖T (τ.toL2 1)‖ * ‖w‖ := fun w => by
    refine τ.denseRange_toL2.induction_on w (isClosed_le (by fun_prop) (by fun_prop)) fun a => ?_
    have h : τ.toL2 a = τ.leftMul a (τ.toL2 1) := by simp
    have h' : ⟪τ.toL2 1, τ.leftMul a (T (τ.toL2 1))⟫_ℂ = ⟪τ.toL2 (star a), T (τ.toL2 1)⟫_ℂ := by
      have h2 : τ.toL2 (star a) = adjoint (τ.leftMul a) (τ.toL2 1) := by
        rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star]; simp
      rw [h2, ContinuousLinearMap.adjoint_inner_left]
    rw [ContinuousLinearMap.adjoint_inner_left, h, hT, h', ← h, mul_comm, ← τ.norm_toL2_star a]
    exact norm_inner_le_norm _ _
  have h := key (adjoint T (τ.toL2 1))
  rw [inner_self_eq_norm_sq_to_K] at h
  have h' : ‖adjoint T (τ.toL2 1)‖ * ‖adjoint T (τ.toL2 1)‖ ≤
      ‖T (τ.toL2 1)‖ * ‖adjoint T (τ.toL2 1)‖ := by
    simpa [sq] using h
  rcases (norm_nonneg (adjoint T (τ.toL2 1))).eq_or_lt with h0 | h0
  · rw [← h0]; exact norm_nonneg _
  · exact le_of_mul_le_mul_right h' h0

/-- **The trace on the commutant of the standard form.**  An operator on `L²(A, τ)` that commutes
with the left action and its adjoint take the vector of the unit to vectors of the same length. -/
theorem norm_adjoint_toL2_one {T : τ.L2 →L[ℂ] τ.L2}
    (hT : ∀ a ξ, T (τ.leftMul a ξ) = τ.leftMul a (T ξ)) :
    ‖adjoint T (τ.toL2 1)‖ = ‖T (τ.toL2 1)‖ := by
  refine le_antisymm (τ.norm_adjoint_toL2_one_le hT) ?_
  have h := τ.norm_adjoint_toL2_one_le (T := adjoint T) (adjoint_map_of_map hT)
  rwa [ContinuousLinearMap.adjoint_adjoint] at h

private theorem enorm_sq_eq {E : Type*} [NormedAddCommGroup E] (v : E) :
    ‖v‖ₑ ^ 2 = ENNReal.ofReal (‖v‖ ^ 2) := by
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

namespace IsModuleBasis

variable {τ} {ι κ : Type*} {L : ι → τ.L2 →L[ℂ] H} {K : κ → τ.L2 →L[ℂ] H}

/-- Parseval's equation for a basis of a Hilbert module. -/
theorem hasSum_norm_sq (hL : τ.IsModuleBasis π L) (ξ : H) :
    HasSum (fun i => ‖adjoint (L i) ξ‖ ^ 2) (‖ξ‖ ^ 2) := by
  have h : HasSum (fun i => (⟪ξ, L i (adjoint (L i) ξ)⟫_ℂ).re) (⟪ξ, ξ⟫_ℂ).re :=
    ((hL.hasSum ξ).mapL (innerSL ℂ ξ)).mapL Complex.reCLM
  have hi : ∀ i, (⟪ξ, L i (adjoint (L i) ξ)⟫_ℂ).re = ‖adjoint (L i) ξ‖ ^ 2 := fun i => by
    rw [← ContinuousLinearMap.adjoint_inner_left]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  simp only [hi] at h
  rwa [show (⟪ξ, ξ⟫_ℂ).re = ‖ξ‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) ξ] at h

/-- Parseval's equation in the extended numbers. -/
theorem tsum_enorm_sq (hL : τ.IsModuleBasis π L) (ξ : H) :
    ∑' i, ‖adjoint (L i) ξ‖ₑ ^ 2 = ‖ξ‖ₑ ^ 2 := by
  have h := hL.hasSum_norm_sq ξ
  simp only [enorm_sq_eq]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => sq_nonneg _) h.summable, h.tsum_eq]

/-- Two bases of a Hilbert module give the same sum. -/
theorem tsum_eq (hL : τ.IsModuleBasis π L) (hK : τ.IsModuleBasis π K) :
    ∑' i, ‖L i (τ.toL2 1)‖ₑ ^ 2 = ∑' k, ‖K k (τ.toL2 1)‖ₑ ^ 2 := by
  have h : ∀ i k, ‖adjoint (K k) (L i (τ.toL2 1))‖ₑ = ‖adjoint (L i) (K k (τ.toL2 1))‖ₑ := by
    intro i k
    have hT : ∀ a ξ, (adjoint (K k) ∘L L i) (τ.leftMul a ξ) =
        τ.leftMul a ((adjoint (K k) ∘L L i) ξ) := fun a ξ => by
      simp only [ContinuousLinearMap.comp_apply, hL.intertwines]
      exact adjoint_map_of_map (hK.intertwines k) a _
    have h := τ.norm_adjoint_toL2_one hT
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint] at h
    rw [← ofReal_norm, ← ofReal_norm]
    exact congrArg _ h.symm
  calc ∑' i, ‖L i (τ.toL2 1)‖ₑ ^ 2
      = ∑' i, ∑' k, ‖adjoint (K k) (L i (τ.toL2 1))‖ₑ ^ 2 := by simp_rw [hK.tsum_enorm_sq]
    _ = ∑' k, ∑' i, ‖adjoint (L i) (K k (τ.toL2 1))‖ₑ ^ 2 := by
        rw [ENNReal.tsum_comm]; simp_rw [h]
    _ = ∑' k, ‖K k (τ.toL2 1)‖ₑ ^ 2 := by simp_rw [hL.tsum_enorm_sq]

/-- A member of a basis that vanishes at the unit is zero. -/
theorem eq_zero (hL : τ.IsModuleBasis π L) {i : ι} (hi : L i (τ.toL2 1) = 0) : L i = 0 :=
  τ.ext_toL2 fun a => by
    have h : τ.toL2 a = τ.leftMul a (τ.toL2 1) := by simp
    rw [h, hL.intertwines, hi, map_zero, zero_apply]

/-- Zero operators can be added to a basis or left out. -/
theorem comp_iff {e : κ → ι} (he : Function.Injective e) (h0 : ∀ i ∉ Set.range e, L i = 0) :
    τ.IsModuleBasis π (L ∘ e) ↔ τ.IsModuleBasis π L := by
  have h : ∀ ξ : H, HasSum (fun k => (L ∘ e) k (adjoint ((L ∘ e) k) ξ)) ξ ↔
      HasSum (fun i => L i (adjoint (L i) ξ)) ξ := fun ξ =>
    he.hasSum_iff (f := fun i => L i (adjoint (L i) ξ)) fun i hi => by simp [h0 i hi]
  refine ⟨fun hL => ⟨fun i a ξ => ?_, fun ξ => (h ξ).1 (hL.hasSum ξ)⟩,
    fun hL => ⟨fun k => hL.intertwines (e k), fun ξ => (h ξ).2 (hL.hasSum ξ)⟩⟩
  by_cases hi : i ∈ Set.range e
  · obtain ⟨k, rfl⟩ := hi
    exact hL.intertwines k a ξ
  · simp [h0 i hi]

/-- **The coupling constant does not depend on the basis.**  Every basis, with any index
set, computes it. -/
theorem couplingConstant_eq (hL : τ.IsModuleBasis π L) :
    τ.couplingConstant π = ∑' i, ‖L i (τ.toL2 1)‖ₑ ^ 2 := by
  refine le_antisymm ?_ (le_iInf₂ fun K hK => (hL.tsum_eq hK).le)
  by_cases ht : ∑' i, ‖L i (τ.toL2 1)‖ₑ ^ 2 = ∞
  · exact ht ▸ le_top
  -- only countably many members of the basis are not zero
  have hS := Summable.countable_support_ennreal ht
  have := hS.to_subtype
  obtain ⟨f, hf⟩ := exists_injective_nat (Function.support fun i => ‖L i (τ.toL2 1)‖ₑ ^ 2)
  have h1 : τ.IsModuleBasis π (L ∘ Subtype.val) := (comp_iff (Subtype.val_injective
    (p := (· ∈ Function.support fun i => ‖L i (τ.toL2 1)‖ₑ ^ 2)) ) fun i hi =>
      hL.eq_zero (by simpa using hi)).2 hL
  let K : ℕ → τ.L2 →L[ℂ] H := Function.extend f (L ∘ Subtype.val) 0
  have hK : ∀ n ∉ Set.range f, K n = 0 := fun n hn => by
    rw [show K n = (0 : ℕ → τ.L2 →L[ℂ] H) n from Function.extend_apply' _ _ _ hn, Pi.zero_apply]
  have h2 : τ.IsModuleBasis π K := by
    refine (comp_iff hf hK).1 ?_
    rwa [show K ∘ f = L ∘ Subtype.val from funext fun i => hf.extend_apply _ _ _]
  exact (iInf₂_le K h2).trans (h2.tsum_eq hL).le

end IsModuleBasis

/-! ### Isometries to a sum of copies of the standard form -/

section Isometry

variable {τ} {ι : Type*}

/-- The components of an isometry of modules from `H` to a sum of copies of `L²(A, τ)` are the
adjoints of a basis. -/
theorem isModuleBasis_of_isometry {u : H →ₗᵢ[ℂ] lp (fun _ : ι => τ.L2) 2}
    (hu : ∀ a ξ i, u (π a ξ) i = τ.leftMul a (u ξ i)) :
    τ.IsModuleBasis π fun i =>
      adjoint (lp.evalCLM ℂ (fun _ : ι => τ.L2) 2 i ∘L u.toContinuousLinearMap) := by
  classical
  refine ⟨fun i => adjoint_map_of_map fun a ξ => hu a ξ i, fun ξ => ?_⟩
  have h := (lp.hasSum_single (p := 2) ENNReal.ofNat_ne_top (u ξ)).mapL
    (adjoint u.toContinuousLinearMap)
  have h0 : adjoint u.toContinuousLinearMap (u ξ) = ξ := by
    refine ext_inner_left ℂ fun η => ?_
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact u.inner_map_map η ξ
  rw [h0] at h
  convert h using 2 with i
  refine ext_inner_left ℂ fun η => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_adjoint,
    ContinuousLinearMap.adjoint_inner_right, lp.inner_single_right]
  rfl

omit [CompleteSpace H] in
/-- Bounded operators with Parseval's equation are the components of an isometry. -/
theorem exists_isometry_of_tsum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {S : ι → H →L[ℂ] E} (hS : ∀ ξ, ∑' i, ‖S i ξ‖ₑ ^ 2 = ‖ξ‖ₑ ^ 2) :
    ∃ u : H →ₗᵢ[ℂ] lp (fun _ : ι => E) 2, ∀ ξ i, u ξ i = S i ξ := by
  have h2 : (2 : ℝ≥0∞).toReal = (2 : ℕ) := by simp
  have hs : ∀ ξ : H, HasSum (fun i => ‖S i ξ‖ ^ 2) (‖ξ‖ ^ 2) := fun ξ => by
    have h := hS ξ
    simp only [enorm_sq_eq] at h
    have h1 := ENNReal.summable_toReal (h ▸ ENNReal.ofReal_ne_top)
    have h3 := congrArg ENNReal.toReal h
    rw [ENNReal.tsum_toReal_eq fun i => ENNReal.ofReal_ne_top] at h3
    simp only [ENNReal.toReal_ofReal (sq_nonneg _)] at h1 h3
    exact h3 ▸ h1.hasSum
  have hmem : ∀ ξ : H, Memℓp (fun i => S i ξ) (2 : ℝ≥0∞) := fun ξ => memℓp_gen <| by
    simpa only [h2, Real.rpow_natCast] using (hs ξ).summable
  let f : H →ₗ[ℂ] lp (fun _ : ι => E) 2 :=
    { toFun := fun ξ => ⟨fun i => S i ξ, hmem ξ⟩
      map_add' := fun ξ η => by ext i : 2; exact map_add _ _ _
      map_smul' := fun c ξ => by ext i : 2; exact map_smul _ _ _ }
  refine ⟨⟨f, fun ξ => ?_⟩, fun ξ i => rfl⟩
  have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (f ξ)
  simp only [h2, Real.rpow_natCast] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (h.trans (hs ξ).tsum_eq)

/-- Maps of modules from `L²(A, τ)` to `H` are a basis exactly when Parseval's equation
holds. -/
theorem isModuleBasis_iff_tsum {L : ι → τ.L2 →L[ℂ] H} :
    τ.IsModuleBasis π L ↔ (∀ i a ξ, L i (τ.leftMul a ξ) = π a (L i ξ)) ∧
      ∀ ξ, ∑' i, ‖adjoint (L i) ξ‖ₑ ^ 2 = ‖ξ‖ₑ ^ 2 := by
  refine ⟨fun hL => ⟨hL.intertwines, hL.tsum_enorm_sq⟩, fun ⟨hL, h⟩ => ?_⟩
  obtain ⟨u, hu⟩ := exists_isometry_of_tsum h
  have h1 := isModuleBasis_of_isometry (π := π) (u := u) fun a ξ i => by
    rw [hu, hu, adjoint_map_of_map (hL i)]
  convert h1 with i
  rw [← ContinuousLinearMap.adjoint_adjoint (L i)]
  exact congrArg _ (ContinuousLinearMap.ext fun ξ => (hu ξ i).symm)

end Isometry

end Published2.TracialState
