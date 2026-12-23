import Canon.Algebra.Lie.YangBaxter.Spectral
import Canon.Lemmas.Lie.ClassicalRMatrix.TensorOperator
import Canon.Lemmas.Lie.LegPair
import Canon.Lemmas.Lie.TrigonometricRMatrix.Series.Equation
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-!
# The tensor of the kernel of a family of operators

The operator of the second leg of a tensor valued function turns the spectral Yang–Baxter equation
into an equation of operators. Thus a function with the kernel of a family with the loop equations
as its operator is a nondegenerate trigonometric solution, with poles at the zeros of `exp u - 1`.

## Main results

* `LieAlgebra.sum_commutators_eq_tripleLegs`: the three commutators in the legs.
* `LieAlgebra.BelavinDrinfeld.yangBaxterTriple_eq_zero_iff`: the equation of operators.
* `LieAlgebra.BelavinDrinfeld.IsLoopCayley.isTrigonometric_solution`: the solution.
-/

noncomputable section

open TensorProduct Module UniversalEnvelopingAlgebra

attribute [local instance] LieRing.ofAssociativeRing

namespace LieAlgebra

section Legs

variable {K g : Type*} [CommRing K] [LieRing g] [LieAlgebra K g]

/-- The image of a triple tensor in the third tensor power of the enveloping algebra. -/
def tripleLegs : g ⊗[K] (g ⊗[K] g) →ₗ[K] ⨂[K] (_ : Fin 3), UniversalEnvelopingAlgebra K g :=
  TensorProduct.lift ((LinearMap.mul K _).compl₁₂ (legι K g 3 0) (legPair K g 3 1 2))

/-- The three commutators of three tensors are the image of their triple expression. -/
theorem sum_commutators_eq_tripleLegs (a b d : g ⊗[K] g) :
    legPair K g 3 0 1 a * legPair K g 3 0 2 b - legPair K g 3 0 2 b * legPair K g 3 0 1 a +
      (legPair K g 3 0 1 a * legPair K g 3 1 2 d - legPair K g 3 1 2 d * legPair K g 3 0 1 a) +
      (legPair K g 3 0 2 b * legPair K g 3 1 2 d - legPair K g 3 1 2 d * legPair K g 3 0 2 b) =
      tripleLegs (yangBaxterTriple K a b d) := by
  let L : Fin 3 → g →ₗ[K] ⨂[K] (_ : Fin 3), UniversalEnvelopingAlgebra K g := legι K g 3
  have hc : ∀ {i j : Fin 3}, i ≠ j → ∀ x y, Commute (L i x) (L j y) :=
    fun h ↦ legι_commute K g 3 h
  -- one commutator for each pair of tensors
  have key : ∀ s t : g ⊗[K] g,
      legPair K g 3 0 1 s * legPair K g 3 0 2 t - legPair K g 3 0 2 t * legPair K g 3 0 1 s =
          tripleLegs (legBracketOne K s t) ∧
        legPair K g 3 0 1 s * legPair K g 3 1 2 t - legPair K g 3 1 2 t * legPair K g 3 0 1 s =
          tripleLegs (legBracketTwo K s t) ∧
        legPair K g 3 0 2 s * legPair K g 3 1 2 t - legPair K g 3 1 2 t * legPair K g 3 0 2 s =
          tripleLegs (legBracketThree K s t) := by
    intro s t
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv =>
      simp only [map_add, LinearMap.add_apply, add_mul, mul_add]
      rw [← hu.1, ← hu.2.1, ← hu.2.2, ← hv.1, ← hv.2.1, ← hv.2.2]
      refine ⟨?_, ?_, ?_⟩ <;> abel
    | tmul p q =>
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv =>
        simp only [map_add, add_mul, mul_add]
        rw [← hu.1, ← hu.2.1, ← hu.2.2, ← hv.1, ← hv.2.1, ← hv.2.2]
        refine ⟨?_, ?_, ?_⟩ <;> abel
      | tmul u v =>
        simp only [legBracketOne_tmul, legBracketTwo_tmul, legBracketThree_tmul, tripleLegs,
          TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.mul_apply', legPair_tmul,
          legι_lie]
        refine ⟨?_, ?_, ?_⟩
        · change L 0 p * L 1 q * (L 0 u * L 2 v) - L 0 u * L 2 v * (L 0 p * L 1 q) =
            (L 0 p * L 0 u - L 0 u * L 0 p) * (L 1 q * L 2 v)
          rw [(hc (by decide) q u).mul_mul_mul_comm (L 0 p) (L 2 v),
            (hc (by decide) v p).mul_mul_mul_comm (L 0 u) (L 1 q),
            (hc (show (2 : Fin 3) ≠ 1 by decide) v q).eq, sub_mul]
        · change L 0 p * L 1 q * (L 1 u * L 2 v) - L 1 u * L 2 v * (L 0 p * L 1 q) =
            L 0 p * ((L 1 q * L 1 u - L 1 u * L 1 q) * L 2 v)
          rw [(hc (by decide) v p).mul_mul_mul_comm (L 1 u) (L 1 q),
            (hc (show (1 : Fin 3) ≠ 0 by decide) u p).eq,
            (hc (show (2 : Fin 3) ≠ 1 by decide) v q).eq, sub_mul, mul_sub]
          simp only [mul_assoc]
        · change L 0 p * L 2 q * (L 1 u * L 2 v) - L 1 u * L 2 v * (L 0 p * L 2 q) =
            L 0 p * (L 1 u * (L 2 q * L 2 v - L 2 v * L 2 q))
          rw [(hc (by decide) q u).mul_mul_mul_comm (L 0 p) (L 2 v),
            (hc (by decide) v p).mul_mul_mul_comm (L 1 u) (L 2 q),
            (hc (show (1 : Fin 3) ≠ 0 by decide) u p).eq, mul_sub, mul_sub]
          simp only [mul_assoc]
  rw [yangBaxterTriple, map_add, map_add, (key a b).1, (key a d).2.1, (key b d).2.2]

end Legs

namespace BelavinDrinfeld

section Operator

variable {K g : Type*} [Field K] [LieRing g] [LieAlgebra K g] [FiniteDimensional K g]
  {B : LinearMap.BilinForm K g}

/-- The triple expression of three tensors vanishes when the equation of their operators holds. -/
theorem yangBaxterTriple_eq_zero_iff (hB : B.Nondegenerate) (hs : B.IsSymm)
    (hinv : B.lieInvariant g) (a b d : g ⊗[K] g) :
    yangBaxterTriple K a b d = 0 ↔ ∀ y z,
      ⁅B.tensorOperator (TensorProduct.comm K g g a) y,
          B.tensorOperator (TensorProduct.comm K g g b) z⁆ +
        B.tensorOperator (TensorProduct.comm K g g a)
          ⁅B.tensorOperator (TensorProduct.comm K g g d) z, y⁆ +
        B.tensorOperator (TensorProduct.comm K g g b) ⁅B.tensorOperator d y, z⁆ = 0 := by
  have hassoc : ∀ u v w : g, B ⁅u, v⁆ w = B u ⁅v, w⁆ := fun u v w ↦ by
    rw [← lie_skew, map_neg, LinearMap.neg_apply, hinv, neg_neg]
  have htr : ∀ t u w, B (B.tensorOperator (TensorProduct.comm K g g t) u) w =
      B u (B.tensorOperator t w) := fun t ↦ LinearMap.BilinForm.apply_tensorOperator_comm hs t
  have key : ∀ x y z, pairTriple B x y z (yangBaxterTriple K a b d) =
      B (⁅B.tensorOperator (TensorProduct.comm K g g a) y,
          B.tensorOperator (TensorProduct.comm K g g b) z⁆ +
        B.tensorOperator (TensorProduct.comm K g g a)
          ⁅B.tensorOperator (TensorProduct.comm K g g d) z, y⁆ +
        B.tensorOperator (TensorProduct.comm K g g b) ⁅B.tensorOperator d y, z⁆) x := by
    intro x y z
    rw [yangBaxterTriple, map_add, map_add, pairTriple_legBracketOne hs,
      pairTriple_legBracketTwo hs, pairTriple_legBracketThree, map_add, map_add,
      LinearMap.add_apply, LinearMap.add_apply, hassoc (B.tensorOperator a x),
      hassoc (B.tensorOperator b x), htr, htr, hs.eq _ (B.tensorOperator a x),
      hs.eq _ (B.tensorOperator b x)]
  refine ⟨fun h y z ↦ hB.1 _ fun x ↦ ?_, fun h ↦ eq_zero_of_pairTriple hB fun x y z ↦ ?_⟩
  · rw [← key, h, map_zero]
  · rw [key, h, map_zero, LinearMap.zero_apply]

end Operator

section Solution

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
  {B : LinearMap.BilinForm ℂ g} {N : ℕ} {V : ℤ → Submodule ℂ g} {F : ℤ → Module.End ℂ g}

open Complex Filter Topology Set

attribute [local instance] basisNormedAddCommGroup basisNormedSpace

/-- The coordinates of the kernel are analytic off the zeros of `exp u - 1`, and meromorphic. -/
theorem analyticAt_loopKernel {D : ℕ}
    (hD : ∀ (n : ℤ) (x : g), x ∈ V n → ((D : ℤ) < n → F n x = x) ∧ (n < -(D : ℤ) → F n x = 0))
    (Λ : Module.End ℂ g →ₗ[ℂ] ℂ) (u : ℂ) :
    MeromorphicAt (fun v ↦ Λ (loopKernel N V F v)) u ∧
      (exp u ≠ 1 → AnalyticAt ℂ (fun v ↦ Λ (loopKernel N V F v)) u) := by
  have hrw : (fun v ↦ Λ (loopKernel N V F v)) = fun v ↦
      (exp v - 1)⁻¹ * ∑ j ∈ Finset.range N, loopExp N j v * Λ (gradingProj N V j) -
        ∑ n ∈ Finset.Icc (-(D : ℤ)) D, loopExp N n v * Λ (loopCorrection N V F n) := by
    funext v
    simp only [loopKernel, loopPrincipal, loopTail_eq_sum hD, map_sub, map_smul, map_sum,
      smul_eq_mul]
  have hexp : ∀ n : ℤ, AnalyticAt ℂ (loopExp N n) u := fun n ↦
    (differentiable_loopExp n).analyticAt u
  have hsum : AnalyticAt ℂ (fun v ↦ ∑ j ∈ Finset.range N,
      loopExp N j v * Λ (gradingProj N V j)) u :=
    Finset.analyticAt_fun_sum _ fun j _ ↦ (hexp j).fun_mul analyticAt_const
  have htail : AnalyticAt ℂ (fun v ↦ ∑ n ∈ Finset.Icc (-(D : ℤ)) D,
      loopExp N n v * Λ (loopCorrection N V F n)) u :=
    Finset.analyticAt_fun_sum _ fun j _ ↦ (hexp j).fun_mul analyticAt_const
  have hden : AnalyticAt ℂ (fun v ↦ exp v - 1) u :=
    (differentiable_exp.sub_const 1).analyticAt u
  rw [hrw]
  exact ⟨(hden.meromorphicAt.fun_inv.fun_mul hsum.meromorphicAt).fun_sub htail.meromorphicAt,
    fun hu ↦ ((hden.fun_inv (sub_ne_zero.mpr hu)).fun_mul hsum).fun_sub htail⟩

/-- A tensor valued function with the kernel of a family with the loop equations as the operator
of its second leg is a nondegenerate trigonometric solution. -/
theorem IsLoopCayley.isTrigonometric_solution [Nontrivial g] (hF : IsLoopCayley B N V F)
    (hB : B.Nondegenerate) (hs : B.IsSymm) (hinv : B.lieInvariant g) {r : ℂ → g ⊗[ℂ] g}
    (hr : ∀ u, B.tensorOperator (TensorProduct.comm ℂ g g (r u)) = loopKernel N V F u) :
    IsDifferenceYangBaxterSolution r univ ∧ IsNondegenerateOn r univ ∧ IsTrigonometric r := by
  obtain ⟨D, hD⟩ := hF.eventually
  have hbij : Function.Bijective B := (LinearMap.BilinForm.toDual B hB).bijective
  let e : g ⊗[ℂ] g ≃ₗ[ℂ] Module.End ℂ g := TensorProduct.comm ℂ g g ≪≫ₗ
    LinearEquiv.ofBijective B.tensorOperator (LinearMap.BilinForm.tensorOperator_bijective hbij)
  have he : ∀ u, r u = e.symm (loopKernel N V F u) := fun u ↦
    e.eq_symm_apply.2 (hr u)
  have hcoord : ∀ φ : Dual ℂ (g ⊗[ℂ] g), (fun u ↦ φ (r u)) =
      fun u ↦ (φ ∘ₗ e.symm.toLinearMap) (loopKernel N V F u) := fun φ ↦ by
    funext u
    rw [he]
    rfl
  have hmero : IsMeromorphicMapOn r univ := fun φ u _ ↦ by
    rw [hcoord]
    exact (analyticAt_loopKernel hD _ u).1
  have hreg : ∀ {u : ℂ}, exp u ≠ 1 → IsRegularAt r u := fun hu φ ↦ by
    rw [hcoord]
    exact (analyticAt_loopKernel hD _ _).2 hu
  -- the zeros of `exp u - 1` are poles
  have hpole : ∀ p : ℂ, exp p = 1 → p ∈ poleSet r := by
    intro p hp
    have hS : loopPrincipal N V p ≠ 0 := by
      intro h0
      obtain ⟨x, hx⟩ := exists_ne (0 : g)
      refine hx (DFunLike.congr_fun (?_ : (1 : Module.End ℂ g) = 0) x)
      refine hF.grading.hom_ext fun m w hw ↦ ?_
      have hN : (0 : ℤ) < N := by exact_mod_cast Nat.pos_of_ne_zero hF.grading.ne_zero
      have h1 := DFunLike.congr_fun h0 w
      have hge := Int.emod_nonneg m hN.ne'
      have hlt := Int.emod_lt_of_pos m hN
      rw [loopPrincipal, LinearMap.sum_apply, Finset.sum_eq_single_of_mem (m % N).toNat
        (Finset.mem_range.mpr (by omega)), LinearMap.smul_apply,
        hF.grading.gradingProj_apply hB hw, if_pos, LinearMap.zero_apply, smul_eq_zero] at h1
      · exact h1.resolve_left (exp_ne_zero _)
      · rw [Int.toNat_of_nonneg hge]
        exact Int.dvd_self_sub_emod
      · intro j hj hne
        rw [LinearMap.smul_apply, hF.grading.gradingProj_apply hB hw, if_neg, smul_zero]
        intro hd
        rw [Finset.mem_range] at hj
        refine hne ?_
        have : m % N = (j : ℤ) % N := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
          (Int.emod_eq_zero_of_dvd hd)
        rw [this, Int.emod_eq_of_lt (by omega) (by omega)]
        simp
    obtain ⟨ξ, hξ⟩ : ∃ ξ : Dual ℂ (Module.End ℂ g), ξ (loopPrincipal N V p) ≠ 0 := by
      by_contra h
      simp only [not_exists, not_not] at h
      exact hS ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 h)
    refine ⟨ξ ∘ₗ e.toLinearMap, lt_of_not_ge fun ho ↦ ?_⟩
    have hφ : (fun u ↦ (ξ ∘ₗ e.toLinearMap) (r u)) = fun u ↦ ξ (loopKernel N V F u) := by
      funext u
      rw [he]
      simp
    rw [hφ] at ho
    obtain ⟨c, hc⟩ :=
      tendsto_nhds_of_meromorphicOrderAt_nonneg (analyticAt_loopKernel hD ξ p).1 ho
    have hexp : Tendsto (fun u ↦ exp u - 1) (𝓝[≠] p) (𝓝 0) := by
      rw [← sub_self (1 : ℂ)]
      nth_rw 2 [← hp]
      exact (continuous_exp.sub continuous_const).continuousAt.mono_left nhdsWithin_le_nhds
    have hzero : Tendsto (fun u ↦ (exp u - 1) * ξ (loopKernel N V F u)) (𝓝[≠] p) (𝓝 0) := by
      simpa using hexp.mul hc
    have hd : Differentiable ℂ fun u ↦ ξ (loopNumerator N V F u) := by
      simp only [loopNumerator, loopPrincipal, loopTail_eq_sum hD, map_sub, map_smul, map_sum,
        smul_eq_mul]
      exact (Differentiable.fun_sum fun (j : ℕ) _ ↦ (differentiable_loopExp _).mul_const _).fun_sub
        ((differentiable_exp.sub_const 1).fun_mul
          (Differentiable.fun_sum fun n _ ↦ (differentiable_loopExp n).mul_const _))
    have hne : ∀ᶠ u in 𝓝[≠] p, exp u ≠ 1 := by
      have h := (hasDerivAt_exp p).eventually_ne (exp_ne_zero p) (c := 1)
      exact h
    have hnum : Tendsto (fun u ↦ ξ (loopNumerator N V F u)) (𝓝[≠] p) (𝓝 0) :=
      hzero.congr' (hne.mono fun u hu ↦ by
        simp only [loopNumerator_eq_smul hu, map_smul, smul_eq_mul])
    have h0 := tendsto_nhds_unique hnum
      ((hd p).continuousAt.mono_left nhdsWithin_le_nhds)
    simp [loopNumerator, hp] at h0
    exact hξ h0.symm
  have hset : poleSet r = AddSubgroup.zmultiples (2 * (Real.pi : ℂ) * I) := by
    ext u
    rw [SetLike.mem_coe, AddSubgroup.mem_zmultiples_iff]
    constructor
    · rintro ⟨φ, hφ⟩
      by_contra h
      refine not_lt.2 (hreg (fun hu ↦ h ?_) φ).meromorphicOrderAt_nonneg hφ
      obtain ⟨k, hk⟩ := exp_eq_one_iff.1 hu
      exact ⟨k, by rw [hk, zsmul_eq_mul]⟩
    · rintro ⟨k, rfl⟩
      exact hpole _ (by rw [zsmul_eq_mul]; exact exp_int_mul_two_pi_mul_I k)
  have hnot : ∀ {u : ℂ}, IsRegularAt r u → exp u ≠ 1 := fun hu h1 ↦ by
    obtain ⟨φ, hφ⟩ := hpole _ h1
    exact not_lt.2 (hu φ).meromorphicOrderAt_nonneg hφ
  -- the transpose
  have htr : ∀ {u : ℂ}, exp u ≠ 1 → ∀ θ : g,
      B.tensorOperator (r u) θ = -loopKernel N V F (-u) θ := fun {u} hu θ ↦ by
    refine sub_eq_zero.1 (hB.2 _ fun η ↦ ?_)
    rw [sub_neg_eq_add, map_add, ← LinearMap.BilinForm.apply_tensorOperator_comm hs, hr]
    exact hF.form_loopKernel hB hu η θ
  refine ⟨⟨hmero, fun u₁ u₂ u₃ _ _ _ h12 h13 h23 ↦ ?_⟩, ?_, hmero, 2 * (Real.pi : ℂ) * I,
    by simp [Real.pi_ne_zero], hset⟩
  · dsimp only
    rw [sum_commutators_eq_tripleLegs]
    refine (congrArg tripleLegs ((yangBaxterTriple_eq_zero_iff hB hs hinv _ _ _).2 ?_)).trans
      (map_zero _)
    intro y z
    have hsum : u₁ - u₃ = u₁ - u₂ + (u₂ - u₃) := by ring
    rw [hsum] at h13 ⊢
    rw [hr, hr, hr, htr (hnot h23), neg_lie, map_neg, ← sub_eq_add_neg]
    exact hF.loopEquation hB (hnot h12) (hnot h23) (hnot h13) y z
  · -- nondegenerate near the pole at zero
    let G : ℂ → g →L[ℂ] g := fun u ↦ LinearMap.toContinuousLinearMap (loopNumerator N V F u)
    have hG0 : G 0 = 1 := by
      simp only [G, loopNumerator, exp_zero, sub_self, zero_smul, sub_zero, loopPrincipal, loopExp,
        mul_zero, zero_div, one_smul, hF.grading.sum_gradingProj hB]
      rfl
    have hcont : Continuous G := by
      simp only [G, loopNumerator, loopPrincipal, loopTail_eq_sum hD, map_sub, map_smul, map_sum]
      exact ((Differentiable.fun_sum fun (j : ℕ) _ ↦
        (differentiable_loopExp _).smul_const _).fun_sub
        ((differentiable_exp.sub_const 1).fun_smul
          (Differentiable.fun_sum fun n _ ↦ (differentiable_loopExp n).smul_const _))).continuous
    have hev : ∀ᶠ u in 𝓝 (0 : ℂ), IsUnit (G u) :=
      hcont.continuousAt.preimage_mem_nhds (Units.isOpen.mem_nhds (by rw [hG0]; exact isUnit_one))
    obtain ⟨v, hv, hv1⟩ := (hev.filter_mono nhdsWithin_le_nhds).and
      ((hasDerivAt_exp 0).eventually_ne (exp_ne_zero 0) (c := 1)) |>.exists
    obtain ⟨c, hc⟩ := hv
    have hbijv : Function.Bijective (loopKernel N V F v) := by
      have h : Function.Bijective (G v) := by
        refine Function.bijective_iff_has_inverse.2 ⟨(↑c⁻¹ : g →L[ℂ] g), fun x ↦ ?_, fun x ↦ ?_⟩
        · rw [← hc, ← mul_apply_eq_comp, c.inv_mul, one_apply_eq_self]
        · rw [← hc, ← mul_apply_eq_comp, c.mul_inv, one_apply_eq_self]
      simp only [G, LinearMap.coe_toContinuousLinearMap', loopNumerator_eq_smul hv1] at h
      exact (LinearEquiv.smulOfNeZero ℂ g _ (sub_ne_zero.mpr hv1)).bijective.of_comp_iff' _ |>.1 h
    have hv2 : exp (-v) ≠ 1 := by rwa [exp_neg, ne_eq, inv_eq_one]
    refine ⟨-v, mem_univ _, hreg hv2, ?_⟩
    set T := dualTensorHom ℂ (Dual ℂ g) g ((Dual.eval ℂ g).rTensor g (r (-v)))
    have hT : ∀ x, T (B x) = B.tensorOperator (r (-v)) x := fun x ↦ by
      simp only [T]
      generalize r (-v) = t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
      | tmul a b => simp [hs.eq x a]
    refine (Function.Bijective.of_comp_iff _ hbij).1 ?_
    have hfun : (⇑T ∘ ⇑B) = fun x ↦ -loopKernel N V F v x := funext fun x ↦ by
      rw [Function.comp_apply, hT, htr hv2, neg_neg]
    rw [hfun]
    exact (Equiv.neg g).bijective.comp hbijv

end Solution

end BelavinDrinfeld

end LieAlgebra
