/-
Operations on holomorphic equivalences of solutions.
-/
import Canon.Algebra.Lie.BelavinDrinfeld.Trigonometric
import Canon.Algebra.Lie.YangBaxter.Trichotomy
import Canon.Lemmas.Lie.TrigonometricRMatrix.Monodromy
import Mathlib.Algebra.Lie.TensorProduct
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Holomorphic equivalence of solutions

The exponentials `exp (u ad a)` form an entire family of automorphisms and fix each tensor that
`a` annihilates. So a gauge step is a holomorphic equivalence; this relation is symmetric, and
transitive through meromorphic maps.

## Main results

* `LieAlgebra.exists_expAdjoint_path`: the automorphisms `exp (u ad a)`.
* `LieAlgebra.map_expAdjoint_eq_self`: the invariance of annihilated tensors.
* `LieAlgebra.IsGaugeStep.isHolomorphicallyEquivalent`: a gauge step is a holomorphic equivalence.
* `LieAlgebra.IsHolomorphicallyEquivalent.symm`, `LieAlgebra.IsHolomorphicallyEquivalent.trans`.
* `LieAlgebra.isHolomorphicallyEquivalent_smul_map`: constant changes.
-/

noncomputable section

open TensorProduct Module Filter Topology Set

namespace LinearMap

/-- A bilinear form in the coordinates of a basis. -/
theorem eq_sum_sum_coord_mul {K V ι : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    [Fintype ι] (β : V →ₗ[K] V →ₗ[K] K) (b : Basis ι K V) (p q : V) :
    β p q = ∑ i, ∑ j, b.coord i p * (b.coord j q * β (b i) (b j)) := by
  conv_lhs => rw [← b.sum_repr p, ← b.sum_repr q]
  simp only [map_sum, map_smul, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, Basis.coord_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end LinearMap

namespace LieAlgebra

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]

/-- The coordinates of `exp (u ad a) x` have those of `exp (u ad a) [a, x]` as derivatives. -/
theorem hasDerivAt_expAdjoint (a x : g) (ξ : Dual ℂ g) (u : ℂ) :
    HasDerivAt (fun v => ξ (expAdjoint a v x)) (ξ (expAdjoint a u ⁅a, x⁆)) u ∧
      expAdjoint a 0 x = x ∧ ∀ v, expAdjoint a (u + v) x = expAdjoint a u (expAdjoint a v x) := by
  let N₁ : NormedAddCommGroup g :=
    NormedAddCommGroup.induced g (Fin (finrank ℂ g) → ℂ) (finBasis ℂ g).equivFun
      (finBasis ℂ g).equivFun.injective
  let N₂ : NormedSpace ℂ g :=
    NormedSpace.induced ℂ g (Fin (finrank ℂ g) → ℂ) (finBasis ℂ g).equivFun
  have : CompleteSpace g := FiniteDimensional.complete ℂ g
  let := moduleTopology ℂ (Module.End ℂ g)
  have : IsModuleTopology ℂ (Module.End ℂ g) := ⟨rfl⟩
  have := IsModuleTopology.isTopologicalRing ℂ (Module.End ℂ g)
  have := IsModuleTopology.toContinuousAdd ℂ (Module.End ℂ g)
  let e : (g →L[ℂ] g) ≃ₗ[ℂ] Module.End ℂ g :=
    (LinearMap.toContinuousLinearMap : (g →ₗ[ℂ] g) ≃ₗ[ℂ] (g →L[ℂ] g)).symm
  have he : Continuous e := e.toLinearMap.continuous_of_finiteDimensional
  have he' : Continuous e.symm := IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap
  have : T2Space (Module.End ℂ g) := (Homeomorph.mk e.toEquiv he he').t2Space
  let φ : (g →L[ℂ] g) →+* Module.End ℂ g :=
    { e.toLinearMap.toAddMonoidHom with
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let X : g →L[ℂ] g := LinearMap.toContinuousLinearMap (ad ℂ g a)
  have hE : ∀ v y, expAdjoint a v y = NormedSpace.exp (v • X) y := fun v y => by
    have h : expAdjoint a v = φ (NormedSpace.exp (v • X)) := by
      have hs := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (v • X)).map φ he
      have hf : (φ ∘ fun n : ℕ => (n.factorial : ℂ)⁻¹ • (v • X) ^ n) =
          fun n : ℕ => (n.factorial : ℂ)⁻¹ • (v • ad ℂ g a) ^ n := funext fun n => by
        change e _ = _
        rw [map_smul]
        congr 1
        exact map_pow φ _ n
      rw [hf] at hs
      unfold expAdjoint
      rw [NormedSpace.exp_eq_tsum ℂ]
      exact hs.tsum_eq
    rw [h]
    rfl
  refine ⟨?_, by rw [hE]; simp, fun v => ?_⟩
  · let L : (g →L[ℂ] g) →L[ℂ] ℂ :=
      (LinearMap.toContinuousLinearMap ξ).comp (ContinuousLinearMap.apply ℂ g x)
    have h := L.hasFDerivAt.comp_hasDerivAt u (hasDerivAt_exp_smul_const X u)
    simpa [L, X, hE, Function.comp_def] using h
  · let : NormedAlgebra ℚ (g →L[ℂ] g) := NormedAlgebra.restrictScalars ℚ ℂ _
    rw [hE, hE, hE, add_smul,
      NormedSpace.exp_add_of_commute ((Commute.refl X).smul_left u |>.smul_right v)]
    rfl

/-- `ad a` commutes with `exp (u ad a)`. -/
theorem expAdjoint_lie_self (a z : g) (v : ℂ) :
    expAdjoint a v ⁅a, z⁆ = ⁅a, expAdjoint a v z⁆ := by
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun η => ?_)
  rw [map_sub, sub_eq_zero]
  have h1 : HasDerivAt (fun w => η (expAdjoint a w z)) (η (expAdjoint a v ⁅a, z⁆)) (v + 0) := by
    rw [add_zero]
    exact (hasDerivAt_expAdjoint a z η v).1
  have h2 : HasDerivAt (fun w => η (expAdjoint a (v + w) z)) (η (expAdjoint a v ⁅a, z⁆)) 0 :=
    h1.comp_const_add v 0
  have h3 : HasDerivAt (fun w => η (expAdjoint a (v + w) z)) (η ⁅a, expAdjoint a v z⁆) 0 := by
    have h := (hasDerivAt_expAdjoint a (expAdjoint a v z) η 0).1
    rw [(hasDerivAt_expAdjoint a ⁅a, expAdjoint a v z⁆ η 0).2.1] at h
    convert h using 2 with w
    rw [add_comm, ← (hasDerivAt_expAdjoint a z η w).2.2 v]
  exact h2.unique h3

/-- The derivative of a bilinear form along `exp (u ad a)`. -/
theorem hasDerivAt_bilin_expAdjoint (a x y : g) (β : g →ₗ[ℂ] g →ₗ[ℂ] ℂ) (v : ℂ) :
    HasDerivAt (fun w => β (expAdjoint a w x) (expAdjoint a w y))
      (β (expAdjoint a v ⁅a, x⁆) (expAdjoint a v y) +
        β (expAdjoint a v x) (expAdjoint a v ⁅a, y⁆)) v := by
  let b := Module.finBasis ℂ g
  have hf : (fun w => β (expAdjoint a w x) (expAdjoint a w y)) = fun w => ∑ i, ∑ j,
      b.coord i (expAdjoint a w x) * (b.coord j (expAdjoint a w y) * β (b i) (b j)) :=
    funext fun w => β.eq_sum_sum_coord_mul b _ _
  rw [hf, β.eq_sum_sum_coord_mul b (expAdjoint a v ⁅a, x⁆),
    β.eq_sum_sum_coord_mul b (expAdjoint a v x)]
  refine (HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
    ((hasDerivAt_expAdjoint a x (b.coord i) v).1.mul
      ((hasDerivAt_expAdjoint a y (b.coord j) v).1.mul_const _))).congr_deriv ?_
  simp only [← Finset.sum_add_distrib]

/-- `exp (u ad a)` preserves the bracket. -/
theorem expAdjoint_lie (a x y : g) (u : ℂ) :
    expAdjoint a u ⁅x, y⁆ = ⁅expAdjoint a u x, expAdjoint a u y⁆ := by
  have h0 : ∀ x, expAdjoint a 0 x = x := fun x => (hasDerivAt_expAdjoint a x 0 0).2.1
  have hadd : ∀ u v x, expAdjoint a (u + v) x = expAdjoint a u (expAdjoint a v x) :=
    fun u v x => (hasDerivAt_expAdjoint a x 0 u).2.2 v
  have key : expAdjoint a (-u) ⁅expAdjoint a u x, expAdjoint a u y⁆ = ⁅x, y⁆ := by
    refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun ξ => ?_)
    let b := Module.finBasis ℂ g
    have hder : ∀ v, HasDerivAt
        (fun w => ∑ k, b.coord k ⁅expAdjoint a w x, expAdjoint a w y⁆ *
          ξ (expAdjoint a (-w) (b k))) 0 v := by
      intro v
      refine (HasDerivAt.fun_sum fun k _ =>
        (hasDerivAt_bilin_expAdjoint a x y ((ad ℂ g : g →ₗ[ℂ] Module.End ℂ g).compr₂ (b.coord k))
          v).mul
          ((hasDerivAt_expAdjoint a (b k) ξ (-v)).1.comp v (hasDerivAt_neg v))).congr_deriv ?_
      simp only [LinearMap.compr₂_apply, LieHom.coe_toLinearMap, ad_apply, Function.comp_apply,
        expAdjoint_lie_self, ← map_add, ← leibniz_lie]
      have e : ∀ (f : Dual ℂ g) (z : g), ∑ k, b.coord k z * f (b k) = f z := fun f z => by
        conv_rhs => rw [← b.sum_repr z]
        simp only [map_sum, map_smul, smul_eq_mul, Basis.coord_apply]
      simp only [mul_neg, mul_one, Finset.sum_add_distrib, Finset.sum_neg_distrib]
      have e2 := e (ξ ∘ₗ ad ℂ g a ∘ₗ expAdjoint a (-v)) ⁅expAdjoint a v x, expAdjoint a v y⁆
      simp only [LinearMap.comp_apply, ad_apply] at e2
      rw [e2]
      have e1 := e (ξ ∘ₗ expAdjoint a (-v)) ⁅a, ⁅expAdjoint a v x, expAdjoint a v y⁆⁆
      simp only [LinearMap.comp_apply] at e1
      rw [e1, expAdjoint_lie_self, add_neg_cancel]
    have hsum : ∀ w, ∑ k, b.coord k ⁅expAdjoint a w x, expAdjoint a w y⁆ *
        ξ (expAdjoint a (-w) (b k)) =
          ξ (expAdjoint a (-w) ⁅expAdjoint a w x, expAdjoint a w y⁆) := fun w => by
      conv_rhs => rw [← b.sum_repr ⁅expAdjoint a w x, expAdjoint a w y⁆]
      simp only [map_sum, map_smul, smul_eq_mul, Basis.coord_apply]
    have hconst := is_const_of_deriv_eq_zero (fun v => (hder v).differentiableAt)
      (fun v => (hder v).deriv) u 0
    rw [hsum, hsum, neg_zero, h0, h0, h0] at hconst
    rw [map_sub, hconst, sub_self]
  rw [← key, ← hadd, add_neg_cancel, h0]

/-- The exponentials `exp (u ad a)` are an entire family of automorphisms through the identity. -/
theorem exists_expAdjoint_path (a : g) : ∃ φ : ℂ → g ≃ₗ⁅ℂ⁆ g,
    (∀ u, (φ u : g →ₗ[ℂ] g) = expAdjoint a u) ∧ (∀ x, φ 0 x = x) ∧
      ∀ (x : g) (ξ : Dual ℂ g), Differentiable ℂ fun u => ξ (φ u x) := by
  have h0 : ∀ x, expAdjoint a 0 x = x := fun x => (hasDerivAt_expAdjoint a x 0 0).2.1
  have hadd : ∀ u v x, expAdjoint a (u + v) x = expAdjoint a u (expAdjoint a v x) :=
    fun u v x => (hasDerivAt_expAdjoint a x 0 u).2.2 v
  have hinv : ∀ u x, expAdjoint a (-u) (expAdjoint a u x) = x := fun u x => by
    rw [← hadd, neg_add_cancel, h0]
  let φ : ℂ → g ≃ₗ⁅ℂ⁆ g := fun u =>
    { (expAdjoint a u : g →ₗ[ℂ] g) with
      map_lie' := fun {x y} => expAdjoint_lie a x y u
      invFun := expAdjoint a (-u)
      left_inv := fun x => hinv u x
      right_inv := fun x => by simpa using hinv (-u) x }
  exact ⟨φ, fun u => rfl, h0, fun x ξ u => (hasDerivAt_expAdjoint a x ξ u).1.differentiableAt⟩

/-- The image of a tensor under two entire families has entire coordinates. -/
theorem differentiable_map_path (A B : ℂ → g ≃ₗ⁅ℂ⁆ g)
    (hA : ∀ (x : g) (ξ : Dual ℂ g), Differentiable ℂ fun u => ξ (A u x))
    (hB : ∀ (x : g) (ξ : Dual ℂ g), Differentiable ℂ fun u => ξ (B u x))
    (ψ : Dual ℂ (g ⊗[ℂ] g)) (t : g ⊗[ℂ] g) :
    Differentiable ℂ fun u => ψ (TensorProduct.map (A u : g →ₗ[ℂ] g) (B u : g →ₗ[ℂ] g) t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp [differentiable_const]
  | add s t hs ht => simpa using hs.fun_add ht
  | tmul x y =>
    let b := Module.finBasis ℂ g
    have h : (fun u => ψ (TensorProduct.map (A u : g →ₗ[ℂ] g) (B u : g →ₗ[ℂ] g) (x ⊗ₜ y))) =
        fun u => ∑ i, ∑ j, b.coord i (A u x) * b.coord j (B u y) * ψ (b i ⊗ₜ b j) := by
      funext u
      rw [TensorProduct.map_tmul]
      refine (((TensorProduct.mk ℂ g g).compr₂ ψ).eq_sum_sum_coord_mul b (A u x) (B u y)).trans ?_
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm
    rw [h]
    exact Differentiable.fun_sum fun i _ => Differentiable.fun_sum fun j _ =>
      ((hA x _).mul (hB y _)).mul_const _

/-- A tensor that `a` annihilates is fixed by `exp (u ad a)` on both legs. -/
theorem map_expAdjoint_eq_self (a : g) {t : g ⊗[ℂ] g} (ht : ⁅a, t⁆ = 0) (u : ℂ) :
    TensorProduct.map (expAdjoint a u) (expAdjoint a u) t = t := by
  have h0 : ∀ x, expAdjoint a 0 x = x := fun x => (hasDerivAt_expAdjoint a x 0 0).2.1
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun ψ => ?_)
  have key : ∀ (s : g ⊗[ℂ] g) (v : ℂ), HasDerivAt
      (fun w => ψ (TensorProduct.map (expAdjoint a w) (expAdjoint a w) s))
      (ψ (TensorProduct.map (expAdjoint a v) (expAdjoint a v) ⁅a, s⁆)) v := by
    intro s v
    induction s using TensorProduct.induction_on with
    | zero => simpa using hasDerivAt_const v (0 : ℂ)
    | add s t hs ht => simpa only [lie_add, map_add] using hs.fun_add ht
    | tmul x y =>
      rw [TensorProduct.LieModule.lie_tmul_right, map_add, map_add]
      exact hasDerivAt_bilin_expAdjoint a x y ((TensorProduct.mk ℂ g g).compr₂ ψ) v
  have hconst := is_const_of_deriv_eq_zero (fun v => (key t v).differentiableAt)
    (fun v => by rw [(key t v).deriv, ht, map_zero, map_zero]) u 0
  have h1 : expAdjoint a 0 = LinearMap.id := LinearMap.ext h0
  rw [h1, TensorProduct.map_id, LinearMap.id_apply] at hconst
  rw [map_sub, hconst, sub_self]

/-- The image of a regular map under two entire families is regular. -/
theorem IsRegularAt.map_path {r : ℂ → g ⊗[ℂ] g} {u : ℂ} (hr : IsRegularAt r u)
    (A B : ℂ → g ≃ₗ⁅ℂ⁆ g) (hA : ∀ (x : g) (ξ : Dual ℂ g), Differentiable ℂ fun u => ξ (A u x))
    (hB : ∀ (x : g) (ξ : Dual ℂ g), Differentiable ℂ fun u => ξ (B u x)) :
    IsRegularAt (fun z => TensorProduct.map (A z : g →ₗ[ℂ] g) (B z : g →ₗ[ℂ] g) (r z)) u := by
  intro ψ
  let b := Module.finBasis ℂ (g ⊗[ℂ] g)
  have h : (fun z => ψ (TensorProduct.map (A z : g →ₗ[ℂ] g) (B z : g →ₗ[ℂ] g) (r z))) =
      fun z => ∑ k, b.coord k (r z) *
        ψ (TensorProduct.map (A z : g →ₗ[ℂ] g) (B z : g →ₗ[ℂ] g) (b k)) := by
    funext z
    conv_lhs => rw [← b.sum_repr (r z)]
    simp only [map_sum, map_smul, smul_eq_mul, Basis.coord_apply]
  rw [h]
  exact Finset.analyticAt_fun_sum _ fun k _ =>
    (hr _).mul ((differentiable_map_path A B hA hB ψ (b k)).analyticAt u)

omit [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] in
/-- Regularity along an affine change of the variable. -/
theorem IsRegularAt.comp_affine {V : Type*} [AddCommGroup V] [Module ℂ V] {r : ℂ → V} {a c u : ℂ}
    (hr : IsRegularAt r (a + c * u)) : IsRegularAt (fun z => r (a + c * z)) u := fun ψ =>
  AnalyticAt.comp (g := fun z => ψ (r z)) (f := fun z => a + c * z) (hr ψ)
    (analyticAt_const.add (analyticAt_const.mul analyticAt_id))

omit [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] in
/-- Regular maps that agree near a point agree at it. -/
theorem IsRegularAt.eq_of_eventuallyEq {V : Type*} [AddCommGroup V] [Module ℂ V] {r r' : ℂ → V}
    {u : ℂ} (hr : IsRegularAt r u) (hr' : IsRegularAt r' u) (h : r =ᶠ[𝓝[≠] u] r') :
    r u = r' u := by
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun ψ => ?_)
  rw [map_sub, sub_eq_zero]
  exact tendsto_nhds_unique ((hr ψ).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (((hr' ψ).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (h.symm.mono fun z hz => by simp [hz]))

omit [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] in
/-- A map is regular when its coordinates in a finite basis are analytic, hence near a regular
point and near each point of a meromorphic map, that point excepted. -/
theorem eventually_isRegularAt {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {r : ℂ → V} (u : ℂ) :
    (IsRegularAt r u → ∀ᶠ z in 𝓝 u, IsRegularAt r z) ∧
      (IsMeromorphicMapOn r univ → ∀ᶠ z in 𝓝[≠] u, IsRegularAt r z) := by
  let b := Module.finBasis ℂ V
  have key : ∀ z, (∀ k, AnalyticAt ℂ (fun w => b.coord k (r w)) z) → IsRegularAt r z := by
    intro z hz ψ
    have h : (fun w => ψ (r w)) = fun w => ∑ k, b.coord k (r w) * ψ (b k) := by
      funext w
      conv_lhs => rw [← b.sum_repr (r w)]
      simp only [map_sum, map_smul, smul_eq_mul, Basis.coord_apply]
    rw [h]
    exact Finset.analyticAt_fun_sum _ fun k _ => (hz k).mul analyticAt_const
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact (eventually_all.2 fun k => (h (b.coord k)).eventually_analyticAt).mono key
  · exact (eventually_all.2 fun k =>
      (h (b.coord k) u (mem_univ u)).eventually_analyticAt).mono key

omit [FiniteDimensional ℂ g] in
/-- A constant automorphism, a scalar and a change of scale give an equivalent map. -/
theorem isHolomorphicallyEquivalent_smul_map {r r' : ℂ → g ⊗[ℂ] g} (σ : g ≃ₗ⁅ℂ⁆ g) {c μ : ℂ}
    (hc : c ≠ 0) (hμ : μ ≠ 0)
    (h : ∀ w, IsRegularAt r' w → IsRegularAt r (μ * w) →
      r' w = c • TensorProduct.map (σ : g →ₗ[ℂ] g) (σ : g →ₗ[ℂ] g) (r (μ * w))) :
    IsHolomorphicallyEquivalent r r' :=
  ⟨c, μ, fun _ => σ, hc, hμ, fun _ _ => differentiable_const _, fun _ _ h' hr => h _ h' hr⟩

/-- Maps one gauge step apart are holomorphically equivalent. -/
theorem IsGaugeStep.isHolomorphicallyEquivalent {r r' : ℂ → g ⊗[ℂ] g}
    (h : IsGaugeStep r r') : IsHolomorphicallyEquivalent r r' := by
  obtain ⟨c, μ, σ, a, ha, heq⟩ := h
  obtain ⟨φ, hφ, hφ0, hφd⟩ := exists_expAdjoint_path a
  refine ⟨c, μ, fun u => (φ u).trans σ, c.ne_zero, μ.ne_zero, fun x ξ =>
    differentiable_comp_path (fun _ => σ) φ (fun _ _ => differentiable_const _) hφd x ξ,
    fun u v hr' hr => ?_⟩
  set G : ℂ → g ⊗[ℂ] g := fun z => c • TensorProduct.map (σ : g →ₗ[ℂ] g) (σ : g →ₗ[ℂ] g)
    (LinearMap.rTensor g (expAdjoint a z) (r (μ * z)))
  have hG : IsRegularAt G (u - v) := fun ψ => by
    have hs : IsRegularAt (fun z => r (μ * z)) (u - v) := by
      have := IsRegularAt.comp_affine (a := 0) (c := μ) (u := u - v) (by simpa using hr)
      simpa using this
    refine ((hs.map_path φ (fun _ => φ 0) hφd fun x ξ => differentiable_const _)
      ((c • ψ) ∘ₗ TensorProduct.map (σ : g →ₗ[ℂ] g) (σ : g →ₗ[ℂ] g))).congr ?_
    refine Eventually.of_forall fun z => ?_
    have h1 : (φ 0 : g →ₗ[ℂ] g) = LinearMap.id := LinearMap.ext hφ0
    simp [G, h1, hφ, LinearMap.rTensor]
  rw [hr'.eq_of_eventuallyEq hG (by
    have h := disjoint_principal_right.1 (mem_codiscrete.1 heq (u - v))
    rwa [compl_compl] at h)]
  change G (u - v) = _
  simp only [G]
  congr 1
  have hfix := map_expAdjoint_eq_self a (ha _ hr) v
  have hw : expAdjoint a (u - v) ∘ₗ expAdjoint a v = expAdjoint a u := LinearMap.ext fun x => by
    rw [LinearMap.comp_apply, ← (hasDerivAt_expAdjoint a x 0 (u - v)).2.2 v, sub_add_cancel]
  conv_lhs => rw [← hfix]
  rw [LinearMap.rTensor, ← LinearMap.comp_apply, ← TensorProduct.map_comp, ← LinearMap.comp_apply,
    ← TensorProduct.map_comp, LinearMap.comp_id, LinearMap.comp_assoc, hw]
  simp only [← hφ]
  rfl

/-- Holomorphic equivalence is symmetric. -/
theorem IsHolomorphicallyEquivalent.symm {r r' : ℂ → g ⊗[ℂ] g}
    (h : IsHolomorphicallyEquivalent r r') : IsHolomorphicallyEquivalent r' r := by
  obtain ⟨c, μ, φ, hc, hμ, hφ, he⟩ := h
  refine ⟨c⁻¹, μ⁻¹, fun u => (φ (u * μ⁻¹)).symm, inv_ne_zero hc, inv_ne_zero hμ,
    fun x ξ => (differentiable_symm_path φ hφ x ξ).comp (differentiable_id.mul_const _),
    fun u v hr hr' => ?_⟩
  have e1 : u * μ⁻¹ - v * μ⁻¹ = μ⁻¹ * (u - v) := by ring
  have e2 : μ * (μ⁻¹ * (u - v)) = u - v := by rw [← mul_assoc, mul_inv_cancel₀ hμ, one_mul]
  have := he (u * μ⁻¹) (v * μ⁻¹) (by rwa [e1]) (by rwa [e1, e2])
  rw [e1, e2] at this
  rw [this, map_smul, smul_smul, inv_mul_cancel₀ hc, one_smul, ← LinearMap.comp_apply,
    ← TensorProduct.map_comp]
  have hid : ∀ z, ((φ z).symm : g →ₗ[ℂ] g) ∘ₗ (φ z : g →ₗ[ℂ] g) = LinearMap.id := fun z =>
    LinearMap.ext fun x => (φ z).symm_apply_apply x
  rw [hid, hid, TensorProduct.map_id, LinearMap.id_apply]

/-- Holomorphic equivalence is transitive through a meromorphic map. -/
theorem IsHolomorphicallyEquivalent.trans {r r' r'' : ℂ → g ⊗[ℂ] g}
    (h : IsHolomorphicallyEquivalent r r') (h' : IsHolomorphicallyEquivalent r' r'')
    (hm : IsMeromorphicMapOn r' univ) : IsHolomorphicallyEquivalent r r'' := by
  obtain ⟨c, μ, φ, hc, hμ, hφ, he⟩ := h
  obtain ⟨c', μ', φ', hc', hμ', hφ', he'⟩ := h'
  set ψ : ℂ → g ≃ₗ⁅ℂ⁆ g := fun u => (φ (u * μ')).trans (φ' u)
  have hψ : ∀ (x : g) (ξ : Dual ℂ g), Differentiable ℂ fun u => ξ (ψ u x) := fun x ξ =>
    differentiable_comp_path φ' (fun u => φ (u * μ')) hφ'
      (differentiable_comp_affine φ hφ μ') x ξ
  refine ⟨c' * c, μ * μ', ψ, mul_ne_zero hc' hc, mul_ne_zero hμ hμ', hψ, fun u v hr'' hr => ?_⟩
  -- both sides as functions of `z = u' - v`
  set G : ℂ → g ⊗[ℂ] g := fun z => (c' * c) •
    TensorProduct.map (ψ (v + 1 * z) : g →ₗ[ℂ] g) (ψ v : g →ₗ[ℂ] g) (r (0 + μ * μ' * z))
  have hG : IsRegularAt G (u - v) := fun ξ => by
    have hs : IsRegularAt (fun z => r (0 + μ * μ' * z)) (u - v) :=
      IsRegularAt.comp_affine (by simpa using hr)
    exact (hs.map_path (fun z => ψ (v + 1 * z)) (fun _ => ψ v)
      (fun x η => (hψ x η).comp (by fun_prop)) (fun _ _ => differentiable_const _)
      ((c' * c) • ξ)).congr (Eventually.of_forall fun z => by simp [G])
  have hev : r'' =ᶠ[𝓝[≠] (u - v)] G := by
    have h1 : ∀ᶠ z in 𝓝[≠] (u - v), IsRegularAt r' (μ' * z) := by
      refine Tendsto.eventually ?_ ((eventually_isRegularAt (μ' * (u - v))).2 hm)
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuous_const_mul μ').continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact fun e => hz (mul_left_cancel₀ hμ' e)
    have h2 : ∀ᶠ z in 𝓝[≠] (u - v), IsRegularAt r'' z :=
      ((eventually_isRegularAt (u - v)).1 hr'').filter_mono nhdsWithin_le_nhds
    have h3 : ∀ᶠ z in 𝓝[≠] (u - v), IsRegularAt r (μ * μ' * z) :=
      (((continuous_const_mul (μ * μ')).continuousAt.tendsto).eventually
        ((eventually_isRegularAt (μ * μ' * (u - v))).1 hr)).filter_mono nhdsWithin_le_nhds
    filter_upwards [h1, h2, h3] with z hz' hz'' hz
    have e1 : v + 1 * z - v = z := by ring
    have e2 : (v + 1 * z) * μ' - v * μ' = μ' * z := by ring
    have := he' (v + 1 * z) v (by rwa [e1]) (by rwa [e1])
    rw [e1] at this
    rw [this]
    have h5 := he ((v + 1 * z) * μ') (v * μ') (by rwa [e2]) (by rw [e2, ← mul_assoc]; exact hz)
    rw [e2, ← mul_assoc] at h5
    rw [h5, map_smul, smul_smul, ← LinearMap.comp_apply, ← TensorProduct.map_comp]
    simp only [G, zero_add]
    rfl
  rw [hr''.eq_of_eventuallyEq hG hev]
  simp [G]

end LieAlgebra
