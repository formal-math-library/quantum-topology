/-
The leading part of an element that acts by zero on all type one modules.
-/
import Canon.Lemmas.FurtherNotions.DrinfeldBeck.Span
import Canon.Lemmas.FurtherNotions.DrinfeldBeck.Tensor

/-!
# Leading parts

An element of the affine quantum group is a combination of triangular monomials
`F_{i_1} ⋯ F_{i_a} E_{j_1} ⋯ E_{j_b} K_μ`.  If it acts by zero on all type one modules, then the
monomials with the greatest number of lowering generators satisfy a relation in which the lowering
and the raising generators act on two different modules: this is the component of lowest principal
degree of the coproduct.

## Main definitions

* `FurtherNotions.affineWeight`: a weight on `I` as an affine weight.
* `FurtherNotions.triangularSum`: the combinations of triangular monomials.

## Main statements

* `FurtherNotions.leading_eq_zero`.
-/

open Module QuantumGroup QuantumGroup.QuantumAffine QuantumGroup.QuantumAffine.Loop TensorProduct
open Finsupp (single linearCombination)

namespace FurtherNotions

variable {I : Type} [Fintype I]

/-- A weight on the finite diagram as an affine weight, with coefficient zero at the node zero. -/
noncomputable def affineWeight (μ : I → ℤ) : Option I →₀ ℤ :=
  Finsupp.equivFunOnFinite.symm fun o => o.elim 0 μ

/-- The weight on the finite diagram is recovered. -/
theorem finiteWeight_affineWeight {C : CartanDatum I} (μ : I → ℤ) :
    C.finiteWeight (affineWeight μ) = μ := by
  funext i
  simp [CartanDatum.finiteWeight_apply, affineWeight]

variable [DecidableEq I] {C : CartanDatum I} (q : ℂˣ) (hC : C.IsFiniteType)
  (hind : C.IsIndecomposable)

/-- The combinations of triangular monomials with torus part on the finite diagram. -/
noncomputable def triangularSum :
    (List (Option I) × List (Option I) × (I → ℤ) →₀ ℂ) →ₗ[ℂ]
      Uq ℂ q (RootDatum.rootLattice (C.affineExtension hC hind)) :=
  linearCombination ℂ fun s => triangular q _ (s.1, s.2.1, affineWeight s.2.2)

variable {q hC hind} (hq : ¬ IsOfFinOrder q) {l : List I} {j : I}
  {Ψ : Uq ℂ q (RootDatum.rootLattice (C.affineExtension hC hind)) →ₐ[ℂ] QuantumLoop C q}
  (hΨ : IsAffineHom C q hC hind l j Ψ)
include hΨ hq

/-- **The leading part of a combination that acts by zero.** -/
theorem leading_eq_zero {X : List (Option I) × List (Option I) × (I → ℤ) →₀ ℂ} {N : ℕ}
    (hN : ∀ s ∈ X.support, s.1.length ≤ N)
    (hX : ∀ V : TypeOneModule C q, V.loopEnd (Ψ (triangularSum q hC hind X)) = 0)
    (V W : TypeOneModule C q) (v : V) (w : W) :
    ∑ s ∈ X.support with s.1.length = N,
      X s • (V.loopEnd (Ψ ((s.1.map (Uq.F ℂ q _)).prod * Uq.K ℂ q _ (affineWeight s.2.2))) v ⊗ₜ[ℂ]
        W.loopEnd (Ψ ((s.2.1.map (Uq.E ℂ q _)).prod * Uq.K ℂ q _ (affineWeight s.2.2))) w) =
      0 := by
  classical
  let ρ : ∀ U : TypeOneModule C q, Uq ℂ q (RootDatum.rootLattice (C.affineExtension hC hind))
      →ₐ[ℂ] End ℂ U := fun U => U.loopEnd.comp Ψ
  let G : Option (Option I ⊕ Option I) → End ℂ (V ⊗[ℂ] W)
    | none => 0
    | some (.inl o) => TensorProduct.map (ρ V (Uq.F ℂ q _ o)) 1
    | some (.inr o) => TensorProduct.map 1 (ρ W (Uq.E ℂ q _ o))
  let H : Option (Option I ⊕ Option I) → End ℂ (V ⊗[ℂ] W)
    | none => 1
    | some (.inl o) => TensorProduct.map (ρ V (Uq.K ℂ q _ (-single o 1))) (ρ W (Uq.F ℂ q _ o))
    | some (.inr o) => TensorProduct.map (ρ V (Uq.E ℂ q _ o)) (ρ W (Uq.K ℂ q _ (single o 1)))
  let xs : List (Option I) × List (Option I) × (I → ℤ) →
      List (Option (Option I ⊕ Option I)) →₀ ℂ := fun s =>
    single (List.replicate (N - s.1.length) none ++
      (s.1.map (fun o => some (.inl o)) ++ s.2.1.map fun o => some (.inr o))) (X s)
  let u : List (Option I) × List (Option I) × (I → ℤ) → V ⊗[ℂ] W := fun s =>
    ρ V (Uq.K ℂ q _ (affineWeight s.2.2)) v ⊗ₜ ρ W (Uq.K ℂ q _ (affineWeight s.2.2)) w
  have key := sum_eval_apply_eq_zero G H X.support xs u fun a => by
    obtain ⟨T, φ, hE, hF, hK⟩ := exists_twistedTensor hq hΨ V W a
    let B : Option (Option I ⊕ Option I) → End ℂ T
      | none => algebraMap ℂ (End ℂ T) a
      | some (.inl o) => (a : ℂ) • ρ T (Uq.F ℂ q _ o)
      | some (.inr o) => ρ T (Uq.E ℂ q _ o)
    have hφ : ∀ o z, φ ((G o + (a : ℂ) • H o) z) = B o (φ z) := fun o z => by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add y z hy hz => rw [map_add, map_add, hy, hz, map_add, map_add]
      | tmul v w =>
        rcases o with _ | o | o
        · simp [G, H, B]
        · refine Eq.trans ?_ (hF o v w).symm
          simp [G, H, ρ]
        · refine Eq.trans ?_ (hE o v w).symm
          simp [G, H, ρ]
          exact add_comm _ _
    have hB : ∀ o, φ.conjAlgEquiv ℂ (G o + (a : ℂ) • H o) = B o := fun o => by
      refine LinearMap.ext fun t => ?_
      obtain ⟨z, rfl⟩ := φ.surjective t
      simpa using hφ o z
    have hword : ∀ s ∈ X.support, φ (Words.eval (fun o => G o + (a : ℂ) • H o) (xs s) (u s)) =
        (a : ℂ) ^ N • X s • ρ T (triangular q _ (s.1, s.2.1, affineWeight s.2.2)) (φ (v ⊗ₜ w)) := by
      intro s hs
      have hF' : ∀ t : List (Option I), (t.map fun o => (a : ℂ) • ρ T (Uq.F ℂ q _ o)).prod =
          (a : ℂ) ^ t.length • ρ T (t.map (Uq.F ℂ q _)).prod := fun t => by
        induction t with
        | nil => simp
        | cons o t ih =>
          rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, map_mul,
            smul_mul_smul, List.length_cons, pow_succ']
      have hE' : ∀ t : List (Option I), (t.map fun o => ρ T (Uq.E ℂ q _ o)).prod =
          ρ T (t.map (Uq.E ℂ q _)).prod := fun t => by
        rw [map_list_prod, List.map_map]
        rfl
      have hx : Words.eval B (xs s) = ((a : ℂ) ^ N * X s) •
          (ρ T (s.1.map (Uq.F ℂ q _)).prod * ρ T (s.2.1.map (Uq.E ℂ q _)).prod) := by
        rw [Words.eval_single, List.map_append, List.map_append, List.prod_append, List.prod_append,
          List.map_replicate, List.prod_replicate, List.map_map, List.map_map]
        refine (congrArg (X s • ·) (congrArg₂ (· * ·) rfl
          (congrArg₂ (· * ·) (hF' s.1) (hE' s.2.1)))).trans ?_
        change X s • (algebraMap ℂ (End ℂ T) a ^ (N - s.1.length) * _) = _
        rw [← map_pow, ← Algebra.smul_def, smul_mul_assoc, smul_smul, smul_smul, mul_assoc,
          pow_sub_mul_pow _ (hN s hs), mul_comm]
      have h : φ.conjAlgEquiv ℂ (Words.eval (fun o => G o + (a : ℂ) • H o) (xs s)) =
          Words.eval B (xs s) :=
        (Words.map_eval (φ.conjAlgEquiv ℂ).toAlgHom _ _).trans
          (congrArg (fun f => Words.eval f (xs s)) (funext hB))
      have hz : φ (Words.eval (fun o => G o + (a : ℂ) • H o) (xs s) (u s)) =
          Words.eval B (xs s) (φ (u s)) := by
        rw [← h]
        simp
      rw [hz, hx, show φ (u s) = _ from (hK _ v w).symm]
      simp [triangular, ρ, mul_smul]
    refine φ.map_eq_zero_iff.1 ?_
    rw [map_sum, Finset.sum_congr rfl hword, ← Finset.smul_sum]
    have h0 := LinearMap.congr_fun (hX T) (φ (v ⊗ₜ w))
    rw [triangularSum, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_sum,
      LinearMap.sum_apply] at h0
    simp only [map_smul, LinearMap.smul_apply, LinearMap.zero_apply] at h0
    exact (congrArg _ h0).trans (smul_zero _)
  rw [Finset.sum_filter]
  refine (Finset.sum_congr rfl fun s hs => ?_).trans key
  have hF' : ∀ t : List (Option I), (t.map fun o => G (some (.inl o))).prod =
      TensorProduct.map (ρ V (t.map (Uq.F ℂ q _)).prod) 1 := fun t => by
    induction t with
    | nil => simp
    | cons o t ih =>
      rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, map_mul]
      exact (TensorProduct.map_mul _ _ _ _).symm
  have hE' : ∀ t : List (Option I), (t.map fun o => G (some (.inr o))).prod =
      TensorProduct.map 1 (ρ W (t.map (Uq.E ℂ q _)).prod) := fun t => by
    induction t with
    | nil => simp
    | cons o t ih =>
      rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, map_mul]
      exact (TensorProduct.map_mul _ _ _ _).symm
  have hx : Words.eval G (xs s) = X s • ((0 : End ℂ (V ⊗[ℂ] W)) ^ (N - s.1.length) *
      (TensorProduct.map (ρ V (s.1.map (Uq.F ℂ q _)).prod) 1 *
        TensorProduct.map 1 (ρ W (s.2.1.map (Uq.E ℂ q _)).prod))) := by
    rw [Words.eval_single, List.map_append, List.map_append, List.prod_append, List.prod_append,
      List.map_replicate, List.prod_replicate, List.map_map, List.map_map]
    exact congrArg (X s • ·) (congrArg₂ (· * ·) rfl (congrArg₂ (· * ·) (hF' s.1) (hE' s.2.1)))
  rw [hx]
  have hs' := hN s hs
  split_ifs with h
  · simp [h, u, ρ]
  · rw [zero_pow (by omega), zero_mul, smul_zero, LinearMap.zero_apply]

end FurtherNotions
