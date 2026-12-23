/-
The functions on the group `ℤ/2 × ℤ/2` form a topological bialgebra.
-/
import Canon.Hadic.Bialgebra
import Canon.Lemmas.Hadic.Bialgebra
import Canon.Lemmas.Hadic.QuadFun

/-!
# The bialgebra of functions on `ℤ/2 × ℤ/2`

The algebra of functions on the group `ℤ/2 × ℤ/2` with values in `k⟦X⟧`, with the coproduct
`Δ f = ∑ f(a + b) • δ_a ⊗̂ δ_b` and the evaluation at `0` for counit, satisfies the bialgebra
axioms (`Hadic.QuadFun.isBialgebra`): coassociativity is the associativity of the group, and the
counit laws say that `0` is its neutral element.
-/

open PowerSeries TensorProduct

namespace Hadic.QuadFun

open Quad

variable (k : Type*) [CommRing k]

/-- The coproduct of the indicator function of `c` is `∑ δ_a ⊗̂ δ_(c + a)`. -/
theorem comul_dirac (c : Quad) :
    comul k (dirac k c) = ∑ a, tmul k (dirac k a) (dirac k (c + a)) := by
  rw [comul_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (c + a)]
  · have h : ∀ a c : Quad, a + (c + a) = c := by decide
    rw [h, dirac_apply, if_pos rfl, one_smul]
  · intro b _ hb
    have h : ∀ a b c : Quad, b ≠ c + a → a + b ≠ c := by decide
    rw [dirac_apply, if_neg (h a b c hb), zero_smul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Two linear maps from the functions on `ℤ/2 × ℤ/2` that agree on the indicator functions
are equal. -/
theorem linearMap_ext {M : Type*} [AddCommMonoid M] [Module k⟦X⟧ M]
    {φ ψ : QuadFun k →ₗ[k⟦X⟧] M} (h : ∀ c, φ (dirac k c) = ψ (dirac k c)) : φ = ψ := by
  refine LinearMap.ext fun f => ?_
  rw [← sum_smul_dirac k f, map_sum, map_sum]
  exact Finset.sum_congr rfl fun c _ => by rw [map_smul, map_smul, h]

/-- The associativity map on `(Δ ⊗̂ id)(δ_a ⊗̂ δ_b)`. -/
theorem assoc_map_comul_tmul (a b : Quad) : completedTensorAssoc k (QuadFun k)
      (completedTensorMap k (comul k) (AlgHom.id k⟦X⟧ (QuadFun k))
        (tmul k (dirac k a) (dirac k b))) =
    ∑ x, tmul k (dirac k x) (tmul k (dirac k (a + x)) (dirac k b)) := by
  have e1 : completedTensorMap k (comul k) (AlgHom.id k⟦X⟧ (QuadFun k))
      (tmul k (dirac k a) (dirac k b)) = tmul k (comul k (dirac k a)) (dirac k b) :=
    completedTensorMap_tmul k (comul k) (AlgHom.id k⟦X⟧ (QuadFun k)) (dirac k a) (dirac k b)
  have e2 : tmul k (comul k (dirac k a)) (dirac k b) =
      tmul k (∑ x, tmul k (dirac k x) (dirac k (a + x))) (dirac k b) :=
    congrArg (fun z => tmul k z (dirac k b)) (comul_dirac k a)
  have e3 : tmul k (∑ x, tmul k (dirac k x) (dirac k (a + x))) (dirac k b) =
      ∑ x, tmul k (tmul k (dirac k x) (dirac k (a + x))) (dirac k b) :=
    sum_tmul k Finset.univ (fun x => tmul k (dirac k x) (dirac k (a + x))) (dirac k b)
  have e4 : completedTensorAssoc k (QuadFun k)
      (∑ x, tmul k (tmul k (dirac k x) (dirac k (a + x))) (dirac k b)) =
      ∑ x, completedTensorAssoc k (QuadFun k)
        (tmul k (tmul k (dirac k x) (dirac k (a + x))) (dirac k b)) :=
    map_sum (completedTensorAssoc k (QuadFun k)) _ Finset.univ
  have e5 : ∑ x, completedTensorAssoc k (QuadFun k)
        (tmul k (tmul k (dirac k x) (dirac k (a + x))) (dirac k b)) =
      ∑ x, tmul k (dirac k x) (tmul k (dirac k (a + x)) (dirac k b)) :=
    Finset.sum_congr rfl fun x _ => completedTensorAssoc_tmul k (QuadFun k) _ _ _
  exact (congrArg (completedTensorAssoc k (QuadFun k)) (e1.trans (e2.trans e3))).trans
    (e4.trans e5)

/-- The map `id ⊗̂ Δ` on `δ_a ⊗̂ δ_b`. -/
theorem map_id_comul_tmul (a b : Quad) :
    completedTensorMap k (AlgHom.id k⟦X⟧ (QuadFun k)) (comul k)
        (tmul k (dirac k a) (dirac k b)) =
      ∑ y, tmul k (dirac k a) (tmul k (dirac k y) (dirac k (b + y))) := by
  have e1 : completedTensorMap k (AlgHom.id k⟦X⟧ (QuadFun k)) (comul k)
      (tmul k (dirac k a) (dirac k b)) = tmul k (dirac k a) (comul k (dirac k b)) :=
    completedTensorMap_tmul k (AlgHom.id k⟦X⟧ (QuadFun k)) (comul k) (dirac k a) (dirac k b)
  have e2 : tmul k (dirac k a) (comul k (dirac k b)) =
      tmul k (dirac k a) (∑ y, tmul k (dirac k y) (dirac k (b + y))) :=
    congrArg (tmul k (dirac k a)) (comul_dirac k b)
  have e3 : tmul k (dirac k a) (∑ y, tmul k (dirac k y) (dirac k (b + y))) =
      ∑ y, tmul k (dirac k a) (tmul k (dirac k y) (dirac k (b + y))) :=
    tmul_sum k Finset.univ (dirac k a) (fun y => tmul k (dirac k y) (dirac k (b + y)))
  exact e1.trans (e2.trans e3)

/-- The coproduct of the functions on `ℤ/2 × ℤ/2` is coassociative. -/
theorem comul_isCoassociative : IsCoassociative k (QuadFun k) (comul k) := by
  have key : ((completedTensorAssoc k (QuadFun k)).comp
        ((completedTensorMap k (comul k) (AlgHom.id k⟦X⟧ (QuadFun k))).comp
          (comul k))).toLinearMap =
      ((completedTensorMap k (AlgHom.id k⟦X⟧ (QuadFun k)) (comul k)).comp
        (comul k)).toLinearMap := by
    refine linearMap_ext k fun c => ?_
    have hl : completedTensorAssoc k (QuadFun k)
          (completedTensorMap k (comul k) (AlgHom.id k⟦X⟧ (QuadFun k)) (comul k (dirac k c))) =
        ∑ x, ∑ y, tmul k (dirac k x) (tmul k (dirac k y) (dirac k (c + x + y))) := by
      have e1 : completedTensorAssoc k (QuadFun k)
            (completedTensorMap k (comul k) (AlgHom.id k⟦X⟧ (QuadFun k))
              (comul k (dirac k c))) =
          ∑ a, completedTensorAssoc k (QuadFun k)
            (completedTensorMap k (comul k) (AlgHom.id k⟦X⟧ (QuadFun k))
              (tmul k (dirac k a) (dirac k (c + a)))) :=
        (congrArg (fun z => completedTensorAssoc k (QuadFun k)
          (completedTensorMap k (comul k) (AlgHom.id k⟦X⟧ (QuadFun k)) z))
            (comul_dirac k c)).trans
          ((congrArg (completedTensorAssoc k (QuadFun k))
            (map_sum (completedTensorMap k (comul k) (AlgHom.id k⟦X⟧ (QuadFun k))) _
              Finset.univ)).trans
            (map_sum (completedTensorAssoc k (QuadFun k)) _ Finset.univ))
      have e2 : ∑ a, completedTensorAssoc k (QuadFun k)
            (completedTensorMap k (comul k) (AlgHom.id k⟦X⟧ (QuadFun k))
              (tmul k (dirac k a) (dirac k (c + a)))) =
          ∑ a, ∑ x, tmul k (dirac k x) (tmul k (dirac k (a + x)) (dirac k (c + a))) :=
        Finset.sum_congr rfl fun a _ => assoc_map_comul_tmul k a (c + a)
      have h2 : ∀ a c x : Quad, c + x + (a + x) = c + a := by decide
      have e3 : ∑ a, ∑ x, tmul k (dirac k x) (tmul k (dirac k (a + x)) (dirac k (c + a))) =
          ∑ x, ∑ a, tmul k (dirac k x) (tmul k (dirac k (a + x)) (dirac k (c + a))) :=
        Finset.sum_comm
      have e4 : ∀ x : Quad,
          ∑ a, tmul k (dirac k x) (tmul k (dirac k (a + x)) (dirac k (c + a))) =
            ∑ y, tmul k (dirac k x) (tmul k (dirac k y) (dirac k (c + x + y))) := fun x =>
        (Finset.sum_congr rfl fun a _ => by
          show _ = tmul k (dirac k x) (tmul k (dirac k (a + x)) (dirac k (c + x + (a + x))))
          exact congrArg (fun z => tmul k (dirac k x) (tmul k (dirac k (a + x)) (dirac k z)))
            (h2 a c x).symm).trans
          (Equiv.sum_comp (Equiv.addRight x)
            fun y => tmul k (dirac k x) (tmul k (dirac k y) (dirac k (c + x + y))))
      exact e1.trans (e2.trans (e3.trans (Finset.sum_congr rfl fun x _ => e4 x)))
    have hr : completedTensorMap k (AlgHom.id k⟦X⟧ (QuadFun k)) (comul k)
          (comul k (dirac k c)) =
        ∑ x, ∑ y, tmul k (dirac k x) (tmul k (dirac k y) (dirac k (c + x + y))) :=
      (congrArg (completedTensorMap k (AlgHom.id k⟦X⟧ (QuadFun k)) (comul k))
        (comul_dirac k c)).trans
        ((map_sum (completedTensorMap k (AlgHom.id k⟦X⟧ (QuadFun k)) (comul k)) _
          Finset.univ).trans
          (Finset.sum_congr rfl fun x _ => map_id_comul_tmul k x (c + x)))
    exact hl.trans hr.symm
  exact AlgHom.ext fun f => LinearMap.congr_fun key f

/-- The functions on `ℤ/2 × ℤ/2`, with the coproduct of the group and the evaluation at `0`
for counit, satisfy the bialgebra axioms. -/
theorem isBialgebra :
    IsBialgebra k (comul k) (Pi.evalAlgHom k⟦X⟧ (fun _ : Quad => k⟦X⟧) 0) where
  coassoc := comul_isCoassociative k
  counit_comul := by
    have key : (completedTensorMap k (Pi.evalAlgHom k⟦X⟧ (fun _ : Quad => k⟦X⟧) 0)
          (AlgHom.id k⟦X⟧ (QuadFun k))).toLinearMap ∘ₗ (comul k).toLinearMap =
        (inr k k⟦X⟧ (QuadFun k)).toLinearMap := by
      refine linearMap_ext k fun c => ?_
      have e1 : completedTensorMap k (Pi.evalAlgHom k⟦X⟧ (fun _ : Quad => k⟦X⟧) 0)
            (AlgHom.id k⟦X⟧ (QuadFun k)) (comul k (dirac k c)) =
          ∑ a, tmul k (dirac k a 0) (dirac k (c + a)) :=
        (congrArg (completedTensorMap k (Pi.evalAlgHom k⟦X⟧ (fun _ : Quad => k⟦X⟧) 0)
          (AlgHom.id k⟦X⟧ (QuadFun k))) (comul_dirac k c)).trans
          (map_sum (completedTensorMap k (Pi.evalAlgHom k⟦X⟧ (fun _ : Quad => k⟦X⟧) 0)
            (AlgHom.id k⟦X⟧ (QuadFun k))) _ Finset.univ)
      have e2 : ∑ a, tmul k (dirac k a 0) (dirac k (c + a)) = tmul k (1 : k⟦X⟧) (dirac k c) := by
        rw [Finset.sum_eq_single 0]
        · rw [add_zero, dirac_apply, if_pos rfl]
        · intro a _ ha
          rw [dirac_apply, if_neg (Ne.symm ha), zero_tmul]
        · intro h
          exact absurd (Finset.mem_univ _) h
      exact e1.trans (e2.trans (inr_apply k (dirac k c)).symm)
    intro x
    exact (LinearMap.congr_fun key x).trans (inr_apply k x)
  comul_counit := by
    have key : (completedTensorMap k (AlgHom.id k⟦X⟧ (QuadFun k))
          (Pi.evalAlgHom k⟦X⟧ (fun _ : Quad => k⟦X⟧) 0)).toLinearMap ∘ₗ
          (comul k).toLinearMap =
        (inl k (QuadFun k) k⟦X⟧).toLinearMap := by
      refine linearMap_ext k fun c => ?_
      have e1 : completedTensorMap k (AlgHom.id k⟦X⟧ (QuadFun k))
            (Pi.evalAlgHom k⟦X⟧ (fun _ : Quad => k⟦X⟧) 0) (comul k (dirac k c)) =
          ∑ a, tmul k (dirac k a) (dirac k (c + a) 0) :=
        (congrArg (completedTensorMap k (AlgHom.id k⟦X⟧ (QuadFun k))
          (Pi.evalAlgHom k⟦X⟧ (fun _ : Quad => k⟦X⟧) 0)) (comul_dirac k c)).trans
          (map_sum (completedTensorMap k (AlgHom.id k⟦X⟧ (QuadFun k))
            (Pi.evalAlgHom k⟦X⟧ (fun _ : Quad => k⟦X⟧) 0)) _ Finset.univ)
      have e2 : ∑ a, tmul k (dirac k a) (dirac k (c + a) 0) = tmul k (dirac k c) (1 : k⟦X⟧) := by
        rw [Finset.sum_eq_single c]
        · have h : ∀ c : Quad, c + c = 0 := by decide
          rw [h, dirac_apply, if_pos rfl]
        · intro a _ ha
          have h : ∀ a c : Quad, a ≠ c → (0 : Quad) ≠ c + a := by decide
          rw [dirac_apply, if_neg (h a c ha), tmul_zero]
        · intro h
          exact absurd (Finset.mem_univ _) h
      exact e1.trans (e2.trans (inl_apply k (dirac k c)).symm)
    intro x
    exact (LinearMap.congr_fun key x).trans (inl_apply k x)

end Hadic.QuadFun
