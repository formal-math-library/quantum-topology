/-
The two-dimensional theory of a commutative Frobenius algebra and its values on surfaces.
-/
import Canon.Bordism.PartitionFunction
import Canon.Lemmas.FurtherProofs.PushPull.Theory.Characters
import Canon.Lemmas.FurtherProofs.PushPull.Theory.Operations
import Canon.Lemmas.FurtherProofs.PushPull.Theory.Pairing

/-!
# The theory of a commutative Frobenius algebra

A commutative Frobenius algebra `A` with handle element `H` is the value on the circle of a
two-dimensional theory.  A closed surface of genus `g` goes to the trace of `H ^ g`, and the
characters of `A` give the values of the theory on the surfaces with outgoing circles.

## Main results

* `BordismB.exists_theory`: this theory and its values.
-/

open CategoryTheory MonoidalCategory FrobeniusAlgebra
open PiTensorProduct (tprod)
open scoped TensorProduct

universe u v

noncomputable section

namespace BordismB

/-- **The theory of a commutative Frobenius algebra** `A` with handle element `H`.  Its value on the
circle is `A`, and a closed surface of genus `g` goes to the trace of `H ^ g`.  On the value of a
surface of genus `g` with `m + 1` outgoing circles, a tuple of different characters of `A` vanishes,
and one character `χ` repeated is `χ (H ^ (g + m))` times the values on the incoming circles. -/
theorem exists_theory (k : Type u) [CommRing k] (A : Type u) [CommRing A] [Algebra k A]
    [Coalgebra k A] [FrobeniusAlgebra k A] :
    ∃ (R : TQFT 1 (ModuleCat.{u} k)) (ψ : A ≃ₗ[k] R.obj circle),
      ψ 1 = R.circleUnit 1 ∧ (∀ a b, ψ (a * b) = R.circleMul (ψ a ⊗ₜ ψ b)) ∧
      (∀ a, R.circleCounit (ψ a) = Coalgebra.counit a) ∧
      (∀ (g : ℕ) (W : BordismB (𝟙_ (ClosedOrientedManifold 1)) (𝟙_ (ClosedOrientedManifold 1))),
        Surface.IsOfType W.carrier g 0 0 →
          R.partitionFunction W = Coalgebra.counit (handleElement k A ^ g)) ∧
      ∀ (g b p m : ℕ)
        (W : BordismB (BraidRep.tensorPow circle p) (BraidRep.tensorPow circle (m + 1))),
        Surface.IsOfType W.carrier g b 0 →
        ∀ (K : Type v) [CommRing K] [IsDomain K] [Algebra k K] (χ : Fin (m + 1) → A →ₐ[k] K)
          (a : Fin p → A) [Decidable (∀ i, χ i = χ 0)],
          characterPow χ (R.operationOn ψ W (tprod k a)) =
            if ∀ i, χ i = χ 0 then χ 0 (handleElement k A ^ (g + m) * ∏ i, a i) else 0 := by
  refine ⟨stateSumTQFT genusData k A, (stateSumCircleEquiv k A).symm, ?_, fun a b => ?_,
    fun a => ?_, fun g W hW => ?_, fun g b p m W hW K _ _ _ χ a _ => ?_⟩
  · exact (LinearEquiv.symm_apply_eq _).2 ((LinearMap.congr_fun
      (stateSumCircleEquiv_comp_stateSumMap_disc genusData k A) 1).trans
        (map_one (algebraMap k A))).symm
  · refine (LinearEquiv.symm_apply_eq _).2 (Eq.trans ?_ (LinearMap.congr_fun
      (stateSumCircleEquiv_comp_stateSumMap_pants genusData k A)
        ((stateSumCircleEquiv k A).symm a ⊗ₜ (stateSumCircleEquiv k A).symm b)).symm)
    simp
  · exact (stateSumTQFT_circleCounit_apply genusData k A _).trans
      (congrArg _ (LinearEquiv.apply_symm_apply _ _))
  · have := hW.connectedSpace
    have : IsEmpty (ConnectedComponents (ClosedOrientedManifold.empty 1).carrier) :=
      isEmpty_connectedComponents_empty
    let _ : Unique (ConnectedComponents W.carrier) := Classical.choice (nonempty_unique _)
    have h := stateSum_of_isEmpty k A W.compIn W.compOut (genusData.genus W) isEmptyElim
    unfold TQFT.partitionFunction
    rw [η_stateSumTQFT]
    refine Eq.trans ?_ (h.trans ?_)
    · refine congrArg (fun x => PiTensorProduct.isEmptyEquiv _ (stateSum k A W.compIn W.compOut
        (genusData.genus W) x)) ?_
      exact (stateSumUnitEquiv_apply (1 : k)).trans
        ((one_smul _ _).trans (congrArg _ (Subsingleton.elim _ _)))
    · rw [show genusData.genus W default = g from genus_eq_of_isOfType W hW default]
      simp
  · have := hW.connectedSpace
    let _ : Unique (ConnectedComponents W.carrier) := Classical.choice (nonempty_unique _)
    classical
    rw [operationOn_stateSumTQFT, characterPow_stateSum _ _ _ χ 0 a, Fintype.card_fin,
      Nat.add_sub_cancel, show genusData.genus W default = g from genus_eq_of_isOfType W hW default]
    congr

end BordismB
