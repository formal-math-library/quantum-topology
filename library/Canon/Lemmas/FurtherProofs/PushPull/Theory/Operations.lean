/-
The operations of surfaces in the state sum theory of a commutative Frobenius algebra.
-/
import Canon.Lemmas.Bordism.StateSumTQFT
import Canon.Lemmas.Bordism.TwoDim.OperationOn
import Canon.Lemmas.TensorCat.Coordinate

/-!
# Operations of the state sum theory

The state sum theory of a commutative Frobenius algebra `A` has the value `A` on the circle.  Its
operation for a surface is the state sum of the components of this surface.

## Main definitions

* `BordismB.circlesEquiv`: the numbers of the components of several circles.

## Main results

* `BordismB.operationOn_stateSumTQFT`: the operation of a surface.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal
open PiTensorProduct (tprod)
open scoped TensorProduct

universe u

noncomputable section

namespace BordismB

variable (G : GenusData) (k : Type u) [CommRing k] (A : Type u) [CommRing A] [Algebra k A]
  [Coalgebra k A] [FrobeniusAlgebra k A]

/-- Numbers from zero for one component followed by others. -/
theorem bijective_elim_zero_succ {n : ℕ} {C D : Type*} [Unique C] (e : D ≃ Fin n) :
    Function.Bijective (Sum.elim (fun _ : C => (0 : Fin (n + 1))) fun c => (e c).succ) := by
  refine ⟨?_, fun i => Fin.cases ⟨.inl default, rfl⟩ (fun i => ⟨.inr (e.symm i), by simp⟩) i⟩
  rintro (x | x) (y | y) h
  · rw [Subsingleton.elim x y]
  · exact absurd h (Fin.succ_ne_zero _).symm
  · exact absurd h (Fin.succ_ne_zero _)
  · rw [e.injective (Fin.succ_injective _ h)]

/-- **The components of `n` circles** are numbered in their order. -/
def circlesEquiv : (n : ℕ) → ConnectedComponents (BraidRep.tensorPow circle n).carrier ≃ Fin n
  | 0 =>
    have : IsEmpty (ConnectedComponents (BraidRep.tensorPow circle 0).carrier) :=
      isEmpty_connectedComponents_empty
    Equiv.equivOfIsEmpty _ _
  | n + 1 =>
    have := connectedSpace_circle
    letI : Unique (ConnectedComponents circle.carrier) :=
      ⟨⟨ConnectedComponents.mk (1 : Circle)⟩, fun _ => Subsingleton.elim _ _⟩
    (ClosedOrientedManifold.componentsSumEquiv circle (BraidRep.tensorPow circle n)).trans
      (Equiv.ofBijective _ (bijective_elim_zero_succ (circlesEquiv n)))

/-- The coordinates of the state sum theory on `n` circles. -/
theorem tensorPowEquiv_stateSumTQFT (n : ℕ) (a : Fin n → A) :
    TensorCat.tensorPowEquiv (stateSumTQFT G k A).toFunctor circle n
        (tprod k fun c => a (circlesEquiv n c)) =
      tprod k fun i => (stateSumCircleEquiv k A).symm (a i) := by
  induction n with
  | zero =>
    have h := TensorCat.tensorPowEquiv_zero_ε (stateSumTQFT G k A).toFunctor circle 1
    rw [one_smul] at h
    have : IsEmpty (ConnectedComponents (BraidRep.tensorPow circle 0).carrier) :=
      isEmpty_connectedComponents_empty
    refine Eq.trans (congrArg _ ?_) (h.trans (congrArg _ (Subsingleton.elim _ _)))
    exact ((stateSumUnitEquiv_apply (1 : k)).trans
      ((one_smul _ _).trans (congrArg _ (Subsingleton.elim _ _)))).symm
  | succ n ih =>
    have h1 : ∀ x, Sum.elim (fun _ => a 0) (fun c => a (circlesEquiv n c).succ) x =
        a (Sum.elim (fun _ : ConnectedComponents circle.carrier => 0)
          (fun c => (circlesEquiv n c).succ) x) := by
      rintro (x | x) <;> rfl
    have h2 := stateSumTensorEquiv_tmul_tprod (k := k) (M := circle)
      (N := BraidRep.tensorPow circle n) (fun _ => a 0) (fun c => a (circlesEquiv n c).succ)
    have h3 := TensorCat.tensorPowEquiv_succ_μ (stateSumTQFT G k A).toFunctor circle n
      (tprod k fun _ => a 0) (tprod k fun c => a (circlesEquiv n c).succ)
    rw [ih fun i => a i.succ] at h3
    refine Eq.trans (congrArg _ ?_) (h3.trans ?_)
    · exact (congrArg _ (funext fun c => (h1 _).symm)).trans h2.symm
    · refine Eq.trans (congrArg (fun x => TensorCat.consEquiv k _ n (x ⊗ₜ[k] _)) ?_)
        ((TensorCat.consEquiv_tmul_tprod k _ n ((stateSumCircleEquiv k A).symm (a 0)) _).trans
          (congrArg _ (funext fun i => ?_)))
      · exact ((LinearEquiv.symm_apply_eq _).2 (stateSumCircleEquiv_tprod _
          (ConnectedComponents.mk (1 : Circle))).symm).symm
      · exact Fin.cases rfl (fun _ => rfl) i

/-- **The operation of a surface** in the state sum theory is the state sum of its components. -/
theorem operationOn_stateSumTQFT {p q : ℕ}
    (W : BordismB (BraidRep.tensorPow circle p) (BraidRep.tensorPow circle q)) :
    (stateSumTQFT G k A).operationOn (stateSumCircleEquiv k A).symm W =
      FrobeniusAlgebra.stateSum k A (fun i => W.compIn ((circlesEquiv p).symm i))
        (fun o => W.compOut ((circlesEquiv q).symm o)) (G.genus W) := by
  have hmap (n : ℕ) (x) : PiTensorProduct.map (fun _ => (stateSumCircleEquiv k A).symm.toLinearMap)
        (PiTensorProduct.reindex k (fun _ => A) (circlesEquiv n) x) =
          TensorCat.coordinate (stateSumTQFT G k A).toFunctor (Iso.refl _) x := by
    refine LinearMap.congr_fun (f := PiTensorProduct.map (fun _ =>
      (stateSumCircleEquiv k A).symm.toLinearMap) ∘ₗ
        (PiTensorProduct.reindex k (fun _ => A) (circlesEquiv n)).toLinearMap)
      (g := (TensorCat.coordinate (stateSumTQFT G k A).toFunctor (Iso.refl _)).toLinearMap)
      (PiTensorProduct.ext (MultilinearMap.ext fun b => ?_)) x
    have h := tensorPowEquiv_stateSumTQFT G k A n fun i => b ((circlesEquiv n).symm i)
    simp only [Equiv.symm_apply_apply] at h
    refine Eq.trans ?_ (h.symm.trans (TensorCat.coordinate_refl _ _).symm)
    exact (congrArg _ (PiTensorProduct.reindex_tprod (circlesEquiv n) b)).trans
      (PiTensorProduct.map_tprod _ _)
  refine LinearMap.ext fun x => ?_
  obtain ⟨y, rfl⟩ := (PiTensorProduct.reindex k (fun _ => A) (circlesEquiv p)).surjective x
  have h1 := LinearMap.congr_fun (FrobeniusAlgebra.reindex_comp_stateSum k A
    (fun i => W.compIn ((circlesEquiv p).symm i)) W.compOut (G.genus W) (circlesEquiv q))
      (PiTensorProduct.reindex k (fun _ => A) (circlesEquiv p) y)
  have h2 := LinearMap.congr_fun (FrobeniusAlgebra.stateSum_comp_reindex k A
    (fun i => W.compIn ((circlesEquiv p).symm i)) W.compOut (G.genus W) (circlesEquiv p)) y
  simp only [Equiv.symm_apply_apply] at h2
  refine Eq.trans ?_ ((congrArg (PiTensorProduct.reindex k (fun _ => A) (circlesEquiv q))
    h2.symm).trans h1)
  have h3 (z : ⨂[k]^q A) : PiTensorProduct.map (fun _ => (stateSumCircleEquiv k A).toLinearMap)
      (PiTensorProduct.map (fun _ => (stateSumCircleEquiv k A).symm.toLinearMap) z) = z := by
    rw [← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
    simp
  refine Eq.trans (congrArg (fun z => PiTensorProduct.map
    (fun _ => (stateSumCircleEquiv k A).toLinearMap) (TensorCat.coordinate
      (stateSumTQFT G k A).toFunctor (Iso.refl _) (((stateSumTQFT G k A).map (Hom.mk W)).hom z)))
        ((LinearEquiv.symm_apply_eq _).2 (hmap p y))) ?_
  exact (congrArg _ (hmap q _).symm).trans (h3 _)

end BordismB
