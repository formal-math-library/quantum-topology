/-
Equivalences of torsion cohomology pass to filtered colimits.
-/
import Canon.Lemmas.StatementNotions.EtaleCohomology.LocalEquiv

/-!
# Equivalences and filtered colimits

If the base change of a homomorphism `A → A'` to certain `A`-algebras is an equivalence of torsion
cohomology, so is its base change to filtered colimits of them.
-/

universe u v

open CategoryTheory TensorProduct

namespace StatementNotions.EtaleCohomology

/-- Exactness of complexes of flasque functors passes to filtered colimits. -/
theorem FunctorComplex.isExactAt_of_ind {A : Type u} [CommRing A]
    {G : FunctorComplex.{v} (CommAlgCat.{u} A)} (hG : ∀ n, IsFlasque (G.X n)) {n : ℤ}
    {P : ObjectProperty (CommAlgCat.{u} A)} (hP : ∀ E, P E → G.IsExactAt n E) {C : CommAlgCat.{u} A}
    (hC : ObjectProperty.ind.{u} P C) : G.IsExactAt n C := fun x hx => by
  obtain ⟨I, _, _, D, hD⟩ := hC
  have := (hG (n + 1)).preservesFilteredColimits
  have := (hG (n + 1 + 1)).preservesFilteredColimits
  obtain ⟨i, y, rfl⟩ := exists_map_eq_of_isColimit D.isColimit x
  obtain ⟨j, f, hf⟩ := exists_map_eq_zero_of_isColimit D.isColimit (F := G.X (n + 1 + 1))
    (y := G.d _ _ y) ((G.d_map _ _ y).symm.trans hx)
  obtain ⟨w, hw⟩ := hP _ (hD j) (G.map _ (D.diag.map f) y) ((G.d_map _ _ y).trans hf)
  refine ⟨G.map _ (D.ι.app j) w, ?_⟩
  rw [G.d_map, hw, ← G.map_comp, D.w]
  rfl

namespace FlasqueComplex

open FunctorComplex

variable {k : Type u} [CommRing k] {J : FlasqueComplex.{u, v} k} {N : ℕ} {A A' : Type u}
  [CommRing A] [CommRing A'] [Algebra k A] [Algebra A A']

/-- Equivalences of torsion cohomology pass to filtered colimits. -/
theorem isTorsionEquiv_of_ind {P : ObjectProperty (CommAlgCat.{u} A)}
    (hP : ∀ (E : Type u) [CommRing E] [Algebra A E] [Algebra k E] [IsScalarTower k A E],
      P (.of A E) → J.IsTorsionEquiv N (Algebra.TensorProduct.includeLeft : E →ₐ[k] E ⊗[A] A'))
    {C : Type u} [CommRing C] [Algebra A C] [Algebra k C] [IsScalarTower k A C]
    (hC : ObjectProperty.ind.{u} P (.of A C)) :
    J.IsTorsionEquiv N (Algebra.TensorProduct.includeLeft : C →ₐ[k] C ⊗[A] A') := by
  refine isTorsionEquiv_iff.2 fun n ↦ ?_
  let G := (J.torsionComplex N).restrictScalars A
  have h : (G.cone (toTensorRight (.of A A'))).IsExactAt n (.of A C) :=
    isExactAt_of_ind (isFlasque_cone (G := G)
      (fun n ↦ (J.isFlasque_torsionComplex N n).restrictScalars A) _) (fun E hE => by
      let := ((algebraMap A E).comp (algebraMap k A)).toAlgebra
      have : IsScalarTower k A E := .of_algebraMap_eq' rfl
      exact (isExactAt_cone_iff _).2 ((isTorsionEquiv_iff.1 (hP E hE) n).of_iso
        (restrictScalarsIso A E).symm (restrictScalarsIso A (E ⊗[A] A')).symm rfl)) hC
  have h' : (J.torsionComplex N).IsEquivAt n ((EtaleCohomology.restrictScalars k A).map
    (toObj (toTensorRight (.of A A')) (.of A C))) := (isExactAt_cone_iff _).1 h
  exact h'.of_iso (restrictScalarsIso A C) (restrictScalarsIso A (C ⊗[A] A')) rfl

end FlasqueComplex

end StatementNotions.EtaleCohomology
