import Canon.Lemmas.Links2.Proofs.StateSum.SimplicialInvariant
import Canon.Other.Proofs.Lemmas.StateSum.LabelInvariance
import Canon.StateSum.StateSumInvariant

/-!
# The state sum of Barrett and Westbury

The state sum of an oriented singular manifold is computed with a finite family of simple objects,
one from each isomorphism class (`Canon.StateSum.stateSum`), or with a set of such objects
(`StateSum.stateSumInvariant`).  For every finite semisimple spherical category and every oriented
singular manifold with ordered simplices the two numbers are equal, whatever the family and the
set.

## Main results

* `Published2.Links.StateSum.stateSumInvariant_eq`: the two state sums agree.
-/

universe w v u t i

open CategoryTheory MonoidalCategory PreAbstractSimplicialComplex Equiv

namespace Published2.Links.StateSum

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- The members of a complete family of simple objects correspond to the members of any set of
simple objects with one object from each isomorphism class. -/
theorem exists_equiv_of_existsUnique {ι : Type i} [DecidableEq ι] {S : ι → C}
    (hS : Canon.IsCompleteSimpleFamily k S) {J : Set {X : C // IsSimpleObject k X}}
    (hJ : ∀ X : C, IsSimpleObject k X →
      ∃! a : {X : C // IsSimpleObject k X}, a ∈ J ∧ Nonempty (X ≅ (a : C))) :
    ∃ e : ι ≃ J, ∀ i, Nonempty (S i ≅ ((e i : {X : C // IsSimpleObject k X}) : C)) := by
  have hsp := IsSplittingFamily.of_otherComplete hS
  choose f hf hf' using fun i => hJ (S i) (hsp.isSimpleObject i)
  refine ⟨Equiv.ofBijective (fun i => ⟨f i, (hf i).1⟩) ⟨fun i j h => ?_, fun a => ?_⟩,
    fun i => (hf i).2⟩
  · have h' : f i = f j := congrArg Subtype.val h
    obtain ⟨⟨-, ⟨φ⟩⟩, ⟨-, ⟨ψ⟩⟩⟩ := And.intro (hf i) (hf j)
    exact hsp.2.1 i j ⟨φ ≪≫ eqToIso (by rw [h']) ≪≫ ψ.symm⟩
  · obtain ⟨i, ⟨φ⟩⟩ := hsp.exists_iso a.1.2
    refine ⟨i, Subtype.ext ?_⟩
    exact (hf' i a.1 ⟨a.2, ⟨φ.symm⟩⟩).symm

variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [P : Canon.PivotalCategory C] [hC : Canon.IsFiniteSemisimpleSpherical k C]
  {V : Type t} [DecidableEq V] [Fintype V] [LT V] (T : Canon.OrientedSingularManifold V)
  (hrel : ∀ v w : V, T.rel v w ↔ v < w ∧ {v, w} ∈ T.faces)

include hrel in
/-- The state sum of an oriented singular manifold, computed with any set `J` of simple objects
that has one member in each isomorphism class, is the state sum computed with any complete family
`S` of simple objects.  The relation `<` is the order of the simplices; it can be `T.rel`
itself. -/
theorem stateSumInvariant_eq {ι : Type i} [Fintype ι] [DecidableEq ι] {S : ι → C}
    (hS : Canon.IsCompleteSimpleFamily k S) {J : Set {X : C // IsSimpleObject k X}}
    (hJ : ∀ X : C, IsSimpleObject k X →
      ∃! a : {X : C // IsSimpleObject k X}, a ∈ J ∧ Nonempty (X ≅ (a : C))) :
    letI := TensorCat.pivotalEquiv C P
    haveI := ((isFiniteSemisimpleSpherical_iff k C).2 hC).1.1
    StateSum.stateSumInvariant k J (complex T) (positiveOrderings T) =
      Canon.StateSum.stateSum k T S hS := by
  classical
  let Q := TensorCat.pivotalEquiv C P
  have hA : IsAdditiveSpherical k C := ((isFiniteSemisimpleSpherical_iff k C).2 hC).1.1
  obtain ⟨e, he⟩ := exists_equiv_of_existsUnique hS hJ
  have hq (i : ι) : StateSum.sphericalTrace k ((e i : {X : C // IsSimpleObject k X}) : C) (𝟙 _) =
      Canon.qdim k (S i) := by
    rw [← StateSum.qdim_eq_sphericalTrace fun _ => rfl, Canon.qdim, Canon.qdim,
      Canon.catDim_congr (he i).some]
  have hcard : (complex T).vertices.ncard = Fintype.card (T.Simplex 0) := by
    rw [show (complex T).vertices = Set.univ from Set.eq_univ_of_forall T.singleton_mem,
      Set.ncard_univ, Nat.card_eq_fintype_card]
    exact Fintype.card_congr
      { toFun := fun v => ⟨fun _ => v, fun i j h => absurd h (by omega), by
          simpa using T.singleton_mem v⟩
        invFun := fun f => f.1 0
        left_inv := fun v => rfl
        right_inv := fun f => Subtype.ext (funext fun i => by rw [Fin.fin_one_eq_zero i]) }
  unfold StateSum.stateSumInvariant Canon.StateSum.stateSum Canon.StateSum.categoryDimension
    Canon.StateSum.familyDimension
  rw [if_pos ⟨isSingularManifold_complex T, isOrientation_positiveOrderings T, hJ⟩, hcard]
  let eℓ : (T.Simplex 1 → ι) ≃ ((complex T).OrdEdge → J) := (edgeEquiv hrel).arrowCongr e
  congr 1
  · rw [← finsum_comp_equiv e, finsum_eq_sum_of_fintype]
    simp only [hq]
  · rw [← finsum_comp_equiv eℓ, finsum_eq_sum_of_fintype]
    have heℓ (j : T.Simplex 1 → ι) (f : T.Simplex 1) : eℓ j (edgeEquiv hrel f) = e (j f) := by
      simp [eℓ]
    refine Finset.sum_congr rfl fun j _ => congrArg₂ _ ?_ ?_
    · rw [simplicialInvariant_eq hrel]
      refine Canon.StateSum.simplicialInvariant_congr T fun f => ?_
      rw [heℓ]
      exact (he (j f)).some.symm
    · let _ : Fintype (complex T).OrdEdge := Fintype.ofEquiv _ (edgeEquiv hrel)
      rw [finprod_eq_prod_of_fintype, ← (edgeEquiv hrel).prod_comp]
      exact Finset.prod_congr rfl fun f _ => by rw [heℓ, hq]

end Published2.Links.StateSum
