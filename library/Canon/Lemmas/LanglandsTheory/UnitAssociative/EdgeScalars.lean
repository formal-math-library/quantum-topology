import Canon.DerivedGeometry.DG.HomologyModule
import Canon.DerivedGeometry.DG.ZeroHomologyMap
import Canon.Lemmas.LanglandsTheory.UnitAssociative.FieldFree
import Canon.Lemmas.LanglandsTheory.UnitAssociative.UnaryClasses

/-!
# Scalars along edges of the family of modules

The map of algebras of an edge only depends on its edge of algebras, so over a degenerate one it
is an isomorphism, and the maps on homology at positions with one input reach all multiples.

## Main results

* `LanglandsTheory.isIso_algHom_of_toAlgebra_eq`, `LanglandsTheory.isIso_algHom_of_constant`;
* `LanglandsTheory.unaryClass_smul`, `LanglandsTheory.exists_unaryClass_smul_eq`.
-/

universe u

open CategoryTheory Opposite DerivedGeometry DerivedGeometry.Koszul CommDGAlgCat Simplicial
  InfinityCat

noncomputable section

namespace LanglandsTheory

variable {k : Type u} [CommRing k]

/-- The map of algebras of an edge only depends on its edge of algebras. -/
theorem isIso_algHom_of_toAlgebra_eq {e e' : (moduleFamily k) _⦋1⦌}
    (h : (moduleFamilyToAlgebra k).app _ e = (moduleFamilyToAlgebra k).app _ e')
    (h' : IsIso (moduleEdgeMap e').algHom) : IsIso (moduleEdgeMap e).algHom := by
  let Q : (DGAlgebra k) _⦋1⦌ → Prop := fun S =>
    IsIso ((((CoherentNerve.underlying
      (show EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 2)))
        (semifreeAlgebras k).Obj from S)).map
      (CoherentNerve.edgePath (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2)))).1.app
        (op ⦋0⦌)))
  exact (congrArg Q h).mpr h'

/-- Transport along equalities keeps isomorphisms of algebras, both ways. -/
theorem isIso_algHom_conj {A B A' B' : ModuleTuple.{u} k} (p : A = A') (q : B' = B)
    (G : A' ⟶ B') : IsIso (eqToHom p ≫ G ≫ eqToHom q).algHom ↔ IsIso G.algHom := by
  subst p q
  simp

/-- **Over a degenerate edge of algebras the map of algebras is an isomorphism.** -/
theorem isIso_algHom_of_constant {v w : (moduleFamily k) _⦋0⦌} (φ : SSet.Edge v w)
    (hA : (moduleFamilyToAlgebra k).app _ φ.edge =
      (DGAlgebra k).σ 0 ((moduleFamilyToAlgebra k).app _ v)) :
    IsIso (levelEdgeMap φ).algHom := by
  have h₀ : (moduleFamilyToAlgebra k).app _ ((moduleFamily k).σ 0 v) =
      (DGAlgebra k).σ 0 ((moduleFamilyToAlgebra k).app _ v) :=
    SSet.σ_naturality_apply (moduleFamilyToAlgebra k) 0 v
  have hid : IsIso (moduleEdgeMap ((moduleFamily k).σ 0 v)).algHom := by
    refine (isIso_algHom_conj (congrArg vertexTuple (SSet.Edge.id v).src_eq).symm
      (congrArg vertexTuple (SSet.Edge.id v).tgt_eq) _).1 ?_
    change IsIso (levelEdgeMap (SSet.Edge.id v)).algHom
    rw [levelEdgeMap_id]
    exact inferInstanceAs (IsIso (𝟙 _))
  refine (isIso_algHom_conj _ _ _).2 ?_
  exact isIso_algHom_of_toAlgebra_eq (hA.trans h₀.symm) hid

/-- The map on homology in degree zero of an isomorphism is surjective. -/
theorem surjective_zeroHomologyMap {A B : CommDGAlgCat.{u} k} (f : A ⟶ B) [IsIso f] :
    Function.Surjective (zeroHomologyMap f) := by
  intro r
  obtain ⟨s, rfl⟩ : ∃ s, toZeroHomology B s = r := Ideal.Quotient.mk_surjective r
  refine ⟨toZeroHomology A (zeroCyclesMap (inv f) s), ?_⟩
  rw [zeroHomologyMap_toZeroHomology]
  refine congrArg (toZeroHomology B) (Subtype.ext ?_)
  exact congrArg (fun g : B ⟶ B => g.hom.toAlgHom s.1) (IsIso.inv_hom_id f)

variable {A B : ModuleTuple.{u} k} (G : A ⟶ B) {i : Fin A.index.card} {j : Fin B.index.card}
  (hi : fibre G.indexHom j = {i}) {n : ℤ}

/-- The map on homology at a position with one input is semilinear. -/
theorem unaryClass_smul (r : A.alg.zeroHomology) (x : (A.obj i).homology n) :
    unaryClass G j hi n (r • x) = zeroHomologyMap G.algHom r • unaryClass G j hi n x := by
  obtain ⟨s, rfl⟩ : ∃ s, toZeroHomology A.alg s = r := Ideal.Quotient.mk_surjective r
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [zeroHomologyMap_toZeroHomology, unaryClass_mk_positionHom]
  refine (unaryClass_mk_positionHom G hi ⟨s.1 • z.1, scalar_smul_mem_cycles s z.2⟩).trans ?_
  refine congrArg QuotientAddGroup.mk (Subtype.ext ?_)
  exact (ModuleTuple.unaryPart G rfl hi).toLinearMap.map_smul s.1 z.1

/-- If the map of algebras is onto in degree zero it reaches all multiples. -/
theorem exists_unaryClass_smul_eq (h : Function.Surjective (zeroHomologyMap G.algHom))
    (s : B.alg.zeroHomology) (x : (A.obj i).homology n) :
    ∃ t : A.alg.zeroHomology, unaryClass G j hi n (t • x) = s • unaryClass G j hi n x := by
  obtain ⟨t, rfl⟩ := h s
  exact ⟨t, unaryClass_smul G hi t x⟩

end LanglandsTheory

end
