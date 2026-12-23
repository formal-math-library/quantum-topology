import Canon.InfinityCat.AlgebraObjects
import Canon.Lemmas.InfinityCat.Monadicity.MonadOfAdjunction
import Canon.Lemmas.LanglandsSpectral.SL.UnitAlgebraSection

/-!
# The family of commutative algebras in modules over semifree algebras

A commutative algebra in the modules over a semifree algebra is a family of tuples on pointed
finite sets that sends inert edges to coCartesian edges.  These form a simplicial set over
semifree algebras, and the algebras over themselves are a section of it.  An arrow of it to a
value of the section is an algebra map to the pushforward of the structure sheaf of an affine.

## Main definitions and results

* `LanglandsSpectral.algebraFamily k`, with `algebraFamilyProj`, `algebraFamilyForget`.
* `LanglandsSpectral.unitAlgebras k`: the section.
* `LanglandsSpectral.connectiveAlgebras k`: the algebras with connective underlying module.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
  DerivedGeometry InfinityCat

noncomputable section

namespace LanglandsSpectral

variable (k : Type u) [CommRing k]

/-- The families on pointed finite sets with coCartesian values on inert edges. -/
def inertFamilies : Set (((ihom NFin.{u + 1}).obj (moduleFamily k)) _⦋0⦌) :=
  {s | ∀ e, NFin.IsInertEdge e →
    IsCoCartesianEdge (moduleFamilyProj k) (((homVertexEquiv _ _).symm s).app _ e)}

/-- The family over semifree algebras of the commutative algebras in modules over them. -/
def algebraFamily : ((ihom NFin.{u + 1}).obj (moduleFamily k) ⊗ DGAlgebra k).Subcomplex where
  obj d := {x | (fst _ _ ≫ (ihom NFin.{u + 1}).map (moduleFamilyProj k)).app d x =
      (snd _ _ ≫ MonoidalClosed.curry (β_ NFin.{u + 1} (DGAlgebra k)).hom).app d x ∧
    (fst ((ihom NFin.{u + 1}).obj (moduleFamily k)) (DGAlgebra k)).app d x ∈
      (InfinityCat.fullSubcomplex _ (inertFamilies k)).obj d}
  map {d d'} φ x hx := by
    refine ⟨?_, ?_⟩
    · rw [NatTrans.naturality_apply, NatTrans.naturality_apply, hx.1]
    · rw [NatTrans.naturality_apply]
      exact (InfinityCat.fullSubcomplex _ (inertFamilies k)).map φ hx.2

/-- The algebra of scalars. -/
abbrev algebraFamilyProj : (algebraFamily k : SSet.{u + 1}) ⟶ DGAlgebra k :=
  (algebraFamily k).ι ≫ snd _ _

/-- The underlying module. -/
abbrev algebraFamilyForget : (algebraFamily k : SSet.{u + 1}) ⟶ moduleFamily k :=
  (algebraFamily k).ι ≫ fst _ _ ≫ evalVertex (moduleFamily k) (NFin.pt.{u + 1} 1)

/-- The algebras whose underlying module is connective. -/
def connectiveAlgebras : Set ((algebraFamily k : SSet.{u + 1}) _⦋0⦌) :=
  {B | ∀ a, ∀ i : ℤ, i < 0 →
    ((tupleOf ((algebraFamilyForget k).app _ B)).obj a).toDGModule.HomologyVanishes i}

variable [Algebra ℚ k]

/-- The algebras over themselves are in the family. -/
theorem range_unitAlgebras_le :
    Subcomplex.range (lift (MonoidalClosed.curry
      ((β_ NFin.{u + 1} (DGAlgebra k)).hom ≫ UnitPower.section_ k)) (𝟙 (DGAlgebra k))) ≤
      algebraFamily k := by
  let c := MonoidalClosed.curry ((β_ NFin.{u + 1} (DGAlgebra k)).hom ≫ UnitPower.section_ k)
  have h₁ : lift c (𝟙 (DGAlgebra k)) ≫ fst _ _ ≫ (ihom NFin.{u + 1}).map (moduleFamilyProj k) =
      lift c (𝟙 (DGAlgebra k)) ≫ snd _ _ ≫
        MonoidalClosed.curry (β_ NFin.{u + 1} (DGAlgebra k)).hom := by
    rw [lift_fst_assoc, lift_snd_assoc, Category.id_comp, ← MonoidalClosed.curry_natural_right,
      Category.assoc, UnitPower.section_comp_proj, Category.comp_id]
  rintro d _ ⟨R, rfl⟩
  refine show _ ∧ _ from ⟨?_, ?_⟩
  · have h := ConcreteCategory.congr_hom (NatTrans.congr_app h₁ d) R
    rw [NatTrans.comp_app, NatTrans.comp_app (lift c _), ConcreteCategory.comp_apply,
      ConcreteCategory.comp_apply] at h
    exact h
  · intro v
    show ((ihom NFin.{u + 1}).obj (moduleFamily k)).map v.op (c.app d R) ∈ inertFamilies k
    rw [← NatTrans.naturality_apply]
    generalize (DGAlgebra k).map v.op R = A
    intro e _
    rw [Monadicity.homVertexEquiv_symm_curry_app, NatTrans.comp_app, NatTrans.comp_app,
      ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
    exact UnitPower.isCoCartesianEdge_section _

/-- The algebras over themselves, as a section of the family. -/
def unitAlgebras : DGAlgebra k ⟶ (algebraFamily k : SSet.{u + 1}) :=
  Subcomplex.lift _ (range_unitAlgebras_le k)

/-- It is a section. -/
theorem unitAlgebras_comp_proj : unitAlgebras k ≫ algebraFamilyProj k = 𝟙 _ := by
  rw [unitAlgebras, algebraFamilyProj, Subcomplex.lift_ι_assoc, lift_snd]

end LanglandsSpectral
