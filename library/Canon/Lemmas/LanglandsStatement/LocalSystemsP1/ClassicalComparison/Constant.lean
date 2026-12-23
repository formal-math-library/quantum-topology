/-
The constant family of trivial torsors.
-/
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ClassicalComparison.ToFamily

/-!
# The constant family

The trivial torsors, with the maps that keep the trivialisations, are a family over every class
of points.

## Main definitions

* `LanglandsStatement.ProjectiveLine.TorsorFamily.constant`
-/

noncomputable section

open CategoryTheory DerivedGeometry DerivedGeometry.DeRhamLine DerivedGeometry.DeRhamLine.LinePoint
open HopfAlgebra HopfAlgebra.AffineTorsor
open scoped TensorProduct

universe u

namespace LanglandsStatement.ProjectiveLine.TorsorFamily

variable {k : Type u} [Field k] (H : Type u) [CommRing H] [HopfAlgebra k H]
  (R : Type u) [CommRing R] [Algebra k R] (E : ObjectProperty (LinePoint k))

/-- The map of trivial torsors that keeps the trivialisation. -/
theorem existsUnique_constantMap {B C : Type u} [CommRing B] [Algebra k B] [CommRing C]
    [Algebra k C] (χ : B →ₐ[k] C) :
    ∃! e : AffineTorsor.Hom χ (AffineTorsor.trivial k H B) (AffineTorsor.trivial k H C),
      e.mapTrivialisation (trivialisation k H B) = trivialisation k H C :=
  let ⟨e, he⟩ := exists_hom_trivial χ (trivialisation k H C)
  ⟨e, he, fun _ h ↦ hom_trivial_ext (h.trans he.symm)⟩

/-- **The constant family.** -/
def constant : TorsorFamily H R E where
  torsor z := AffineTorsor.trivial k H (R ⊗[k] z.obj.alg)
  isLocallyTrivial _ := AffineTorsor.isLocallyTrivial_trivial _
  map f := (existsUnique_constantMap H (valuesMap R f.hom)).choose
  map_id z := by
    let T := AffineTorsor.trivial k H (R ⊗[k] z.obj.alg)
    have h := (existsUnique_constantMap H (valuesMap R (𝟙 z : z ⟶ z).hom)).choose_spec.2
      ⟨AlgHom.id k T.A, (AffineTorsor.Hom.id T).isEquivariant, fun x ↦
        (congrArg (algebraMap (R ⊗[k] z.obj.alg) T.A)
          (ChartConnection.valuesMap_id z.obj x)).symm⟩
      (AffineTorsor.Hom.ext (AlgHom.id_comp _))
    exact congrArg AffineTorsor.Hom.toAlgHom h.symm
  map_comp {z w v} f g := by
    let e := (existsUnique_constantMap H (valuesMap R f.hom)).choose
    let e' := (existsUnique_constantMap H (valuesMap R g.hom)).choose
    have he := congrArg AffineTorsor.Hom.toAlgHom
      (existsUnique_constantMap H (valuesMap R f.hom)).choose_spec.1
    have he' := congrArg AffineTorsor.Hom.toAlgHom
      (existsUnique_constantMap H (valuesMap R g.hom)).choose_spec.1
    have h := (existsUnique_constantMap H (valuesMap R (f ≫ g).hom)).choose_spec.2
      (e'.comp e (ChartConnection.valuesMap_comp f.hom g.hom))
      (AffineTorsor.Hom.ext ((AlgHom.comp_assoc _ _ _).trans
        ((congrArg e'.toAlgHom.comp he).trans he')))
    exact congrArg AffineTorsor.Hom.toAlgHom h.symm

end LanglandsStatement.ProjectiveLine.TorsorFamily

end
