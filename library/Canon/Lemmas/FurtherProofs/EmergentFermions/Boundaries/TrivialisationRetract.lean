/-
Trivialisations of a central homomorphism at a retract.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.Trivialisation
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.TrivialisedRetract

/-!
# Trivialisations at a retract

Central trivialisations at a retract that belong to a trivialisation of a central homomorphism are
natural and compatible with tensor products, so they form a trivialisation.

* `FurtherProofs.EmergentFermions.Trivialisation.exists_iso_eq_of_point`
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open FarTopology.Fusion.CentralHomomorphism (toHalfBraided)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions.Trivialisation

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {MA : MonoidalBicategory A}
  {BA : BraidedMonoidalBicategory MA.toTensorAssociator MA.pentagonator MA.associahedron
    MA.tensorUnit MA.twoUnitors} {M : Type u₂} [Bicategory.{w₂, v₂} M] {C : MonoidalBicategory M}
  {K : CentralHomomorphism BA C} {Y Y' : HalfBraided C}

/-- **Trivialisations at a retract.** Central trivialisations at a retract that belong to a
trivialisation of a central homomorphism form one. -/
theorem exists_iso_eq_of_point (L : TensorLaws C) (t : Trivialisation K Y)
    (r : PointRetraction Y Y')
    {u : ∀ b, (K.halfBraiding b).app Y'.obj ≫ Y'.braiding.app (K.obj b) ≅ 𝟙 _}
    (hu : ∀ b, IsCentralTrivialisation (X := (toHalfBraided K).obj b) (Y := Y') (u b))
    (h : ∀ b, SquareComm (squareAfter ((toHalfBraided K).obj b) r.point) (idNat _) (t.iso b).hom
      (u b).hom) : ∃ t' : Trivialisation K Y', t'.iso = u := by
  refine ⟨⟨u, hu, fun f => ?_, fun b b' => ?_⟩, rfl⟩
  · exact squareComm_doubleSquare_of_point r ((toHalfBraided K).map f) (h _) (h _) (t.naturality f)
  · obtain ⟨T, hT, hχ⟩ := t.tensor b b'
    obtain ⟨T', hT'⟩ := exists_isTensorTrivialisation (W := (toHalfBraided K).obj b)
      (W' := (toHalfBraided K).obj b') (Y := Y') (u b) (u b')
    let f : L.tensor.obj ((toHalfBraided K).obj b, (toHalfBraided K).obj b') ⟶
        (toHalfBraided K).obj (MA.tensorObj b b') :=
      ⟨K.χ.hom.app (b, b'), K.tensorLift b b', K.tensorLift_natural b b',
        K.tensorLift_monoidal b b'⟩
    exact ⟨T', hT', squareComm_doubleSquare_of_point r f (hT.squareComm hT' (h b) (h b')) (h _) hχ⟩

end FurtherProofs.EmergentFermions.Trivialisation
