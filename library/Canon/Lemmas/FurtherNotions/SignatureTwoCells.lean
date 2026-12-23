/-
Two 2-cells of the componentwise-signature bordism bicategory with one class of bordisms.
-/
import Canon.Bordism.SignatureBicategory
import Canon.Lemmas.Bordism.SignatureClosed
import Canon.Lemmas.Bordism.SignatureEmpty
import Canon.Lemmas.Bordism.SignatureInvariance
import Canon.Lemmas.Bordism.SignatureQuadric
import Canon.Lemmas.BordismPresentation.Signature.UnitObject
import Canon.Lemmas.Manifold.Orientation.OpensTop

/-!
# Different 2-cells with one class of bordisms

Real projective three-space bounds connected 4-manifolds of signatures `1` and `-1`.  So two
different 2-cells on the identity of the unit object of the componentwise-signature bordism
bicategory have the same class of 3-dimensional bordisms.

## Main result

* `FurtherNotions.exists_twoCells_of_bordismClass_eq`: these 2-cells.
-/

open CategoryTheory BordismB Bordism Set
open scoped Manifold ContDiff

namespace FurtherNotions

/-- **The class of bordisms does not determine the 2-cell.** -/
theorem exists_twoCells_of_bordismClass_eq (B : ComponentwiseSignatureBordismBicategory) :
    ∃ η η' : 𝟙 B.toSymMonBicat.monoidal.tensorUnit.unit ⟶
        𝟙 B.toSymMonBicat.monoidal.tensorUnit.unit,
      (B.hom₂ η).bordismClass = (B.hom₂ η').bordismClass ∧ η ≠ η' := by
  have : IsEmpty (B.hom (𝟙 B.toSymMonBicat.monoidal.tensorUnit.unit)).closed.carrier := by
    obtain ⟨-, -, e, -⟩ := B.bicategoryCells.hom_id B.toSymMonBicat.monoidal.tensorUnit.unit
    exact ⟨fun p => (BordismPresentation.Signature.isEmpty_bounding_unit B).elim
      (e.symm ((B.hom (𝟙 _)).boundaryIncl p)).2⟩
  obtain ⟨o, W, W', hW, hW', hs, hs'⟩ := SignatureQuadric.exists_bounding
  have hP : ConnectedSpace SignatureQuadric.Projective :=
    inferInstanceAs (ConnectedSpace Skein.RP3.Space)
  have hcw : ∀ V : Bounding ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) SignatureQuadric.Projective o,
      ConnectedSpace V.carrier →
      IsComponentwise fun p => V.collar (Manifold.halfLineMk 0, p) := fun V _ =>
    ⟨fun w => ⟨hP.toNonempty.some, by
        rw [PreconnectedSpace.connectedComponent_eq_univ]
        exact mem_univ _⟩,
      fun x y _ => by
        rw [PreconnectedSpace.connectedComponent_eq_univ]
        exact mem_univ _⟩
  have htop : ∀ (V : Bounding ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) SignatureQuadric.Projective o) (n t : ℤ),
      (∀ r, Manifold.IsSignature 1 V.orientation r ↔ r = n) →
      (Manifold.IsSignature 1 (V.orientation.restrictOpens ⊤) t ↔ t = n) := fun V n t hV => by
    refine ⟨fun h => (hV t).1 (h.map_diffeomorph
      (Manifold.diffeomorphOpensTop ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡∂ (1 + 1)))) V.carrier ∞).symm
      (V.orientation.restrictOpens_preserves ⊤) rfl), ?_⟩
    rintro rfl
    exact ((hV t).2 rfl).map_diffeomorph _ V.orientation.preserves_diffeomorphOpensTop rfl
  refine ⟨B.hom₂.symm (CSig.TwoClass.mk (CSig.TwoHom.ofClosed _ _ SignatureQuadric.Projective o W
      (hcw W hW))), B.hom₂.symm (CSig.TwoClass.mk (CSig.TwoHom.ofClosed _ _
      SignatureQuadric.Projective o W' (hcw W' hW'))), ?_, fun h => ?_⟩
  · simp only [Equiv.apply_symm_apply]
    rfl
  · have h1 := (CSig.TwoClass.isSignature_iff_of_mk_eq_mk (B.hom₂.symm.injective h)).1
      ((htop W 1 1 hs).2 rfl)
    exact absurd ((htop W' (-1) 1 hs').1 h1) (by decide)

end FurtherNotions
