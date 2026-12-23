/-
The fermion as an endomorphism of the odd object.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.Odd

/-!
# The fermion at the odd object

* `FurtherProofs.EmergentFermions.oddMarkHom`: the fermion as an endomorphism of the odd object in
  the centre of the marked objects.
-/

universe w v u

open CategoryTheory Bicategory FarTopology.Fusion

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {D : Type u} [Bicategory.{w, v} D] {MD : MonoidalBicategory D} {U : CentreUnit MD}
  {s : (unitBraided U).obj ⟶ (unitBraided U).obj} (μ : s ≫ s ≅ 𝟙 (unitBraided U).obj)
  [∀ a b : D, Preadditive (a ⟶ b)] {k : Type*} [Field k] [∀ a b : D, Linear k (a ⟶ b)]
  (hD : MD.IsLinear k) (hs : ∀ θ, (MD.tensorUnit.endSwap θ s s).hom = -𝟙 (s ≫ s))

/-- **The fermion is an endomorphism of the odd object** in the centre of the marked objects: its
cells are the marks. -/
def oddMarkHom : oddBraided μ hD ⟶ oddBraided μ hD where
  hom := ⟨s, by
    have := hD.toLocallyLinear
    exact CellsCommute.neg (k := k) (mem_unitMark μ hs)⟩
  cell x := Restriction.iso x.mark.1
  natural f := Restriction.Cell.ext (Restriction.Hom.mem f)
  monoidal x y := Restriction.Cell.ext (exists_cellsPaste _ _ x.mark.1 y.mark.1).choose_spec

end FurtherProofs.EmergentFermions
