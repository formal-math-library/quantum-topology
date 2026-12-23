import Canon.Lemmas.AdditionalLemmas.SegalCompletion.ArrowRows
import Canon.Lemmas.HigherFusion.Ribbon.Proofs.PictureMaps
import Canon.Lemmas.HigherFusion.Ribbon.Regions.BundleNerve
import Canon.Lemmas.HigherFusion.Ribbon.Regions.Slides

/-!
# Framed pictures are the mapping spaces of solidly framed stratified spaces

In the `∞`-category of solidly framed stratified spaces the maps from `M` to `D` are the points of a
groupoid, in families over simplices: the solidly framed constructible bundles over the 1-simplex
with special fibre `M` and generic fibre `D`, and their isomorphisms.  The framed pictures from a
cell to a standard cell have the homotopy type of this simplicial groupoid.

## Main definitions

* `HigherFusion.bundleSpace J len`: the classifying space of the groupoid of bundles.
* `HigherFusion.pictureToBundleSpace J len`: the bundle of a picture.

## Main results

* `HigherFusion.isWeakEquivalence_pictureToBundleSpace`
-/

open CategoryTheory Simplicial Opposite CobordismProgram.Bisimplicial

noncomputable section

namespace HigherFusion

open ParameterSpace (simplex)

open Region HigherCat

section FibreHomotopy

variable {l : ℕ} {E E' : SSet.{0}} {π : E ⟶ Δ[l]} {π' : E' ⟶ Δ[l]}

/-- Maps that are homotopic over the simplex have the same homotopy class. -/
theorem FibreHomotopic.homotopyClass_eq {a b : E ⟶ E'} (h : FibreHomotopic π π' a b) :
    HomotopyClass.mk a = HomotopyClass.mk b := by
  induction h with
  | rel x y h =>
    obtain ⟨H, -, rfl, rfl⟩ := h
    refine HomotopyClass.mk_eq_of_homotopy { h := H, h₀ := rfl, h₁ := rfl, rel := ?_ }
    ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Homotopy equivalences over the simplex are weak equivalences. -/
theorem IsFibreHomotopyEquivalence.isWeakEquivalence {f : E ⟶ E'}
    (h : IsFibreHomotopyEquivalence π π' f) : IsWeakEquivalence f := by
  obtain ⟨g, -, h₁, h₂⟩ := h.2
  exact isWeakEquivalence_of_homotopyInverse f g h₁.homotopyClass_eq h₂.homotopyClass_eq

end FibreHomotopy

variable (J : Cell) (len : Fin 3 → ℕ)

/-- The classifying space of the simplicial groupoid of solidly framed constructible bundles over
the 1-simplex whose special fibre is the stratified space of a standard cell and whose generic fibre
is that of the cell `J`. -/
abbrev bundleSpace : SSet.{0} :=
  diag.obj (bundleNerve J.region (Cell.standard len).region (simplex 0))

/-- The bundle of a picture. -/
def pictureToBundleSpace : intoSSet J len ⟶ bundleSpace J len :=
  (pictureMaps J len (simplex 0) ≫ precomp J.inclusionMap ≫
    postcomp (Cell.standard len).collapseMap) ≫ toBundleNerve _ _ _ ≫
      AdditionalLemmas.SegalCompletion.toDiag.app
        (bundleNerve J.region (Cell.standard len).region (simplex 0))

/-- **Framed pictures are the mapping spaces of solidly framed stratified spaces**: the pictures
from a cell to a standard cell are, up to weak equivalence, the solidly framed constructible bundles
over the 1-simplex with their isomorphisms. -/
theorem isWeakEquivalence_pictureToBundleSpace :
    IsWeakEquivalence (pictureToBundleSpace J len) := by
  have := isIso_toBundleNerve J.region (Cell.standard len).region (simplex 0)
  exact ((isFibreHomotopyEquivalence_pictureMaps J len _).comp
    (isFibreHomotopyEquivalence_thin J len _)).isWeakEquivalence.comp
      ((isWeakEquivalence_of_isIso _).comp
        (AdditionalLemmas.SegalCompletion.isWeakEquivalence_toDiag
          (isWeakEquivalence_bundleNerve_map _ _ _)))

end HigherFusion

end
