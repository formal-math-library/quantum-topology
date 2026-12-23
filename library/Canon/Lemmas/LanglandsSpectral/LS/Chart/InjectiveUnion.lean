import Canon.Lemmas.InfinityCat.CofinalIso
import Canon.Lemmas.InfinityCat.LeftSectionsUnion
import Canon.Lemmas.LanglandsSpectral.LS.Chart.ConnectedFibres
import Canon.Lemmas.LanglandsSpectral.LS.Chart.InjectiveAlong

/-!
# Points over a union of parts, in a family

The points over a union of two parts, times an index of the family, are the pairs of points over
the parts that agree on the intersection.

## Main results

* `LanglandsSpectral.preimageFstIso`: a part times the index, as a part of the product.
* `LanglandsSpectral.isPullback_precomp_union_whiskerRight`: the pullback square.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open InfinityCat HigherCat HomotopicalAlgebra SSet.modelCategoryQuillen
open SSet (leftFibrations)

noncomputable section

namespace LanglandsSpectral

variable {N L : SSet.{u}}

/-- The simplices of a product over a part of the first factor are the product with that part. -/
def preimageFstIso (S : N.Subcomplex) (L : SSet.{u}) :
    (S.preimage (fst N L) : SSet.{u}) ≅ (S : SSet.{u}) ⊗ L where
  hom := { app := fun _ => ↾fun x => (⟨x.1.1, x.2⟩, x.1.2)
           naturality := fun _ _ _ => rfl }
  inv := { app := fun _ => ↾fun y => ⟨(y.1.1, y.2), y.1.2⟩
           naturality := fun _ _ _ => rfl }

variable {B X : SSet.{u}}

/-- **Points over a union, in a family, are compatible pairs of points over the parts.** -/
theorem isPullback_precomp_union_whiskerRight (q : X ⟶ B) {A C : N.Subcomplex} (hAC : A ⊔ C = ⊤)
    (Φ : N ⊗ L ⟶ B)
    (hA : (SSet.Subcomplex.homOfLE (inf_le_left : A ⊓ C ≤ A) ▷ L) ≫ (A.ι ▷ L) ≫ Φ =
      ((A ⊓ C).ι ▷ L) ≫ Φ)
    (hC : (SSet.Subcomplex.homOfLE (inf_le_right : A ⊓ C ≤ C) ▷ L) ≫ (C.ι ▷ L) ≫ Φ =
      ((A ⊓ C).ι ▷ L) ≫ Φ) :
    IsPullback (mapOver.precomp (A.ι ▷ L) (rfl : (A.ι ▷ L) ≫ Φ = _) q)
      (mapOver.precomp (C.ι ▷ L) (rfl : (C.ι ▷ L) ≫ Φ = _) q)
      (mapOver.precomp (SSet.Subcomplex.homOfLE (inf_le_left : A ⊓ C ≤ A) ▷ L) hA q)
      (mapOver.precomp (SSet.Subcomplex.homOfLE (inf_le_right : A ⊓ C ≤ C) ▷ L) hC q) := by
  let A' := A.preimage (fst N L)
  let C' := C.preimage (fst N L)
  have hAC' : A' ⊔ C' = ⊤ := by
    ext n x
    exact ⟨fun _ => trivial, fun _ => (show x.1 ∈ (A ⊔ C).obj n by rw [hAC]; trivial)⟩
  have sq := mapOver.isPullback_precomp_union q Φ hAC'
    (rfl : SSet.Subcomplex.homOfLE (inf_le_left : A' ⊓ C' ≤ A') ≫ A'.ι ≫ Φ = (A' ⊓ C').ι ≫ Φ)
    (rfl : SSet.Subcomplex.homOfLE (inf_le_right : A' ⊓ C' ≤ C') ≫ C'.ι ≫ Φ = (A' ⊓ C').ι ≫ Φ)
  let eI : ((A' ⊓ C' : _) : SSet.{u}) ≅ ((A ⊓ C : N.Subcomplex) : SSet.{u}) ⊗ L :=
    preimageFstIso (A ⊓ C) L
  refine sq.of_iso (Iso.refl _)
    (mapOver.precompIso (preimageFstIso A L) (rfl : _ ≫ (A.ι ▷ L) ≫ Φ = A'.ι ≫ Φ) q).symm
    (mapOver.precompIso (preimageFstIso C L) (rfl : _ ≫ (C.ι ▷ L) ≫ Φ = C'.ι ≫ Φ) q).symm
    (mapOver.precompIso eI (rfl : _ ≫ ((A ⊓ C).ι ▷ L) ≫ Φ = (A' ⊓ C').ι ≫ Φ) q).symm
    ?_ ?_ ?_ ?_ <;>
  · rw [Iso.symm_hom, Iso.comp_inv_eq]
    simp only [mapOver.precompIso, Iso.refl_hom, Category.id_comp, Category.assoc]
    rfl

/-- A restriction to one part of a union is injective on components when restriction of the other
part to the intersection has connected fibres. -/
theorem injectiveAlong_union {W : Over B} (hW : leftFibrations W.hom) {A C : N.Subcomplex}
    (hAC : A ⊔ C = ⊤) (Φ : N ⊗ L ⟶ B)
    (h : ∀ b : (Δ[0] : SSet.{u}) ⟶ mapOver (((A ⊓ C).ι ▷ L) ≫ Φ) W.hom,
      Subsingleton (SSet.π₀ (pullback
        (mapOver.precomp (SSet.Subcomplex.homOfLE (inf_le_left : A ⊓ C ≤ A) ▷ L)
          (by rw [← comp_whiskerRight_assoc, SSet.Subcomplex.homOfLE_ι] :
            _ ≫ (A.ι ▷ L) ≫ Φ = ((A ⊓ C).ι ▷ L) ≫ Φ) W.hom) b))) :
    InjectiveAlong W (C.ι ▷ L) Φ := by
  have := hW.kanComplex_mapOver Φ
  have := hW.kanComplex_mapOver ((C.ι ▷ L) ≫ Φ)
  have := hW.kanComplex_mapOver ((A.ι ▷ L) ≫ Φ)
  have := hW.kanComplex_mapOver (((A ⊓ C).ι ▷ L) ≫ Φ)
  have : Mono (SSet.Subcomplex.homOfLE (inf_le_left : A ⊓ C ≤ A) ▷ L) :=
    mono_whiskerRight' _
  have := hW.fibration_precomp (SSet.Subcomplex.homOfLE (inf_le_left : A ⊓ C ≤ A) ▷ L)
    (by rw [← comp_whiskerRight_assoc, SSet.Subcomplex.homOfLE_ι] :
      _ ≫ (A.ι ▷ L) ≫ Φ = ((A ⊓ C).ι ▷ L) ≫ Φ)
  exact injective_mapπ₀_of_isPullback
    (isPullback_precomp_union_whiskerRight W.hom hAC Φ _
      (by rw [← comp_whiskerRight_assoc, SSet.Subcomplex.homOfLE_ι])).flip h

end LanglandsSpectral

end
