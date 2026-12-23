/-
Isomorphisms between two half-braidings of an object, from objects that cover.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.PointParticles.CoveredCells

/-!
# Isomorphisms between half-braidings of one object

Let `h` and `h'` be half-braidings of an object of a linear monoidal 2-category all of whose objects
are covered by the objects of a family. Isomorphisms from `h` to `h'` at the objects of the family
which commute with the 1-morphisms between them and respect their tensor products extend to all
objects.

* `FurtherProofs.EmergentFermions.BraidsPaste`: an isomorphism at a tensor product is pasted from
  those at the factors.
* `FurtherProofs.EmergentFermions.BraidingIso`: the isomorphisms between two half-braidings.
* `FurtherProofs.EmergentFermions.exists_braidingIso_of_cover`: the extension.
-/

universe w w₁ v₁ u₁

open CategoryTheory Bicategory HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions

variable {D : Type u₁} [Bicategory.{w₁, v₁} D]

section Paste

variable {S : TensorAssociator D} {a : D} {h h' : BraidFamily S a}

/-- The isomorphism `t` at a tensor product is pasted from the isomorphisms `r` and `r'` at the
factors. -/
def BraidsPaste {x y : D} (R : MonoidalityCell S h x y) (R' : MonoidalityCell S h' x y)
    (r : h x ≅ h' x) (r' : h y ≅ h' y) (t : h (S.tensorObj x y) ≅ h' (S.tensorObj x y)) : Prop :=
  S.assocApp a x y ◁ t.hom ▷ S.assocApp x y a ≫ R'.hom =
    R.hom ≫ (S.tensorHomIso r (Iso.refl (𝟙 y))).hom ▷ (S.assocApp x a y ≫ S.tensorHom (𝟙 x) (h y)) ≫
      S.tensorHom (h' x) (𝟙 y) ◁ S.assocApp x a y ◁ (S.tensorHomIso (Iso.refl (𝟙 x)) r').hom

/-- The law of pasted isomorphisms passes along 1-morphisms. -/
theorem BraidsPaste.whiskerLeft_eq {n : FamilySquares S h} {n' : FamilySquares S h'}
    {x x' y y' : D} {g : x ⟶ x'} {g' : y ⟶ y'} {R : MonoidalityCell S h x y}
    {R₁ : MonoidalityCell S h x' y'} {R' : MonoidalityCell S h' x y}
    {R₁' : MonoidalityCell S h' x' y'}
    (hR : SquareComm
      (pasteNat (S.assocNat (𝟙 a) g g') (pasteNat (n (S.tensorHom g g')) (S.assocNat g g' (𝟙 a))))
      (pasteNat (S.tensorNat (n g) (idNat g'))
        (pasteNat (S.assocNat g (𝟙 a) g') (S.tensorNat (idNat g) (n g')))) R.hom R₁.hom)
    (hR' : SquareComm
      (pasteNat (S.assocNat (𝟙 a) g g') (pasteNat (n' (S.tensorHom g g')) (S.assocNat g g' (𝟙 a))))
      (pasteNat (S.tensorNat (n' g) (idNat g'))
        (pasteNat (S.assocNat g (𝟙 a) g') (S.tensorNat (idNat g) (n' g')))) R'.hom R₁'.hom)
    {r : h x ≅ h' x} {r' : h y ≅ h' y} {t : h (S.tensorObj x y) ≅ h' (S.tensorObj x y)}
    (H : BraidsPaste R R' r r' t) {s : h x' ≅ h' x'} {s' : h y' ≅ h' y'}
    {t' : h (S.tensorObj x' y') ≅ h' (S.tensorObj x' y')} (hs : SquareComm (n g) (n' g) r.hom s.hom)
    (hs' : SquareComm (n g') (n' g') r'.hom s'.hom)
    (ht : SquareComm (n (S.tensorHom g g')) (n' (S.tensorHom g g')) t.hom t'.hom) :
    S.tensorHom (S.tensorHom (𝟙 a) g) g' ◁
        (S.assocApp a x' y' ◁ t'.hom ▷ S.assocApp x' y' a ≫ R₁'.hom) =
      S.tensorHom (S.tensorHom (𝟙 a) g) g' ◁ (R₁.hom ≫ (S.tensorHomIso s (Iso.refl (𝟙 y'))).hom ▷
          (S.assocApp x' a y' ≫ S.tensorHom (𝟙 x') (h y')) ≫
        S.tensorHom (h' x') (𝟙 y') ◁ S.assocApp x' a y' ◁
          (S.tensorHomIso (Iso.refl (𝟙 x')) s').hom) := by
  have h₁ := (SquareComm.whiskerLeft (S.assocNat (𝟙 a) g g')
    (ht.whiskerRight (S.assocNat g g' (𝟙 a)))).comp hR'
  have h₂ := hR.comp <|
    ((S.tensorNat_squareComm hs (SquareComm.refl (idNat g'))).whiskerRight _).comp <|
    SquareComm.whiskerLeft _ <| SquareComm.whiskerLeft (S.assocNat g (𝟙 a) g') <|
      S.tensorNat_squareComm (SquareComm.refl (idNat g)) hs'
  exact (cancel_mono _).1 (h₁.trans ((congrArg (fun t => _ ≫ t ▷ _) H).trans h₂.symm))

end Paste

variable {MD : MonoidalBicategory D} {a : D}

/-- The isomorphisms between two half-braidings of an object. -/
structure BraidingIso (h h' : TwoHalfBraiding MD a) where
  /-- The isomorphism at an object. -/
  app (x : D) : h.app x ≅ h'.app x
  natural {x y : D} (g : x ⟶ y) : SquareComm (h.squares g) (h'.squares g) (app x).hom (app y).hom
  monoidal (x y : D) : BraidsPaste (h.monoidality x y) (h'.monoidality x y) (app x) (app y)
    (app (MD.tensorObj x y))

variable {h h' : TwoHalfBraiding MD a} (k : Type w) [Field k] [∀ a b : D, Preadditive (a ⟶ b)]
  [∀ a b : D, Linear k (a ⟶ b)]

/-- **Isomorphisms of half-braidings from those at objects that cover.** -/
theorem exists_braidingIso_of_cover (hD : MD.IsLinear k) {ι : Type*} {R : ι → D}
    (hR : ∀ z : D, ∃ c : ObjectCover R z, ∑ i, c.part i = 𝟙 (𝟙 z))
    (r : ∀ c, h.app (R c) ≅ h'.app (R c)) (hn : ∀ {c c' : ι} (g : R c ⟶ R c'),
      SquareComm (h.squares g) (h'.squares g) (r c).hom (r c').hom)
    (hm : ∀ (c d : ι) (t : h.app (MD.tensorObj (R c) (R d)) ≅ h'.app (MD.tensorObj (R c) (R d))),
      (∀ (e : ι) (g : MD.tensorObj (R c) (R d) ⟶ R e),
        SquareComm (h.squares g) (h'.squares g) t.hom (r e).hom) →
      BraidsPaste (h.monoidality (R c) (R d)) (h'.monoidality (R c) (R d)) (r c) (r d) t) :
    ∃ ρ : BraidingIso h h', ∀ c, ρ.app (R c) = r c := by
  have := hD.toLocallyLinear
  obtain ⟨ρ, hρ, hr⟩ := exists_isoFamily_of_cover k
    (fun z => (hR z).imp fun c hc => ObjectCover.Splits.tensorLeftBy hD hc a)
    (θ := h.braid) (θ' := h'.braid) r hn
  have hp (c d : ι) : BraidsPaste (h.monoidality (R c) (R d)) (h'.monoidality (R c) (R d))
      (ρ (R c)) (ρ (R d)) (ρ (MD.tensorObj (R c) (R d))) := by
    rw [hr, hr]
    exact hm c d _ fun e g => hr e ▸ hρ g
  refine ⟨⟨ρ, hρ, fun x y => ?_⟩, hr⟩
  obtain ⟨c, hc⟩ := hR x
  obtain ⟨d, hd⟩ := hR y
  have hd' : d.Splits (Pseudofunctor.id D) := hd
  exact (c.prod d).hom_ext
    (F := ((tensorLeftBy MD.toTensorAssociator a).prod (Pseudofunctor.id D)).comp MD.tensor) k
    ((ObjectCover.Splits.tensorLeftBy hD hc a).tensor hD hd') fun i =>
      (hp (c.obj i.1) (d.obj i.2)).whiskerLeft_eq (h.monoidality_naturality _ _)
        (h'.monoidality_naturality _ _) (hρ (c.point i.1)) (hρ (d.point i.2)) (hρ _)

end FurtherProofs.EmergentFermions
