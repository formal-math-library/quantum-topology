/-
A half-braiding of a marked object commutes with the marks.
-/
import Canon.Lemmas.FurtherTheory.FusionTwo.UnitInterchange
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.BraidingCompatible
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.Monoidality
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.MarkOf

/-!
# Half-braidings commute with the marks

Let `s` be an endomorphism of the unit. A half-braided object `x` with its mark passes an object `y`
with a cell over `s`. The two pasted cells, at `x ⊗ y` and at `y ⊗ x`, commute with this 1-morphism
`x ⊗ y ⟶ y ⊗ x`, by the naturality and the monoidality of the half-braiding of `x`.

* `FurtherProofs.EmergentFermions.cellsCommute_of_squareComm`: commutation with a 1-morphism `g`
  along any square of the half-braiding of the unit at `g`.
* `FurtherProofs.EmergentFermions.exists_squareComm_passed`: such a square for half-braidings.
* `FurtherProofs.EmergentFermions.IsMarkOf.cellsCommute_app`: half-braidings commute with marks.
-/

universe w v u

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Families

variable {D : Type u} [Bicategory.{w, v} D] {S : TensorAssociator D} {c x : D} {u : BraidFamily S c}
  {h : BraidFamily S x}

/-- Two inverse 1-morphisms cancel under an object on the right. -/
def cancelTensorRight (e : h c ≫ u x ≅ 𝟙 _) (y : D) :
    S.tensorHom (h c) (𝟙 y) ≫ S.tensorHom (u x) (𝟙 y) ≅ 𝟙 _ :=
  tensorator S.tensor _ _ _ _ ≪≫ S.tensorHomIso e (λ_ (𝟙 y)) ≪≫ S.tensorIdIso _ _

/-- Two inverse 1-morphisms cancel under an object on the left. -/
def cancelTensorLeft (e : h c ≫ u x ≅ 𝟙 _) (y : D) :
    S.tensorHom (𝟙 y) (h c) ≫ S.tensorHom (𝟙 y) (u x) ≅ 𝟙 _ :=
  tensorator S.tensor _ _ _ _ ≪≫ S.tensorHomIso (λ_ (𝟙 y)) e ≪≫ S.tensorIdIso _ _

variable (Ru : ∀ a b, MonoidalityCell S u a b) {y : D}
  (B : S.tensorHom (h c) (𝟙 y) ≫ S.assocApp c x y ≫ S.tensorHom (𝟙 c) (h y) ≫
        S.assocInvApp c y x ≫ S.tensorHom (u y) (𝟙 x) ≫ S.assocApp y c x ≅
      (S.assocApp x c y ≫ S.tensorHom (𝟙 x) (u y) ≫ S.assocInvApp x y c ≫ S.tensorHom (h y) (𝟙 c) ≫
        S.assocApp y x c) ≫ S.tensorHom (𝟙 y) (h c)) (e : h c ≫ u x ≅ 𝟙 _)

/-- After `x` has passed `c`, it passes `y`, and `c` passes `y ⊗ x`. -/
def passFirst :
    (S.tensorHom (h c) (𝟙 y) ≫ S.assocApp c x y) ≫
        (S.tensorHom (𝟙 c) (h y) ≫ u (S.tensorObj y x)) ≫ S.assocApp y x c ≅
      S.assocApp x c y ≫ S.tensorHom (𝟙 x) (u y) ≫ S.assocInvApp x y c ≫ S.tensorHom (h y) (𝟙 c) ≫
        S.assocApp y x c :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (S.tensorHom (h c) (𝟙 y) ≫ S.assocApp c x y ≫ S.tensorHom (𝟙 c) (h y))
      (whiskerRightIso (S.assocCounitIso c y x).symm
        (u (S.tensorObj y x) ≫ S.assocApp y x c)) ≪⊗≫
    whiskerLeftIso (S.tensorHom (h c) (𝟙 y) ≫ S.assocApp c x y ≫
      S.tensorHom (𝟙 c) (h y) ≫ S.assocInvApp c y x) (Ru y x) ≪⊗≫
    whiskerRightIso B (S.tensorHom (𝟙 y) (u x)) ≪⊗≫
    whiskerLeftIso (S.assocApp x c y ≫ S.tensorHom (𝟙 x) (u y) ≫ S.assocInvApp x y c ≫
      S.tensorHom (h y) (𝟙 c) ≫ S.assocApp y x c) (cancelTensorLeft e y) ≪⊗≫ Iso.refl _

/-- After `x` has passed `c`, the object `c` passes `x ⊗ y`, and `x` passes `y`. -/
def passSecond (y : D) :
    (S.tensorHom (h c) (𝟙 y) ≫ S.assocApp c x y) ≫
        (u (S.tensorObj x y) ≫ S.tensorHom (h y) (𝟙 c)) ≫ S.assocApp y x c ≅
      S.assocApp x c y ≫ S.tensorHom (𝟙 x) (u y) ≫ S.assocInvApp x y c ≫ S.tensorHom (h y) (𝟙 c) ≫
        S.assocApp y x c :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (S.tensorHom (h c) (𝟙 y) ≫ S.assocApp c x y ≫ u (S.tensorObj x y))
      (whiskerRightIso (S.assocUnitIso x y c)
        (S.tensorHom (h y) (𝟙 c) ≫ S.assocApp y x c)) ≪⊗≫
    whiskerLeftIso (S.tensorHom (h c) (𝟙 y)) (whiskerRightIso (Ru x y)
      (S.assocInvApp x y c ≫ S.tensorHom (h y) (𝟙 c) ≫ S.assocApp y x c)) ≪⊗≫
    whiskerRightIso (cancelTensorRight e y) (S.assocApp x c y ≫ S.tensorHom (𝟙 x) (u y) ≫
      S.assocInvApp x y c ≫ S.tensorHom (h y) (𝟙 c) ≫ S.assocApp y x c) ≪⊗≫ Iso.refl _

variable {Ru B e} {s : c ⟶ c} {n : FamilySquares S h} {κ : CellAt u u s x} {l : CellAt u u s y}
  (he : SquareComm (pasteNat (n s) κ) (idNat (S.tensorHom (𝟙 x) s)) e.hom e.hom)
  {w : S.tensorHom (𝟙 x) (𝟙 y) ≫ h y ≅ h y ≫ S.tensorHom (𝟙 y) (𝟙 x)}

include he

/-- `passFirst` commutes with the squares over `s`. -/
theorem passFirst_squareComm (hB : SquareComm
      (pasteNat (S.tensorNat (n s) (idNat (𝟙 y))) (tensorSquare l w))
      (pasteNat (tensorSquare w l) (S.tensorNat (idNat (𝟙 y)) (n s))) B.hom B.hom)
    {E : S.tensorHom s (S.tensorHom (𝟙 y) (𝟙 x)) ≫ u (S.tensorObj y x) ≅
      u (S.tensorObj y x) ≫ S.tensorHom (S.tensorHom (𝟙 y) (𝟙 x)) s}
    (hE : SquareComm (pasteNat (S.assocNat s (𝟙 y) (𝟙 x)) (pasteNat E (S.assocNat (𝟙 y) (𝟙 x) s)))
      (pasteNat (S.tensorNat l (idNat (𝟙 x)))
        (pasteNat (S.assocNat (𝟙 y) s (𝟙 x)) (S.tensorNat (idNat (𝟙 y)) κ)))
      (Ru y x).hom (Ru y x).hom) :
    SquareComm
      (pasteNat (pasteNat (S.tensorNat (n s) (idNat (𝟙 y))) (S.assocNat s (𝟙 x) (𝟙 y)))
        (pasteNat (pasteNat (S.tensorNat (idNat s) w) E) (S.assocNat (𝟙 y) (𝟙 x) s)))
      (tensorSquare w l) (passFirst Ru B e).hom (passFirst Ru B e).hom := by
  have hc : SquareComm
      (pasteNat (S.tensorNat (idNat (𝟙 y)) (n s)) (S.tensorNat (idNat (𝟙 y)) κ))
      (idNat (S.tensorHom (𝟙 y) (S.tensorHom (𝟙 x) s))) (cancelTensorLeft e y).hom
      (cancelTensorLeft e y).hom :=
    (S.tensorator_squareComm _ _ _ _).comp <|
      (S.tensorHomIso_squareComm (SquareComm.leftUnitor_hom _) he).comp S.tensorIdIso_squareComm
  simp only [passFirst, bicategoricalIsoComp, BicategoricalCoherence.iso,
    Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  repeat' first
    | with_reducible exact SquareComm.refl _
    | with_reducible apply SquareComm.comp
    | with_reducible apply SquareComm.whiskerLeft
    | with_reducible apply SquareComm.whiskerRight
    | with_reducible exact SquareComm.associator_hom _ _ _
    | with_reducible exact SquareComm.associator_inv _ _ _
    | with_reducible exact SquareComm.leftUnitor_hom _
    | with_reducible exact SquareComm.leftUnitor_inv _
    | with_reducible exact SquareComm.rightUnitor_hom _
    | with_reducible exact (SquareComm.rightUnitor_hom _).inv (ρ_ _) (ρ_ _)
    | with_reducible exact S.assocCounitIso_inv_squareComm _ _ _
    | with_reducible exact hc
    | with_reducible exact hE
    | with_reducible exact hB

/-- `passSecond` commutes with the squares over `s`. -/
theorem passSecond_squareComm
    {E : S.tensorHom s (S.tensorHom (𝟙 x) (𝟙 y)) ≫ u (S.tensorObj x y) ≅
      u (S.tensorObj x y) ≫ S.tensorHom (S.tensorHom (𝟙 x) (𝟙 y)) s}
    (hE : SquareComm (pasteNat (S.assocNat s (𝟙 x) (𝟙 y)) (pasteNat E (S.assocNat (𝟙 x) (𝟙 y) s)))
      (pasteNat (S.tensorNat κ (idNat (𝟙 y)))
        (pasteNat (S.assocNat (𝟙 x) s (𝟙 y)) (S.tensorNat (idNat (𝟙 x)) l)))
      (Ru x y).hom (Ru x y).hom) :
    SquareComm
      (pasteNat (pasteNat (S.tensorNat (n s) (idNat (𝟙 y))) (S.assocNat s (𝟙 x) (𝟙 y)))
        (pasteNat (pasteNat E (S.tensorNat w (idNat s))) (S.assocNat (𝟙 y) (𝟙 x) s)))
      (tensorSquare w l) (passSecond Ru e y).hom (passSecond Ru e y).hom := by
  have hc : SquareComm
      (pasteNat (S.tensorNat (n s) (idNat (𝟙 y))) (S.tensorNat κ (idNat (𝟙 y))))
      (idNat (S.tensorHom (S.tensorHom (𝟙 x) s) (𝟙 y))) (cancelTensorRight e y).hom
      (cancelTensorRight e y).hom :=
    (S.tensorator_squareComm _ _ _ _).comp <|
      (S.tensorHomIso_squareComm he (SquareComm.leftUnitor_hom _)).comp S.tensorIdIso_squareComm
  simp only [passSecond, bicategoricalIsoComp, BicategoricalCoherence.iso,
    Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  repeat' first
    | with_reducible exact SquareComm.refl _
    | with_reducible apply SquareComm.comp
    | with_reducible apply SquareComm.whiskerLeft
    | with_reducible apply SquareComm.whiskerRight
    | with_reducible exact SquareComm.associator_hom _ _ _
    | with_reducible exact SquareComm.associator_inv _ _ _
    | with_reducible exact SquareComm.leftUnitor_hom _
    | with_reducible exact SquareComm.leftUnitor_inv _
    | with_reducible exact SquareComm.rightUnitor_hom _
    | with_reducible exact (SquareComm.rightUnitor_hom _).inv (ρ_ _) (ρ_ _)
    | with_reducible exact S.assocUnitIso_squareComm _ _ _
    | with_reducible exact hc
    | with_reducible exact hE

end Families

variable {D : Type u} [Bicategory.{w, v} D] {MD : MonoidalBicategory D}

section Passed

variable {c x y : D} {u : TwoHalfBraiding MD c} {h : TwoHalfBraiding MD x} {s : c ⟶ c}
  {κ : CellAt u.app u.app s x} {l : CellAt u.app u.app s y} {e : h.app c ≫ u.app x ≅ 𝟙 _}

variable (u h l) in
/-- The cell of a braiding commutes with the squares of the two half-braidings at an endomorphism
with a cell at the object that is passed. -/
theorem braidingCell_squareComm :
    SquareComm
      (pasteNat (MD.tensorNat (h.squares s) (idNat (𝟙 y))) (tensorSquare l (h.squares (𝟙 y))))
      (pasteNat (tensorSquare (h.squares (𝟙 y)) l) (MD.tensorNat (idNat (𝟙 y)) (h.squares s)))
      (braidingCell h.squares h.monoidality u.app y).hom
      (braidingCell h.squares h.monoidality u.app y).hom := by
  have H := braidingCell_crossSquare_squareComm (h := h) (h' := h)
    ⟨𝟙 x, idCell h.app, cellNatural_idCell _, cellMonoidal_idCell _⟩ (l := u.app) (l' := u.app)
    (r := s) (g := 𝟙 y) l
  rwa [crossSquare_idCell, crossSquare_idCell] at H

/-- A square between conjugate legs. -/
private theorem legsComm_conj {B : Type*} [Bicategory B] {a b a' b' : B} {x : a ⟶ b} {x' : a' ⟶ b'}
    {f f' : a ⟶ a'} {g g' : b ⟶ b'} (n : f' ≫ x' ≅ x ≫ g') (r : f ≅ f') (t : g ≅ g') :
    LegsComm (whiskerRightIso r x' ≪≫ n ≪≫ whiskerLeftIso x t.symm) n r.hom t.hom := by
  simp [LegsComm]

/-- There is a square of `u` at `h_y` that commutes with the pasted cells over `s`. -/
theorem exists_squareComm_passed
    (he : SquareComm (pasteNat (h.squares s) κ) (idNat (MD.tensorHom (𝟙 x) s)) e.hom e.hom)
    {p : CellAt u.app u.app s (MD.tensorObj x y)} {q : CellAt u.app u.app s (MD.tensorObj y x)}
    (hp : CellsPaste u.monoidality u.monoidality κ l p)
    (hq : CellsPaste u.monoidality u.monoidality l κ q) :
    ∃ T : MD.tensorHom (𝟙 c) (h.app y) ≫ u.app (MD.tensorObj y x) ≅
        u.app (MD.tensorObj x y) ≫ MD.tensorHom (h.app y) (𝟙 c),
      SquareComm (pasteNat (MD.tensorInterchange s (h.app y)) q)
        (pasteNat p (MD.tensorInterchange (h.app y) s).symm) T.hom T.hom := by
  have hα (a b d : D) : Bicategory.IsEquivalence (MD.assocApp a b d) :=
    ⟨MD.assocInvApp a b d, ⟨MD.assocUnitIso a b d⟩, ⟨MD.assocCounitIso a b d⟩⟩
  have hc : Bicategory.IsEquivalence (h.app c) := by
    obtain ⟨E, hE⟩ := h.isEquivalence c
    exact (show Bicategory.IsEquivalence (h.braid.app c) from
      hE ▸ ⟨E.inv, ⟨E.unit⟩, ⟨E.counit⟩⟩)
  obtain ⟨f₁, ⟨η₁⟩, ⟨ε₁⟩⟩ := (SymBicatGeneral.isEquivalence_tensorHom MD.toTensorAssociator hc
    (.id y)).comp (hα c x y)
  obtain ⟨f₂, ⟨η₂⟩, ⟨ε₂⟩⟩ := hα y x c
  let P := passFirst u.monoidality (braidingCell h.squares h.monoidality u.app y) e
  let P' := passSecond (h := h.app) u.monoidality e y
  obtain ⟨T₁, hT₁⟩ := (whiskerLeftIsoEquiv η₁ ε₁ _ _).surjective (P ≪≫ P'.symm)
  obtain ⟨T, hT⟩ := (whiskerRightIsoEquiv η₂ ε₂ _ _).surjective T₁
  have hT' : _ ◁ T.hom ▷ MD.assocApp y x c = P.hom ≫ P'.inv :=
    (congrArg (fun t => _ ◁ Iso.hom t) hT).trans (congrArg Iso.hom hT₁)
  have h₁ := (passFirst_squareComm he (braidingCell_squareComm u h l) hq).comp
    ((passSecond_squareComm (w := h.squares (𝟙 y)) he hp).inv _ _)
  have h₂ := SquareComm.of_whiskerRight _ η₂.symm (SquareComm.of_whiskerLeft _ ε₁
    ((congrArg₂ (SquareComm _ _) hT' hT').mpr h₁))
  have h₃ := legsComm_interchange' (S := MD.toTensorAssociator) (h.app y) s (MD.tensorIdIso x y)
    (MD.tensorIdIso y x) (legsComm_braid_id h.braid y)
  have h₄ := legsComm_interchange (S := MD.toTensorAssociator) (h.app y) s (MD.tensorIdIso x y)
    (MD.tensorIdIso y x) (legsComm_braid_id h.braid y)
  have h₅ := legsComm_conj p (MD.tensorHomIso (Iso.refl s) (MD.tensorIdIso x y))
    (MD.tensorHomIso (MD.tensorIdIso x y) (Iso.refl s))
  have h₆ := legsComm_conj q (MD.tensorHomIso (Iso.refl s) (MD.tensorIdIso y x))
    (MD.tensorHomIso (MD.tensorIdIso y x) (Iso.refl s))
  exact ⟨T, h₂.of_legsComm_iso (MD.tensorHomIso (Iso.refl s) (MD.tensorIdIso x y))
    (MD.tensorHomIso (MD.tensorIdIso y x) (Iso.refl s)) (h₃.pasteNat h₆) (h₅.pasteNat h₄)⟩

end Passed

/-- Two cells at the unit commute with `g` if they do so along any square of the half-braiding of
the unit at `g`. -/
theorem cellsCommute_of_squareComm {u : TwoHalfBraiding MD MD.tensorUnit.unit}
    {s : MD.tensorUnit.unit ⟶ MD.tensorUnit.unit} {a b : D} {g : a ⟶ b}
    {p : CellAt u.app u.app s a} {q : CellAt u.app u.app s b}
    (T : MD.tensorHom (𝟙 _) g ≫ u.app b ≅ u.app a ≫ MD.tensorHom g (𝟙 _))
    (hT : SquareComm (pasteNat (MD.tensorInterchange s g) q)
      (pasteNat p (MD.tensorInterchange g s).symm) T.hom T.hom) :
    CellsCommute u.squares u.squares g p q := by
  obtain ⟨u', ⟨η⟩, ⟨ε⟩⟩ : Bicategory.IsEquivalence (u.app b) := by
    obtain ⟨E, hE⟩ := u.isEquivalence b
    exact (show Bicategory.IsEquivalence (u.braid.app b) from
      hE ▸ ⟨E.inv, ⟨E.unit⟩, ⟨E.counit⟩⟩)
  have hid : ((Pseudofunctor.id D).mapFunctor a b).IsEquivalence :=
    inferInstanceAs (𝟭 (a ⟶ b)).IsEquivalence
  let P := tensorLeftBy MD.toTensorAssociator MD.tensorUnit.unit
  have hI : (P.mapFunctor a b).IsEquivalence :=
    FurtherTheory.isEquivalence_mapFunctor_of_equivalence MD.tensorUnit.leftUnitor _ _
  obtain ⟨β, hβ⟩ := (whiskerRightIsoEquiv η ε _ _).surjective (u.squares g ≪≫ T.symm)
  obtain ⟨t, ht⟩ := (P.mapFunctor a b).map_surjective β.hom
  have h₁ : leftMap₂ (S := MD.toTensorAssociator) MD.tensorUnit.unit t ▷ u.app b ≫ T.hom =
      (u.squares g).hom :=
    (Iso.eq_comp_inv T).1 ((congrArg (· ▷ u.app b) ht).trans (congrArg Iso.hom hβ))
  exact SquareComm.inv p.symm q.symm (SquareComm.transpose _ _ _ _ _ _
    ((congrArg₂ (SquareComm _ _) h₁ h₁).mp
      (((tensorInterchange_squareComm' s t).whiskerRight q).comp hT)))

variable {U : CentreUnit MD} {s : MD.tensorUnit.unit ⟶ MD.tensorUnit.unit} {x y : D}

/-- **Half-braidings commute with the marks.** -/
theorem IsMarkOf.cellsCommute_app {h : TwoHalfBraiding MD x}
    {κ : CellAt U.braiding.app U.braiding.app s x} (hκ : IsMarkOf h.squares κ)
    {l : CellAt U.braiding.app U.braiding.app s y}
    {p : CellAt U.braiding.app U.braiding.app s (MD.tensorObj x y)}
    {q : CellAt U.braiding.app U.braiding.app s (MD.tensorObj y x)}
    (hp : CellsPaste U.braiding.monoidality U.braiding.monoidality κ l p)
    (hq : CellsPaste U.braiding.monoidality U.braiding.monoidality l κ q) :
    CellsCommute U.braiding.squares U.braiding.squares (h.app y) p q := by
  obtain ⟨e, he⟩ := hκ
  obtain ⟨T, hT⟩ := exists_squareComm_passed he hp hq
  exact cellsCommute_of_squareComm T hT

end FurtherProofs.EmergentFermions
end
