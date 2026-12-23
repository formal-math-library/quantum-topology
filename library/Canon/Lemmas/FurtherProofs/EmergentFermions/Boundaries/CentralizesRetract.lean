/-
Retracts of half-braided objects that centralize a central homomorphism.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Module.EvaluationUnit
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.CentralizedHom
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.DoubleBraiding

/-!
# Retracts of objects that centralize

Let a half-braided object `X` centralize a central homomorphism, and let `Y` be a retract of `X` in
the centre. If the trivialisations of the double half-braidings of `X` commute with the endomorphism
of the retraction, then they induce trivialisations for `Y`, so that `Y` centralizes too.

## Main results

* `FurtherProofs.EmergentFermions.Centralizes.of_point`
* `FurtherProofs.EmergentFermions.squareComm_of_point`: the trivialisations for `Y` are natural.
* `FurtherProofs.EmergentFermions.tensorCell_eq_of_point`: they are compatible with tensor
  products.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open CategoryTheory.Bicategory.MonoidalHomomorphismData
open scoped CategoryTheory.Prod

namespace FurtherProofs.EmergentFermions

variable {M : Type u₂} [Bicategory.{w₂, v₂} M] {C : MonoidalBicategory M} {X Y : HalfBraided C}

section Natural

variable {y y' : M} {k : BraidFamily C.toTensorAssociator y}
    {k' : BraidFamily C.toTensorAssociator y'} {m : FamilySquares C.toTensorAssociator k}
    {m' : FamilySquares C.toTensorAssociator k'} {g : y ⟶ y'}
    {L : CellOver C.toTensorAssociator k k' g}

/-- The squares of the double half-braidings at `s` and at `g` commute. -/
theorem squareComm_double {s : X.obj ⟶ Y.obj} (hL : CellNatural m m' L)
    {r : CellAt X.braiding.app Y.braiding.app s y}
    {r' : CellAt X.braiding.app Y.braiding.app s y'}
    (hr : CellsCommute X.braiding.squares Y.braiding.squares g r r') :
    SquareComm
      (pasteNat (C.tensorInterchange s g).symm (pasteNat (Y.braiding.squares g) (L Y.obj)))
      (pasteNat (pasteNat (X.braiding.squares g) (L X.obj)) (C.tensorInterchange s g).symm)
      (pasteNat r (m s)).hom (pasteNat r' (m' s)).hom :=
  SquareComm.pasteNat_cube hr
    (SquareComm.inv (m s).symm (m' s).symm (SquareComm.transpose _ _ _ _ _ _ (hL s)))

/-- Trivialisations for a retract are natural if those for the object are. -/
theorem squareComm_of_point (r : PointRetraction X Y) (hL : CellNatural m m' L)
    {t : X.braiding.app y ≫ k X.obj ≅ 𝟙 _} {t' : X.braiding.app y' ≫ k' X.obj ≅ 𝟙 _}
    {u : Y.braiding.app y ≫ k Y.obj ≅ 𝟙 _} {u' : Y.braiding.app y' ≫ k' Y.obj ≅ 𝟙 _}
    (ht : SquareComm (pasteNat (X.braiding.squares g) (L X.obj)) (idNat _) t.hom t'.hom)
    (hu : SquareComm (pasteNat (TwoHalfBraiding.Hom.cell r.point y) (m r.point.hom)) (idNat _)
      t.hom u.hom)
    (hu' : SquareComm (pasteNat (TwoHalfBraiding.Hom.cell r.point y') (m' r.point.hom)) (idNat _)
      t'.hom u'.hom) :
    SquareComm (pasteNat (Y.braiding.squares g) (L Y.obj)) (idNat _) u.hom u'.hom :=
  ext_point r (SquareComm.cube_middle (squareComm_double hL (r.point.natural g))
    (((SquareComm.rightUnitor_hom _).comp (SquareComm.leftUnitor_inv _) : SquareComm
      (pasteNat (C.tensorInterchange r.point.hom g).symm (idNat _))
      (pasteNat (idNat _) (C.tensorInterchange r.point.hom g).symm) (idNat _).hom (idNat _).hom))
    ht hu hu')

end Natural

section Cubes

variable {B : Type*} [Bicategory B]

/-- A 2-isomorphism passes to the front of two squares whose legs there are equivalences. -/
theorem exists_squareComm {a b a' b' : B} {u : a ⟶ a'} {v : b ⟶ b'} (hv : IsEquivalence v)
    {x y : a ⟶ b} {x' y' : a' ⟶ b'} (n : u ≫ x' ≅ x ≫ v) (m : u ≫ y' ≅ y ≫ v) (σ : x' ≅ y') :
    ∃ ρ : x ≅ y, SquareComm n m ρ.hom σ.hom := by
  obtain ⟨z, ⟨η⟩, ⟨ε⟩⟩ := hv
  obtain ⟨ρ, hρ⟩ := (whiskerRightIsoEquiv η ε x y).surjective (n.symm ≪≫ whiskerLeftIso u σ ≪≫ m)
  refine ⟨ρ, ?_⟩
  have h : ρ.hom ▷ v = n.inv ≫ u ◁ σ.hom ≫ m.hom := congrArg Iso.hom hρ
  rw [SquareComm, h, Iso.hom_inv_id_assoc]

/-- A cube with five commuting faces: the face at the front commutes, if the leg is an
equivalence. -/
theorem squareComm_front {a a' b b' c c' d d' : B} {m : a ⟶ a'} {u : c ⟶ c'} {v : b ⟶ b'}
    (hv : IsEquivalence v)
    {k : d ⟶ d'} {P : c ⟶ a} {P' : c' ⟶ a'} {Q Q₂ : a ⟶ b} {Q' Q₂' : a' ⟶ b'}
    {R R₂ : c ⟶ d} {R' R₂' : c' ⟶ d'} {S : d ⟶ b} {S' : d' ⟶ b'}
    {L₁ : u ≫ P' ≅ P ≫ m} {L₂ : m ≫ Q' ≅ Q ≫ v} {L₂₂ : m ≫ Q₂' ≅ Q₂ ≫ v}
    {R₁ : u ≫ R' ≅ R ≫ k} {R₁₂ : u ≫ R₂' ≅ R₂ ≫ k} {T : k ≫ S' ≅ S ≫ v}
    {w : P ≫ Q ≅ R ≫ S} {w' : P' ≫ Q' ≅ R' ≫ S'} {w₂ : P ≫ Q₂ ≅ R₂ ≫ S}
    {w₂' : P' ≫ Q₂' ≅ R₂' ≫ S'} {gQ : Q ⟶ Q₂} {gQ' : Q' ⟶ Q₂'} {gR : R ⟶ R₂}
    {gR' : R' ⟶ R₂'}
    (h₁ : SquareComm (pasteNat L₁ L₂) (pasteNat R₁ T) w.hom w'.hom)
    (h₂ : SquareComm (pasteNat L₁ L₂₂) (pasteNat R₁₂ T) w₂.hom w₂'.hom)
    (hQ : SquareComm L₂ L₂₂ gQ gQ') (hR : SquareComm R₁ R₁₂ gR gR')
    (h : SquareComm w' w₂' gR' gQ') : SquareComm w w₂ gR gQ := by
  have e₁ : SquareComm _ _ (P ◁ gQ ≫ w₂.hom) (P' ◁ gQ' ≫ w₂'.hom) := (hQ.whiskerLeft L₁).comp h₂
  have e₂ : SquareComm _ _ (w.hom ≫ gR ▷ S) (w'.hom ≫ gR' ▷ S') := h₁.comp (hR.whiskerRight T)
  unfold SquareComm at h e₁ e₂
  rw [h, e₂, cancel_epi] at e₁
  exact hv.whiskerRight_injective e₁.symm

/-- Trivialisations that commute with two pasted squares do so with the inverse squares, pasted
along an end. -/
theorem legsComm_of_squareComm_idNat {a b c d : B} {u : a ⟶ b} {v : c ⟶ d} {f : a ⟶ c} {g : c ⟶ a}
    {f' : b ⟶ d} {g' : d ⟶ b} {N : u ≫ f' ≅ f ≫ v} {N' : v ≫ g' ≅ g ≫ u} {t : f ≫ g ⟶ 𝟙 a}
    {t' : f' ≫ g' ⟶ 𝟙 b} (h : SquareComm (pasteNat N N') (idNat u) t t') :
    LegsComm (sqVPaste N.symm N'.symm) (unitSquare u) t t' :=
  LegsComm.of_squareComm_symm (by rwa [sqVPaste_symm])

end Cubes

section Tensor

variable {S : TensorAssociator M} {x x' y y' z z' : M} {g : x ⟶ x'} {p : y ⟶ y'} {q : z ⟶ z'}
  {P : S.tensorObj x (S.tensorObj y z) ⟶ S.tensorObj (S.tensorObj y z) x}
  {Q : S.tensorObj (S.tensorObj y z) x ⟶ S.tensorObj x (S.tensorObj y z)}
  {P' : S.tensorObj x' (S.tensorObj y' z') ⟶ S.tensorObj (S.tensorObj y' z') x'}
  {Q' : S.tensorObj (S.tensorObj y' z') x' ⟶ S.tensorObj x' (S.tensorObj y' z')}

/-- A natural trivialisation of a double passage is natural between the associators. -/
theorem squareComm_tensorCell {N : S.tensorHom g (S.tensorHom p q) ≫ P' ≫ Q' ≅
      (P ≫ Q) ≫ S.tensorHom g (S.tensorHom p q)} {T : P ≫ Q ≅ 𝟙 _} {T' : P' ≫ Q' ≅ 𝟙 _}
    (h : SquareComm N (idNat _) T.hom T'.hom) :
    SquareComm (pasteNat (S.assocNat g p q) (pasteNat N (S.assocInvNat g p q)))
      (idNat (S.tensorHom (S.tensorHom g p) q)) (Descent.tensorCell S x y z T)
      (Descent.tensorCell S x' y' z' T') := by
  have e (x y z : M) {P : S.tensorObj x (S.tensorObj y z) ⟶ S.tensorObj (S.tensorObj y z) x}
      {Q : S.tensorObj (S.tensorObj y z) x ⟶ S.tensorObj x (S.tensorObj y z)} (T : P ≫ Q ≅ 𝟙 _) :
      Descent.tensorCell S x y z T = S.assocApp x y z ◁ (T.hom ▷ S.assocInvApp x y z) ≫
        S.assocApp x y z ◁ (λ_ _).hom ≫ (S.assocUnitIso x y z).inv := by
    simp [Descent.tensorCell, bicategoricalComp]
  rw [e, e]
  exact ((h.whiskerRight _).whiskerLeft _).comp
    ((SquareComm.whiskerLeft _ (SquareComm.leftUnitor_hom _)).comp
      (S.assocUnitIso_inv_squareComm _ _ _))

end Tensor

/-- Trivialisations for a retract are compatible with a tensor product if those for the object
are. -/
theorem tensorCell_eq_of_point (r : PointRetraction X Y) {y z : M} {h : TwoHalfBraiding C y}
    {k : TwoHalfBraiding C z} {t : X.braiding.app y ≫ h.app X.obj ≅ 𝟙 _}
    {t' : X.braiding.app z ≫ k.app X.obj ≅ 𝟙 _} {u : Y.braiding.app y ≫ h.app Y.obj ≅ 𝟙 _}
    {u' : Y.braiding.app z ≫ k.app Y.obj ≅ 𝟙 _}
    (hu : SquareComm (pasteNat (r.point.cell y) (h.squares r.point.hom)) (idNat _) t.hom u.hom)
    (hu' : SquareComm (pasteNat (r.point.cell z) (k.squares r.point.hom)) (idNat _) t'.hom u'.hom)
    {T : X.braiding.app (C.tensorObj y z) ≫ tensorFamily h.app k.app X.obj ≅ 𝟙 _}
    {U : Y.braiding.app (C.tensorObj y z) ≫ tensorFamily h.app k.app Y.obj ≅ 𝟙 _}
    (hU : SquareComm (pasteNat (r.point.cell (C.tensorObj y z))
      (tensorFamilySquares h.squares k.squares r.point.hom)) (idNat _) T.hom U.hom)
    (hT : Descent.tensorCell C.toTensorAssociator X.obj y z T =
      Descent.factorsCell (X.braiding.monoidality y z) (hexagonCell h.app k.app X.obj) t t') :
    Descent.tensorCell C.toTensorAssociator Y.obj y z U =
      Descent.factorsCell (Y.braiding.monoidality y z) (hexagonCell h.app k.app Y.obj) u u' := by
  let s := r.point.hom
  let i := C.tensorHomIso (Iso.refl s) (C.tensorIdIso y z)
  let j := C.tensorHomIso (C.tensorIdIso y z) (Iso.refl s)
  have h₁ := squareComm_factorsCell (Q := tensorFamily h.app k.app X.obj)
    (Q' := tensorFamily h.app k.app Y.obj) (r.point.monoidal y z) (hexagonCell_squareComm _ _) hu
      hu'
  have h₂ := squareComm_tensorCell (N := pasteNat (cellAtTensor r.point.cell y z)
    (HigherFusion.tensorSquare (h.squares s) (k.squares s))) <|
    SquareComm.of_legsComm_iso i.symm i.symm
    (LegsComm.inv i i <| LegsComm.pasteNat (s := j.hom) (by
      show i.hom ▷ _ ≫ (r.point.cell _).hom =
        (i.hom ▷ _ ≫ (r.point.cell _).hom ≫ _ ◁ j.inv) ≫ _ ◁ j.hom
      simp) (legsComm_tensorFamilySquares _ _ _)) (LegsComm.inv i i (LegsComm.idNat _)) hU
  rw [← hT] at h₁
  exact PointTrans.hom_ext_point (F := ((HalfBraided.forget C).comp
    (tensorRightBy C.toTensorAssociator y)).comp (tensorRightBy C.toTensorAssociator z)) r
      ((cancel_mono (idNat (C.tensorHom (C.tensorHom s (𝟙 y)) (𝟙 z))).hom).1 (h₂.trans h₁.symm))

variable {Z : Type u₁} [Bicategory.{w₁, v₁} Z] {MZ : MonoidalBicategory Z}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors}

/-- **Retracts of objects that centralize.** If a half-braided object centralizes a central
homomorphism by trivialisations that commute with the endomorphism of a retraction, then the retract
centralizes it. -/
theorem Centralizes.of_point {K : CentralHomomorphism Br C} (r : PointRetraction X Y)
    {t : ∀ y : Z, X.braiding.app (K.obj y) ≫ (K.halfBraiding y).app X.obj ≅ 𝟙 _}
    (ht : ∀ {y y' : Z} (g : y ⟶ y'),
      (pasteNat (X.braiding.squares (K.map g)) (K.cell g X.obj)).hom ≫
          (t y).hom ▷ C.tensorHom (𝟙 X.obj) (K.map g) ≫ (λ_ _).hom =
        C.tensorHom (𝟙 X.obj) (K.map g) ◁ (t y').hom ≫ (ρ_ _).hom)
    (hT : ∀ y z, ∃ T : X.braiding.app (C.tensorObj (K.obj y) (K.obj z)) ≫
        tensorFamily (K.halfBraiding y).app (K.halfBraiding z).app X.obj ≅ 𝟙 _,
      LegsComm (Bicategory.sqVPaste (X.braiding.squares ((Descent.hom K).χApp y z)).symm
          (K.tensorLift y z X.obj).symm) (Bicategory.unitSquare _) T.hom
          (t (MZ.tensorObj y z)).hom ∧
        Descent.tensorCell C.toTensorAssociator X.obj (K.obj y) (K.obj z) T =
          Descent.factorsCell (X.braiding.monoidality (K.obj y) (K.obj z))
            (hexagonCell (K.halfBraiding y).app (K.halfBraiding z).app X.obj) (t y) (t z))
    (hr : ∀ y, SquareComm (doubleSquare (r.point ≫ r.back) ⟨K.obj y, K.halfBraiding y⟩) (idNat _)
      (t y).hom (t y).hom) :
    Centralizes K Y := by
  choose u hu using fun y => exists_trivialisation_of_point r (hr y)
  refine ⟨u, fun g => ?_, fun y z => ?_⟩
  · have h := squareComm_of_point r (K.cell_natural g) (squareComm_idNat (ht g)) (hu _) (hu _)
    rw [← Category.assoc, ← h]
    simp [idNat]
  obtain ⟨T, h₁, h₂⟩ := hT y z
  have hχ : Bicategory.IsEquivalence (C.tensorHom (𝟙 Y.obj) ((Descent.hom K).χApp y z)) :=
    SymBicatGeneral.isEquivalence_tensorHom C.toTensorAssociator (.id _)
      (isEquivalence_app K.χ (y, z))
  obtain ⟨U, hU⟩ := exists_squareComm hχ
    (pasteNat (Y.braiding.squares ((Descent.hom K).χApp y z)) (K.tensorLift y z Y.obj)) (idNat _)
    (u (MZ.tensorObj y z))
  refine ⟨U, ?_, ?_⟩
  · exact legsComm_of_squareComm_idNat hU
  · refine tensorCell_eq_of_point r (hu y) (hu z) ?_ h₂
    exact squareComm_front hχ
      (squareComm_double (K.tensorLift_natural y z) (r.point.natural ((Descent.hom K).χApp y z)))
      ((SquareComm.rightUnitor_hom _).comp (SquareComm.leftUnitor_inv _)) hU
      (squareComm_pasteNat_idNat h₁) (hu _)

end FurtherProofs.EmergentFermions
