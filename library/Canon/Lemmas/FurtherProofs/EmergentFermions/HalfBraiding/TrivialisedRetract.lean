/-
Trivialised double half-braidings at a retract.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.CentralizesRetract
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.Below
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.CommutingEquivalent
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.Trivialised

/-!
# Trivialisations at a retract

Let `Y'` be a retract of `Y` in the centre. Trivialisations of the double half-braidings of `W` with
`Y` that commute with the endomorphism of the retraction induce some for `Y'`. The induced ones are
central, commute with the same 1-morphisms and multiply along the same products.

* `FurtherProofs.EmergentFermions.CentreLaws.exists_isCentralTrivialisation_of_point`
* `FurtherProofs.EmergentFermions.squareComm_doubleSquare_of_point`
* `FurtherProofs.EmergentFermions.Multiply.of_retract`
-/

universe w₁ w₂ w v₁ v₂ v u₁ u₂ u

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace CategoryTheory.Pseudofunctor.StrongTrans

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  {F F' : M ⥤ᵖ D} {θ θ' : F ⟶ F'} {a b a' b' : M}

/-- Let `e ≫ p` be a retract of `f ≫ e'`, where `e` and `e'` are equivalences and `p` is the point
of a retraction. If `e`, `f` and `p` commute with 2-cells, then `e'` does. -/
theorem commutes_of_retract_comp {e : a ⟶ b} (he : Bicategory.IsEquivalence e)
    (s : PointRetraction b b') {f : a ⟶ a'} {e' : a' ⟶ b'} (he' : Bicategory.IsEquivalence e')
    (r : Retract (e ≫ s.point) (f ≫ e')) {A : θ.app a ⟶ θ'.app a} {B : θ.app b ⟶ θ'.app b}
    {A' : θ.app a' ⟶ θ'.app a'} {B' : θ.app b' ⟶ θ'.app b'}
    (hA : F.map e ◁ B ≫ (θ'.naturality e).hom = (θ.naturality e).hom ≫ A ▷ F'.map e)
    (hf : F.map f ◁ A' ≫ (θ'.naturality f).hom = (θ.naturality f).hom ≫ A ▷ F'.map f)
    (hs : F.map s.point ◁ B' ≫ (θ'.naturality s.point).hom =
      (θ.naturality s.point).hom ≫ B ▷ F'.map s.point) :
    F.map e' ◁ B' ≫ (θ'.naturality e').hom = (θ.naturality e').hom ≫ A' ▷ F'.map e' := by
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := he'
  obtain ⟨B₀, h⟩ := exists_appHom_of_point ⟨e', g, ε.inv, ε.hom, ε.inv_hom_id⟩ A'
    (commutes_of_iso η (commutes_id A'))
  have h' := commutes_of_comp he _ hA (commutes_of_retract r (commutes_comp _ _ hf h))
  rw [← hs, cancel_mono] at h'
  rwa [← PointTrans.hom_ext_point s h']

end CategoryTheory.Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions

variable {M : Type u} [Bicategory.{w, v} M]

section Tensor

variable {S : TensorAssociator M} {x y z : M}
  {P : S.tensorObj x (S.tensorObj y z) ⟶ S.tensorObj (S.tensorObj y z) x}
  {Q : S.tensorObj (S.tensorObj y z) x ⟶ S.tensorObj x (S.tensorObj y z)}
  {bxy : S.tensorObj x y ⟶ S.tensorObj y x} {byx : S.tensorObj y x ⟶ S.tensorObj x y}
  {bxz : S.tensorObj x z ⟶ S.tensorObj z x} {bzx : S.tensorObj z x ⟶ S.tensorObj x z}

/-- Trivialisations at two factors give one at the tensor product. -/
theorem exists_tensorCell_eq_factorsCell
    (R : S.assocApp x y z ≫ P ≫ S.assocApp y z x ≅
      S.tensorHom bxy (𝟙 z) ≫ S.assocApp y x z ≫ S.tensorHom (𝟙 y) bxz)
    (V : S.assocInvApp y z x ≫ Q ≫ S.assocInvApp x y z ≅
      S.tensorHom (𝟙 y) bzx ≫ S.assocInvApp y x z ≫ S.tensorHom byx (𝟙 z))
    (t : bxy ≫ byx ≅ 𝟙 _) (t' : bxz ≫ bzx ≅ 𝟙 _) :
    ∃ T : P ≫ Q ≅ 𝟙 _, Descent.tensorCell S x y z T = Descent.factorsCell R V t t' := by
  have h₁ : IsIso (leftMap₂ (S := S) y t'.hom) := ((tensorLeftBy S y).map₂Iso t').isIso_hom
  have h₂ : IsIso (rightMap₂ (S := S) t.hom z) := ((tensorRightBy S z).map₂Iso t).isIso_hom
  have : IsIso (Descent.factorsCell R V t t') := by
    unfold Descent.factorsCell bicategoricalComp
    infer_instance
  let i := whiskerLeftIso (S.assocApp x y z) (λ_ (S.assocInvApp x y z)) ≪≫
    (S.assocUnitIso x y z).symm
  obtain ⟨K, hK⟩ := (whiskerLeftIsoEquiv (S.assocUnitIso x y z) (S.assocCounitIso x y z) _
    _).surjective (asIso (Descent.factorsCell R V t t') ≪≫ i.symm)
  obtain ⟨T, hT⟩ := (whiskerRightIsoEquiv (S.assocCounitIso x y z).symm
    (S.assocUnitIso x y z).symm _ _).surjective K
  refine ⟨T, ?_⟩
  have h : S.assocApp x y z ◁ (T.hom ▷ S.assocInvApp x y z) =
      Descent.factorsCell R V t t' ≫ i.inv :=
    (congrArg (S.assocApp x y z ◁ ·) (congrArg Iso.hom hT)).trans (congrArg Iso.hom hK)
  have e : Descent.tensorCell S x y z T =
      S.assocApp x y z ◁ (T.hom ▷ S.assocInvApp x y z) ≫ i.hom := by
    simp [Descent.tensorCell, bicategoricalComp, i]
  rw [e, h, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end Tensor

variable {C : MonoidalBicategory M} {W W' X Y Y' Z Z' : HalfBraided C}

/-- The square of the double half-braiding of `W` with half-braided objects at a 1-morphism between
them. -/
def squareAfter (W : HalfBraided C) (f : Y ⟶ Y') :
    C.tensorHom (𝟙 W.obj) (TwoHalfBraiding.Hom.hom f) ≫
        W.braiding.app Y'.obj ≫ Y'.braiding.app W.obj ≅
      (W.braiding.app Y.obj ≫ Y.braiding.app W.obj) ≫
        C.tensorHom (𝟙 W.obj) (TwoHalfBraiding.Hom.hom f) :=
  pasteNat (W.braiding.squares (TwoHalfBraiding.Hom.hom f)) (TwoHalfBraiding.Hom.cell f W.obj)

/-- The double half-braidings of `W` with half-braided objects, as a transformation between
pseudofunctors to the centre. -/
def CentreLaws.doubleAfter (L : CentreLaws C) (W : HalfBraided C) :
    tensorLeftBy L.tensorAssociator W ⟶ tensorLeftBy L.tensorAssociator W :=
  Pseudofunctor.StrongTrans.preWhisker (Bicategory.Prod.sectR W _).toPseudofunctor
    (doubleBraiding L.braid)

theorem CentreLaws.doubleAfter_naturality (L : CentreLaws C) (f : Y ⟶ Y') :
    ((L.doubleAfter W).naturality f).hom.1 = (squareAfter W f).hom := by
  have h₁ : crossSquare W.braiding.squares (TwoHalfBraiding.Hom.cell (𝟙 W))
      (TwoHalfBraiding.Hom.hom f) = W.braiding.squares (TwoHalfBraiding.Hom.hom f) :=
    crossSquare_idCell _
  have h₂ : crossSquare Y.braiding.squares (TwoHalfBraiding.Hom.cell f)
      (TwoHalfBraiding.Hom.hom (𝟙 W)) = TwoHalfBraiding.Hom.cell f W.obj := crossSquare_id _ _
  exact congrArg₂ (fun a b => (pasteNat a b).hom) h₁ h₂

/-- **Central trivialisations pass to retracts**, if they commute with the endomorphism of the
retraction. -/
theorem CentreLaws.exists_isCentralTrivialisation_of_point (L : CentreLaws C)
    (r : PointRetraction Y Y') {t : W.braiding.app Y.obj ≫ Y.braiding.app W.obj ≅ 𝟙 _}
    (hc : IsCentralTrivialisation t)
    (ht : SquareComm (squareAfter W (r.point ≫ r.back)) (idNat _) t.hom t.hom) :
    ∃ t' : W.braiding.app Y'.obj ≫ Y'.braiding.app W.obj ≅ 𝟙 _, IsCentralTrivialisation t' ∧
      SquareComm (squareAfter W r.point) (idNat _) t.hom t'.hom := by
  let T : (L.doubleAfter W).app Y ≅ (𝟙 (tensorLeftBy L.tensorAssociator W) : _ ⟶ _).app Y :=
    HalfBraided.isoMk t hc
  obtain ⟨T', hT'⟩ := Pseudofunctor.StrongTrans.exists_appIso_of_point (θ := L.doubleAfter W)
    (θ' := 𝟙 _) r T (Subtype.ext (ht.trans (congrArg (· ≫ t.hom ▷ C.tensorHom (𝟙 W.obj)
      (TwoHalfBraiding.Hom.hom (r.point ≫ r.back))) (L.doubleAfter_naturality _).symm)))
  exact ⟨isoVal T', T'.hom.2, (congrArg Subtype.val hT').trans (congrArg (· ≫ t.hom ▷ C.tensorHom
    (𝟙 W.obj) (TwoHalfBraiding.Hom.hom r.point)) (L.doubleAfter_naturality _))⟩

/-- **1-morphisms that commute with trivialisations at `Y`** do so with those at a retract. -/
theorem squareComm_doubleSquare_of_point (r : PointRetraction Y Y') (f : W ⟶ W')
    {t : W.braiding.app Y.obj ≫ Y.braiding.app W.obj ≅ 𝟙 _}
    {u : W'.braiding.app Y.obj ≫ Y.braiding.app W'.obj ≅ 𝟙 _}
    {t' : W.braiding.app Y'.obj ≫ Y'.braiding.app W.obj ≅ 𝟙 _}
    {u' : W'.braiding.app Y'.obj ≫ Y'.braiding.app W'.obj ≅ 𝟙 _}
    (ht : SquareComm (squareAfter W r.point) (idNat _) t.hom t'.hom)
    (hu : SquareComm (squareAfter W' r.point) (idNat _) u.hom u'.hom)
    (h : SquareComm (doubleSquare f Y) (idNat _) t.hom u.hom) :
    SquareComm (doubleSquare f Y') (idNat _) t'.hom u'.hom := by
  have H := squareComm_double (X := W) (Y := W') (TwoHalfBraiding.Hom.natural r.point)
    (TwoHalfBraiding.Hom.natural f (TwoHalfBraiding.Hom.hom r.point))
  exact PointTrans.hom_ext_point
    (F := (HalfBraided.forget C).comp (tensorLeftBy C.toTensorAssociator W.obj)) r
    (SquareComm.cube_middle
      (SquareComm.inv (squareAfter W r.point).symm (squareAfter W' r.point).symm
        (SquareComm.transpose _ _ _ _ _ _ H))
      ((SquareComm.rightUnitor_hom _).comp (SquareComm.leftUnitor_inv _)) h ht hu)

/-- Trivialisations at tensor products are natural if those at the factors are. -/
theorem squareComm_tensor_of_factors {f : Y ⟶ Y'} {g : Z ⟶ Z'}
    {t : X.braiding.app Y.obj ≫ Y.braiding.app X.obj ≅ 𝟙 _}
    {u : X.braiding.app Z.obj ≫ Z.braiding.app X.obj ≅ 𝟙 _}
    {t' : X.braiding.app Y'.obj ≫ Y'.braiding.app X.obj ≅ 𝟙 _}
    {u' : X.braiding.app Z'.obj ≫ Z'.braiding.app X.obj ≅ 𝟙 _}
    (ht : SquareComm (squareAfter X f) (idNat _) t.hom t'.hom)
    (hu : SquareComm (squareAfter X g) (idNat _) u.hom u'.hom)
    {T : X.braiding.app (C.tensorObj Y.obj Z.obj) ≫
      tensorFamily Y.braiding.app Z.braiding.app X.obj ≅ 𝟙 _}
    {T' : X.braiding.app (C.tensorObj Y'.obj Z'.obj) ≫
      tensorFamily Y'.braiding.app Z'.braiding.app X.obj ≅ 𝟙 _}
    (hT : Descent.tensorCell C.toTensorAssociator X.obj Y.obj Z.obj T =
      Descent.factorsCell (X.braiding.monoidality Y.obj Z.obj)
        (hexagonCell Y.braiding.app Z.braiding.app X.obj) t u)
    (hT' : Descent.tensorCell C.toTensorAssociator X.obj Y'.obj Z'.obj T' =
      Descent.factorsCell (X.braiding.monoidality Y'.obj Z'.obj)
        (hexagonCell Y'.braiding.app Z'.braiding.app X.obj) t' u') :
    SquareComm (pasteNat
        (X.braiding.squares (C.tensorHom (TwoHalfBraiding.Hom.hom f) (TwoHalfBraiding.Hom.hom g)))
        (HigherFusion.tensorCell (TwoHalfBraiding.Hom.cell f) (TwoHalfBraiding.Hom.cell g) X.obj))
      (idNat _) T.hom T'.hom := by
  refine squareComm_of_tensorCell (S := C.toTensorAssociator) (g := 𝟙 X.obj) ?_
  rw [hT, hT']
  exact squareComm_factorsCell (X.braiding.monoidality_naturality _ _)
    (hexagonCell_squareComm _ _) ht hu

/-- **Products of trivialisations pass to retracts.** Let trivialisations at `Y` and `Z` multiply to
one at `V` along an equivalence `e`, and let `e` followed by the point of a retraction be a retract
of `f ⊗ g` followed by `e'`. The trivialisations that belong to the given ones along `f`, `g` and
the point multiply along `e'`. -/
theorem Multiply.of_retract (L : TensorLaws C) {V V' : HalfBraided C}
    {e : L.tensor.obj (Y, Z) ⟶ V} (he : Bicategory.IsEquivalence e)
    {e' : L.tensor.obj (Y', Z') ⟶ V'} (he' : Bicategory.IsEquivalence e') {f : Y ⟶ Y'} {g : Z ⟶ Z'}
    (s : PointRetraction V V') (r : Retract (e ≫ s.point) (L.tensor.map (f ×ₘ g) ≫ e'))
    {t : X.braiding.app Y.obj ≫ Y.braiding.app X.obj ≅ 𝟙 _}
    {u : X.braiding.app Z.obj ≫ Z.braiding.app X.obj ≅ 𝟙 _}
    {q : X.braiding.app V.obj ≫ V.braiding.app X.obj ≅ 𝟙 _}
    {t' : X.braiding.app Y'.obj ≫ Y'.braiding.app X.obj ≅ 𝟙 _}
    {u' : X.braiding.app Z'.obj ≫ Z'.braiding.app X.obj ≅ 𝟙 _}
    {q' : X.braiding.app V'.obj ≫ V'.braiding.app X.obj ≅ 𝟙 _}
    (ht : SquareComm (squareAfter X f) (idNat _) t.hom t'.hom)
    (hu : SquareComm (squareAfter X g) (idNat _) u.hom u'.hom)
    (hq : SquareComm (squareAfter X s.point) (idNat _) q.hom q'.hom)
    (h : Multiply (X := X) (TwoHalfBraiding.Hom.cell e X.obj) t u q) :
    Multiply (X := X) (TwoHalfBraiding.Hom.cell e' X.obj) t' u' q' := by
  obtain ⟨T, h₁, h₂⟩ := h
  obtain ⟨T', h'⟩ := exists_tensorCell_eq_factorsCell (X.braiding.monoidality Y'.obj Z'.obj)
    (hexagonCell Y'.braiding.app Z'.braiding.app X.obj) t' u'
  exact ⟨T', Pseudofunctor.StrongTrans.commutes_of_retract_comp
    (θ := braidingBack X ≫ braidingAt C X.obj) (θ' := 𝟙 _) he s he' r (A := T.hom) (B := q.hom)
    (A' := T'.hom) (B' := q'.hom) h₁ (squareComm_tensor_of_factors ht hu h₂ h') hq, h'⟩

end FurtherProofs.EmergentFermions

end
