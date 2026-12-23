/-
1-morphisms between neutral objects commute or anticommute with the odd object.
-/
import Canon.Lemmas.Bicategory.HomomorphismScalar
import Canon.Lemmas.TopologicalTheories.Fusion.FixedPoints.Collapse
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.CentralizedHom
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.Neutral
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.TrivialisedRetract
import Canon.Lemmas.SemisimpleAbelian.Indecomposable

/-!
# Signs of 1-morphisms between neutral objects

Let `W` and `W'` be neutral for an odd pair. A 1-morphism `f : W ⟶ W'` of the centre commutes with
the trivialisations up to a scalar at the unit and one at the odd object, if it stays simple there.
These scalars multiply as the trivialisations do. So the first one is `1` and the second one is a
sign.

## Main results

* `FurtherProofs.EmergentFermions.Multiply.squareComm_doubleSquare`: 1-morphisms that commute with
  trivialisations at two objects.
* `FurtherProofs.EmergentFermions.OddPair.Neutral.commutes_or_anticommutes`: the signs.
* `FurtherProofs.EmergentFermions.OddPair.Neutral.Anticommutes.comp`: signs multiply.
-/

universe w₀ w v u

open CategoryTheory Bicategory Limits HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {k : Type w₀} [Field k]

section Scalars

variable {M : Type u} [Bicategory.{w, v} M] [∀ a b : M, Preadditive (a ⟶ b)]
  [∀ a b : M, Linear k (a ⟶ b)]

section Plain

variable [LocallyLinear k M] {a b : M} {u : a ⟶ b} {x : a ⟶ a} {y : b ⟶ b} (n : u ≫ y ≅ x ≫ u)
  (s : x ≅ 𝟙 a) (t : y ≅ 𝟙 b)

/-- Trivialisations commute with a 1-morphism that has scalar endomorphisms only, up to a scalar. -/
theorem exists_squareComm_unitSMul (hu : ∀ φ : u ⟶ u, ∃ c : k, c • 𝟙 u = φ) (hu₀ : ¬ IsZero u) :
    ∃ c : kˣ, SquareComm n (idNat u) (s.unitSMul c).hom t.hom := by
  obtain ⟨c, hc⟩ := hu (collapse n s t).hom
  have hc₀ : c ≠ 0 := fun h => hu₀ ((IsZero.iff_id_eq_zero u).2 (by
    rw [← (collapse n s t).hom_inv_id, ← hc, h, zero_smul, zero_comp]))
  refine ⟨(Units.mk0 c hc₀)⁻¹, squareComm_idNat
    ((collapse_hom_eq_id_iff n (s.unitSMul (Units.mk0 c hc₀)⁻¹) t).1 ?_)⟩
  have h : (collapse n (s.unitSMul (Units.mk0 c hc₀)⁻¹) t).hom = c⁻¹ • (collapse n s t).hom := by
    simp [collapse, LocallyLinear.smul_whiskerRight]
  rw [h, ← hc, smul_smul, inv_mul_cancel₀ hc₀, one_smul]

variable {n s t}

/-- The scalar is unique. -/
theorem unit_eq_of_squareComm (hu₀ : ¬ IsZero u) {c d : kˣ}
    (hc : SquareComm n (idNat u) (s.unitSMul c).hom t.hom)
    (hd : SquareComm n (idNat u) (s.unitSMul d).hom t.hom) : c = d := by
  by_contra hcd
  have h : (c : k) • s.hom ▷ u = (d : k) • s.hom ▷ u := by
    simpa [LocallyLinear.smul_whiskerRight] using (cancel_epi n.hom).1 (hc.symm.trans hd)
  have h₀ : s.hom ▷ u = 0 :=
    (smul_eq_zero.1 ((sub_smul _ _ _).trans (sub_eq_zero.2 h))).resolve_left
      fun h' => hcd (Units.ext (sub_eq_zero.1 h'))
  have h₁ : 𝟙 (𝟙 a ≫ u) = 0 := by
    rw [← inv_hom_whiskerRight s u, h₀, comp_zero]
  exact hu₀ (((IsZero.iff_id_eq_zero _).2 h₁).of_iso (λ_ u).symm)

end Plain

variable {MC : MonoidalBicategory M} {x y z : M}

/-- The trivialisation of the double braiding with a tensor product is linear. -/
theorem tensorCell_unitSMul [LocallyLinear k M] {S : TensorAssociator M}
    {P : S.tensorObj x (S.tensorObj y z) ⟶ S.tensorObj (S.tensorObj y z) x}
    {P' : S.tensorObj (S.tensorObj y z) x ⟶ S.tensorObj x (S.tensorObj y z)} (T : P ≫ P' ≅ 𝟙 _)
    (c : kˣ) : Descent.tensorCell S x y z (T.unitSMul c) =
      (c : k) • Descent.tensorCell S x y z T := by
  simp [Descent.tensorCell, bicategoricalComp, LocallyLinear.smul_whiskerRight,
    LocallyLinear.whiskerLeft_smul]

/-- The trivialisation factor by factor is bilinear. -/
theorem factorsCell_unitSMul (hM : MC.IsLinear k) {bxy : MC.tensorObj x y ⟶ MC.tensorObj y x}
    {byx : MC.tensorObj y x ⟶ MC.tensorObj x y} {bxz : MC.tensorObj x z ⟶ MC.tensorObj z x}
    {bzx : MC.tensorObj z x ⟶ MC.tensorObj x z}
    {P : MC.tensorObj x (MC.tensorObj y z) ⟶ MC.tensorObj (MC.tensorObj y z) x}
    {P' : MC.tensorObj (MC.tensorObj y z) x ⟶ MC.tensorObj x (MC.tensorObj y z)}
    (R : MC.assocApp x y z ≫ P ≫ MC.assocApp y z x ≅
      MC.tensorHom bxy (𝟙 z) ≫ MC.assocApp y x z ≫ MC.tensorHom (𝟙 y) bxz)
    (Q : MC.assocInvApp y z x ≫ P' ≫ MC.assocInvApp x y z ≅
      MC.tensorHom (𝟙 y) bzx ≫ MC.assocInvApp y x z ≫ MC.tensorHom byx (𝟙 z))
    (t : bxy ≫ byx ≅ 𝟙 _) (t' : bxz ≫ bzx ≅ 𝟙 _) (c d : kˣ) :
    Descent.factorsCell (S := MC.toTensorAssociator) R Q (t.unitSMul c) (t'.unitSMul d) =
      ((c * d : kˣ) : k) • Descent.factorsCell (S := MC.toTensorAssociator) R Q t t' := by
  have := hM.toLocallyLinear
  have h₁ : leftMap₂ (S := MC.toTensorAssociator) y ((d : k) • t'.hom) =
    (d : k) • leftMap₂ y t'.hom := hM.map₂_smul_right _ _ _
  have h₂ : rightMap₂ (S := MC.toTensorAssociator) ((c : k) • t.hom) z =
    (c : k) • rightMap₂ t.hom z := hM.map₂_smul_left _ _ _
  simp [Descent.factorsCell, bicategoricalComp, LocallyLinear.smul_whiskerRight,
    LocallyLinear.whiskerLeft_smul, h₁, h₂, smul_smul]

end Scalars

variable {M : Type u} [Bicategory.{w, v} M] {C : MonoidalBicategory M}

/-- **A 1-morphism that commutes with trivialisations at two objects** commutes with their product
at an object equivalent to the tensor product. -/
theorem Multiply.squareComm_doubleSquare (L : TensorLaws C) {X X' Y Y' V : HalfBraided C}
    {e : L.tensor.obj (Y, Y') ⟶ V} (he : Bicategory.IsEquivalence e) (f : X ⟶ X')
    {t : X.braiding.app Y.obj ≫ Y.braiding.app X.obj ≅ 𝟙 _}
    {t' : X.braiding.app Y'.obj ≫ Y'.braiding.app X.obj ≅ 𝟙 _}
    {r : X.braiding.app V.obj ≫ V.braiding.app X.obj ≅ 𝟙 _}
    {u : X'.braiding.app Y.obj ≫ Y.braiding.app X'.obj ≅ 𝟙 _}
    {u' : X'.braiding.app Y'.obj ≫ Y'.braiding.app X'.obj ≅ 𝟙 _}
    {s : X'.braiding.app V.obj ≫ V.braiding.app X'.obj ≅ 𝟙 _}
    (h : Multiply (TwoHalfBraiding.Hom.cell e X.obj) t t' r)
    (h' : Multiply (TwoHalfBraiding.Hom.cell e X'.obj) u u' s)
    (ht : SquareComm (doubleSquare f Y) (idNat _) t.hom u.hom)
    (ht' : SquareComm (doubleSquare f Y') (idNat _) t'.hom u'.hom) :
    SquareComm (doubleSquare f V) (idNat _) r.hom s.hom := by
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := he
  obtain ⟨T, hT, hT'⟩ := h
  obtain ⟨U, hU, hU'⟩ := h'
  exact squareComm_doubleSquare_of_point ⟨e, g, ε.inv, ε.hom, ε.inv_hom_id⟩ f hT hU
    (squareComm_pasted_inverse (TwoHalfBraiding.Hom.monoidal f Y.obj Y'.obj) ht ht' hT' hU')

variable [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)]

/-- Products of trivialisations are bilinear. -/
theorem Multiply.unitSMul (hC : C.IsLinear k) {X Y Y' W : HalfBraided C}
    {e : C.tensorObj Y.obj Y'.obj ⟶ W.obj}
    {γ : C.tensorHom e (𝟙 X.obj) ≫ W.braiding.app X.obj ≅
      tensorFamily Y.braiding.app Y'.braiding.app X.obj ≫ C.tensorHom (𝟙 X.obj) e}
    {t : X.braiding.app Y.obj ≫ Y.braiding.app X.obj ≅ 𝟙 _}
    {t' : X.braiding.app Y'.obj ≫ Y'.braiding.app X.obj ≅ 𝟙 _}
    {r : X.braiding.app W.obj ≫ W.braiding.app X.obj ≅ 𝟙 _} (h : Multiply γ t t' r) (c d : kˣ) :
    Multiply γ (t.unitSMul c) (t'.unitSMul d) (r.unitSMul (c * d)) := by
  obtain ⟨T, hT, hT'⟩ := h
  have := hC.toLocallyLinear
  exact ⟨T.unitSMul (c * d), hT.smul _, (tensorCell_unitSMul T _).trans
    ((congrArg (_ • ·) hT').trans (factorsCell_unitSMul hC _ _ t t' c d).symm)⟩

namespace OddPair

variable {L : TensorLaws C} {N : OddPair L} {W W' W'' : HalfBraided C}

/-- A 1-morphism of the centre **anticommutes** with the trivialisations of two neutral objects when
it commutes with those at the unit and anticommutes with those at the odd object. -/
def Neutral.Anticommutes (t : N.Neutral W) (t' : N.Neutral W') (f : W ⟶ W') : Prop :=
  SquareComm (doubleSquare f N.unit) (idNat _) t.unit.hom t'.unit.hom ∧
    SquareComm (doubleSquare f N.odd) (idNat _) (-t.odd.hom) t'.odd.hom

/-- **1-morphisms between neutral objects commute or anticommute** if they are simple after
tensoring with the unit and with the odd object. -/
theorem Neutral.commutes_or_anticommutes [IsAlgClosed k] (hC : IsFusionTwoCategory k C)
    (t : N.Neutral W) (t' : N.Neutral W') (f : W ⟶ W')
    (hu : Simple (C.tensorHom (TwoHalfBraiding.Hom.hom f) (𝟙 N.unit.obj)))
    (ho : Simple (C.tensorHom (TwoHalfBraiding.Hom.hom f) (𝟙 N.odd.obj))) :
    t.Commutes t' f ∨ t.Anticommutes t' f := by
  have := hC.isLinear.toLocallyLinear
  have hS := hC.isFiniteSemisimpleTwoCategory
  have key {a b : M} (g : a ⟶ b) [Simple g] (φ : g ⟶ g) : ∃ c : k, c • 𝟙 g = φ := by
    obtain ⟨c, hc⟩ := SemisimpleAbelian.exists_smul_id_of_division k
      (fun f => (eq_or_ne f 0).imp_right (hS.isFiniteSemisimple _ _).isIso_of_ne_zero)
      ((hS.isFiniteSemisimple _ _).2.1 _ _) φ
    exact ⟨c, hc.symm⟩
  obtain ⟨c, hc⟩ := exists_squareComm_unitSMul (doubleSquare f N.unit) t.unit t'.unit (key _)
    (Simple.not_isZero _)
  obtain ⟨d, hd⟩ := exists_squareComm_unitSMul (doubleSquare f N.odd) t.odd t'.odd (key _)
    (Simple.not_isZero _)
  have h₁ : d = c * d := unit_eq_of_squareComm (Simple.not_isZero _) hd
    ((t.act.unitSMul hC.isLinear c d).squareComm_doubleSquare L N.isEquivalence_act f t'.act hc hd)
  have h₂ : c = d * d := unit_eq_of_squareComm (Simple.not_isZero _) hc
    ((t.mul.unitSMul hC.isLinear d d).squareComm_doubleSquare L N.isEquivalence_mul f t'.mul hd hd)
  obtain rfl : c = 1 := right_eq_mul.1 h₁
  have h₃ : SquareComm (doubleSquare f N.unit) (idNat _) t.unit.hom t'.unit.hom := by
    simpa using hc
  obtain h | h := mul_self_eq_one_iff.1 (congrArg Units.val h₂).symm
  · exact .inl ⟨h₃, by simpa [h] using hd⟩
  · exact .inr ⟨h₃, by simpa [h] using hd⟩

/-- The composite of two 1-morphisms that anticommute commutes. -/
theorem Neutral.Anticommutes.comp (hC : IsFusionTwoCategory k C) {t : N.Neutral W}
    {t' : N.Neutral W'} {t'' : N.Neutral W''} {f : W ⟶ W'} {g : W' ⟶ W''} (hf : t.Anticommutes t' f)
    (hg : t'.Anticommutes t'' g) : t.Commutes t'' (f ≫ g) := by
  have := hC.isLinear.toLocallyLinear
  have h := hf.2.smul (-1 : k)
  rw [neg_smul, one_smul, neg_neg, neg_smul, one_smul] at h
  exact ⟨Pseudofunctor.StrongTrans.commutes_comp (θ := braidingAt C _ ≫ braidingBack _) (θ' := 𝟙 _)
      f g hf.1 hg.1, Pseudofunctor.StrongTrans.commutes_comp (θ := braidingAt C _ ≫ braidingBack _)
        (θ' := 𝟙 _) f g h hg.2⟩

end OddPair

end FurtherProofs.EmergentFermions
