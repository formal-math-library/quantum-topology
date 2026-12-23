import Canon.BraidedDualizability.BrTensExistence.Proofs
import Canon.BraidedDualizability.Invertible
import Canon.PrTensor.FramedFieldTheory.Proofs.BrFusPart.Invertible.Main
import Canon.PrTensor.Presentation.Proofs.AdjointOne.Main
import Canon.PrTensor.Presentation.Proofs.Duals.Dual
import Canon.PrTensor.Presentation.Proofs.Invertible.Spaces
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# Braided fusion categories invertible in `BrTens` are invertible in `BrFus`

Let `X` be a braided fusion category that is invertible in the Morita 4-category of all braided
tensor categories. The evaluation of `X` and its braiding reverse is then an equivalence, so its
right adjoint, which is its opposite and hence a multifusion category, is an inverse. The
bimodule categories that compare the composites with the identities are invertible, so they are
finite semisimple and everything takes place in `BrFus`. In every space presented as `BrFus` the
object of `X` is invertible.

## Main results

* `FurtherProofs.isIso_of_isIso_zigzags`: a counit with invertible zigzags at an invertible
  object is invertible.
* `FurtherProofs.arrLabel_comp_mopAlg`: a 1-morphism to the vector spaces with invertible label
  is inverse to its opposite.
* `FurtherProofs.isInvertibleObject_of_isBrFus`: invertibility in `BrFus`.
* `FurtherProofs.isInvertibleObj_obj`: invertibility in presented spaces.

See more: Brochier, Jordan, Safronov, Snyder, *Invertible braided tensor categories*.
-/

universe v u

open CategoryTheory MonoidalCategory HigherCat HigherCat.NUpleSimplicialSpace PrTensor
open Canon.Bridge.PrTensorCells
open scoped Bicategory

namespace FurtherProofs

open BraidedDualizability Reading LevelOne AdjointOne

section Monoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {x y z : C}

/-- The evaluation of an exact pairing of an invertible object is invertible. -/
theorem isIso_evaluation [ExactPairing x y] (u : y ⊗ z ≅ 𝟙_ C) : IsIso (ε_ x y) := by
  have : (tensorLeft y).IsEquivalence :=
    (CategoryTheory.Equivalence.mk (tensorLeft y) (tensorLeft z)
      ((leftUnitorNatIso C).symm ≪≫ (curriedTensor C).mapIso ((β_ z y ≪≫ u).symm) ≪≫
        tensorLeftTensor z y)
      ((tensorLeftTensor y z).symm ≪≫ (curriedTensor C).mapIso u ≪≫
        leftUnitorNatIso C)).isEquivalence_functor
  have h : (tensorLeftAdjunction x y).counit.app (𝟙_ C) = y ◁ (ρ_ x).hom ≫ ε_ x y := by
    change y ◁ 𝟙 (x ⊗ 𝟙_ C) ≫ (α_ y x (𝟙_ C)).inv ≫ ε_ x y ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom = _
    rw [unitors_equal, rightUnitor_naturality]
    simp
  exact IsIso.of_isIso_fac_left h.symm

/-- A counit with invertible zigzags at an invertible object is invertible. -/
theorem isIso_of_isIso_zigzags (u : y ⊗ z ≅ 𝟙_ C) (g : 𝟙_ C ⟶ x ⊗ y) (e : y ⊗ x ⟶ 𝟙_ C)
    (hr : IsIso (rightSnake g e)) (hl : IsIso (leftSnake g e)) : IsIso e := by
  set a := y ◁ inv (leftSnake g e) ≫ e with ha
  have h₁ : leftSnake g a = 𝟙 x := by
    rw [ha, leftSnake_comp_whiskerLeft, IsIso.inv_hom_id]
  have h₂ : rightSnake g (inv (rightSnake g e) ▷ x ≫ e) = 𝟙 y := by
    rw [rightSnake_comp_whiskerRight, IsIso.inv_hom_id]
  have hab : inv (rightSnake g e) ▷ x ≫ e = a := by
    simpa [h₁, h₂] using whiskerLeft_leftSnake_comp g a (inv (rightSnake g e) ▷ x ≫ e)
  rw [hab] at h₂
  let p : ExactPairing x y :=
    { coevaluation' := g, evaluation' := a
      coevaluation_evaluation' := by
        rw [← cancel_epi (ρ_ y).inv, ← cancel_mono (λ_ y).hom]
        simpa [rightSnake] using h₂
      evaluation_coevaluation' := by
        rw [← cancel_epi (λ_ x).inv, ← cancel_mono (ρ_ x).hom]
        simpa [leftSnake] using h₁ }
  have : IsIso a := @isIso_evaluation _ _ _ _ x y z p u
  exact IsIso.of_isIso_fac_left ha.symm

omit [MonoidalCategory C] [BraidedCategory C] in
/-- A morphism is invertible when it is so between two isomorphisms. -/
theorem isIso_of_isIso_conj {a b c d : C} (i : a ≅ b) (f : b ⟶ c) (j : d ≅ c)
    (h : IsIso (i.hom ≫ f ≫ j.inv)) : IsIso f :=
  (isIso_comp_right_iff f j.inv).1 ((isIso_comp_left_iff i.hom _).1 h)

end Monoidal

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} {S : SubBrTens k}

section Labels

variable (P : BrTensPresentation S A)

/-- Labelled 1-morphisms are isomorphic exactly when they have one label. -/
theorem nonempty_iso_iff_arrLabel_eq {i j : (oneLabels P).Bicat (oneComparison P)} (f g : i ⟶ j) :
    Nonempty (f ≅ g) ↔ Objects.arrLabel P ((oneLabels P).label _ f) =
      Objects.arrLabel P ((oneLabels P).label _ g) := by
  refine ⟨fun ⟨e⟩ => congrArg (hoPointsFunctor P.monoidal 1).map
    (hoCat.homMk_eq_of_isEquivalentObj (isEquivalentObj_of_hoCat_iso
      (isComplete_oneHom P i.val j.val) ⟨(oneLabels P).cellHom _ e.hom,
        (oneLabels P).cellHom _ e.inv, congrArg ((oneLabels P).cellHom _) e.hom_inv_id,
        congrArg ((oneLabels P).cellHom _) e.inv_hom_id⟩)), fun h => ?_⟩
  have := isEquivalence_hoPointsFunctor P.monoidal 1
  obtain ⟨e⟩ := hoCat.nonempty_iso_of_isEquivalentObj
    ((isEquivalentObj_iff_of_isCompleteNFoldSegal (isComplete_oneHom P i.val j.val) _ _).2
      (π₀_mk_eq_of_homMk_eq P.complete ((hoPointsFunctor P.monoidal 1).map_injective h)))
  exact ⟨⟨(oneLabels P).cell _ e.hom, (oneLabels P).cell _ e.inv,
    (oneLabels P).cellHom_injective _ e.hom_inv_id,
    (oneLabels P).cellHom_injective _ e.inv_hom_id⟩⟩

/-- The right adjoint of a 1-morphism with invertible label has the inverse label. -/
theorem arrLabel_comp_eq_id {i j : (oneLabels P).Bicat (oneComparison P)} {f : i ⟶ j} {g : j ⟶ i}
    (adj : f ⊣ g) (h : IsIso (Objects.arrLabel P ((oneLabels P).label _ f))) :
    Objects.arrLabel P ((oneLabels P).label _ f) ≫ Objects.arrLabel P ((oneLabels P).label _ g) =
        𝟙 _ ∧
      Objects.arrLabel P ((oneLabels P).label _ g) ≫ Objects.arrLabel P ((oneLabels P).label _ f) =
        𝟙 _ := by
  obtain ⟨d, hd⟩ := Objects.arrLabel_surjective P (X := j.val) (Y := i.val)
    (inv (Objects.arrLabel P ((oneLabels P).label _ f)))
  let d' : j ⟶ i := d
  obtain ⟨η⟩ := (nonempty_iso_iff_arrLabel_eq P (𝟙 i) (f ≫ d')).2
    ((Objects.arrLabel_regular P i.val).trans ((IsIso.hom_inv_id _).symm.trans
      ((congrArg (_ ≫ ·) hd.symm).trans (Objects.arrLabel_composite P (oneComposite S f d).2))))
  obtain ⟨θ⟩ := (nonempty_iso_iff_arrLabel_eq P (d' ≫ f) (𝟙 j)).2
    ((Objects.arrLabel_composite P (oneComposite S d f).2).symm.trans
      ((congrArg (· ≫ _) hd).trans ((IsIso.inv_hom_id _).trans
        (Objects.arrLabel_regular P j.val).symm)))
  let e := Bicategory.Equivalence.mkOfAdjointifyCounit η θ
  rw [(nonempty_iso_iff_arrLabel_eq P g d').1 ⟨Bicategory.conjugateIsoEquiv adj
    ⟨e.unit.hom, e.counit.hom, e.left_triangle_hom, e.right_triangle_hom⟩ (Iso.refl f)⟩, hd]
  exact ⟨IsIso.hom_inv_id _, IsIso.inv_hom_id _⟩

/-- In a space presented by a sub-4-category the objects invertible in it are invertible. -/
theorem isInvertibleObj_obj {X : S.Obj} (h : IsInvertibleObject S X) :
    IsInvertibleObj A (P.obj X) := by
  obtain ⟨Y, T, ⟨π⟩, C, D, E, F, ⟨c⟩, hE, ⟨d⟩, hF⟩ := h
  have := isEquivalence_hoPointsFunctor P.monoidal 1
  let Q := hoPointsFunctor P.monoidal 1
  have hT : IsEquivalentObj (A.obj (1 : ℕ)) (P.obj T) (P.obj ⟨BrTensCat.vect k, S.obj_vect⟩) :=
    isEquivalentObj_of_hoCat_iso P.complete
      ⟨hoCat.homMk (P.one C), hoCat.homMk (P.one D),
        Q.map_injective ((Q.map_comp _ _).trans ((Objects.arrLabel_composite P c).trans
          ((Objects.arrLabel_eq_of_isEquivalentOne P hE).trans
            ((Objects.arrLabel_regular P _).trans (Q.map_id _).symm)))),
        Q.map_injective ((Q.map_comp _ _).trans ((Objects.arrLabel_composite P d).trans
          ((Objects.arrLabel_eq_of_isEquivalentOne P hF).trans
            ((Objects.arrLabel_regular P _).trans (Q.map_id _).symm))))⟩
  obtain ⟨-, t, a, b, p, -⟩ := P.matchesProduct.1
  obtain ⟨-, e, -⟩ := id P.obj_vect
  let τ := (⟨(X, Y, T), π⟩ : Σ q : S.Obj × S.Obj × S.Obj, BrTensCat.Product q.1.1 q.2.1.1 q.2.2.1)
  exact ⟨P.obj Y, (t τ).as, e, isEquivalentObj_of_hoCat_iso P.complete (a τ),
    isEquivalentObj_of_hoCat_iso P.complete (b τ),
    (Invertible.isEquivalentObj_unit_iff P.symmetricMonoidal P.complete P.obj_vect e _).2
      (isEquivalentObj_trans_of_isCompleteNFoldSegal P.complete
        (isEquivalentObj_of_hoCat_iso P.complete (p τ)) hT)⟩

end Labels

section Evaluation

variable (P : BrTensPresentation (⊤ : SubBrTens k) A)

/-- An object invertible in `BrTens` labels an invertible object of the category on points. -/
theorem exists_objLabel_iso_unit {X : BrTensCat k}
    (h : IsInvertibleObject (⊤ : SubBrTens k) ⟨X, trivial⟩) :
    letI := (segalDiagram_hoPointsDiagram P.monoidal.1).monoidalCategory
    ∃ Y : (⊤ : SubBrTens k).Obj, Nonempty (Objects.objLabel P ⟨X, trivial⟩ ⊗ Objects.objLabel P Y ≅
      𝟙_ (gammaLevel (hoPointsDiagram P.monoidal.1) 1)) := by
  let := (segalDiagram_hoPointsDiagram P.monoidal.1).monoidalCategory
  obtain ⟨Y, T, ⟨π⟩, C, D, E, F, ⟨c⟩, hE, ⟨d⟩, hF⟩ := h
  obtain ⟨i⟩ := Objects.nonempty_vectIso P
  refine ⟨Y, ⟨(Objects.exists_productIso P).choose (X := ⟨X, trivial⟩) (Y := Y) (Z := T) π ≪≫
    ⟨Objects.arrLabel P C, Objects.arrLabel P D, ?_, ?_⟩ ≪≫ i.symm⟩⟩
  · rw [Objects.arrLabel_composite P c, Objects.arrLabel_eq_of_isEquivalentOne P hE]
    exact Objects.arrLabel_regular P T
  · rw [Objects.arrLabel_composite P d, Objects.arrLabel_eq_of_isEquivalentOne P hF]
    exact Objects.arrLabel_regular P _

/-- An object invertible in `BrTens` has an evaluation with invertible label. -/
theorem exists_isIso_arrLabel_evaluation {X : BrTensCat k}
    (h : IsInvertibleObject (⊤ : SubBrTens k) ⟨X, trivial⟩) :
    ∃ (W : (⊤ : SubBrTens k).Obj) (π : BrTensCat.Product X X.bop W.1),
      IsIso (Objects.arrLabel P (X := W) (Y := ⟨BrTensCat.vect k, trivial⟩)
        ⟨evaluation π, trivial⟩) := by
  let := (segalDiagram_hoPointsDiagram P.monoidal.1).monoidalCategory
  let := (segalDiagram_hoPointsDiagram P.monoidal.1).symmetricCategory
  let L := DualLabels.Labels.ofPresentation P (R := (⊤ : SubBrTens k)) (fun hD => hD)
  obtain ⟨Y, ⟨u⟩⟩ := exists_objLabel_iso_unit P h
  obtain ⟨W, W', π, ρ, hr, hl⟩ := BrTensModel.Duals.exists_isIso_zigzags P ⟨X, trivial⟩
  exact ⟨W, π, isIso_of_isIso_conj (L.productIso π) _ L.vectIso
    (isIso_of_isIso_zigzags u _ _ hr hl)⟩

/-- A 1-morphism to the vector spaces with invertible label is inverse to its opposite. -/
theorem arrLabel_comp_mopAlg {W : (⊤ : SubBrTens k).Obj} (F : CentralAlg W.1 (BrTensCat.vect k))
    (h : IsIso (Objects.arrLabel P (X := W) (Y := ⟨BrTensCat.vect k, trivial⟩) ⟨F, trivial⟩)) :
    Objects.arrLabel P (X := W) (Y := ⟨BrTensCat.vect k, trivial⟩) ⟨F, trivial⟩ ≫
        Objects.arrLabel P (X := ⟨BrTensCat.vect k, trivial⟩) (Y := W) ⟨mopAlg F, trivial⟩ = 𝟙 _ ∧
      Objects.arrLabel P (X := ⟨BrTensCat.vect k, trivial⟩) (Y := W) ⟨mopAlg F, trivial⟩ ≫
        Objects.arrLabel P (X := W) (Y := ⟨BrTensCat.vect k, trivial⟩) ⟨F, trivial⟩ = 𝟙 _ := by
  let f : (⟨W⟩ : (oneLabels P).Bicat (oneComparison P)) ⟶ vectObj P (oneComparison P) :=
    (⟨F, trivial⟩ : (⊤ : SubBrTens k).One W ⟨BrTensCat.vect k, trivial⟩)
  let g : vectObj P (oneComparison P) ⟶ (⟨W⟩ : (oneLabels P).Bicat (oneComparison P)) :=
    (⟨mopAlg F, trivial⟩ : (⊤ : SubBrTens k).One ⟨BrTensCat.vect k, trivial⟩ W)
  obtain ⟨adj⟩ := nonempty_adjunction_in (f := f) (g := g) (fun _ => trivial) (fun _ => trivial)
    (fun l => ⟨isLeftAdjoint_loop (fun _ => trivial) (fun _ => trivial) (fun _ => trivial) l,
      isRightAdjoint_loop (fun _ => trivial) (fun _ => trivial) (fun _ => trivial) l⟩)
    (fun h _ => exists_counit_universal (fun _ => trivial) (fun _ => trivial) h) (mopAlgPairing F)
  exact arrLabel_comp_eq_id P adj h

end Evaluation

section BrFus

variable (hS : S.IsBrFus)

include hS

/-- 1-morphisms of `BrFus` equivalent in `BrTens` are equivalent in `BrFus`. -/
theorem isEquivalentOne_of_top {X Y : S.Obj} {C D : S.One X Y}
    (h : IsEquivalentOne (⊤ : SubBrTens k) (X := ⟨X.1, trivial⟩) (Y := ⟨Y.1, trivial⟩)
      ⟨C.1, trivial⟩ ⟨D.1, trivial⟩) : IsEquivalentOne S C D := by
  obtain ⟨f⟩ := (Invertible.isEquivalentOne_iff _ _).1 h
  obtain ⟨p⟩ := nonempty_centeredComposite_centeredBack f.hom_inv
  obtain ⟨q⟩ := nonempty_centeredComposite_centeredBack f.inv_hom
  rw [centeredBack_identityBimodule] at p q
  have hC := (hS.2.2.1 C.1).1 C.2
  have hD := (hS.2.2.1 D.1).1 D.2
  exact ⟨⟨centeredBack f.hom, (hS.2.2.2.1 _).2
      (FFT.isFiniteSemisimple_of_invertible p.toComposite q.toComposite hC hD)⟩,
    ⟨centeredBack f.inv, (hS.2.2.2.1 (C := D) (D := C) _).2
      (FFT.isFiniteSemisimple_of_invertible q.toComposite p.toComposite hD hC)⟩,
    ⟨CenteredBimod.regular C.1, S.two_regular C.2⟩, ⟨CenteredBimod.regular D.1, S.two_regular D.2⟩,
    ⟨p⟩, ⟨Bicategory.Equivalence.id _, S.three_id (S.two_regular C.2),
      S.three_id (S.two_regular C.2)⟩,
    ⟨q⟩, ⟨Bicategory.Equivalence.id _, S.three_id (S.two_regular D.2),
      S.three_id (S.two_regular D.2)⟩⟩

/-- A braided fusion category invertible in `BrTens` is invertible in `BrFus`: the inverse is the
braiding reverse, and the evaluation and its opposite are multifusion. -/
theorem isInvertibleObject_of_isBrFus {X : BrTensCat k} (hX : S.obj X)
    (h : IsInvertibleObject (⊤ : SubBrTens k) ⟨X, trivial⟩) : IsInvertibleObject S ⟨X, hX⟩ := by
  obtain ⟨A, -, ⟨P⟩⟩ := exists_brTens_proved k
  obtain ⟨W, π, hW⟩ := exists_isIso_arrLabel_evaluation P h
  obtain ⟨h₁, h₂⟩ := arrLabel_comp_mopAlg P (evaluation π) hW
  have hc := DualLabels.hasBopCells_of_isBrFus hS
  have hW' : S.obj W.1 := S.obj_product π hX (hc.obj_bop hX)
  let F : S.One ⟨W.1, hW'⟩ ⟨BrTensCat.vect k, S.obj_vect⟩ :=
    ⟨evaluation π, hc.one_of_toTensCat_eq hX hW' S.obj_vect rfl⟩
  let G : S.One ⟨BrTensCat.vect k, S.obj_vect⟩ ⟨W.1, hW'⟩ :=
    ⟨mopAlg (evaluation π), one_mop hS F⟩
  let E := oneComposite S F G
  let E' := oneComposite S G F
  refine ⟨⟨X.bop, hc.obj_bop hX⟩, ⟨W.1, hW'⟩, ⟨π⟩, F, G, E.1.2.2, E'.1.2.2, ⟨E.2⟩,
    isEquivalentOne_of_top hS (Objects.isEquivalentOne_of_arrLabel_eq P ?_), ⟨E'.2⟩,
    isEquivalentOne_of_top hS (Objects.isEquivalentOne_of_arrLabel_eq P ?_)⟩
  · exact (Objects.arrLabel_composite P (X := W) (Y := ⟨BrTensCat.vect k, trivial⟩) (Z := W)
      (C := ⟨F.1, trivial⟩) (D := ⟨G.1, trivial⟩) (E := ⟨E.1.2.2.1, trivial⟩) E.2).symm.trans
        (h₁.trans (Objects.arrLabel_regular P W).symm)
  · exact (Objects.arrLabel_composite P (X := ⟨BrTensCat.vect k, trivial⟩) (Y := W)
      (Z := ⟨BrTensCat.vect k, trivial⟩) (C := ⟨G.1, trivial⟩) (D := ⟨F.1, trivial⟩)
      (E := ⟨E'.1.2.2.1, trivial⟩) E'.2).symm.trans
        (h₂.trans (Objects.arrLabel_regular P ⟨BrTensCat.vect k, trivial⟩).symm)

end BrFus

end FurtherProofs
