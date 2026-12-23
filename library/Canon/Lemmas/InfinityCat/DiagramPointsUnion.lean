import Canon.Lemmas.InfinityCat.DiagramPointsLocal
import Canon.Lemmas.InfinityCat.LeftSectionsUnion
import Canon.Lemmas.InfinityCat.UniversalMapRestriction

/-!
# Points over diagrams on a union

Let `ψ : L ⊗ B ⟶ S` be a family of diagrams and `W` a left fibration over `S`.  The points over
the diagrams on a union of two simplicial subsets of `L` are the pairs of points over the two
parts that agree on the intersection.  Restriction along a simplicial subset is a trivial
fibration when `W` is local along it in every diagram, in particular when it is left anodyne, and
the points over diagrams on a point are the base change of `W`.

## Main results

* `InfinityCat.rlp_diagramPointsRestrict_of_restricts`: trivial restrictions.
* `InfinityCat.isPullback_diagramPointsMap_union`: the points over a union.
* `InfinityCat.isPullback_diagramPointsPoint`: the points over diagrams on a point.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
open Opposite

noncomputable section

namespace InfinityCat

open LeftLocalization

variable {S B L L' Z Z' : SSet.{u}} {ψ : L ⊗ B ⟶ S} {W : Over S}

/-- Restriction of points along a map of shapes, to the family of restricted diagrams. -/
def diagramPointsMap (a : L' ⟶ L) {ψ' : L' ⊗ B ⟶ S} (h : (a ▷ B) ≫ ψ = ψ') :
    diagramPoints ψ W ⟶ diagramPoints ψ' W :=
  diagramPointsRestrict ψ W a ≫ eqToHom (congrArg (diagramPoints · W) h)

/-- The diagrams in `W` of a family of points. -/
abbrev diagramPointsEval (x : Z ⟶ (diagramPoints ψ W).left) : L ⊗ Z ⟶ W.left :=
  uncurry (x ≫ pullback.fst _ _)

/-- The diagrams of a family of points lie over those of the family. -/
theorem diagramPointsEval_comp (x : Z ⟶ (diagramPoints ψ W).left) :
    diagramPointsEval x ≫ W.hom = (L ◁ (x ≫ (diagramPoints ψ W).hom)) ≫ ψ := by
  rw [← uncurry_natural_right, Category.assoc, pullback.condition, ← Category.assoc,
    uncurry_natural_left, uncurry_curry]
  rfl

/-- The diagrams are natural in the family of points. -/
theorem diagramPointsEval_naturality (z : Z' ⟶ Z) (x : Z ⟶ (diagramPoints ψ W).left) :
    (L ◁ z) ≫ diagramPointsEval x = diagramPointsEval (z ≫ x) := by
  rw [diagramPointsEval, diagramPointsEval, ← uncurry_natural_left, Category.assoc]

/-- The diagrams of restricted points are the restricted diagrams. -/
theorem diagramPointsEval_map (a : L' ⟶ L) {ψ' : L' ⊗ B ⟶ S} (h : (a ▷ B) ≫ ψ = ψ')
    (x : Z ⟶ (diagramPoints ψ W).left) :
    diagramPointsEval (x ≫ (diagramPointsMap a h).left) = (a ▷ Z) ≫ diagramPointsEval x := by
  subst h
  rw [diagramPointsMap, eqToHom_refl, Category.comp_id, diagramPointsEval, Category.assoc]
  refine (congrArg (fun t => uncurry (x ≫ t)) (pullback.lift_fst _ _ _)).trans ?_
  rw [← Category.assoc, uncurry_pre_app]

/-- A family of points is determined by its diagrams and its parameters. -/
theorem diagramPoints_hom_ext {x y : Z ⟶ (diagramPoints ψ W).left}
    (he : diagramPointsEval x = diagramPointsEval y)
    (hb : x ≫ (diagramPoints ψ W).hom = y ≫ (diagramPoints ψ W).hom) : x = y :=
  pullback.hom_ext (uncurry_injective he) hb

/-- The family of points given by diagrams over those of the family. -/
def diagramPointsLift (U : L ⊗ Z ⟶ W.left) (b : Z ⟶ B) (h : U ≫ W.hom = (L ◁ b) ≫ ψ) :
    Z ⟶ (diagramPoints ψ W).left :=
  pullback.lift (curry U) b (by rw [← curry_natural_right, h, curry_natural_left])

/-- The diagrams of the family of points given by diagrams. -/
theorem diagramPointsEval_lift (U : L ⊗ Z ⟶ W.left) (b : Z ⟶ B)
    (h : U ≫ W.hom = (L ◁ b) ≫ ψ) : diagramPointsEval (diagramPointsLift U b h) = U := by
  rw [diagramPointsEval, diagramPointsLift, pullback.lift_fst, uncurry_curry]

/-- The parameters of the family of points given by diagrams. -/
@[reassoc]
theorem diagramPointsLift_hom (U : L ⊗ Z ⟶ W.left) (b : Z ⟶ B)
    (h : U ≫ W.hom = (L ◁ b) ≫ ψ) : diagramPointsLift U b h ≫ (diagramPoints ψ W).hom = b :=
  pullback.lift_snd _ _ _

variable {J : SSet.{u}} {i : J ⟶ L}

/-- Restriction of points along a monomorphism is a left fibration. -/
theorem leftFibrations_diagramPointsMap [Mono i] (hW : SSet.leftFibrations W.hom)
    {ψ' : J ⊗ B ⟶ S} (h : (i ▷ B) ≫ ψ = ψ') :
    SSet.leftFibrations (diagramPointsMap (W := W) i h).left := by
  subst h
  rw [diagramPointsMap, eqToHom_refl, Category.comp_id]
  exact leftFibrations_diagramPointsRestrict hW

/-- When `W` is local along `i` in each diagram, restriction of points along it is a trivial
fibration. -/
theorem rlp_diagramPointsRestrict_of_restricts [Mono i] (hW : SSet.leftFibrations W.hom)
    (h : ∀ b, Restricts (diagramAt ψ i b) W) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (diagramPointsRestrict ψ W i).left := by
  let r := diagramPointsRestrict ψ W i
  refine (leftFibrations_diagramPointsRestrict hW).rlp_monomorphisms_of_fibres fun t n u hu => ?_
  let b := (diagramPoints ((i ▷ B) ≫ ψ) W).hom.app _ t
  have hub : u ≫ (diagramPoints ψ W).hom = SSet.const b := by
    rw [← Over.w r, ← Category.assoc, hu, SSet.const_comp]
  have hd : ∀ {M : SSet.{u}}, (L ◁ (SSet.const b : M ⟶ B)) ≫ ψ =
      fst L M ≫ lift (𝟙 L) (SSet.const b) ≫ ψ := fun {M} => by
    rw [← Category.assoc]
    exact congrArg (· ≫ ψ) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))
  obtain ⟨w, hw, hwu, hwv⟩ := exists_extension
    (h b (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι (MorphismProperty.monomorphisms.infer_property _))
    (diagramPointsEval u) (diagramPointsEval (SSet.const t : Δ[n] ⟶ _))
    ((diagramPointsEval_comp u).trans ((congrArg (fun v => (L ◁ v) ≫ ψ) hub).trans hd))
    (by
      refine (diagramPointsEval_comp _).trans ((congrArg (fun v => (J ◁ v) ≫ (i ▷ B) ≫ ψ)
        (SSet.const_comp _ _)).trans ?_)
      change (J ◁ SSet.const b) ≫ (i ▷ B) ≫ ψ = fst _ _ ≫ i ≫ lift (𝟙 L) (SSet.const b) ≫ ψ
      rw [whisker_exchange_assoc, hd, whiskerRight_fst_assoc])
    (by
      change (i ▷ _) ≫ diagramPointsEval u = _
      have e := diagramPointsEval_map (W := W) i (ψ := ψ) rfl u
      rw [diagramPointsMap, eqToHom_refl, Category.comp_id, hu] at e
      rw [← e]
      exact ((diagramPointsEval_naturality _ _).trans (congrArg _ (SSet.comp_const _ _))).symm)
  refine ⟨diagramPointsLift w (SSet.const b) (hw.trans hd.symm), diagramPoints_hom_ext ?_ ?_,
    diagramPoints_hom_ext ?_ ?_⟩
  · rw [← diagramPointsEval_naturality, diagramPointsEval_lift]
    exact hwu
  · rw [Category.assoc, diagramPointsLift_hom, SSet.comp_const, hub]
  · have e := diagramPointsEval_map (W := W) i (ψ := ψ) rfl
      (diagramPointsLift w (SSet.const b) (hw.trans hd.symm))
    rw [diagramPointsMap, eqToHom_refl, Category.comp_id, diagramPointsEval_lift] at e
    exact e.trans hwv
  · rw [Category.assoc, Over.w r, diagramPointsLift_hom, SSet.const_comp]

/-- Restriction of points to a left anodyne part of the shape is a trivial fibration. -/
theorem rlp_diagramPointsMap_of_leftAnodyne [Mono i] (hW : SSet.leftFibrations W.hom)
    (hi : SSet.leftAnodyne i) {ψ' : J ⊗ B ⟶ S} (h : (i ▷ B) ≫ ψ = ψ') :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (diagramPointsMap (W := W) i h).left := by
  subst h
  rw [diagramPointsMap, eqToHom_refl, Category.comp_id]
  exact rlp_diagramPointsRestrict_of_restricts hW fun b =>
    restricts_of_leftAnodyne (diagramAt ψ i b) hi hW

/-- **Points over diagrams on a union.** -/
theorem isPullback_diagramPointsMap_union {A A' : L.Subcomplex} (hAB : A ⊔ A' = ⊤)
    (hA : (SSet.Subcomplex.homOfLE (inf_le_left : A ⊓ A' ≤ A) ▷ B) ≫ (A.ι ▷ B) ≫ ψ =
      ((A ⊓ A').ι ▷ B) ≫ ψ)
    (hA' : (SSet.Subcomplex.homOfLE (inf_le_right : A ⊓ A' ≤ A') ▷ B) ≫ (A'.ι ▷ B) ≫ ψ =
      ((A ⊓ A').ι ▷ B) ≫ ψ) :
    IsPullback (diagramPointsMap (W := W) A.ι (rfl : (A.ι ▷ B) ≫ ψ = _)).left
      (diagramPointsMap (W := W) A'.ι (rfl : (A'.ι ▷ B) ≫ ψ = _)).left
      (diagramPointsMap (W := W) _ hA).left (diagramPointsMap (W := W) _ hA').left := by
  refine IsPullback.mk' ?_ (fun Z x y h₁ h₂ => ?_) fun Z x y e => ?_
  · refine diagramPoints_hom_ext ?_ ?_
    · conv_lhs => rw [diagramPointsEval_map, ← Category.id_comp (diagramPointsMap A.ι rfl).left,
        diagramPointsEval_map]
      conv_rhs => rw [diagramPointsEval_map, ← Category.id_comp (diagramPointsMap A'.ι rfl).left,
        diagramPointsEval_map]
      rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, SSet.Subcomplex.homOfLE_ι,
        SSet.Subcomplex.homOfLE_ι]
    · simp only [Category.assoc, Over.w]
  · refine diagramPoints_hom_ext ((SSet.Subcomplex.isPushout_whiskerRight_union hAB Z).hom_ext
      ?_ ?_) ?_
    · rw [← diagramPointsEval_map A.ι rfl, ← diagramPointsEval_map A.ι rfl, h₁]
    · rw [← diagramPointsEval_map A'.ι rfl, ← diagramPointsEval_map A'.ι rfl, h₂]
    · rw [← Over.w (diagramPointsMap (W := W) A.ι (rfl : (A.ι ▷ B) ≫ ψ = _)), ← Category.assoc,
        h₁, Category.assoc]
  · have sq := SSet.Subcomplex.isPushout_whiskerRight_union hAB Z
    have hb : x ≫ (diagramPoints _ W).hom = y ≫ (diagramPoints _ W).hom := by
      rw [← Over.w (diagramPointsMap (W := W) _ hA), ← Category.assoc, e, Category.assoc, Over.w]
    have he : (SSet.Subcomplex.homOfLE inf_le_left ▷ Z) ≫ diagramPointsEval x =
        (SSet.Subcomplex.homOfLE inf_le_right ▷ Z) ≫ diagramPointsEval y := by
      rw [← diagramPointsEval_map _ hA, ← diagramPointsEval_map _ hA', e]
    let U := sq.desc (diagramPointsEval x) (diagramPointsEval y) he
    have hU : U ≫ W.hom = (L ◁ (x ≫ (diagramPoints _ W).hom)) ≫ ψ := by
      refine sq.hom_ext ?_ ?_
      · rw [IsPushout.inl_desc_assoc, diagramPointsEval_comp, whisker_exchange_assoc]
      · rw [IsPushout.inr_desc_assoc, diagramPointsEval_comp, hb, whisker_exchange_assoc]
    refine ⟨diagramPointsLift U _ hU, diagramPoints_hom_ext ?_ ?_, diagramPoints_hom_ext ?_ ?_⟩
    · rw [diagramPointsEval_map, diagramPointsEval_lift, sq.inl_desc]
    · rw [Category.assoc, Over.w, diagramPointsLift_hom]
    · rw [diagramPointsEval_map, diagramPointsEval_lift, sq.inr_desc]
    · rw [Category.assoc, Over.w, diagramPointsLift_hom, hb]

/-- **Points over diagrams on a point** are the base change of `W`. -/
theorem isPullback_diagramPointsPoint (φ : (Δ[0] : SSet.{u}) ⊗ B ⟶ S) :
    IsPullback (lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫
        diagramPointsEval (ψ := φ) (W := W) (𝟙 _)) (diagramPoints φ W).hom W.hom
      (lift (SSet.stdSimplex.isTerminalObj₀.from B) (𝟙 B) ≫ φ) := by
  have hl : ∀ {M : SSet.{u}}, snd (Δ[0] : SSet.{u}) M ≫
      lift (SSet.stdSimplex.isTerminalObj₀.from M) (𝟙 M) = 𝟙 _ := fun {M} =>
    CartesianMonoidalCategory.hom_ext _ _ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp)
  have hn : ∀ {M : SSet.{u}} (x : M ⟶ (diagramPoints φ W).left),
      snd _ _ ≫ x ≫ lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫
        diagramPointsEval (𝟙 _) = diagramPointsEval x := fun {M} x => by
    conv_rhs => rw [← Category.comp_id x, ← diagramPointsEval_naturality]
    simp only [← Category.assoc]
    exact congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp))
  refine IsPullback.mk' ?_ (fun Z x y h₁ h₂ => ?_) fun Z f g e => ?_
  · rw [Category.assoc, diagramPointsEval_comp, Category.id_comp, lift_whiskerLeft_assoc]
    simp only [← Category.assoc]
    exact congrArg (· ≫ φ) (CartesianMonoidalCategory.hom_ext _ _
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp))
  · exact diagramPoints_hom_ext (by rw [← hn x, ← hn y, h₁]) h₂
  · refine ⟨diagramPointsLift (snd _ _ ≫ f) g ?_, ?_, diagramPointsLift_hom _ _ _⟩
    · rw [Category.assoc, e]
      simp only [← Category.assoc]
      exact congrArg (· ≫ φ) (CartesianMonoidalCategory.hom_ext _ _
        (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp))
    · have : IsIso (snd (Δ[0] : SSet.{u}) Z) :=
        ⟨lift (SSet.stdSimplex.isTerminalObj₀.from Z) (𝟙 Z), hl, lift_snd _ _⟩
      rw [← cancel_epi (snd (Δ[0] : SSet.{u}) Z), hn, diagramPointsEval_lift]

end InfinityCat
