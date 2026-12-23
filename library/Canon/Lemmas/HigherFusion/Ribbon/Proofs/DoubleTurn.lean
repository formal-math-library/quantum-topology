import Canon.Lemmas.HigherFusion.Ribbon.Delooping.PairsDoubling
import Canon.Lemmas.HigherFusion.Ribbon.Proofs.TurnFamily

/-!
# One turn of the frames and the double braiding

Let `E` be a small rigid braided category and `X` a framed picture.  One full turn of the frames
acts on the sections over `X` with values in the grids of `E`.  The turned section, with the
identity functor and the double braiding applied to its values, is isomorphic to the section itself,
by the paths of the turn on the cells with one gap.  The isomorphism is natural in the section and
in `X`.  So one full turn acts as the inverse of the double braiding.

In a ribbon category the twist turns the values.  A rigid braided category without a twist is a
faithful part of its enlargement by finite families, where every object is a retract of one that
comes from the ribbon pairs.

## Main definitions

* `HigherFusion.HasTurn σ x`: some morphism of values at `x` agrees with the paths of the turn.

## Main results

* `HigherFusion.hasTurn`: there is one at every element of a cell with one height over a point.
* `HigherFusion.exists_turnIso`: one turn of the frames and the double braiding cancel.
-/

open CategoryTheory MonoidalCategory Opposite HigherBord HigherCat

noncomputable section

namespace HigherFusion

open PseudoSection

variable {E : Type} [SmallCategory E] [MonoidalCategory E] [BraidedCategory E]
  {X : FramedPictureCell} (σ : PseudoSection (framedSet X) (cellGroupoids E)) {e : BoxCell}

/-- Some morphism of values agrees with the paths of the turn. -/
def HasTurn (x : (framedSet X).obj (op e)) : Prop :=
  ∃ T, (turnFamily σ).Extends (x := x) T

variable {σ}

/-- **In a ribbon category** every element of a cell with one height over a point has such a
morphism. -/
theorem hasTurn_of_isRibbon [RigidCategory E] {θ : 𝟭 E ≅ 𝟭 E} (hθ : TensorCat.IsRibbon θ)
    (hd : e.cell.dim = 0) (hl : e.cell.len 2 = 0) (x : (framedSet X).obj (op e)) :
    HasTurn σ x := by
  obtain ⟨T, hT⟩ := exists_isTurn hθ hd hl σ x
  obtain ⟨m, hm⟩ := exists_twistHom hθ.1 ((precomp (turnShift X)).obj σ)
  refine ⟨T ≫ Hom.app m x, fun c hc u => ?_⟩
  refine (carry_comp_hom (ψ := (precomp (turnShift X)).obj σ) u.op T (Hom.app m x)).trans ?_
  refine (congrArg₂ (fun f g => f ≫ g) (hT.turnsAlong hc u)
    (PseudoSection.carry_app m u.op x)).trans ?_
  refine (Category.assoc _ _ _).trans (congrArg (fun f => _ ≫ f) ?_)
  exact gapTwist_symm_comp θ (k := op (BoxCell.toIndex.obj c)) (hm _)

/-- Such morphisms are carried along morphisms of sections. -/
theorem HasTurn.of_hom {τ : PseudoSection (framedSet X) (cellGroupoids E)} (β : σ ⟶ τ)
    {x : (framedSet X).obj (op e)} (h : HasTurn τ x) : HasTurn σ x := by
  obtain ⟨T, hT⟩ := h
  let B := (postcomp (doubleValues E)).map ((precomp (turnShift X)).map β)
  have := @IsGroupoid.all_isIso _ _ PseudoSection.isGroupoid _ _ B
  refine ⟨_, hT.of_homs β (inv B) fun c hc y => ?_⟩
  have h : Hom.app B y ≫ Hom.app (inv B) y = 𝟙 _ :=
    congrArg (fun f => Hom.app f y) (IsIso.hom_inv_id B)
  refine Eq.trans ?_ ((congrArg (fun f => f ≫ Hom.app (inv B) y)
    (turnFamily_naturality β hc y)).trans (Category.assoc _ _ _))
  exact ((Category.assoc _ _ _).trans ((congrArg (fun f => _ ≫ f) h).trans
    (Category.comp_id _))).symm

/-- **Elements of a restriction along a framed picture** have such morphisms when their images
do, and conversely. -/
theorem hasTurn_precomp_iff {Y : FramedPictureCell} (g : Y ⟶ X) (y : (framedSet Y).obj (op e)) :
    HasTurn ((precomp (framedMap g)).obj σ) y ↔ HasTurn σ ((framedMap g).app (op e) y) := by
  have h := congrArg (fun z => ((doubleValues E).app (op e)).toFunctor.obj (σ.obj z))
    (framedMap_turnShift g y)
  exact ⟨fun ⟨T, hT⟩ => ⟨T ≫ eqToHom h, (extends_turnFamily_precomp_iff g
    (Conjugate.comp_eqToHom T h).symm).1 hT⟩, fun ⟨T, hT⟩ => ⟨T ≫ eqToHom h.symm,
      (extends_turnFamily_precomp_iff g (Conjugate.comp_eqToHom T h.symm)).2 hT⟩⟩

variable {E' : Type} [SmallCategory E'] [MonoidalCategory E'] [BraidedCategory E']

/-- Braided functors keep such morphisms. -/
theorem HasTurn.postcomp (F : E ⥤ E') [F.Braided] {x : (framedSet X).obj (op e)}
    (h : HasTurn σ x) : HasTurn ((postcomp (mappedValues F)).obj σ) x := by
  obtain ⟨T, hT⟩ := h
  obtain ⟨m, hm⟩ := exists_turnFamily_postcomp σ F
  refine ⟨_, fun c hc u => (carry_map_comp_app F m u T).trans ?_⟩
  rw [hm, hT hc u]

/-- Faithful ones detect them. -/
theorem HasTurn.of_postcomp (F : E ⥤ E') [F.Braided] [F.Faithful] {x : (framedSet X).obj (op e)}
    (h : HasTurn ((PseudoSection.postcomp (mappedValues F)).obj σ) x) : HasTurn σ x := by
  obtain ⟨T', hT'⟩ := h
  obtain ⟨m, hm⟩ := exists_turnFamily_postcomp σ F
  obtain ⟨T, hT⟩ := (turnFamily σ).exists_of_keepsSquares x
  have h : ((mappedValues F).app (op e)).toFunctor.map T ≫ Hom.app m x = T' :=
    GapFamily.carry_ext fun c hc u hu => (carry_map_comp_app F m u T).trans (by
      rw [hT' hc u, hm, hT (hasOneGap_of_len hc) u hu])
  refine ⟨T, fun c hc u => ?_⟩
  have : IsIso (Hom.app m ((framedSet X).map u.op x)) :=
    @IsGroupoid.all_isIso _ _ (cellGroupoids.isGroupoid E' (op c)) _ _ _
  refine ((gridDiagramMap F).app (op (BoxCell.toIndex.obj c))).toFunctor.map_injective
    ((cancel_mono (Hom.app m ((framedSet X).map u.op x))).1 ?_)
  exact (carry_map_comp_app F m u T).symm.trans ((congrArg (((PseudoSection.postcomp
    (mappedValues F)).obj σ).carry _ u.op) h).trans ((hT' hc u).trans (hm _ _)))

variable [RigidCategory E]

/-- Ribbon pairs are rigid. -/
instance RibbonPair.rigid (C : Type) [SmallCategory C] [MonoidalCategory C] [BraidedCategory C]
    [RightRigidCategory C] : RigidCategory (RibbonPair C) :=
  BraidedCategory.rigidCategoryOfRightRigidCategory

/-- Every value at a cell is that of one section over the cell, up to isomorphism. -/
theorem isEquivalence_eval_identity (E : Type) [SmallCategory E] [MonoidalCategory E]
    [BraidedCategory E] [RigidCategory E] (J : BoxCell) :
    (PseudoSection.eval (P := framedSet (BoxCell.toFramed.obj J)) (K := cellGroupoids E)
      (d := op J) (identityElement J)).IsEquivalence :=
  isEquivalence_eval_of_hasCalculusAt (hasCalculusAt_of_isKMonoidal (isKMonoidal_gridDelooping E)
    (hasAdjoints_gridDelooping E) J)

/-- **Such morphisms descend along split steps**, from the upper height of a cell with two heights
to the lower one. -/
theorem HasTurn.lower {M : Type} [SmallCategory M] [MonoidalCategory M] [BraidedCategory M]
    {τ : PseudoSection (framedSet X) (cellGroupoids M)} {B : ℝ} (h : ∀ s, (e.cell.I 2).b 0 s < B)
    (hl : e.cell.len 2 = 0) {x : (framedSet X).obj (op (e.withUpper B h))}
    (hmono : ∀ ⦃t t'⦄ (l : t ⟶ t'), IsSplitMono ((τ.obj x).of.map l))
    (hx : HasTurn τ ((framedSet X).map (e.upperOperator B h).op x)) :
    HasTurn τ ((framedSet X).map (e.lowerOperator B h hl).op x) := by
  obtain ⟨T, hT⟩ := hx
  obtain ⟨S, -⟩ := (turnFamily τ).exists_of_keepsSquares x
  exact hT.exists_lower h hl (gridDiagram.isSplitMono_of_hom S hmono)

/-- In the enlargement by finite families every grid of the category has such a morphism: it is the
lower height of a split step to a grid that comes from the ribbon pairs. -/
theorem hasTurn_enlargement (hd : e.cell.dim = 0) (hl : e.cell.len 2 = 0)
    (x : (framedSet X).obj (op e)) :
    HasTurn ((postcomp (mappedValues (Enlargement.incl E))).obj σ) x := by
  obtain ⟨B, hB⟩ := BoxCell.exists_forall_lt (e := e) hd
  let M := Enlargement E
  let R := RibbonPair M
  choose a i p hip using fun r s =>
    Enlargement.exists_ribbonPair_retract ((Grid.gap r s).obj ((σ.obj x).of.obj 0))
  obtain ⟨W, hW⟩ := Grid.exists_obj_gap (E := R) a
  have hm : ∀ r s, IsSplitMono (i r s ≫ (RibbonPair.forget M).map (hW r s).some.inv) := fun r s =>
    IsSplitMono.mk' ⟨(RibbonPair.forget M).map (hW r s).some.hom ≫ p r s,
      (Category.assoc _ _ _).trans ((congrArg (i r s ≫ ·) (((RibbonPair.forget M).mapIso
        (hW r s).some).inv_hom_id_assoc (p r s))).trans (hip r s))⟩
  obtain ⟨g, hg⟩ := @Grid.exists_splitMono M _ _ _ _ _
    ((Grid.map (Enlargement.incl E)).obj ((σ.obj x).of.obj 0))
    ((Grid.map (RibbonPair.forget M)).obj W)
    (fun r s => i r s ≫ (RibbonPair.forget M).map (hW r s).some.inv) hm
  let A : (gridDiagram M).obj (op (BoxCell.toIndex.obj (e.withUpper B hB))) :=
    Core.mk (ComposableArrows.mk₁ g)
  have hmono : ∀ ⦃t t' : Fin 2⦄ (l : t ⟶ t'), IsSplitMono ((ComposableArrows.mk₁ g).map l) := by
    intro t t' l
    fin_cases t <;> fin_cases t'
    exacts [inferInstanceAs (IsSplitMono (𝟙 _)), hg, absurd (leOfHom l) (by decide),
      inferInstanceAs (IsSplitMono (𝟙 _))]
  -- a section with the diagram as value
  have := isEquivalence_eval_identity M (e.withUpper B hB)
  let x₂ := identityElement (e.withUpper B hB)
  let ev := PseudoSection.eval (K := cellGroupoids M) (d := op (e.withUpper B hB)) x₂
  let τ := ev.objPreimage A
  let j : τ.obj x₂ ≅ A := ev.objObjPreimageIso A
  -- a section of ribbon pairs with the upper grid as value
  have := isEquivalence_eval_identity R (e.upper B)
  let y₁ := identityElement (e.upper B)
  let ev₁ := PseudoSection.eval (K := cellGroupoids R) (d := op (e.upper B)) y₁
  let W' : (gridDiagram R).obj (op (BoxCell.toIndex.obj (e.upper B))) :=
    Core.mk (ComposableArrows.mk₀ W)
  let ρ := ev₁.objPreimage W'
  let j₁ : ρ.obj y₁ ≅ W' := ev₁.objObjPreimageIso W'
  have h₀ : HasTurn ρ y₁ :=
    hasTurn_of_isRibbon (E := R) (X := BoxCell.toFramed.obj (e.upper B)) (σ := ρ) (e := e.upper B)
      (θ := RibbonPair.twistAll M) RibbonPair.isRibbon_twistAll hd rfl y₁
  have h₁ := h₀.postcomp (RibbonPair.forget M)
  let ρ' := (postcomp (mappedValues (RibbonPair.forget M))).obj ρ
  -- so the upper height has a turn
  have := isEquivalence_eval_identity M (e.upper B)
  let x₁ := (framedSet (BoxCell.toFramed.obj (e.withUpper B hB))).map (e.upperOperator B hB).op x₂
  let u₁ := BoxCell.toFramed.map (e.upperOperator B hB)
  have hu₁ : (framedMap u₁).app (op (e.upper B)) y₁ = x₁ :=
    ULift.ext _ _ (congrArg Quiver.Hom.op ((Category.id_comp u₁).trans (Category.comp_id u₁).symm))
  obtain ⟨f₁⟩ := gridDiagram.nonempty_hom_of_iso (k := op (BoxCell.toIndex.obj (e.upper B)))
    (x := ((cellGroupoids M).map (e.upperOperator B hB).op).toFunctor.obj A)
    (y := ((gridDiagramMap (RibbonPair.forget M)).app
      (op (BoxCell.toIndex.obj (e.upper B)))).toFunctor.obj W') rfl (eqToIso rfl)
  let β₁ : (precomp (framedMap u₁)).obj τ ⟶ ρ' :=
    (PseudoSection.eval (K := cellGroupoids M) (d := op (e.upper B)) y₁).preimage
      (eqToHom (congrArg τ.obj hu₁) ≫ (τ.iso (e.upperOperator B hB).op x₂).inv ≫
        ((cellGroupoids M).map (e.upperOperator B hB).op).toFunctor.map j.hom ≫ f₁ ≫
          ((gridDiagramMap (RibbonPair.forget M)).app
            (op (BoxCell.toIndex.obj (e.upper B)))).toFunctor.map j₁.inv)
  have h₂ : HasTurn τ x₁ := hu₁ ▸ (hasTurn_precomp_iff u₁ y₁).1 (HasTurn.of_hom β₁ h₁)
  -- it descends to the lower height
  have h₃ := h₂.lower hB hl (gridDiagram.isSplitMono_of_hom j.inv hmono)
  let u := BoxCell.toFramed.map (e.lowerOperator B hB hl)
  have hu : (framedMap u).app (op e) (identityElement e) =
      (framedSet (BoxCell.toFramed.obj (e.withUpper B hB))).map (e.lowerOperator B hB hl).op x₂ :=
    ULift.ext _ _ (congrArg Quiver.Hom.op ((Category.id_comp u).trans (Category.comp_id u).symm))
  have h₄ := (hasTurn_precomp_iff u (identityElement e)).2 (hu.symm ▸ h₃)
  -- and the value there is the grid
  have := isEquivalence_eval_identity M e
  let σ' := (postcomp (mappedValues (Enlargement.incl E))).obj σ
  have hx : (framedMap x.down.unop).app (op e) (identityElement e) = x :=
    ULift.ext _ _ (congrArg Quiver.Hom.op (Category.id_comp x.down.unop))
  obtain ⟨f⟩ := gridDiagram.nonempty_hom_of_iso (k := op (BoxCell.toIndex.obj e)) (x := σ'.obj x)
    (y := ((cellGroupoids M).map (e.lowerOperator B hB hl).op).toFunctor.obj A) hl (eqToIso rfl)
  let β : (precomp (framedMap x.down.unop)).obj σ' ⟶ (precomp (framedMap u)).obj τ :=
    (PseudoSection.eval (K := cellGroupoids M) (d := op e) (identityElement e)).preimage
      (eqToHom (congrArg σ'.obj hx) ≫ f ≫
        ((cellGroupoids M).map (e.lowerOperator B hB hl).op).toFunctor.map j.inv ≫
          (τ.iso (e.lowerOperator B hB hl).op x₂).hom ≫ eqToHom (congrArg τ.obj hu.symm))
  exact hx ▸ (hasTurn_precomp_iff x.down.unop (identityElement e)).1 (HasTurn.of_hom β h₄)

/-- **Every element of a cell with one height over a point has such a morphism.** -/
theorem hasTurn (hd : e.cell.dim = 0) (hl : e.cell.len 2 = 0) (x : (framedSet X).obj (op e)) :
    HasTurn σ x :=
  (hasTurn_enlargement hd hl x).of_postcomp (Enlargement.incl E)

variable (E) in
/-- **One turn of the frames and the double braiding cancel.**  Let `E` be a small braided category
with duals.  The sections over `X` with values in the grids of `E`, turned by one turn of the frames
and with the double braiding on their values, are naturally isomorphic to the sections themselves.
On a cell with one gap the isomorphism is the path of the turn, and it is natural in `X`. -/
theorem exists_turnIso :
    ∃ T : ∀ X : FramedPictureCell, 𝟭 (PseudoSection (framedSet X) (cellGroupoids E)) ≅
        precomp (turnShift X) ⋙ postcomp (doubleValues E),
      (∀ X σ ⦃c : BoxCell⦄ (hc : HasOneGap c) (y : (framedSet X).obj (op c)),
        Hom.app ((T X).hom.app σ) y = (turnFamily σ).app hc y) ∧
      ∀ ⦃X Y : FramedPictureCell⦄ (g : Y ⟶ X) σ ⦃e : BoxCell⦄ (y : (framedSet Y).obj (op e)),
        Conjugate (Hom.app ((T Y).hom.app ((precomp (framedMap g)).obj σ)) y)
          (Hom.app ((T X).hom.app σ) ((framedMap g).app (op e) y)) := by
  choose T hT using fun (X : FramedPictureCell)
      (σ : PseudoSection (framedSet X) (cellGroupoids E)) =>
    ((turnFamily σ).existsUnique_hom fun _ hd hl x => hasTurn hd hl x).exists
  have hext : ∀ X σ (e : BoxCell) (x : (framedSet X).obj (op e)),
      (turnFamily σ).Extends (Hom.app (T X σ) x) := fun X σ e x c hc u =>
    (PseudoSection.carry_app (T X σ) u.op x).trans (hT X σ (hasOneGap_of_len hc) _)
  have hiso : ∀ X σ, IsIso (T X σ) := fun X σ =>
    @IsGroupoid.all_isIso _ _ PseudoSection.isGroupoid _ _ _
  refine ⟨fun X => NatIso.ofComponents (fun σ => asIso (T X σ)) fun {σ τ} β => ?_,
    fun X σ _ hc y => hT X σ hc y, fun X Y g σ e y => ?_⟩
  · refine hom_ext_unitSquares fun c k hc y => ?_
    have h := hasOneGap_of_len (c := c.param (OrderHom.const (Fin 1) k)) hc
    exact (congrArg (Hom.app β y ≫ ·) (hT X τ h y)).trans ((turnFamily_naturality β h y).symm.trans
      (congrArg (· ≫ _) (hT X σ h y).symm))
  · have h := Conjugate.comp_eqToHom (Hom.app (T Y ((precomp (framedMap g)).obj σ)) y)
      (congrArg (fun z => ((doubleValues E).app (op e)).toFunctor.obj (σ.obj z))
        (framedMap_turnShift g y))
    exact h.symm.trans (Conjugate.of_eq
      (((extends_turnFamily_precomp_iff g h.symm).1 (hext Y _ e y)).unique (hext X σ e _)))

end HigherFusion

end
