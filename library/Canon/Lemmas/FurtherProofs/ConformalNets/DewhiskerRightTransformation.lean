/-
The right dewhisker as an invertible 2-morphism.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.SwitchCells
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.VerticalTransformations
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.WhiskerAssociatorRight
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalCells.DewhiskerRight

/-!
# The right dewhisker as a 2-morphism

For multiplicative presentations of fused vacuum sectors the right dewhisker of nets, defects and
sectors respects tensor products, so, being natural, it is an invertible 2-morphism of symmetric
monoidal categories.

## Main results

* `FieldTheoryResults.ConformalNets.Choices.dewhiskerRightIso_tensor`: the dewhisker at tensor products.
* `FieldTheoryResults.ConformalNets.Choices.dewhiskerRightIso_comparison`: the dewhisker respects
  comparisons with tensor products.
* `FieldTheoryResults.ConformalNets.Choices.dewhiskerRightIso_isTwoIso`: the invertible 2-morphism.
-/

open CategoryTheory MonoidalCategory ConformalNet VonNeumannAlgebra
open FieldTheoryResults.ConcreteTwoCategory (smc lift fst snd)

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

open SectorObj (upperFunctor lowerFunctor)
open Operations (tensor_vertComposable tensor_whiskerable)

namespace Choices

variable (C : Choices) (M : C.op.MiddleSplitting)

set_option maxHeartbeats 800000 in
-- the objects of tensor products of composites make the unifications slow
/-- **The right dewhisker at tensor products** is the tensor product of the dewhiskers, through
the comparisons of whiskers and of vertical composites. -/
theorem dewhiskerRightIso_tensor (hm : C.op.IsMultiplicativeFamily M C.presentationFamily)
    {h k h' k' : SectorObj} {Y Y' : DefectObj}
    (e : lowerFunctor.obj h = upperFunctor.obj k)
    (e' : lowerFunctor.obj h' = upperFunctor.obj k')
    (eY : h.tgt = Y.src) (eY' : h'.tgt = Y'.src) (eY₂ : k.tgt = Y.src) (eY₂' : k'.tgt = Y'.src)
    (eV : (C.op.vertObj e).tgt = Y.src) (eV' : (C.op.vertObj e').tgt = Y'.src)
    (eW : lowerFunctor.obj (C.op.whiskerRightObj h Y eY) =
      upperFunctor.obj (C.op.whiskerRightObj k Y eY₂))
    (eW' : lowerFunctor.obj (C.op.whiskerRightObj h' Y' eY') =
      upperFunctor.obj (C.op.whiskerRightObj k' Y' eY₂'))
    (eVT : (C.op.vertObj (tensor_vertComposable e e')).tgt = (DefectObj.tensor Y Y').src)
    (eWT : lowerFunctor.obj (C.op.whiskerRightObj (SectorObj.tensor h h') (DefectObj.tensor Y Y')
        (tensor_whiskerable eY eY')) =
      upperFunctor.obj (C.op.whiskerRightObj (SectorObj.tensor k k') (DefectObj.tensor Y Y')
        (tensor_whiskerable eY₂ eY₂')))
    (w₁ : SectorHom.tgt (C.op.splitVert e e') ≫ eqToHom (tensor_whiskerable eV eV') =
      eqToHom eVT ≫ DefectHom.src (𝟙 (DefectObj.tensor Y Y')))
    (w₂ : lowerFunctor.map (C.op.splitWhiskerRight M eY eY') ≫
        eqToHom (tensor_vertComposable eW eW') =
      eqToHom eWT ≫ upperFunctor.map (C.op.splitWhiskerRight M eY₂ eY₂')) :
    C.op.whiskerRightMap eVT (tensor_whiskerable eV eV') (C.op.splitVert e e') (𝟙 _) w₁ ≫
        C.op.splitWhiskerRight M eV eV' ≫
          SectorObj.tensorMap (C.dewhiskerRightIso h k Y e eY eY₂ eV eW).hom
            (C.dewhiskerRightIso h' k' Y' e' eY' eY₂' eV' eW').hom =
      (C.dewhiskerRightIso (SectorObj.tensor h h') (SectorObj.tensor k k')
          (DefectObj.tensor Y Y') (tensor_vertComposable e e') (tensor_whiskerable eY eY')
          (tensor_whiskerable eY₂ eY₂') eVT eWT).hom ≫
        C.op.vertMap eWT (tensor_vertComposable eW eW') (C.op.splitWhiskerRight M eY eY')
          (C.op.splitWhiskerRight M eY₂ eY₂') w₂ ≫ C.op.splitVert eW eW' := by
  obtain ⟨A, B, D, D₂, H⟩ := h
  obtain ⟨A₀, B₀, E₀, D₃, I⟩ := k
  obtain ⟨B₁, N, E⟩ := Y
  obtain ⟨A', B', D', D₂', H'⟩ := h'
  obtain ⟨A₀', B₀', E₀', D₃', I'⟩ := k'
  obtain ⟨B₁', N', E'⟩ := Y'
  cases e
  cases e'
  cases eY
  cases eY'
  let U : SectorObj := ⟨_, _, _, _, C.op.vertical (tensorSector H H') (tensorSector I I')⟩
  let V : SectorObj := SectorObj.tensor ⟨A, B, D, D₃, C.op.vertical H I⟩
    ⟨A', B', D', D₃', C.op.vertical H' I'⟩
  let YY : DefectObj := DefectObj.tensor ⟨B, N, E⟩ ⟨B', N', E'⟩
  let Θ : U ⟶ V := C.op.splitVert (H := ⟨A, B, D, D₂, H⟩) (K := ⟨A, B, D₂, D₃, I⟩)
    (H' := ⟨A', B', D', D₂', H'⟩) (K' := ⟨A', B', D₂', D₃', I'⟩) rfl rfl
  obtain ⟨uΘ, lΘ, hΘ⟩ := C.op.splitVert_spec H I H' I'
  obtain ⟨u₂, l₂, v₂⟩ := C.op.vertMap_spec
    (H := C.op.whiskerRight (tensorSector H H') (tensorDefect E E'))
    (K := C.op.whiskerRight (tensorSector I I') (tensorDefect E E'))
    (H' := tensorSector (C.op.whiskerRight H E) (C.op.whiskerRight H' E'))
    (K' := tensorSector (C.op.whiskerRight I E) (C.op.whiskerRight I' E'))
    (Operations.splitRight M E E' H H') (Operations.splitRight M E E' I I') w₂
  obtain ⟨su, sl, sv⟩ := C.op.splitVert_spec (C.op.whiskerRight H E) (C.op.whiskerRight I E)
    (C.op.whiskerRight H' E') (C.op.whiskerRight I' E')
  let k₂ := C.op.vertMap
    (H := ⟨_, _, _, _, C.op.whiskerRight (tensorSector H H') (tensorDefect E E')⟩)
    (K := ⟨_, _, _, _, C.op.whiskerRight (tensorSector I I') (tensorDefect E E')⟩)
    (H' := ⟨_, _, _, _, tensorSector (C.op.whiskerRight H E) (C.op.whiskerRight H' E')⟩)
    (K' := ⟨_, _, _, _, tensorSector (C.op.whiskerRight I E) (C.op.whiskerRight I' E')⟩)
    rfl rfl (Operations.splitRight M E E' H H') (Operations.splitRight M E E' I I') w₂
  let Θ₂ := C.op.splitVert (H := ⟨A, N, _, _, C.op.whiskerRight H E⟩)
    (K := ⟨A, N, _, _, C.op.whiskerRight I E⟩) (H' := ⟨A', N', _, _, C.op.whiskerRight H' E'⟩)
    (K' := ⟨A', N', _, _, C.op.whiskerRight I' E'⟩) rfl rfl
  refine Operations.dewhiskerRight_tensor H I H' I' (hm D₂ D₂' E E') Θ uΘ hΘ
    (C.op.whiskerRightMap (H := U) (H' := V) (Y := YY) (Y' := YY) rfl rfl Θ (𝟙 YY) w₁) ?_ ?_ ?_
    k₂ u₂ l₂ v₂ Θ₂ su sl sv
  · exact (C.op.upper_whiskerRightMap (H := U) (H' := V) (Y := YY) (Y' := YY) rfl rfl Θ (𝟙 YY)
      w₁).trans ((C.op.compMap_congr (X := upperFunctor.obj U) (X' := upperFunctor.obj V)
        (Y := YY) (Y' := YY) (e := rfl) (e' := rfl) uΘ rfl w₁ rfl).trans
      (C.op.compMap_id (X := upperFunctor.obj U) (Y := YY) rfl rfl))
  · exact (C.op.lower_whiskerRightMap (H := U) (H' := V) (Y := YY) (Y' := YY) rfl rfl Θ (𝟙 YY)
      w₁).trans ((C.op.compMap_congr (X := lowerFunctor.obj U) (X' := lowerFunctor.obj V)
        (Y := YY) (Y' := YY) (e := rfl) (e' := rfl) lΘ rfl w₁ rfl).trans
      (C.op.compMap_id (X := lowerFunctor.obj U) (Y := YY) rfl rfl))
  · have hv : C.op.vacuumFunctor.map (castHom (Y := YY) (Y' := YY) rfl rfl Θ.tgt (𝟙 YY) w₁) =
        𝟙 (C.op.vacuumFunctor.obj YY) :=
      (congrArg C.op.vacuumFunctor.map
        (castHom_eq_self (Y := YY) (Y' := YY) Θ.tgt (𝟙 YY) w₁)).trans
        (C.op.vacuumFunctor.map_id YY)
    exact (congrArg (fun v => IsHorizontalValue (C.op.rightFusion U.sector YY.defect)
        (C.op.rightFusion V.sector YY.defect) Θ v
        (C.op.whiskerRightMap (H := U) (H' := V) (Y := YY) (Y' := YY) rfl rfl Θ (𝟙 YY) w₁).toCLM)
      hv).mp (C.op.isRightWhiskerValue_whiskerRightMap (H := U) (H' := V) (Y := YY) (Y' := YY)
        rfl rfl Θ (𝟙 YY) w₁)

/-- **The right dewhisker respects comparisons**: on tensor products it is the tensor product of
the dewhiskers, for comparisons given on whiskers and composites. -/
theorem dewhiskerRightIso_comparison (hm : C.op.IsMultiplicativeFamily M C.presentationFamily)
    {h k h' k' P Q : SectorObj} {Y Y' R : DefectObj}
    (e : lowerFunctor.obj h = upperFunctor.obj k)
    (e' : lowerFunctor.obj h' = upperFunctor.obj k')
    (eY : h.tgt = Y.src) (eY' : h'.tgt = Y'.src) (eY₂ : k.tgt = Y.src) (eY₂' : k'.tgt = Y'.src)
    (eV : (C.op.vertObj e).tgt = Y.src) (eV' : (C.op.vertObj e').tgt = Y'.src)
    (eW : lowerFunctor.obj (C.op.whiskerRightObj h Y eY) =
      upperFunctor.obj (C.op.whiskerRightObj k Y eY₂))
    (eW' : lowerFunctor.obj (C.op.whiskerRightObj h' Y' eY') =
      upperFunctor.obj (C.op.whiskerRightObj k' Y' eY₂'))
    (p : lowerFunctor.obj P = upperFunctor.obj Q) (pY : P.tgt = R.src) (pY₂ : Q.tgt = R.src)
    (pV : (C.op.vertObj p).tgt = R.src)
    (pW : lowerFunctor.obj (C.op.whiskerRightObj P R pY) =
      upperFunctor.obj (C.op.whiskerRightObj Q R pY₂))
    (f : SectorObj.tensor h h' ⟶ P) (g : SectorObj.tensor k k' ⟶ Q)
    (m : DefectObj.tensor Y Y' ⟶ R)
    (w : lowerFunctor.map f ≫ eqToHom p =
      eqToHom (tensor_vertComposable e e') ≫ upperFunctor.map g)
    (wY : f.tgt ≫ eqToHom pY = eqToHom (tensor_whiskerable eY eY') ≫ m.src)
    (wY₂ : g.tgt ≫ eqToHom pY₂ = eqToHom (tensor_whiskerable eY₂ eY₂') ≫ m.src)
    (a : SectorObj.tensor (C.op.vertObj e) (C.op.vertObj e') ⟶ C.op.vertObj p)
    (ha : C.op.splitVert e e' ≫ a = C.op.vertMap (tensor_vertComposable e e') p f g w)
    (wa : a.tgt ≫ eqToHom pV = eqToHom (tensor_whiskerable eV eV') ≫ m.src)
    (c₁ : SectorObj.tensor (C.op.whiskerRightObj h Y eY) (C.op.whiskerRightObj h' Y' eY') ⟶
      C.op.whiskerRightObj P R pY)
    (hc₁ : C.op.splitWhiskerRight M eY eY' ≫ c₁ =
      C.op.whiskerRightMap (tensor_whiskerable eY eY') pY f m wY)
    (c₂ : SectorObj.tensor (C.op.whiskerRightObj k Y eY₂) (C.op.whiskerRightObj k' Y' eY₂') ⟶
      C.op.whiskerRightObj Q R pY₂)
    (hc₂ : C.op.splitWhiskerRight M eY₂ eY₂' ≫ c₂ =
      C.op.whiskerRightMap (tensor_whiskerable eY₂ eY₂') pY₂ g m wY₂)
    (wc : lowerFunctor.map c₁ ≫ eqToHom pW =
      eqToHom (tensor_vertComposable eW eW') ≫ upperFunctor.map c₂)
    (d : SectorObj.tensor (C.op.vertObj eW) (C.op.vertObj eW') ⟶ C.op.vertObj pW)
    (hd : C.op.splitVert eW eW' ≫ d =
      C.op.vertMap (tensor_vertComposable eW eW') pW c₁ c₂ wc) :
    C.op.whiskerRightMap (tensor_whiskerable eV eV') pV a m wa ≫
        (C.dewhiskerRightIso P Q R p pY pY₂ pV pW).hom =
      C.op.splitWhiskerRight M eV eV' ≫
        SectorObj.tensorMap (C.dewhiskerRightIso h k Y e eY eY₂ eV eW).hom
          (C.dewhiskerRightIso h' k' Y' e' eY' eY₂' eV' eW').hom ≫ d := by
  let E := tensor_vertComposable e e'
  have eVT : (C.op.vertObj E).tgt = (DefectObj.tensor Y Y').src :=
    (congrArg DefectObj.tgt (C.op.upper_vertObj E)).trans (tensor_whiskerable eY eY')
  have v₁ : SectorHom.tgt (C.op.splitVert e e') ≫ eqToHom (tensor_whiskerable eV eV') =
      eqToHom eVT ≫ DefectHom.src (𝟙 (DefectObj.tensor Y Y')) := by
    obtain ⟨h₀, he⟩ := C.op.upper_splitVert e e'
    have hT : SectorHom.tgt (C.op.splitVert e e') = eqToHom (congrArg DefectObj.tgt h₀) :=
      (congrArg DefectHom.tgt he).trans (eqToHom_map DefectObj.tgtFunctor h₀)
    exact ((congrArg (· ≫ eqToHom (tensor_whiskerable eV eV')) hT).trans
      (eqToHom_trans _ _)).trans (Category.comp_id (eqToHom eVT)).symm
  have eWT : lowerFunctor.obj (C.op.whiskerRightObj (SectorObj.tensor h h')
        (DefectObj.tensor Y Y') (tensor_whiskerable eY eY')) =
      upperFunctor.obj (C.op.whiskerRightObj (SectorObj.tensor k k') (DefectObj.tensor Y Y')
        (tensor_whiskerable eY₂ eY₂')) :=
    have hX : ∀ {X X' Z : DefectObj} (_ : X = X') (a₁ : X.tgt = Z.src) (a₂ : X'.tgt = Z.src),
        C.op.compObj X Z a₁ = C.op.compObj X' Z a₂ := fun h _ _ => by subst h; rfl
    hX E (tensor_whiskerable eY eY') (tensor_whiskerable eY₂ eY₂')
  have v₂ : lowerFunctor.map (C.op.splitWhiskerRight M eY eY') ≫
        eqToHom (tensor_vertComposable eW eW') =
      eqToHom eWT ≫ upperFunctor.map (C.op.splitWhiskerRight M eY₂ eY₂') := by
    obtain ⟨A, B, D, D₂, H⟩ := h
    obtain ⟨A₀, B₀, E₀, D₃, I⟩ := k
    obtain ⟨A', B', D', D₂', H'⟩ := h'
    obtain ⟨A₀', B₀', E₀', D₃', I'⟩ := k'
    cases e
    cases e'
    rw [Operations.lower_splitWhiskerRight, Operations.upper_splitWhiskerRight]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  have := C.op.isIso_splitVert e e'
  have := C.op.isIso_whiskerRightMap eVT (tensor_whiskerable eV eV') (C.op.splitVert e e')
    (𝟙 (DefectObj.tensor Y Y')) v₁
  have w₃ : SectorHom.tgt (C.op.vertMap E p f g w) ≫ eqToHom pV = eqToHom eVT ≫ m.src := by
    rw [← ha]
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) wa).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ m.src) v₁).trans
        (congrArg (fun t => t ≫ m.src) (Category.comp_id (eqToHom eVT))))))
  have w₄ : lowerFunctor.map (C.op.whiskerRightMap (tensor_whiskerable eY eY') pY f m wY) ≫
        eqToHom pW = eqToHom eWT ≫
      upperFunctor.map (C.op.whiskerRightMap (tensor_whiskerable eY₂ eY₂') pY₂ g m wY₂) := by
    rw [← hc₁, ← hc₂, Functor.map_comp, Category.assoc, wc, ← Category.assoc, v₂, Category.assoc,
      ← Functor.map_comp]
  rw [← cancel_epi (C.op.whiskerRightMap eVT (tensor_whiskerable eV eV') (C.op.splitVert e e')
      (𝟙 (DefectObj.tensor Y Y')) v₁), ← Category.assoc,
    ← C.op.whiskerRightMap_comp eVT (tensor_whiskerable eV eV') pV (C.op.splitVert e e')
      (𝟙 (DefectObj.tensor Y Y')) a m v₁ wa (by
        rw [ha, Category.id_comp]
        exact w₃)]
  have ht := C.dewhiskerRightIso_tensor M hm e e' eY eY' eY₂ eY₂' eV eV' eW eW' eVT eWT v₁ v₂
  have hN := C.dewhiskerRightIso_natural E p (tensor_whiskerable eY eY') pY
    (tensor_whiskerable eY₂ eY₂') pY₂ eVT pV eWT pW f g m w wY wY₂ w₃ w₄
  calc
    _ = C.op.whiskerRightMap eVT pV (C.op.vertMap E p f g w) m w₃ ≫
          (C.dewhiskerRightIso P Q R p pY pY₂ pV pW).hom :=
      congrArg (· ≫ _) (C.op.whiskerRightMap_congr ha (Category.id_comp m) _ _)
    _ = (C.dewhiskerRightIso (SectorObj.tensor h h') (SectorObj.tensor k k')
            (DefectObj.tensor Y Y') E (tensor_whiskerable eY eY') (tensor_whiskerable eY₂ eY₂')
            eVT eWT).hom ≫
          C.op.vertMap eWT pW (C.op.whiskerRightMap (tensor_whiskerable eY eY') pY f m wY)
            (C.op.whiskerRightMap (tensor_whiskerable eY₂ eY₂') pY₂ g m wY₂) w₄ := hN
    _ = (C.dewhiskerRightIso (SectorObj.tensor h h') (SectorObj.tensor k k')
            (DefectObj.tensor Y Y') E (tensor_whiskerable eY eY') (tensor_whiskerable eY₂ eY₂')
            eVT eWT).hom ≫
          C.op.vertMap eWT (tensor_vertComposable eW eW') (C.op.splitWhiskerRight M eY eY')
              (C.op.splitWhiskerRight M eY₂ eY₂') v₂ ≫
            C.op.vertMap (tensor_vertComposable eW eW') pW c₁ c₂ wc := by
      refine congrArg (_ ≫ ·) ?_
      rw [← C.op.vertMap_comp eWT _ pW _ _ c₁ c₂ v₂ wc (by rw [hc₁, hc₂]; exact w₄)]
      exact Operations.vertMap_congr hc₁.symm hc₂.symm _ _
    _ = _ := by
      rw [← hd]
      simp only [← Category.assoc] at ht ⊢
      rw [ht]

section TwoIso

open StrictPullback (tensorIso)
open Functor.LaxMonoidal (μ)

attribute [local instance] FiniteNet.monoidalCategory FiniteNet.symmetricCategory
  DefectObj.monoidalCategory DefectObj.symmetricCategory SectorObj.monoidalCategory
  SectorObj.symmetricCategory DefectObj.srcBraided DefectObj.tgtBraided SectorObj.upperBraided
  SectorObj.lowerBraided Operations.compBraided ConcreteTwoCategory.liftBraided

/-- Composable pairs of sectors with a defect on their black side. -/
abbrev DewhiskerPairs : Type 1 :=
  StrictPullback (StrictPullback.π₂ lowerFunctor upperFunctor ⋙ lowerFunctor ⋙
    DefectObj.tgtFunctor) DefectObj.srcFunctor

/-- Composable pairs of sectors with a defect on their black side, as an object. -/
abbrev dewhiskerPairs : smc.{1, 0}.Obj :=
  ConcreteTwoCategory.pullback (snd netCells.t₁ netCells.s₁ ≫ netCells.t₁ ≫ netCells.t₀)
    netCells.s₀

/-- The pair of sectors. -/
abbrev dewhiskerPair : dewhiskerPairs ⟶ netCells.V :=
  fst (snd netCells.t₁ netCells.s₁ ≫ netCells.t₁ ≫ netCells.t₀) netCells.s₀

/-- The defect. -/
abbrev dewhiskerDefect : dewhiskerPairs ⟶ netCells.C₁ :=
  snd (snd netCells.t₁ netCells.s₁ ≫ netCells.t₁ ≫ netCells.t₀) netCells.s₀

set_option maxHeartbeats 1600000 in
-- the composites of lifts into pairs with one image make the unifications slow
/-- **The right dewhisker is an invertible 2-morphism** from the whisker of a vertical composite
to the vertical composite of the two whiskers. -/
theorem dewhiskerRightIso_isTwoIso (b : C.op.VerticalBraiding)
    (hm : C.op.IsMultiplicativeFamily M C.presentationFamily)
    (wL : (dewhiskerPair ≫ C.op.vertHom b) ≫ netCells.t₁ ≫ netCells.t₀ =
      dewhiskerDefect ≫ netCells.s₀)
    (wA : (dewhiskerPair ≫ netCells.vUpper) ≫ netCells.t₁ ≫ netCells.t₀ =
      dewhiskerDefect ≫ netCells.s₀)
    (wB : (dewhiskerPair ≫ netCells.vLower) ≫ netCells.t₁ ≫ netCells.t₀ =
      dewhiskerDefect ≫ netCells.s₀)
    (wK : ((lift (dewhiskerPair ≫ netCells.vUpper) dewhiskerDefect wA :
          dewhiskerPairs ⟶ netCells.R) ≫ C.op.whiskerRightHom M) ≫ netCells.t₁ =
      ((lift (dewhiskerPair ≫ netCells.vLower) dewhiskerDefect wB :
          dewhiskerPairs ⟶ netCells.R) ≫ C.op.whiskerRightHom M) ≫ netCells.s₁)
    (eY : ∀ x : DewhiskerPairs, x.fst.fst.tgt = x.snd.src)
    (eY₂ : ∀ x : DewhiskerPairs, x.fst.snd.tgt = x.snd.src)
    (eV : ∀ x : DewhiskerPairs, (C.op.vertObj x.fst.eq).tgt = x.snd.src)
    (eW : ∀ x : DewhiskerPairs,
      lowerFunctor.obj (C.op.whiskerRightObj x.fst.fst x.snd (eY x)) =
        upperFunctor.obj (C.op.whiskerRightObj x.fst.snd x.snd (eY₂ x))) :
    ConcreteTwoCategory.IsTwoIso
      ((lift (dewhiskerPair ≫ C.op.vertHom b) dewhiskerDefect wL :
          dewhiskerPairs ⟶ netCells.R) ≫ C.op.whiskerRightHom M)
      ((lift ((lift (dewhiskerPair ≫ netCells.vUpper) dewhiskerDefect wA :
            dewhiskerPairs ⟶ netCells.R) ≫ C.op.whiskerRightHom M)
          ((lift (dewhiskerPair ≫ netCells.vLower) dewhiskerDefect wB :
            dewhiskerPairs ⟶ netCells.R) ≫ C.op.whiskerRightHom M) wK :
          dewhiskerPairs ⟶ netCells.V) ≫ C.op.vertHom b)
      fun x => C.dewhiskerRightIso x.fst.fst x.fst.snd x.snd x.fst.eq (eY x) (eY₂ x) (eV x)
        (eW x) := by
  let hL : dewhiskerPairs ⟶ netCells.R := lift (dewhiskerPair ≫ C.op.vertHom b) dewhiskerDefect wL
  let hA : dewhiskerPairs ⟶ netCells.R :=
    lift (dewhiskerPair ≫ netCells.vUpper) dewhiskerDefect wA
  let hB : dewhiskerPairs ⟶ netCells.R :=
    lift (dewhiskerPair ≫ netCells.vLower) dewhiskerDefect wB
  let hK : dewhiskerPairs ⟶ netCells.V :=
    lift (hA ≫ C.op.whiskerRightHom M) (hB ≫ C.op.whiskerRightHom M) wK
  let L : DewhiskerPairs ⥤ RightWhiskerPairs := hL.toFunctor
  let A : DewhiskerPairs ⥤ RightWhiskerPairs := hA.toFunctor
  let B : DewhiskerPairs ⥤ RightWhiskerPairs := hB.toFunctor
  let K : DewhiskerPairs ⥤ SectorPairs := hK.toFunctor
  let : L.Braided := hL.str
  let : A.Braided := hA.str
  let : B.Braided := hB.str
  let : K.Braided := hK.str
  let : C.op.whiskerRightFunctor.Braided := C.op.whiskerRightBraided M
  let : C.op.vertFunctor.Braided := b.braided
  refine ConcreteTwoCategory.isTwoIso_smc _ _ _ (fun {x y} m =>
    C.dewhiskerRightIso_natural (h := x.fst.fst) (k := x.fst.snd) (Y := x.snd)
      (h' := y.fst.fst) (k' := y.fst.snd) (Y' := y.snd) x.fst.eq y.fst.eq (eY x) (eY y) (eY₂ x)
      (eY₂ y) (eV x) (eV y) (eW x) (eW y) m.fst.fst m.fst.snd m.snd m.fst.w (A.map m).w
      (B.map m).w (L.map m).w (K.map m).w) ?_
  let p₁ := StrictPullback.π₁ (StrictPullback.π₂ lowerFunctor upperFunctor ⋙ lowerFunctor ⋙
    DefectObj.tgtFunctor) DefectObj.srcFunctor
  let p₂ := StrictPullback.π₂ (StrictPullback.π₂ lowerFunctor upperFunctor ⋙ lowerFunctor ⋙
    DefectObj.tgtFunctor) DefectObj.srcFunctor
  have sL : (⟨(p₁ ⋙ C.op.vertFunctor) ⋙ lowerFunctor ⋙ DefectObj.tgtFunctor, inferInstance⟩ :
      Σ J : DewhiskerPairs ⥤ FiniteNet, J.Braided) = ⟨p₂ ⋙ DefectObj.srcFunctor, inferInstance⟩ :=
    congrArg (fun k : dewhiskerPairs ⟶ netCells.C₀ => (⟨k.toFunctor, k.str⟩ :
      Σ J : DewhiskerPairs ⥤ FiniteNet, J.Braided)) wL
  have sA : (⟨(p₁ ⋙ StrictPullback.π₁ lowerFunctor upperFunctor) ⋙ lowerFunctor ⋙
      DefectObj.tgtFunctor, inferInstance⟩ : Σ J : DewhiskerPairs ⥤ FiniteNet, J.Braided) =
      ⟨p₂ ⋙ DefectObj.srcFunctor, inferInstance⟩ :=
    congrArg (fun k : dewhiskerPairs ⟶ netCells.C₀ => (⟨k.toFunctor, k.str⟩ :
      Σ J : DewhiskerPairs ⥤ FiniteNet, J.Braided)) wA
  have sB : (⟨(p₁ ⋙ StrictPullback.π₂ lowerFunctor upperFunctor) ⋙ lowerFunctor ⋙
      DefectObj.tgtFunctor, inferInstance⟩ : Σ J : DewhiskerPairs ⥤ FiniteNet, J.Braided) =
      ⟨p₂ ⋙ DefectObj.srcFunctor, inferInstance⟩ :=
    congrArg (fun k : dewhiskerPairs ⟶ netCells.C₀ => (⟨k.toFunctor, k.str⟩ :
      Σ J : DewhiskerPairs ⥤ FiniteNet, J.Braided)) wB
  have sK : (⟨(A ⋙ C.op.whiskerRightFunctor) ⋙ lowerFunctor, inferInstance⟩ :
      Σ J : DewhiskerPairs ⥤ DefectObj, J.Braided) =
      ⟨(B ⋙ C.op.whiskerRightFunctor) ⋙ upperFunctor, inferInstance⟩ :=
    congrArg (fun k : dewhiskerPairs ⟶ netCells.C₁ => (⟨k.toFunctor, k.str⟩ :
      Σ J : DewhiskerPairs ⥤ DefectObj, J.Braided)) wK
  refine StrictPullback.Splitting.isMonoidal_comp (C.op.whiskerRightSplitting M) L
    (K := K ⋙ C.op.vertFunctor) (NatIso.ofComponents _ _) fun x y => ?_
  let n := (tensorIso x.fst y.fst).inv ≫ μ p₁ x y
  let cL := (tensorIso (L.obj x) (L.obj y)).inv ≫ μ L x y
  let cA := (tensorIso (A.obj x) (A.obj y)).inv ≫ μ A x y
  let cB := (tensorIso (B.obj x) (B.obj y)).inv ≫ μ B x y
  let cK := (tensorIso (K.obj x) (K.obj y)).inv ≫ μ K x y
  have hLf : cL.fst = μ (p₁ ⋙ C.op.vertFunctor) x y :=
    have := ConcreteTwoCategory.isMonoidal_of_sigma_eq sL
    StrictPullback.lift_μ_fst (congrArg Sigma.fst sL) x y
  have hLs : cL.snd = μ p₂ x y :=
    have := ConcreteTwoCategory.isMonoidal_of_sigma_eq sL
    StrictPullback.lift_μ_snd (congrArg Sigma.fst sL) x y
  have hAf : cA.fst = n.fst := by
    have := ConcreteTwoCategory.isMonoidal_of_sigma_eq sA
    refine (StrictPullback.lift_μ_fst (congrArg Sigma.fst sA) x y).trans ?_
    exact congrArg (· ≫ (μ p₁ x y).fst) (StrictPullback.μ_fst _ _)
  have hAs : cA.snd = μ p₂ x y :=
    have := ConcreteTwoCategory.isMonoidal_of_sigma_eq sA
    StrictPullback.lift_μ_snd (congrArg Sigma.fst sA) x y
  have hBf : cB.fst = n.snd := by
    have := ConcreteTwoCategory.isMonoidal_of_sigma_eq sB
    refine (StrictPullback.lift_μ_fst (congrArg Sigma.fst sB) x y).trans ?_
    exact congrArg (· ≫ (μ p₁ x y).snd) (StrictPullback.μ_snd _ _)
  have hBs : cB.snd = μ p₂ x y :=
    have := ConcreteTwoCategory.isMonoidal_of_sigma_eq sB
    StrictPullback.lift_μ_snd (congrArg Sigma.fst sB) x y
  have hKf : cK.fst = μ (A ⋙ C.op.whiskerRightFunctor) x y :=
    have := ConcreteTwoCategory.isMonoidal_of_sigma_eq sK
    StrictPullback.lift_μ_fst (congrArg Sigma.fst sK) x y
  have hKs : cK.snd = μ (B ⋙ C.op.whiskerRightFunctor) x y :=
    have := ConcreteTwoCategory.isMonoidal_of_sigma_eq sK
    StrictPullback.lift_μ_snd (congrArg Sigma.fst sK) x y
  have ha : C.op.splitVert x.fst.eq y.fst.eq ≫ μ (p₁ ⋙ C.op.vertFunctor) x y =
      C.op.vertFunctor.map n := Operations.splitVert_comp_μ b p₁ x y
  have hcA : C.op.splitWhiskerRight M (A.obj x).eq (A.obj y).eq ≫
      μ (A ⋙ C.op.whiskerRightFunctor) x y = C.op.whiskerRightFunctor.map cA :=
    (C.op.whiskerRightSplitting M).split_comp_μ A x y
  have hcB : C.op.splitWhiskerRight M (B.obj x).eq (B.obj y).eq ≫
      μ (B ⋙ C.op.whiskerRightFunctor) x y = C.op.whiskerRightFunctor.map cB :=
    (C.op.whiskerRightSplitting M).split_comp_μ B x y
  have hd : C.op.splitVert (K.obj x).eq (K.obj y).eq ≫ μ (K ⋙ C.op.vertFunctor) x y =
      C.op.vertFunctor.map cK := Operations.splitVert_comp_μ b K x y
  have wl := cL.w
  rw [hLf, hLs] at wl
  have wu := cA.w
  rw [hAf, hAs] at wu
  have wd := cB.w
  rw [hBf, hBs] at wd
  have wk := cK.w
  rw [hKf, hKs] at wk
  show C.op.whiskerRightFunctor.map cL ≫ _ = _
  refine Eq.trans (congrArg (· ≫ _) (C.op.whiskerRightMap_congr hLf hLs _ wl)) ?_
  have key := C.dewhiskerRightIso_comparison M hm x.fst.eq y.fst.eq (eY x) (eY y) (eY₂ x) (eY₂ y)
    (eV x) (eV y) (eW x) (eW y) (x ⊗ y).fst.eq (eY (x ⊗ y)) (eY₂ (x ⊗ y)) (eV (x ⊗ y))
    (eW (x ⊗ y)) n.fst n.snd (μ p₂ x y) n.w wu wd (μ (p₁ ⋙ C.op.vertFunctor) x y) ha wl
    (μ (A ⋙ C.op.whiskerRightFunctor) x y)
    (hcA.trans (C.op.whiskerRightMap_congr hAf hAs _ _))
    (μ (B ⋙ C.op.whiskerRightFunctor) x y)
    (hcB.trans (C.op.whiskerRightMap_congr hBf hBs _ _)) wk
    (μ (K ⋙ C.op.vertFunctor) x y) (hd.trans (Operations.vertMap_congr hKf hKs _ _))
  dsimp only [L, A, B, K, hL, hA, hB, hK, NatIso.ofComponents_hom_app, lift, fst, snd,
    StrictPullback.lift, StrictPullback.π₁, StrictPullback.π₂, StrictPullback.tensorPair,
    Operations.vertFunctor, Operations.whiskerRightFunctor, Operations.vertHom,
    CategoryStruct.comp, Functor.comp, dewhiskerPair, dewhiskerDefect, netCells,
    Dicategory.Cells.vUpper, Dicategory.Cells.vLower, p₁, p₂, n] at key ⊢
  exact key

end TwoIso

end Choices

end FieldTheoryResults.ConformalNets

end
