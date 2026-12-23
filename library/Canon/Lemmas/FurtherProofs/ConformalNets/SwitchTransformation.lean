/-
The switch as an invertible 2-morphism.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.SwitchCells
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.VerticalTransformations
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.WhiskerAssociatorLeft
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.WhiskerAssociatorRight
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalCells.Switch

/-!
# The switch as a 2-morphism

Of two sectors side by side either may be put on top. For multiplicative presentations of fused
vacuum sectors the isomorphism of the two vertical composites respects tensor products, and it is
an invertible 2-morphism of symmetric monoidal categories.

## Main results

* `FieldTheoryResults.ConformalNets.Choices.switchCellIso_tensor`: the switch at tensor products.
* `FieldTheoryResults.ConformalNets.Choices.switchCellIso_comparison`: the switch respects comparisons
  with tensor products.
* `FieldTheoryResults.ConformalNets.Choices.switchCellIso_isTwoIso`: the invertible 2-morphism.
-/

open CategoryTheory MonoidalCategory ConformalNet VonNeumannAlgebra
open FieldTheoryResults.ConcreteTwoCategory (smc lift fst snd)

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

open SectorObj (upperFunctor lowerFunctor)
open Operations (tensor_vertComposable tensor_whiskerable tensor_leftWhiskerable)

namespace Choices

variable (C : Choices) (M : C.op.MiddleSplitting)

set_option maxHeartbeats 1600000 in
-- the objects of tensor products of composites make the unifications slow
/-- **The switch at tensor products** is the tensor product of the switches, through the
comparisons of whiskers and of vertical composites. -/
theorem switchCellIso_tensor (hm : C.op.IsMultiplicativeFamily M C.presentationFamily)
    {h k h' k' : SectorObj} (e : h.tgt = k.src) (e' : h'.tgt = k'.src)
    (e₁ : lowerFunctor.obj (C.op.whiskerRightObj h (upperFunctor.obj k) e) =
      upperFunctor.obj (C.op.whiskerLeftObj (lowerFunctor.obj h) k e))
    (e₁' : lowerFunctor.obj (C.op.whiskerRightObj h' (upperFunctor.obj k') e') =
      upperFunctor.obj (C.op.whiskerLeftObj (lowerFunctor.obj h') k' e'))
    (e₂ : lowerFunctor.obj (C.op.whiskerLeftObj (upperFunctor.obj h) k e) =
      upperFunctor.obj (C.op.whiskerRightObj h (lowerFunctor.obj k) e))
    (e₂' : lowerFunctor.obj (C.op.whiskerLeftObj (upperFunctor.obj h') k' e') =
      upperFunctor.obj (C.op.whiskerRightObj h' (lowerFunctor.obj k') e'))
    (eT : (SectorObj.tensor h h').tgt = (SectorObj.tensor k k').src)
    (eT₁ : lowerFunctor.obj (C.op.whiskerRightObj (SectorObj.tensor h h')
        (upperFunctor.obj (SectorObj.tensor k k')) eT) =
      upperFunctor.obj (C.op.whiskerLeftObj (lowerFunctor.obj (SectorObj.tensor h h'))
        (SectorObj.tensor k k') eT))
    (eT₂ : lowerFunctor.obj (C.op.whiskerLeftObj (upperFunctor.obj (SectorObj.tensor h h'))
        (SectorObj.tensor k k') eT) =
      upperFunctor.obj (C.op.whiskerRightObj (SectorObj.tensor h h')
        (lowerFunctor.obj (SectorObj.tensor k k')) eT))
    (w₁ : lowerFunctor.map (C.op.splitWhiskerRight M (H := h) (H' := h')
          (Y := upperFunctor.obj k) (Y' := upperFunctor.obj k') e e') ≫
        eqToHom (tensor_vertComposable e₁ e₁') =
      eqToHom eT₁ ≫ upperFunctor.map (C.op.splitWhiskerLeft M (Y := lowerFunctor.obj h)
        (Y' := lowerFunctor.obj h') (H := k) (H' := k') e e'))
    (w₂ : lowerFunctor.map (C.op.splitWhiskerLeft M (Y := upperFunctor.obj h)
          (Y' := upperFunctor.obj h') (H := k) (H' := k') e e') ≫
        eqToHom (tensor_vertComposable e₂ e₂') =
      eqToHom eT₂ ≫ upperFunctor.map (C.op.splitWhiskerRight M (H := h) (H' := h')
        (Y := lowerFunctor.obj k) (Y' := lowerFunctor.obj k') e e')) :
    C.op.vertMap eT₁ (tensor_vertComposable e₁ e₁')
          (C.op.splitWhiskerRight M (H := h) (H' := h') (Y := upperFunctor.obj k)
            (Y' := upperFunctor.obj k') e e')
          (C.op.splitWhiskerLeft M (Y := lowerFunctor.obj h) (Y' := lowerFunctor.obj h') (H := k)
            (H' := k') e e') w₁ ≫
        C.op.splitVert e₁ e₁' ≫
          SectorObj.tensorMap (C.switchCellIso h k e e₁ e₂).hom
            (C.switchCellIso h' k' e' e₁' e₂').hom =
      (C.switchCellIso (SectorObj.tensor h h') (SectorObj.tensor k k') eT eT₁ eT₂).hom ≫
        C.op.vertMap eT₂ (tensor_vertComposable e₂ e₂')
          (C.op.splitWhiskerLeft M (Y := upperFunctor.obj h) (Y' := upperFunctor.obj h') (H := k)
            (H' := k') e e')
          (C.op.splitWhiskerRight M (H := h) (H' := h') (Y := lowerFunctor.obj k)
            (Y' := lowerFunctor.obj k') e e') w₂ ≫ C.op.splitVert e₂ e₂' := by
  obtain ⟨A, B, D, D₂, H⟩ := h
  obtain ⟨B₀, N, E, E₂, K⟩ := k
  obtain ⟨A', B', D', D₂', H'⟩ := h'
  obtain ⟨B₀', N', E', E₂', K'⟩ := k'
  cases e
  cases e'
  obtain ⟨u₁, l₁, v₁⟩ := C.op.vertMap_spec
    (H := C.op.whiskerRight (tensorSector H H') (tensorDefect E E'))
    (K := C.op.whiskerLeft (tensorDefect D₂ D₂') (tensorSector K K'))
    (H' := tensorSector (C.op.whiskerRight H E) (C.op.whiskerRight H' E'))
    (K' := tensorSector (C.op.whiskerLeft D₂ K) (C.op.whiskerLeft D₂' K'))
    (Operations.splitRight M E E' H H') (Operations.splitLeft M D₂ D₂' K K') w₁
  obtain ⟨u₂, l₂, v₂⟩ := C.op.vertMap_spec
    (H := C.op.whiskerLeft (tensorDefect D D') (tensorSector K K'))
    (K := C.op.whiskerRight (tensorSector H H') (tensorDefect E₂ E₂'))
    (H' := tensorSector (C.op.whiskerLeft D K) (C.op.whiskerLeft D' K'))
    (K' := tensorSector (C.op.whiskerRight H E₂) (C.op.whiskerRight H' E₂'))
    (Operations.splitLeft M D D' K K') (Operations.splitRight M E₂ E₂' H H') w₂
  obtain ⟨su₁, sl₁, s₁⟩ := C.op.splitVert_spec (C.op.whiskerRight H E) (C.op.whiskerLeft D₂ K)
    (C.op.whiskerRight H' E') (C.op.whiskerLeft D₂' K')
  obtain ⟨su₂, sl₂, s₂⟩ := C.op.splitVert_spec (C.op.whiskerLeft D K) (C.op.whiskerRight H E₂)
    (C.op.whiskerLeft D' K') (C.op.whiskerRight H' E₂')
  let k₁ := C.op.vertMap
    (H := ⟨_, _, _, _, C.op.whiskerRight (tensorSector H H') (tensorDefect E E')⟩)
    (K := ⟨_, _, _, _, C.op.whiskerLeft (tensorDefect D₂ D₂') (tensorSector K K')⟩)
    (H' := ⟨_, _, _, _, tensorSector (C.op.whiskerRight H E) (C.op.whiskerRight H' E')⟩)
    (K' := ⟨_, _, _, _, tensorSector (C.op.whiskerLeft D₂ K) (C.op.whiskerLeft D₂' K')⟩)
    rfl rfl (Operations.splitRight M E E' H H') (Operations.splitLeft M D₂ D₂' K K') w₁
  let Θ₁ := C.op.splitVert (H := ⟨A, N, _, _, C.op.whiskerRight H E⟩)
    (K := ⟨A, N, _, _, C.op.whiskerLeft D₂ K⟩) (H' := ⟨A', N', _, _, C.op.whiskerRight H' E'⟩)
    (K' := ⟨A', N', _, _, C.op.whiskerLeft D₂' K'⟩) rfl rfl
  let k₂ := C.op.vertMap
    (H := ⟨_, _, _, _, C.op.whiskerLeft (tensorDefect D D') (tensorSector K K')⟩)
    (K := ⟨_, _, _, _, C.op.whiskerRight (tensorSector H H') (tensorDefect E₂ E₂')⟩)
    (H' := ⟨_, _, _, _, tensorSector (C.op.whiskerLeft D K) (C.op.whiskerLeft D' K')⟩)
    (K' := ⟨_, _, _, _, tensorSector (C.op.whiskerRight H E₂) (C.op.whiskerRight H' E₂')⟩)
    rfl rfl (Operations.splitLeft M D D' K K') (Operations.splitRight M E₂ E₂' H H') w₂
  let Θ₂ := C.op.splitVert (H := ⟨A, N, _, _, C.op.whiskerLeft D K⟩)
    (K := ⟨A, N, _, _, C.op.whiskerRight H E₂⟩) (H' := ⟨A', N', _, _, C.op.whiskerLeft D' K'⟩)
    (K' := ⟨A', N', _, _, C.op.whiskerRight H' E₂'⟩) rfl rfl
  exact Operations.switchIso_tensor (H := H) (K := K) (H' := H') (K' := K') (hm D₂ D₂' E E')
    (hm D D' E₂ E₂') k₁ u₁ l₁ v₁ Θ₁ su₁ sl₁ s₁ k₂ u₂ l₂ v₂ Θ₂ su₂ sl₂ s₂

/-- Composites of composable pairs of morphisms of sectors are composable. -/
theorem comp_vertComposable {H K H' K' H'' K'' : SectorObj}
    {e : lowerFunctor.obj H = upperFunctor.obj K} {e' : lowerFunctor.obj H' = upperFunctor.obj K'}
    {e'' : lowerFunctor.obj H'' = upperFunctor.obj K''} {f : H ⟶ H'} {g : K ⟶ K'}
    {f' : H' ⟶ H''} {g' : K' ⟶ K''}
    (w : lowerFunctor.map f ≫ eqToHom e' = eqToHom e ≫ upperFunctor.map g)
    (w' : lowerFunctor.map f' ≫ eqToHom e'' = eqToHom e' ≫ upperFunctor.map g') :
    lowerFunctor.map (f ≫ f') ≫ eqToHom e'' = eqToHom e ≫ upperFunctor.map (g ≫ g') := by
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, w', ← Category.assoc, w, Category.assoc]

/-- **The switch respects comparisons**: on tensor products it is the tensor product of the
switches, for comparisons given on whiskers and composites. -/
theorem switchCellIso_comparison (hm : C.op.IsMultiplicativeFamily M C.presentationFamily)
    {h k h' k' P Q : SectorObj} (e : h.tgt = k.src) (e' : h'.tgt = k'.src)
    (e₁ : lowerFunctor.obj (C.op.whiskerRightObj h (upperFunctor.obj k) e) =
      upperFunctor.obj (C.op.whiskerLeftObj (lowerFunctor.obj h) k e))
    (e₁' : lowerFunctor.obj (C.op.whiskerRightObj h' (upperFunctor.obj k') e') =
      upperFunctor.obj (C.op.whiskerLeftObj (lowerFunctor.obj h') k' e'))
    (e₂ : lowerFunctor.obj (C.op.whiskerLeftObj (upperFunctor.obj h) k e) =
      upperFunctor.obj (C.op.whiskerRightObj h (lowerFunctor.obj k) e))
    (e₂' : lowerFunctor.obj (C.op.whiskerLeftObj (upperFunctor.obj h') k' e') =
      upperFunctor.obj (C.op.whiskerRightObj h' (lowerFunctor.obj k') e'))
    (p : P.tgt = Q.src)
    (p₁ : lowerFunctor.obj (C.op.whiskerRightObj P (upperFunctor.obj Q) p) =
      upperFunctor.obj (C.op.whiskerLeftObj (lowerFunctor.obj P) Q p))
    (p₂ : lowerFunctor.obj (C.op.whiskerLeftObj (upperFunctor.obj P) Q p) =
      upperFunctor.obj (C.op.whiskerRightObj P (lowerFunctor.obj Q) p))
    (f : SectorObj.tensor h h' ⟶ P) (g : SectorObj.tensor k k' ⟶ Q)
    (w : f.tgt ≫ eqToHom p = eqToHom (tensor_whiskerable (Y := upperFunctor.obj k)
      (Y' := upperFunctor.obj k') e e') ≫ g.src)
    (a₁ : SectorObj.tensor (C.op.whiskerRightObj h (upperFunctor.obj k) e)
        (C.op.whiskerRightObj h' (upperFunctor.obj k') e') ⟶
      C.op.whiskerRightObj P (upperFunctor.obj Q) p)
    (ha₁ : C.op.splitWhiskerRight M (H := h) (H' := h') (Y := upperFunctor.obj k)
          (Y' := upperFunctor.obj k') e e' ≫ a₁ =
      C.op.whiskerRightMap (tensor_whiskerable (Y := upperFunctor.obj k)
        (Y' := upperFunctor.obj k') e e') p f (upperFunctor.map g) w)
    (b₁ : SectorObj.tensor (C.op.whiskerLeftObj (lowerFunctor.obj h) k e)
        (C.op.whiskerLeftObj (lowerFunctor.obj h') k' e') ⟶
      C.op.whiskerLeftObj (lowerFunctor.obj P) Q p)
    (hb₁ : C.op.splitWhiskerLeft M (Y := lowerFunctor.obj h) (Y' := lowerFunctor.obj h') (H := k)
          (H' := k') e e' ≫ b₁ =
      C.op.whiskerLeftMap (tensor_leftWhiskerable (Y := lowerFunctor.obj h)
        (Y' := lowerFunctor.obj h') e e') p (lowerFunctor.map f) g w)
    (a₂ : SectorObj.tensor (C.op.whiskerLeftObj (upperFunctor.obj h) k e)
        (C.op.whiskerLeftObj (upperFunctor.obj h') k' e') ⟶
      C.op.whiskerLeftObj (upperFunctor.obj P) Q p)
    (ha₂ : C.op.splitWhiskerLeft M (Y := upperFunctor.obj h) (Y' := upperFunctor.obj h') (H := k)
          (H' := k') e e' ≫ a₂ =
      C.op.whiskerLeftMap (tensor_leftWhiskerable (Y := upperFunctor.obj h)
        (Y' := upperFunctor.obj h') e e') p (upperFunctor.map f) g w)
    (b₂ : SectorObj.tensor (C.op.whiskerRightObj h (lowerFunctor.obj k) e)
        (C.op.whiskerRightObj h' (lowerFunctor.obj k') e') ⟶
      C.op.whiskerRightObj P (lowerFunctor.obj Q) p)
    (hb₂ : C.op.splitWhiskerRight M (H := h) (H' := h') (Y := lowerFunctor.obj k)
          (Y' := lowerFunctor.obj k') e e' ≫ b₂ =
      C.op.whiskerRightMap (tensor_whiskerable (Y := lowerFunctor.obj k)
        (Y' := lowerFunctor.obj k') e e') p f (lowerFunctor.map g) w)
    (wu : lowerFunctor.map a₁ ≫ eqToHom p₁ =
      eqToHom (tensor_vertComposable e₁ e₁') ≫ upperFunctor.map b₁)
    (wd : lowerFunctor.map a₂ ≫ eqToHom p₂ =
      eqToHom (tensor_vertComposable e₂ e₂') ≫ upperFunctor.map b₂)
    (d : SectorObj.tensor (C.op.vertObj e₂) (C.op.vertObj e₂') ⟶ C.op.vertObj p₂)
    (hd : C.op.splitVert e₂ e₂' ≫ d =
      C.op.vertMap (tensor_vertComposable e₂ e₂') p₂ a₂ b₂ wd) :
    C.op.vertMap (tensor_vertComposable e₁ e₁') p₁ a₁ b₁ wu ≫
        (C.switchCellIso P Q p p₁ p₂).hom =
      C.op.splitVert e₁ e₁' ≫
        SectorObj.tensorMap (C.switchCellIso h k e e₁ e₂).hom
          (C.switchCellIso h' k' e' e₁' e₂').hom ≫ d := by
  have T : (SectorObj.tensor h h').tgt = (SectorObj.tensor k k').src :=
    tensor_whiskerable (Y := upperFunctor.obj k) (Y' := upperFunctor.obj k') e e'
  have eT₁ : lowerFunctor.obj (C.op.whiskerRightObj (SectorObj.tensor h h')
        (upperFunctor.obj (SectorObj.tensor k k')) T) =
      upperFunctor.obj (C.op.whiskerLeftObj (lowerFunctor.obj (SectorObj.tensor h h'))
        (SectorObj.tensor k k') T) := rfl
  have eT₂ : lowerFunctor.obj (C.op.whiskerLeftObj (upperFunctor.obj (SectorObj.tensor h h'))
        (SectorObj.tensor k k') T) =
      upperFunctor.obj (C.op.whiskerRightObj (SectorObj.tensor h h')
        (lowerFunctor.obj (SectorObj.tensor k k')) T) := rfl
  let sA := C.op.splitWhiskerRight M (H := h) (H' := h') (Y := upperFunctor.obj k)
    (Y' := upperFunctor.obj k') e e'
  let sB := C.op.splitWhiskerLeft M (Y := lowerFunctor.obj h) (Y' := lowerFunctor.obj h') (H := k)
    (H' := k') e e'
  let sA₂ := C.op.splitWhiskerLeft M (Y := upperFunctor.obj h) (Y' := upperFunctor.obj h')
    (H := k) (H' := k') e e'
  let sB₂ := C.op.splitWhiskerRight M (H := h) (H' := h') (Y := lowerFunctor.obj k)
    (Y' := lowerFunctor.obj k') e e'
  have v₁ : lowerFunctor.map sA ≫ eqToHom (tensor_vertComposable e₁ e₁') =
      eqToHom eT₁ ≫ upperFunctor.map sB := by
    obtain ⟨A, B, D, D₂, H⟩ := h
    obtain ⟨B₀, N, E, E₂, K⟩ := k
    obtain ⟨A', B', D', D₂', H'⟩ := h'
    obtain ⟨B₀', N', E', E₂', K'⟩ := k'
    cases e
    cases e'
    exact (congrArg (· ≫ _) (C.op.lower_splitWhiskerRight M (H := ⟨A, B, D, D₂, H⟩)
        (H' := ⟨A', B', D', D₂', H'⟩) (Y := ⟨B, N, E⟩) (Y' := ⟨B', N', E'⟩) rfl rfl)).trans
      ((Category.comp_id _).trans ((Category.id_comp _).symm.trans (congrArg (_ ≫ ·)
        (C.op.upper_splitWhiskerLeft M (Y := ⟨A, B, D₂⟩) (Y' := ⟨A', B', D₂'⟩)
          (H := ⟨B, N, E, E₂, K⟩) (H' := ⟨B', N', E', E₂', K'⟩) rfl rfl)).symm))
  have v₂ : lowerFunctor.map sA₂ ≫ eqToHom (tensor_vertComposable e₂ e₂') =
      eqToHom eT₂ ≫ upperFunctor.map sB₂ := by
    obtain ⟨A, B, D, D₂, H⟩ := h
    obtain ⟨B₀, N, E, E₂, K⟩ := k
    obtain ⟨A', B', D', D₂', H'⟩ := h'
    obtain ⟨B₀', N', E', E₂', K'⟩ := k'
    cases e
    cases e'
    exact (congrArg (· ≫ _) (C.op.lower_splitWhiskerLeft M (Y := ⟨A, B, D⟩) (Y' := ⟨A', B', D'⟩)
        (H := ⟨B, N, E, E₂, K⟩) (H' := ⟨B', N', E', E₂', K'⟩) rfl rfl)).trans
      ((Category.comp_id _).trans ((Category.id_comp _).symm.trans (congrArg (_ ≫ ·)
        (C.op.upper_splitWhiskerRight M (H := ⟨A, B, D, D₂, H⟩) (H' := ⟨A', B', D', D₂', H'⟩)
          (Y := ⟨B, N, E₂⟩) (Y' := ⟨B', N', E₂'⟩) rfl rfl)).symm))
  have iA : IsIso sA := C.op.isIso_splitWhiskerRight M (H := h) (H' := h')
    (Y := upperFunctor.obj k) (Y' := upperFunctor.obj k') e e'
  have iB : IsIso sB := C.op.isIso_splitWhiskerLeft M (Y := lowerFunctor.obj h)
    (Y' := lowerFunctor.obj h') (H := k) (H' := k') e e'
  have := @Operations.isIso_vertMap C.op _ _ _ _ eT₁ (tensor_vertComposable e₁ e₁') sA sB iA iB v₁
  have w₁' : lowerFunctor.map (sA ≫ a₁) ≫ eqToHom p₁ =
      eqToHom eT₁ ≫ upperFunctor.map (sB ≫ b₁) := comp_vertComposable v₁ wu
  have w₂' : lowerFunctor.map (sA₂ ≫ a₂) ≫ eqToHom p₂ =
      eqToHom eT₂ ≫ upperFunctor.map (sB₂ ≫ b₂) := comp_vertComposable v₂ wd
  have w₃ : lowerFunctor.map (C.op.whiskerRightMap T p f (upperFunctor.map g) w) ≫ eqToHom p₁ =
      eqToHom eT₁ ≫ upperFunctor.map (C.op.whiskerLeftMap T p (lowerFunctor.map f) g w) :=
    (congrArg₂ (fun u v => lowerFunctor.map u ≫ eqToHom p₁ = eqToHom eT₁ ≫ upperFunctor.map v)
      ha₁ hb₁).mp w₁'
  have w₄ : lowerFunctor.map (C.op.whiskerLeftMap T p (upperFunctor.map f) g w) ≫ eqToHom p₂ =
      eqToHom eT₂ ≫ upperFunctor.map (C.op.whiskerRightMap T p f (lowerFunctor.map g) w) :=
    (congrArg₂ (fun u v => lowerFunctor.map u ≫ eqToHom p₂ = eqToHom eT₂ ≫ upperFunctor.map v)
      ha₂ hb₂).mp w₂'
  have ht := C.switchCellIso_tensor M hm e e' e₁ e₁' e₂ e₂' T eT₁ eT₂ v₁ v₂
  have hN := C.switchCellIso_natural T p eT₁ eT₂ p₁ p₂ f g w w₃ w₄
  refine (cancel_epi (C.op.vertMap eT₁ (tensor_vertComposable e₁ e₁') sA sB v₁)).1 ?_
  calc
    _ = C.op.vertMap eT₁ p₁ (sA ≫ a₁) (sB ≫ b₁) w₁' ≫ (C.switchCellIso P Q p p₁ p₂).hom :=
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
        (C.op.vertMap_comp eT₁ (tensor_vertComposable e₁ e₁') p₁ sA sB a₁ b₁ v₁ wu w₁').symm)
    _ = C.op.vertMap eT₁ p₁ (C.op.whiskerRightMap T p f (upperFunctor.map g) w)
          (C.op.whiskerLeftMap T p (lowerFunctor.map f) g w) w₃ ≫
            (C.switchCellIso P Q p p₁ p₂).hom :=
      congrArg (· ≫ _) (Operations.vertMap_congr ha₁ hb₁ w₁' w₃)
    _ = (C.switchCellIso (SectorObj.tensor h h') (SectorObj.tensor k k') T eT₁ eT₂).hom ≫
          C.op.vertMap eT₂ p₂ (C.op.whiskerLeftMap T p (upperFunctor.map f) g w)
            (C.op.whiskerRightMap T p f (lowerFunctor.map g) w) w₄ := hN
    _ = (C.switchCellIso (SectorObj.tensor h h') (SectorObj.tensor k k') T eT₁ eT₂).hom ≫
          C.op.vertMap eT₂ (tensor_vertComposable e₂ e₂') sA₂ sB₂ v₂ ≫
            C.op.splitVert e₂ e₂' ≫ d :=
      congrArg (_ ≫ ·) ((Operations.vertMap_congr ha₂ hb₂ w₂' w₄).symm.trans
        ((C.op.vertMap_comp eT₂ (tensor_vertComposable e₂ e₂') p₂ sA₂ sB₂ a₂ b₂ v₂ wd w₂').trans
          (congrArg (_ ≫ ·) hd.symm)))
    _ = _ := by
      have ht' := congrArg (· ≫ d) ht
      simp only [Category.assoc] at ht' ⊢
      exact ht'.symm

section TwoIso

open StrictPullback (tensorIso)
open Functor.LaxMonoidal (μ)

attribute [local instance] FiniteNet.monoidalCategory FiniteNet.symmetricCategory
  DefectObj.monoidalCategory DefectObj.symmetricCategory SectorObj.monoidalCategory
  SectorObj.symmetricCategory DefectObj.srcBraided DefectObj.tgtBraided SectorObj.upperBraided
  SectorObj.lowerBraided Operations.compBraided ConcreteTwoCategory.liftBraided
  Operations.isIsofibration_upperSource

/-- Pairs of sectors side by side. -/
abbrev SideBySidePairs : Type 1 :=
  StrictPullback (lowerFunctor ⋙ DefectObj.tgtFunctor) (upperFunctor ⋙ DefectObj.srcFunctor)

/-- Pairs of sectors side by side, as an object. -/
abbrev sideBySidePairs : smc.{1, 0}.Obj :=
  ConcreteTwoCategory.pullback (netCells.t₁ ≫ netCells.t₀) (netCells.s₁ ≫ netCells.s₀)

/-- The left sector. -/
abbrev sideBySideLeft : sideBySidePairs ⟶ netCells.C₂ :=
  fst (netCells.t₁ ≫ netCells.t₀) (netCells.s₁ ≫ netCells.s₀)

/-- The right sector. -/
abbrev sideBySideRight : sideBySidePairs ⟶ netCells.C₂ :=
  snd (netCells.t₁ ≫ netCells.t₀) (netCells.s₁ ≫ netCells.s₀)

set_option maxHeartbeats 1600000 in
-- the composites of lifts into pairs with one image make the unifications slow
/-- **The switch is an invertible 2-morphism** from the composite with the left sector on top to
that with the right sector on top. -/
theorem switchCellIso_isTwoIso (b : C.op.VerticalBraiding)
    (hm : C.op.IsMultiplicativeFamily M C.presentationFamily)
    (wA : sideBySideLeft ≫ netCells.t₁ ≫ netCells.t₀ =
      (sideBySideRight ≫ netCells.s₁) ≫ netCells.s₀)
    (wB : (sideBySideLeft ≫ netCells.t₁) ≫ netCells.t₀ =
      sideBySideRight ≫ netCells.s₁ ≫ netCells.s₀)
    (wK : ((lift sideBySideLeft (sideBySideRight ≫ netCells.s₁) wA :
          sideBySidePairs ⟶ netCells.R) ≫ C.op.whiskerRightHom M) ≫ netCells.t₁ =
      ((lift (sideBySideLeft ≫ netCells.t₁) sideBySideRight wB :
          sideBySidePairs ⟶ netCells.L) ≫ C.op.whiskerLeftHom M) ≫ netCells.s₁)
    (wA' : (sideBySideLeft ≫ netCells.s₁) ≫ netCells.t₀ =
      sideBySideRight ≫ netCells.s₁ ≫ netCells.s₀)
    (wB' : sideBySideLeft ≫ netCells.t₁ ≫ netCells.t₀ =
      (sideBySideRight ≫ netCells.t₁) ≫ netCells.s₀)
    (wK' : ((lift (sideBySideLeft ≫ netCells.s₁) sideBySideRight wA' :
          sideBySidePairs ⟶ netCells.L) ≫ C.op.whiskerLeftHom M) ≫ netCells.t₁ =
      ((lift sideBySideLeft (sideBySideRight ≫ netCells.t₁) wB' :
          sideBySidePairs ⟶ netCells.R) ≫ C.op.whiskerRightHom M) ≫ netCells.s₁)
    (e₁ : ∀ x : SideBySidePairs,
      lowerFunctor.obj (C.op.whiskerRightObj x.fst (upperFunctor.obj x.snd) x.eq) =
        upperFunctor.obj (C.op.whiskerLeftObj (lowerFunctor.obj x.fst) x.snd x.eq))
    (e₂ : ∀ x : SideBySidePairs,
      lowerFunctor.obj (C.op.whiskerLeftObj (upperFunctor.obj x.fst) x.snd x.eq) =
        upperFunctor.obj (C.op.whiskerRightObj x.fst (lowerFunctor.obj x.snd) x.eq)) :
    ConcreteTwoCategory.IsTwoIso
      ((lift ((lift sideBySideLeft (sideBySideRight ≫ netCells.s₁) wA :
            sideBySidePairs ⟶ netCells.R) ≫ C.op.whiskerRightHom M)
          ((lift (sideBySideLeft ≫ netCells.t₁) sideBySideRight wB :
            sideBySidePairs ⟶ netCells.L) ≫ C.op.whiskerLeftHom M) wK :
          sideBySidePairs ⟶ netCells.V) ≫ C.op.vertHom b)
      ((lift ((lift (sideBySideLeft ≫ netCells.s₁) sideBySideRight wA' :
            sideBySidePairs ⟶ netCells.L) ≫ C.op.whiskerLeftHom M)
          ((lift sideBySideLeft (sideBySideRight ≫ netCells.t₁) wB' :
            sideBySidePairs ⟶ netCells.R) ≫ C.op.whiskerRightHom M) wK' :
          sideBySidePairs ⟶ netCells.V) ≫ C.op.vertHom b)
      fun x => C.switchCellIso x.fst x.snd x.eq (e₁ x) (e₂ x) := by
  let hA : sideBySidePairs ⟶ netCells.R := lift sideBySideLeft (sideBySideRight ≫ netCells.s₁) wA
  let hB : sideBySidePairs ⟶ netCells.L := lift (sideBySideLeft ≫ netCells.t₁) sideBySideRight wB
  let hA' : sideBySidePairs ⟶ netCells.L :=
    lift (sideBySideLeft ≫ netCells.s₁) sideBySideRight wA'
  let hB' : sideBySidePairs ⟶ netCells.R :=
    lift sideBySideLeft (sideBySideRight ≫ netCells.t₁) wB'
  let hK : sideBySidePairs ⟶ netCells.V :=
    lift (hA ≫ C.op.whiskerRightHom M) (hB ≫ C.op.whiskerLeftHom M) wK
  let hK' : sideBySidePairs ⟶ netCells.V :=
    lift (hA' ≫ C.op.whiskerLeftHom M) (hB' ≫ C.op.whiskerRightHom M) wK'
  let A : SideBySidePairs ⥤ RightWhiskerPairs := hA.toFunctor
  let B : SideBySidePairs ⥤ LeftWhiskerPairs := hB.toFunctor
  let A' : SideBySidePairs ⥤ LeftWhiskerPairs := hA'.toFunctor
  let B' : SideBySidePairs ⥤ RightWhiskerPairs := hB'.toFunctor
  let K : SideBySidePairs ⥤ SectorPairs := hK.toFunctor
  let K' : SideBySidePairs ⥤ SectorPairs := hK'.toFunctor
  let : A.Braided := hA.str
  let : B.Braided := hB.str
  let : A'.Braided := hA'.str
  let : B'.Braided := hB'.str
  let : K.Braided := hK.str
  let : K'.Braided := hK'.str
  let : C.op.whiskerRightFunctor.Braided := C.op.whiskerRightBraided M
  let : C.op.whiskerLeftFunctor.Braided := C.op.whiskerLeftBraided M
  let : C.op.vertFunctor.Braided := b.braided
  refine ConcreteTwoCategory.isTwoIso_smc _ _ _ (fun {x y} m =>
    C.switchCellIso_natural (h := x.fst) (k := x.snd) (h' := y.fst) (k' := y.snd) x.eq y.eq
      (e₁ x) (e₂ x) (e₁ y) (e₂ y) m.fst m.snd m.w (K.map m).w (K'.map m).w) ?_
  let p := StrictPullback.π₁ (lowerFunctor ⋙ DefectObj.tgtFunctor)
    (upperFunctor ⋙ DefectObj.srcFunctor)
  let q := StrictPullback.π₂ (lowerFunctor ⋙ DefectObj.tgtFunctor)
    (upperFunctor ⋙ DefectObj.srcFunctor)
  have sA : (⟨p ⋙ lowerFunctor ⋙ DefectObj.tgtFunctor, inferInstance⟩ :
      Σ J : SideBySidePairs ⥤ FiniteNet, J.Braided) =
      ⟨(q ⋙ upperFunctor) ⋙ DefectObj.srcFunctor, inferInstance⟩ :=
    congrArg (fun k : sideBySidePairs ⟶ netCells.C₀ => (⟨k.toFunctor, k.str⟩ :
      Σ J : SideBySidePairs ⥤ FiniteNet, J.Braided)) wA
  have sB : (⟨(p ⋙ lowerFunctor) ⋙ DefectObj.tgtFunctor, inferInstance⟩ :
      Σ J : SideBySidePairs ⥤ FiniteNet, J.Braided) =
      ⟨q ⋙ upperFunctor ⋙ DefectObj.srcFunctor, inferInstance⟩ :=
    congrArg (fun k : sideBySidePairs ⟶ netCells.C₀ => (⟨k.toFunctor, k.str⟩ :
      Σ J : SideBySidePairs ⥤ FiniteNet, J.Braided)) wB
  have sA' : (⟨(p ⋙ upperFunctor) ⋙ DefectObj.tgtFunctor, inferInstance⟩ :
      Σ J : SideBySidePairs ⥤ FiniteNet, J.Braided) =
      ⟨q ⋙ upperFunctor ⋙ DefectObj.srcFunctor, inferInstance⟩ :=
    congrArg (fun k : sideBySidePairs ⟶ netCells.C₀ => (⟨k.toFunctor, k.str⟩ :
      Σ J : SideBySidePairs ⥤ FiniteNet, J.Braided)) wA'
  have sB' : (⟨p ⋙ lowerFunctor ⋙ DefectObj.tgtFunctor, inferInstance⟩ :
      Σ J : SideBySidePairs ⥤ FiniteNet, J.Braided) =
      ⟨(q ⋙ lowerFunctor) ⋙ DefectObj.srcFunctor, inferInstance⟩ :=
    congrArg (fun k : sideBySidePairs ⟶ netCells.C₀ => (⟨k.toFunctor, k.str⟩ :
      Σ J : SideBySidePairs ⥤ FiniteNet, J.Braided)) wB'
  have sK : (⟨(A ⋙ C.op.whiskerRightFunctor) ⋙ lowerFunctor, inferInstance⟩ :
      Σ J : SideBySidePairs ⥤ DefectObj, J.Braided) =
      ⟨(B ⋙ C.op.whiskerLeftFunctor) ⋙ upperFunctor, inferInstance⟩ :=
    congrArg (fun k : sideBySidePairs ⟶ netCells.C₁ => (⟨k.toFunctor, k.str⟩ :
      Σ J : SideBySidePairs ⥤ DefectObj, J.Braided)) wK
  have sK' : (⟨(A' ⋙ C.op.whiskerLeftFunctor) ⋙ lowerFunctor, inferInstance⟩ :
      Σ J : SideBySidePairs ⥤ DefectObj, J.Braided) =
      ⟨(B' ⋙ C.op.whiskerRightFunctor) ⋙ upperFunctor, inferInstance⟩ :=
    congrArg (fun k : sideBySidePairs ⟶ netCells.C₁ => (⟨k.toFunctor, k.str⟩ :
      Σ J : SideBySidePairs ⥤ DefectObj, J.Braided)) wK'
  refine StrictPullback.Splitting.isMonoidal_comp b.splitting K
    (K := K' ⋙ C.op.vertFunctor) (NatIso.ofComponents _ _) fun x y => ?_
  let cA := (tensorIso (A.obj x) (A.obj y)).inv ≫ μ A x y
  let cB := (tensorIso (B.obj x) (B.obj y)).inv ≫ μ B x y
  let cA' := (tensorIso (A'.obj x) (A'.obj y)).inv ≫ μ A' x y
  let cB' := (tensorIso (B'.obj x) (B'.obj y)).inv ≫ μ B' x y
  let cK := (tensorIso (K.obj x) (K.obj y)).inv ≫ μ K x y
  let cK' := (tensorIso (K'.obj x) (K'.obj y)).inv ≫ μ K' x y
  have hqu : μ (q ⋙ upperFunctor) x y = upperFunctor.map (μ q x y) := Category.id_comp _
  have hql : μ (q ⋙ lowerFunctor) x y = lowerFunctor.map (μ q x y) := Category.id_comp _
  have hpu : μ (p ⋙ upperFunctor) x y = upperFunctor.map (μ p x y) := Category.id_comp _
  have hpl : μ (p ⋙ lowerFunctor) x y = lowerFunctor.map (μ p x y) := Category.id_comp _
  have hAf : cA.fst = μ p x y :=
    have := ConcreteTwoCategory.isMonoidal_of_sigma_eq sA
    StrictPullback.lift_μ_fst (congrArg Sigma.fst sA) x y
  have hAs : cA.snd = upperFunctor.map (μ q x y) :=
    have := ConcreteTwoCategory.isMonoidal_of_sigma_eq sA
    (StrictPullback.lift_μ_snd (congrArg Sigma.fst sA) x y).trans hqu
  have hBf : cB.fst = lowerFunctor.map (μ p x y) :=
    have := ConcreteTwoCategory.isMonoidal_of_sigma_eq sB
    (StrictPullback.lift_μ_fst (congrArg Sigma.fst sB) x y).trans hpl
  have hBs : cB.snd = μ q x y :=
    have := ConcreteTwoCategory.isMonoidal_of_sigma_eq sB
    StrictPullback.lift_μ_snd (congrArg Sigma.fst sB) x y
  have hA'f : cA'.fst = upperFunctor.map (μ p x y) :=
    have := ConcreteTwoCategory.isMonoidal_of_sigma_eq sA'
    (StrictPullback.lift_μ_fst (congrArg Sigma.fst sA') x y).trans hpu
  have hA's : cA'.snd = μ q x y :=
    have := ConcreteTwoCategory.isMonoidal_of_sigma_eq sA'
    StrictPullback.lift_μ_snd (congrArg Sigma.fst sA') x y
  have hB'f : cB'.fst = μ p x y :=
    have := ConcreteTwoCategory.isMonoidal_of_sigma_eq sB'
    StrictPullback.lift_μ_fst (congrArg Sigma.fst sB') x y
  have hB's : cB'.snd = lowerFunctor.map (μ q x y) :=
    have := ConcreteTwoCategory.isMonoidal_of_sigma_eq sB'
    (StrictPullback.lift_μ_snd (congrArg Sigma.fst sB') x y).trans hql
  have hKf : cK.fst = μ (A ⋙ C.op.whiskerRightFunctor) x y :=
    have := ConcreteTwoCategory.isMonoidal_of_sigma_eq sK
    StrictPullback.lift_μ_fst (congrArg Sigma.fst sK) x y
  have hKs : cK.snd = μ (B ⋙ C.op.whiskerLeftFunctor) x y :=
    have := ConcreteTwoCategory.isMonoidal_of_sigma_eq sK
    StrictPullback.lift_μ_snd (congrArg Sigma.fst sK) x y
  have hK'f : cK'.fst = μ (A' ⋙ C.op.whiskerLeftFunctor) x y :=
    have := ConcreteTwoCategory.isMonoidal_of_sigma_eq sK'
    StrictPullback.lift_μ_fst (congrArg Sigma.fst sK') x y
  have hK's : cK'.snd = μ (B' ⋙ C.op.whiskerRightFunctor) x y :=
    have := ConcreteTwoCategory.isMonoidal_of_sigma_eq sK'
    StrictPullback.lift_μ_snd (congrArg Sigma.fst sK') x y
  have wa := cA.w
  rw [hAf, hAs] at wa
  have wk := cK.w
  rw [hKf, hKs] at wk
  have wk' := cK'.w
  rw [hK'f, hK's] at wk'
  show C.op.vertFunctor.map cK ≫ _ = _
  refine Eq.trans (congrArg (· ≫ _) (Operations.vertMap_congr hKf hKs cK.w wk)) ?_
  rw [b.split_hom]
  have key := C.switchCellIso_comparison M hm x.eq y.eq (e₁ x) (e₁ y) (e₂ x) (e₂ y) (x ⊗ y).eq
    (e₁ (x ⊗ y)) (e₂ (x ⊗ y)) (μ p x y) (μ q x y)
    wa
    (μ (A ⋙ C.op.whiskerRightFunctor) x y)
    (((C.op.whiskerRightSplitting M).split_comp_μ A x y).trans
      (C.op.whiskerRightMap_congr hAf hAs _ _))
    (μ (B ⋙ C.op.whiskerLeftFunctor) x y)
    (((C.op.whiskerLeftSplitting M).split_comp_μ B x y).trans
      (C.op.whiskerLeftMap_congr hBf hBs _ _))
    (μ (A' ⋙ C.op.whiskerLeftFunctor) x y)
    (((C.op.whiskerLeftSplitting M).split_comp_μ A' x y).trans
      (C.op.whiskerLeftMap_congr hA'f hA's _ _))
    (μ (B' ⋙ C.op.whiskerRightFunctor) x y)
    (((C.op.whiskerRightSplitting M).split_comp_μ B' x y).trans
      (C.op.whiskerRightMap_congr hB'f hB's _ _)) wk wk'
    (μ (K' ⋙ C.op.vertFunctor) x y)
    ((Operations.splitVert_comp_μ b K' x y).trans
      (Operations.vertMap_congr (O := C.op) hK'f hK's cK'.w wk'))
  dsimp only [A, B, A', B', K, K', hA, hB, hA', hB', hK, hK', NatIso.ofComponents_hom_app, lift,
    fst, snd, StrictPullback.lift, StrictPullback.π₁, StrictPullback.π₂,
    StrictPullback.tensorPair, Operations.vertFunctor, Operations.whiskerRightFunctor,
    Operations.whiskerLeftFunctor, Operations.vertHom, CategoryStruct.comp, Functor.comp,
    sideBySideLeft, sideBySideRight, netCells, p, q] at key ⊢
  exact key

end TwoIso

end Choices

end FieldTheoryResults.ConformalNets

end
