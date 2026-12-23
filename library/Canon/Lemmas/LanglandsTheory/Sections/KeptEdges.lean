import Canon.InfinityCat.RestrictedFamily
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.LanglandsTheory.Sections.BaseChangeEdges

/-!
# Edges of a family at the points over kept operations

Where a point is determined by its operation and its base, a point over an operation with kept
output is the image of every kept point with the same base.  So a section whose restriction to the
kept colours sends every edge to a coCartesian one sends the step from the inputs to the outputs at
such a point to a coCartesian edge.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry I*, Chapter 7, §1.

## Main results

* `LanglandsTheory.Sections.isCoCartesianEdge_advancePoints_keep`.
-/

universe w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat LanglandsSpectral

noncomputable section

namespace LanglandsTheory.Sections

variable {O O' : Type w} [Category.{0} O] [Category.{0} O'] {π : O ⥤ FinPtd.{w}}
  {π' : O' ⥤ FinPtd.{w}} {Φ : O ⥤ O'} (ι : PositionEmbedding Φ π π') {B E W W' : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {ω' : W' ⟶ nerve (Operation π')} {β' : W' ⟶ B}
  {p : E ⟶ B ⊗ NFin.{w}} (α : pullback (nerveMap (KeptOperation.toKept ι)) ω' ⟶ W)
  (hω : α ≫ ω = pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole ι))
  (hβ : α ≫ β = pullback.snd _ _ ≫ β')

omit [Category.{0} O'] in
/-- The parts along the step at a point. -/
theorem fst_advancePoints (σ : ComposableArrows O 1) (r : Fin (π.obj (σ.obj 1)).card)
    (v : (partSpace ω (inputPart σ r)) _⦋0⦌) :
    (pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app _ ((advancePoints ω σ r).app _
      ((partSpace ω (inputPart σ r)).σ 0 v, SSet.yonedaEquiv (𝟙 Δ[1]))) =
        (nerve.edgeMk (advanceHom σ r)).edge := by
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst
    (f := nerveMap (SubOperation.toOperation σ)) (g := ω) _ _ _) _) _).trans ?_
  change (partEdge (advanceHom σ r)).app _ (SSet.yonedaEquiv (𝟙 Δ[1])) = _
  rw [← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]

omit [Category.{0} O'] in
/-- The point stays along the step. -/
theorem snd_advancePoints (σ : ComposableArrows O 1) (r : Fin (π.obj (σ.obj 1)).card)
    (v : (partSpace ω (inputPart σ r)) _⦋0⦌) :
    (pullback.snd (nerveMap (SubOperation.toOperation σ)) ω).app _ ((advancePoints ω σ r).app _
      ((partSpace ω (inputPart σ r)).σ 0 v, SSet.yonedaEquiv (𝟙 Δ[1]))) =
        W.σ 0 ((pullback.snd _ ω).app _ v) := by
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_snd
    (f := nerveMap (SubOperation.toOperation σ)) (g := ω) _ _ _) _) _).trans ?_
  exact σ_naturality_apply _ _ _

include hβ in
/-- **A section whose restriction to the kept colours sends every edge to a coCartesian one is
coCartesian along the step at the kept outputs.** -/
theorem isCoCartesianEdge_advancePoints_keep [Mono (lift ω β)] (σ : ComposableArrows O 1)
    {s : partPoints ω σ ⟶ E}
    (hs : ∀ a, IsCoCartesianEdge p ((partPoints.keep ι α hω σ ≫ s).app (op ⦋1⦌) a))
    (b : Fin (π'.obj (Φ.obj (σ.obj 1))).card)
    (v : (partSpace ω (inputPart σ (ι.toFun _ b))) _⦋0⦌)
    (v' : (partSpace ω' (inputPart (σ ⋙ Φ) b)) _⦋0⦌)
    (hv : β'.app _ ((pullback.snd _ ω').app _ v') = β.app _ ((pullback.snd _ ω).app _ v)) :
    IsCoCartesianEdge p (s.app _ ((advancePoints ω σ (ι.toFun _ b)).app _
      ((partSpace ω (inputPart σ (ι.toFun _ b))).σ 0 v, SSet.yonedaEquiv (𝟙 Δ[1])))) := by
  let a : (partPoints ω' (σ ⋙ Φ)) _⦋1⦌ := (advancePoints ω' (σ ⋙ Φ) b).app _
    ((partSpace ω' (inputPart (σ ⋙ Φ) b)).σ 0 v', SSet.yonedaEquiv (𝟙 Δ[1]))
  let a₀ : (partPoints ω σ) _⦋1⦌ := (advancePoints ω σ (ι.toFun _ b)).app _
    ((partSpace ω (inputPart σ (ι.toFun _ b))).σ 0 v, SSet.yonedaEquiv (𝟙 Δ[1]))
  have hfst : (pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app _
      ((partPoints.keep ι α hω σ).app _ a) =
        (pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app _ a₀ := by
    rw [← NatTrans.comp_app_apply, partPoints.keep_fst, NatTrans.comp_app_apply,
      fst_advancePoints σ]
    erw [fst_advancePoints (σ ⋙ Φ)]
    exact ComposableArrows.ext₁ rfl rfl (Subsingleton.elim (α := SubOperation.Hom _ _) _ _)
  have hsnd : (pullback.snd (nerveMap (SubOperation.toOperation σ)) ω).app _
      ((partPoints.keep ι α hω σ).app _ a) =
        (pullback.snd (nerveMap (SubOperation.toOperation σ)) ω).app _ a₀ := by
    have hm : Function.Injective ((lift ω β).app (op ⦋1⦌)) :=
      (CategoryTheory.mono_iff_injective _).1 inferInstance
    have hext : ∀ x y : W _⦋1⦌, ω.app _ x = ω.app _ y → β.app _ x = β.app _ y → x = y :=
      fun x y h₁ h₂ => hm (Prod.ext h₁ h₂)
    refine hext _ _ ?_ ?_
    · have h := fun x => ConcreteCategory.congr_hom (NatTrans.congr_app
        (pullback.condition (f := nerveMap (SubOperation.toOperation σ)) (g := ω)) (op ⦋1⦌)) x
      refine (h _).symm.trans (Eq.trans ?_ (h _))
      exact congrArg ((nerveMap (SubOperation.toOperation σ)).app (op ⦋1⦌)) hfst
    · rw [← NatTrans.comp_app_apply (partPoints.keep ι α hω σ), partPoints.keep_snd,
        NatTrans.comp_app_apply, ← NatTrans.comp_app_apply α β, hβ, NatTrans.comp_app_apply,
        ← NatTrans.comp_app_apply (partPoints.toKept ι σ), partPoints.toKept, pullback.lift_snd]
      erw [snd_advancePoints (σ ⋙ Φ), snd_advancePoints σ]
      rw [σ_naturality_apply, σ_naturality_apply, hv]
  have h := hs a
  rw [NatTrans.comp_app_apply,
    InfinityCat.app_ext_of_isPullback (IsPullback.of_hasPullback _ _) hfst hsnd] at h
  exact h

end LanglandsTheory.Sections

end
