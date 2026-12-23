import Canon.InfinityCat.MonoidalFunctorModule
import Canon.Lemmas.FurtherTheory.InfinityCat.NDeltaTransformations
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.InfinityCat.CoCartesianEdgesEquivalentOver
import Canon.Lemmas.InfinityCat.LeftModuleConservative
import Canon.Lemmas.InfinityCat.Monadicity.InvertibleArrows
import Canon.Lemmas.InfinityCat.Straightening.ExtensionAlong

/-!
# Squares of monoidal functors that commute up to equivalence

A square of monoidal functors `f ≫ hB ≃ g ≫ hC` is equivalent to one that commutes strictly:
replace `C` by the triples of an object `c`, an object `e` of `E` and an invertible arrow from
`hC c` to `e`, which are trivially fibred over `C`.

## Main results

* `FurtherTheory.exists_strict_square`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed
open InfinityCat
open InfinityCat.invertibleArrows (ev ofCylinder comp_ev homOfVertex_app trivialFibrations_ev
  ofCylinder_ev_zero ofCylinder_ev_one)

namespace FurtherTheory

variable {A B C E : SSet.{u}} {p : A ⟶ NDelta.{u} 1} 
  {qC : C ⟶ NDelta.{u} 1} {qE : E ⟶ NDelta.{u} 1} {f : A ⟶ B} {g : A ⟶ C} {hB : B ⟶ E}
  {hC : C ⟶ E}

/-- The two evaluations of invertible arrows are naturally equivalent. -/
theorem areNaturallyEquivalent_ev {E : SSet.{u}} :
    AreNaturallyEquivalent (ev E 0) (ev E 1) := by
  refine ⟨(β_ _ _).hom ≫ uncurry (InfinityCat.invertibleArrows E).ι, ?_, ?_, fun k => ?_⟩
  · rw [← Category.id_comp (ev E 0), comp_ev, Category.id_comp]
    congr 1
  · rw [← Category.id_comp (ev E 1), comp_ev, Category.id_comp]
    congr 1
  · have hk := (vertex_mem_fullSubcomplex_iff _).1 k.2
    have e : homOfVertex ((InfinityCat.invertibleArrows E).ι.app _ k) =
        lift (SSet.const k) (𝟙 Δ[1]) ≫ (β_ _ _).hom ≫ uncurry (InfinityCat.invertibleArrows E).ι :=
      homOfVertex_app _ k
    change E.IsInvertibleEdge (SSet.yonedaEquiv
      (homOfVertex ((InfinityCat.invertibleArrows E).ι.app _ k))) at hk
    rw [e] at hk
    obtain ⟨I⟩ := hk
    exact ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩

/-- A square of monoidal functors that commutes up to natural equivalence is equivalent to one
that commutes strictly, with `C` replaced by an infinity-category trivially fibred over it. -/
theorem exists_strict_square (hqC : IsCoCartesianFibration qC) (hqE : IsCoCartesianFibration qE)
    (hg : IsMonoidalFunctor p qC g) (hhC : IsMonoidalFunctor qC qE hC)
    (h : AreNaturallyEquivalent (g ≫ hC) (f ≫ hB)) :
    ∃ (C' : SSet.{u}) (v : C' ⟶ C) (g' : A ⟶ C') (hC' : C' ⟶ E),
      (MorphismProperty.monomorphisms SSet.{u}).rlp v ∧ IsCoCartesianFibration (v ≫ qC) ∧
        IsMonoidalFunctor (v ≫ qC) qC v ∧ IsMonoidalFunctor p (v ≫ qC) g' ∧
        IsMonoidalFunctor (v ≫ qC) qE hC' ∧ g' ≫ v = g ∧ f ≫ hB = g' ≫ hC' ∧
        AreNaturallyEquivalent (v ≫ hC) hC' := by
  have := hqE.1
  have := quasicategory_nDelta_one.{u}
  have : Quasicategory E := quasicategory_of_innerFibration qE
  obtain ⟨H, h₀, h₁, hH⟩ := h
  let v : pullback hC (ev E 0) ⟶ C := pullback.fst _ _
  have hv : (MorphismProperty.monomorphisms SSet.{u}).rlp v :=
    MorphismProperty.pullback_fst (P := (MorphismProperty.monomorphisms SSet.{u}).rlp) hC (ev E 0)
      (trivialFibrations_ev 0)
  let g' : A ⟶ pullback hC (ev E 0) :=
    pullback.lift g (ofCylinder H hH) (by rw [ofCylinder_ev_zero, h₀])
  let hC' : pullback hC (ev E 0) ⟶ E := pullback.snd _ _ ≫ ev E 1
  have heq : AreNaturallyEquivalent (v ≫ hC) hC' := by
    rw [pullback.condition]
    exact areNaturallyEquivalent_ev.comp_left _
  have hover : AreNaturallyEquivalentOver qE (v ≫ hC) hC' := areNaturallyEquivalentOver_nDelta heq
  have hg'v : g' ≫ v = g := pullback.lift_fst _ _ _
  have hvq := isCoCartesianEdge_comp_iff_of_rlp hv qC
  refine ⟨_, v, g', hC', hv, 
    InfinityCat.Straightening.isCoCartesianFibration_comp_of_rlp hv hqC, ⟨rfl,
    fun e he => (hvq e).1 he⟩, ⟨by rw [reassoc_of% hg'v, hg.1], fun e he => (hvq _).2 ?_⟩,
    ⟨(CatTransfer.comp_eq_of_areNaturallyEquivalentOver hover).trans
      ((Category.assoc _ _ _).trans (congrArg (v ≫ ·) hhC.1)), fun e he =>
      (hover.isCoCartesianEdge_app_iff hqE e).1 (hhC.2 _ ((hvq e).1 he))⟩, hg'v, ?_, heq⟩
  · rw [← NatTrans.comp_app_apply, hg'v]
    exact hg.2 e he
  · rw [← h₁, ← ofCylinder_ev_one H hH]
    exact (pullback.lift_snd_assoc _ _ _ _).symm

end FurtherTheory
