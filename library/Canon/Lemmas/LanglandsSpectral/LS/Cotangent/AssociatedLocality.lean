import Canon.Lemmas.HigherCat.HoPullbackLift
import Canon.Lemmas.InfinityCat.AugmentedSections
import Canon.Lemmas.InfinityCat.LocalFibrewise
import Canon.Lemmas.InfinityCat.Monadicity.GoodVertices
import Canon.Lemmas.InfinityCat.RelativeFibreMaps
import Canon.Lemmas.InfinityCat.UniversalMapRestriction

/-!
# Transport along the edges along which a left fibration is local

When a left fibration is local along the inclusion of the end of an edge, every functor of its
fibres associated to the edge is an equivalence.

## Main results

* `LanglandsSpectral.isEquivalence_of_isAssociatedFunctor`.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat InfinityCat.mapOver

namespace LanglandsSpectral

/-- **Transport along an edge along whose end the left fibration is local is an equivalence.** -/
theorem isEquivalence_of_isAssociatedFunctor {B : SSet.{u}} {W : Over B}
    (hW : leftFibrations W.hom) {b b' : B _⦋0⦌} (e : Edge b b')
    (h : IsLocalAlong (Over.homMk (SSet.const (stdSimplex.obj₀Equiv.symm 1)) rfl :
      Over.mk (SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 1) ≫
          SSet.yonedaEquiv.symm e.edge) ⟶ Over.mk (SSet.yonedaEquiv.symm e.edge)) W)
    {F : (fibre W.hom b : SSet.{u}) ⟶ fibre W.hom b'} (hF : IsAssociatedFunctor W.hom e F) :
    InfinityCat.IsEquivalence F := by
  have iso : ∀ c : B _⦋0⦌, IsIso (pullback.lift (fibre W.hom c).ι
      (stdSimplex.isTerminalObj₀.from _) (isPullback_fibre_point W.hom c).w :
        (fibre W.hom c : SSet.{u}) ⟶ pullback W.hom (SSet.const (X := Δ[0]) c)) := fun c => by
    refine (congrArg (fun f => IsIso f) ?_).mp
      (Iso.isIso_hom (isPullback_fibre_point W.hom c).isoPullback)
    exact pullback.hom_ext
      ((isPullback_fibre_point W.hom c).isoPullback_hom_fst.trans (pullback.lift_fst _ _ _).symm)
      (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have := kanComplex_fibre_of_leftFibration hW b
  have := kanComplex_fibre_of_leftFibration hW b'
  have := fun {A : SSet.{u}} (g : A ⟶ B) => hW.kanComplex_mapOver g
  have hK : ∀ c : B _⦋0⦌, KanComplex (fibre W.hom c : SSet.{u}) := fun c =>
    have := iso c
    have := kanComplex_fibre_of_leftFibration hW c
    HigherCat.kanComplex_of_isIso (pullback.lift (fibre W.hom c).ι
      (stdSimplex.isTerminalObj₀.from _) (isPullback_fibre_point W.hom c).w)
  have := hK b
  have := hK b'
  rw [SSet.isEquivalence_iff_isWeakEquivalence]
  obtain ⟨H, ⟨hH, -⟩, hH₀, hH₁⟩ := hF
  let p := SSet.yonedaEquiv.symm e.edge
  let G : (Δ[1] : SSet.{u}) ⊗ (fibre W.hom b : SSet.{u}) ⟶ W.left :=
    lift (snd _ _) (fst _ _) ≫ H
  have hG : G ≫ W.hom = fst _ _ ≫ p := by
    rw [Category.assoc, hH, ← Category.assoc, lift_snd]
  let φ := mapOver.curry p W.hom G hG
  have h₀ := (yonedaEquiv_symm_edge_app e).1
  have h₁ := (yonedaEquiv_symm_edge_app e).2
  have hev : ∀ {i : Fin 2} {c : B _⦋0⦌} (hc : p.app _ (stdSimplex.obj₀Equiv.symm i) = c),
      φ ≫ evalTo W.hom hc ≫ pullback.fst _ _ =
        lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ H := by
    intro i c hc
    rw [evalTo_fst]
    have e₁ : φ ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ (Δ[1] : SSet.{u}) ◁ φ := by
      ext : 1 <;> simp [SSet.comp_const]
    rw [← Category.assoc, e₁, Category.assoc, mapOver.whiskerLeft_curry_ev, ← Category.assoc]
    refine congrArg (· ≫ H) ?_
    ext : 1 <;> simp
  -- the value at the source is the identity
  have e₀ : φ ≫ evalTo W.hom h₀ = pullback.lift (fibre W.hom b).ι
      (stdSimplex.isTerminalObj₀.from _) (isPullback_fibre_point W.hom b).w := by
    refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc, hev, pullback.lift_fst, ← hH₀]
    rfl
  -- the value at the target is the functor
  have e₁ : φ ≫ evalTo W.hom h₁ = F ≫ pullback.lift (fibre W.hom b').ι
      (stdSimplex.isTerminalObj₀.from _) (isPullback_fibre_point W.hom b').w := by
    refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc, hev, Category.assoc, pullback.lift_fst, ← hH₁]
    rfl
  have hs : HigherCat.IsWeakEquivalence φ := by
    refine HigherCat.IsWeakEquivalence.of_comp_right
      (isWeakEquivalence_evalTo hW h₀ (InfinityCat.leftAnodyne_vertexZero 1)) ?_
    rw [e₀]
    have := iso b
    exact HigherCat.isWeakEquivalence_of_isIso _
  have ht : HigherCat.IsWeakEquivalence (evalTo W.hom (p := p) h₁) := by
    rw [isLocalAlong_iff_isEquivalence_precomp,
      SSet.isEquivalence_iff_isWeakEquivalence] at h
    have hpre : ∀ (q : Δ[0] ⟶ B) (hq : SSet.const (stdSimplex.obj₀Equiv.symm 1) ≫ p = q),
        HigherCat.IsWeakEquivalence (mapOver.precomp _ hq W.hom) := fun q hq => by
      subst hq
      exact h
    exact (hpre _ (const_comp_eq h₁)).comp (HigherCat.isWeakEquivalence_of_isIso _)
  have := iso b'
  refine HigherCat.IsWeakEquivalence.of_comp_right
    (HigherCat.isWeakEquivalence_of_isIso (pullback.lift (fibre W.hom b').ι
      (stdSimplex.isTerminalObj₀.from _) (isPullback_fibre_point W.hom b').w)) ?_
  rw [← e₁]
  exact hs.comp ht

end LanglandsSpectral

end
