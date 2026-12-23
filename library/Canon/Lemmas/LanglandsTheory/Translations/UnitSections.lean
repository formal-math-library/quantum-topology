import Canon.Lemmas.LanglandsTheory.Translations.LoopMoves
import Canon.Lemmas.LanglandsTheory.Translations.LoopsHom
import Canon.Lemmas.LanglandsTheory.Translations.MoveDifference

/-!
# Morphisms of chains glued by loops and unit sections

Morphisms of chains glued by loops take unit sections to unit sections.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 2.1.

## Main results

* `LanglandsTheory.Translations.lift_comp_torsor_loopsChainHom`
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  ClassicalLanglands InfinityCat LanglandsStatement FactorisationOperation
open LanglandsTheory.ChainMoves

open scoped MonObj

namespace LanglandsTheory.Translations

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] [Flat G.hom]
  [LocallyOfFinitePresentation G.hom]
  {ρ ρ' : FactorisationOperation.{w}} {hρ : (colour ρ).isHecke = true}
  {hρ' : (colour ρ').isHecke = true} [Subsingleton (Label ρ)] [Subsingleton (Label ρ')]
  {R S : CommAlgCat.{u} k} {x : testScheme R ⟶ X} {y : testScheme S ⟶ X}
  {g : Set (Fin ρ.src.index.card) → Loop (G := G) hρ x}

/-- **Morphisms of chains glued by loops keep unit sections.** -/
theorem lift_comp_torsor_loopsChainHom (f : ρ ⟶ ρ') (φ : R ⟶ S) (hy : y = testHom φ ≫ x)
    (g' : Set (Fin ρ'.src.index.card) → Loop (G := G) hρ' y)
    (hg : ∀ n : ChainNode ρ',
      g' n.inputs = functionsTestHom X (offHom hρ hρ' φ hy) ≫ g (n.lift f).inputs)
    (n : ChainNode ρ') :
    lift (𝟙 _) (1 : _ ⟶ G) ≫ ((loopsChainHom f φ hy g g' hg).torsor n).hom =
      pushMap (loopsChainHom f φ hy g g' hg) n ≫ lift (𝟙 _) 1 := by
  dsimp only [loopsChainHom, loopsChain, pushMap, Disc]
  have h := lift_comp_loopsChainHom (G := G) f φ hy n
  refine Eq.trans h (congrArg (· ≫ lift (𝟙 _) (1 : _ ⟶ G)) ?_)
  exact ChainPoint.functionsTestHom_congr rfl

variable (g) in
/-- **Restriction between nodes with the same steps keeps unit sections.** -/
theorem unitSectionAt_restrict_loopsChain {n n' : ChainNode ρ} (h : n ≤ n')
    (e : n.inputs = n'.inputs) :
    (unitSectionAt n' : Disc (loopsChain hρ x g) n' ⟶ ((loopsChain hρ x g).torsor n').tot) ≫
        ((loopsChain hρ x g).restrict (n := n) (n' := n') h).hom =
      discMap (C := loopsChain hρ x g) (n := n) (N := n') h ≫ unitSectionAt n := by
  dsimp only [loopsChain, discMap, Disc]
  with_reducible exact lift_one_comp_loopMap (G := G) (g := g) h e

end LanglandsTheory.Translations

end
