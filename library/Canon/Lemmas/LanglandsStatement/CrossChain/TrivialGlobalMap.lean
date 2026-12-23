import Canon.Lemmas.LanglandsStatement.CrossChain.Colours

/-!
# Maps of trivial bundles on the curve

A map of operations gives a morphism of the chains of trivial bundles on the curve.

## Main definitions

* `LanglandsStatement.CrossChainSanity.trivialGlobalMap`
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands

namespace LanglandsStatement.CrossChainSanity

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {R : CommAlgCat.{u} k}

/-- Restrictions of nodes commute with the maps of their parts of the curve. -/
theorem restrictDomain_comp_domainHom {R' : CommAlgCat.{u} k} {ρ ρ' : ModuleOperation.{w}}
    (x : Fin ρ.tgt.size → (testScheme R ⟶ X)) (x' : Fin ρ'.tgt.size → (testScheme R' ⟶ X))
    {n n' : GlobalNode ρ'} {m m' : GlobalNode ρ} (hn : n ≤ n') (hm : m ≤ m') (φ : R ⟶ R')
    (h : ∀ p ∈ m.puncturedPoints x, testHom φ ≫ p ∈ n.puncturedPoints x')
    (h' : ∀ p ∈ m'.puncturedPoints x, testHom φ ≫ p ∈ n'.puncturedPoints x') :
    GlobalNode.restrictDomain x' hn ≫ GlobalNode.domainHom x m n φ h =
      GlobalNode.domainHom x m' n' φ h' ≫ GlobalNode.restrictDomain x hm := by
  apply graphsComplement.hom_ext
  rw [Category.assoc, Category.assoc, restrictDomain_inclusion, GlobalNode.domainHom_ι,
    GlobalNode.domainHom_ι, ← Category.assoc, restrictDomain_inclusion]

variable [Flat G.hom] [LocallyOfFinitePresentation G.hom]

set_option maxHeartbeats 400000 in -- the domains of all nodes are unfolded
/-- A map of operations gives one of trivial bundles on the curve. -/
def trivialGlobalMap {ρ ρ' : ModuleOperation.{w}} (f : ρ ⟶ ρ')
    (x : Fin ρ.tgt.size → (testScheme R ⟶ X)) (x' : Fin ρ'.tgt.size → (testScheme R ⟶ X))
    (h : ∀ i, x' i = testHom (𝟙 R) ≫ x (ModuleOperation.labelMap f i)) :
    trivialGlobal (G := G) ρ x ⟶ trivialGlobal ρ' x' where
  operation := f
  map := 𝟙 R
  points_eq := h
  torsor n := ChainPoint.Sanity.trivialMap _
  naturality {n n'} hn := ChainPoint.Sanity.trivialMap_square (by
    have hm := GlobalNode.lift_monotone f hn
    unfold GlobalChain.liftDomain
    dsimp only [trivialGlobal]
    exact restrictDomain_comp_domainHom x x' hn hm (𝟙 R) _ _)

end LanglandsStatement.CrossChainSanity

end
