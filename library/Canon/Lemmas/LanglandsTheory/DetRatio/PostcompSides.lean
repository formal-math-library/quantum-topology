import Canon.Lemmas.LanglandsTheory.DetRatio.RunLatticeHoms
import Canon.Lemmas.LanglandsTheory.DetRatio.RunReading
import Canon.Lemmas.LanglandsSpectral.HK.RunPush.PushAgreeing

/-!
# The sides of runs along morphisms of chains on discs

For a map to a chain on discs followed by a morphism of such chains the disc square of a run of
the chain maps to that of a run of the part under it, with maps of the sides of nodes that map
sections along the morphism and respect lattices.

## Main definitions

* `LanglandsTheory.postcompSquareHom`, `LanglandsTheory.postcompSideHom`

## Main results

* `LanglandsTheory.discSections_postcompSideHom`, `LanglandsTheory.isLatticeHom_postcompSideHom`
* `LanglandsTheory.carries_postcompSideHom`
-/

noncomputable section

universe u w

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite
open AlgebraicGeometry.SchemeTorsor ClassicalLanglands HopfAlgebra LanglandsStatement
open LanglandsStatement.FactorisationOperation LanglandsStatement.ChainPoint
open LanglandsSpectral

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {A : GlobalChain.{u, w} X (hopfGroup k H)}
  {B B' : ColourChain.{u, w} X (hopfGroup k H)} (f : CrossChain A B) (h : B ⟶ B')
  {L : Set (Label B.chain.operation)} {L' : Set (Label B'.chain.operation)}
  (hsub : labelMap (ChainPoint.Hom.operation (ColourChain.Hom.chain h)) '' L' ⊆ L)

omit [IsAlgClosed k] [Algebra.FiniteType k H] in
/-- The maps of algebras commute. -/
theorem postcomp_map :
    f.map ≫ (pushDiscHom (ColourChain.Hom.chain h) hsub).map =
      GlobalChain.Hom.map (𝟙 A) ≫ (f.postcomp h).map :=
  (Category.id_comp _).symm

omit [IsAlgClosed k] [Algebra.FiniteType k H] in
/-- A node restricting to a lifted node, on the curve. -/
theorem postcomp_le {m : ChainNode B.chain.operation} {m' : ChainNode B'.chain.operation}
    (hle : m ≤ m'.lift (ChainPoint.Hom.operation (ColourChain.Hom.chain h)))
    (hs : m'.support.Nonempty) :
    f.operation.lift (B.node m) ≤
      ((f.postcomp h).operation.lift (B'.node m')).lift (GlobalChain.Hom.operation (𝟙 A)) :=
  ((f.operation.lift_mono (B.node_mono hle) (B.node_support_nonempty (hs.image _))).trans
    ((f.operation.lift_postcomp (ColourChain.Hom.operation h) (B'.node m')).trans
      (congrArg f.operation.lift (ColourChain.node_lift h m').symm)).ge).trans
    (GlobalNode.lift_id _).ge

variable {n n₀ : ChainNode B.chain.operation} {n' n₀' : ChainNode B'.chain.operation}

omit [IsAlgClosed k] [Algebra.FiniteType k H] in
/-- Mapping along the morphism on the discs, on the bundles of the chain. -/
theorem pushTorsor_restriction (hL' : L'.Nonempty)
    (hle : n.around L ≤ (n'.around L').lift (ChainPoint.Hom.operation (ColourChain.Hom.chain h))) :
    (pushTorsor (ColourChain.Hom.chain h) hle).hom ≫ (f.restriction (n.around L)).torsor.hom =
      ((f.postcomp h).restriction (n'.around L')).torsor.hom ≫
        (GlobalChain.Hom.torsor (𝟙 A) _).hom ≫ (A.restrict (postcomp_le f h hle hL')).hom := by
  show ((ChainPoint.Hom.torsor (ColourChain.Hom.chain h) (n'.around L')).hom ≫
      (B.chain.restrict hle).hom) ≫ (f.restriction (n.around L)).torsor.hom =
    (((ChainPoint.Hom.torsor (ColourChain.Hom.chain h) (n'.around L')).hom ≫
      (f.restriction _).torsor.hom) ≫ (A.restrict _).hom) ≫
        (GlobalChain.Hom.torsor (𝟙 A) _).hom ≫ (A.restrict (postcomp_le f h hle hL')).hom
  rw [Category.assoc, f.naturality hle (hL'.image _), Category.assoc, Category.assoc]
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
  refine Eq.symm ((congrArg (_ ≫ ·) (A.restrict_trans _ _)).trans ?_)
  rw [A.restrict_trans]

variable (n₀ n₀') in
/-- **The map of the disc squares of the runs.** -/
def postcompSquareHom :
    DiscSquare.Hom (testHom (ChainPoint.Hom.map (ColourChain.Hom.chain h)))
      (runDiscSquare f L n₀) (runDiscSquare (f.postcomp h) L' n₀') :=
  runSquareHom f (f.postcomp h) (pushDiscHom (ColourChain.Hom.chain h) hsub) n₀ n₀'

/-- **The map of the sides of two nodes.** -/
def postcompSideHom {hL : L.Nonempty} {hL' : L'.Nonempty} (hn : ChainNode.AgreesOff n n₀ L)
    (hn' : ChainNode.AgreesOff n' n₀' L')
    (hle : n.around L ≤ (n'.around L').lift (ChainPoint.Hom.operation (ColourChain.Hom.chain h))) :
    DiscSquare.Side.Hom (postcompSquareHom f h hsub n₀ n₀') (runSide f hL hn)
      (runSide (f.postcomp h) hL' hn') :=
  runSideHom f (f.postcomp h) (𝟙 A) (pushDiscHom (ColourChain.Hom.chain h) hsub)
    (postcomp_map f h hsub) hn hn' (postcomp_le f h hle hL')
    (pushTorsor (ColourChain.Hom.chain h) hle) (pushTorsor_restriction f h hL' hle)

/-- **It maps sections along the morphism.** -/
theorem discSections_postcompSideHom {hL : L.Nonempty} {hL' : L'.Nonempty}
    (hn : ChainNode.AgreesOff n n₀ L) (hn' : ChainNode.AgreesOff n' n₀' L')
    (hle : n.around L ≤ (n'.around L').lift (ChainPoint.Hom.operation (ColourChain.Hom.chain h)))
    (t : B.chain.SectionsOn L n) :
    discSections (postcompSideHom f h hsub (hL := hL) (hL' := hL') hn hn' hle)
        (runBaseSection f hL hn t) =
      runBaseSection (f.postcomp h) hL' hn' (pushSections (ColourChain.Hom.chain h) hle t) :=
  discSections_runGlobal f (f.postcomp h) (𝟙 A) (pushDiscHom (ColourChain.Hom.chain h) hsub)
    (postcomp_map f h hsub) hn hn' (postcomp_le f h hle hL')
    (pushTorsor (ColourChain.Hom.chain h) hle) (pushTorsor_restriction f h hL' hle) t

variable {n₁ : ChainNode B.chain.operation} {n₁' : ChainNode B'.chain.operation}

/-- **It respects lattices** when the labels above are the images of those below. -/
theorem isLatticeHom_postcompSideHom {hL : L.Nonempty} {hL' : L'.Nonempty}
    (hLL : L = labelMap (ChainPoint.Hom.operation (ColourChain.Hom.chain h)) '' L')
    (hn : ChainNode.AgreesOff n n₀ L) (hn' : ChainNode.AgreesOff n' n₀' L')
    (hle : n.around L ≤ (n'.around L').lift (ChainPoint.Hom.operation (ColourChain.Hom.chain h)))
    (hn₁ : ChainNode.AgreesOff n₁ n₀ L) (hn₁' : ChainNode.AgreesOff n₁' n₀' L')
    (hle₁ : n₁.around L ≤
      (n₁'.around L').lift (ChainPoint.Hom.operation (ColourChain.Hom.chain h)))
    (hle₀ : n₀.around L ≤
      (n₀'.around L').lift (ChainPoint.Hom.operation (ColourChain.Hom.chain h))) {e M N : ℕ}
    (hl : (runSide f hL hn).IsLattice (runSide f hL hn₁) (adjointComodule k H) e M)
    (hl' : (runSide (f.postcomp h) hL' hn').IsLattice (runSide (f.postcomp h) hL' hn₁')
      (adjointComodule k H) e N) :
    IsLatticeHom (postcompSideHom f h hsub (hL := hL) (hL' := hL') hn hn' hle)
      (postcompSideHom f h hsub (hL := hL) (hL' := hL') hn₁ hn₁' hle₁) (adjointComodule k H)
      hl hl' :=
  isLatticeHom_runSideHom f (f.postcomp h) (𝟙 A) (pushDiscHom (ColourChain.Hom.chain h) hsub)
    (postcomp_map f h hsub) hn hn' (postcomp_le f h hle hL')
    (pushTorsor (ColourChain.Hom.chain h) hle) (pushTorsor_restriction f h hL' hle) hn₁ hn₁'
    (postcomp_le f h hle₁ hL') (pushTorsor (ColourChain.Hom.chain h) hle₁)
    (pushTorsor_restriction f h hL' hle₁)
    (postcomp_le f h (offPoints_le_lift (ColourChain.Hom.chain h) hLL hle₀) hL')
    (testHom_comp_mem_points (ColourChain.Hom.chain h) hLL) hl hl'

omit [Algebra.FiniteType k H] in
/-- **Values carried on the curve are carried by the maps of sides.** -/
theorem carries_postcompSideHom {hL : L.Nonempty} {hL' : L'.Nonempty}
    (hn : ChainNode.AgreesOff n n₀ L) (hn' : ChainNode.AgreesOff n' n₀' L')
    (hle : n.around L ≤ (n'.around L').lift (ChainPoint.Hom.operation (ColourChain.Hom.chain h)))
    (hn₁ : ChainNode.AgreesOff n₁ n₀ L) (hn₁' : ChainNode.AgreesOff n₁' n₀' L')
    (hle₁ : n₁.around L ≤
      (n₁'.around L').lift (ChainPoint.Hom.operation (ColourChain.Hom.chain h)))
    {S : StackLine (bunStack X (hopfGroup k H))}
    {a : f.LineRatio S (n.around L) (n₁.around L) rfl rfl}
    {a' : (f.postcomp h).LineRatio S (n'.around L') (n₁'.around L') rfl rfl}
    {b : S.module (baseCutPoint f (n.around L) rfl) →ₗ[B.chain.algebra]
      S.module (baseCutPoint f (n₁.around L) rfl)}
    {b' : S.module (baseCutPoint (f.postcomp h) (n'.around L') rfl) →ₗ[B'.chain.algebra]
      S.module (baseCutPoint (f.postcomp h) (n₁'.around L') rfl)}
    (hb : S.Carries (toBaseCut f (n.around L) rfl) (toBaseCut f (n₁.around L) rfl) a b)
    (hb' : S.Carries (toBaseCut (f.postcomp h) (n'.around L') rfl)
      (toBaseCut (f.postcomp h) (n₁'.around L') rfl) a' b')
    (ha : S.Carries (f.postcompCutMap h hle hL' rfl rfl) (f.postcompCutMap h hle₁ hL' rfl rfl)
      a a') :
    S.Carries (sideMap (postcompSideHom f h hsub (hL := hL) (hL' := hL') hn hn' hle))
      (sideMap (postcompSideHom f h hsub (hL := hL) (hL' := hL') hn₁ hn₁' hle₁)) b b' :=
  carries_baseCutHom f (f.postcomp h) (𝟙 A) (pushDiscHom (ColourChain.Hom.chain h) hsub).map
    (postcomp_map f h hsub) (postcomp_le f h hle hL') (postcomp_le f h hle₁ hL') hb hb' ha

end LanglandsTheory

end
