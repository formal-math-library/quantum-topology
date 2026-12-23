import Canon.Lemmas.LanglandsTheory.DetRatio.RunSubruns
import Canon.Lemmas.LanglandsTheory.DetRatio.SquareCompat

/-!
# Maps of the squares of runs that respect lattices

When a map of discs covers all points, the part of the curve off the graphs maps to that below,
and with it the bundles of the nodes of reference, compatibly with every map of sides; so maps of
two sides respect the lattices.

## Main definitions

* `LanglandsTheory.runComplementMap`, `LanglandsTheory.runOffMap`

## Main results

* `LanglandsTheory.isLatticeHom_runSideHom`
-/

noncomputable section

universe u w

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite
open AlgebraicGeometry.SchemeTorsor ClassicalLanglands HopfAlgebra LanglandsStatement
open LanglandsSpectral

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory

section Generic

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {C S S' : Over (Spec (CommRingCat.of k))} {σ : S' ⟶ S} {c : DiscSquare H (C ⊗ S)}
  {c' : DiscSquare H (C ⊗ S')} {φ : DiscSquare.Hom σ c c'} {F F₁ : c.Side} {F' F₁' : c'.Side}

/-- Maps of two sides respect lattices when a map of the bundles off the supports commutes with
both after maps out of the bundles on the curves. -/
theorem isLatticeHom_of_fst (g : DiscSquare.Side.Hom φ F F') (g₁ : DiscSquare.Side.Hom φ F₁ F₁')
    (V : FDComod.{u, u} k H) {σ₀ : c'.Y₀ ⟶ c.Y₀} (hσ₀ : σ₀ ≫ c.ι = c'.ι ≫ C ◁ σ)
    (p₀ : MapOver σ₀ c'.P₀ c.P₀) {Z Z' Z₁ Z₁' : Over (Spec (CommRingCat.of k))}
    {Q : SchemeTorsor (hopfGroup k H) Z} {Q' : SchemeTorsor (hopfGroup k H) Z'}
    {Q₁ : SchemeTorsor (hopfGroup k H) Z₁} {Q₁' : SchemeTorsor (hopfGroup k H) Z₁'}
    {b : C ⊗ S ⟶ Z} {b' : C ⊗ S' ⟶ Z'} {b₁ : C ⊗ S ⟶ Z₁} {b₁' : C ⊗ S' ⟶ Z₁'}
    (r : MapOver b F.P Q) (r' : MapOver b' F'.P Q') (r₁ : MapOver b₁ F₁.P Q₁)
    (r₁' : MapOver b₁' F₁'.P Q₁') (p : MapOver (C ◁ σ) F'.P F.P) (hgp : g.p = p)
    (q₁ : MapOver (C ◁ σ) F₁'.P F₁.P) (hgq : g₁.p = q₁)
    {h : Q'.tot ⟶ Q.tot} {a : c.P₀.tot ⟶ Q.tot} {a' : c'.P₀.tot ⟶ Q'.tot}
    {h₁ : Q₁'.tot ⟶ Q₁.tot} {a₁ : c.P₀.tot ⟶ Q₁.tot} {a₁' : c'.P₀.tot ⟶ Q₁'.tot}
    (he : F.e.hom ≫ r.hom = a) (he' : F'.e.hom ≫ r'.hom = a')
    (hp : p.hom ≫ r.hom = r'.hom ≫ h) (ha : p₀.hom ≫ a = a' ≫ h)
    (he₁ : F₁.e.hom ≫ r₁.hom = a₁) (he₁' : F₁'.e.hom ≫ r₁'.hom = a₁')
    (hp₁ : q₁.hom ≫ r₁.hom = r₁'.hom ≫ h₁) (ha₁ : p₀.hom ≫ a₁ = a₁' ≫ h₁)
    {M M' N N' : ℕ} (hL : F.IsLattice F₁ V M M') (hL' : F'.IsLattice F₁' V N N')
    (hle : (c.I ^ M).comap (C ◁ σ).left ≤ c'.I ^ N) : IsLatticeHom g g₁ V hL hL' :=
  isLatticeHom_of_complement g g₁ V hσ₀ p₀
    (hgp ▸ square_ext p₀ F.e F'.e p r r' hσ₀ he he' hp ha)
    (hgq ▸ square_ext p₀ F₁.e F₁'.e q₁ r₁ r₁' hσ₀ he₁ he₁' hp₁ ha₁) hle

end Generic

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H]
  {A A' : GlobalChain.{u, w} X (hopfGroup k H)} {B B' : ColourChain.{u, w} X (hopfGroup k H)}
  (f : CrossChain A B) (f' : CrossChain A' B') (g : A ⟶ A')
  {L : Set (FactorisationOperation.Label B.chain.operation)}
  {L' : Set (FactorisationOperation.Label B'.chain.operation)}
  (d : runDisc B.chain L ⟶ runDisc B'.chain L')
  (hcov : ∀ p ∈ (runDisc B.chain L).points, testHom d.map ≫ p ∈ (runDisc B'.chain L').points)
  {n n₁ n₀ : ChainNode B.chain.operation} {n' n₁' n₀' : ChainNode B'.chain.operation}

/-- The part of the curve off the graphs maps to that below. -/
def runComplementMap : runComplement B' L' ⟶ runComplement B L :=
  graphsComplementRelabel
      (fun p : {p // p ∈ (runDisc B.chain L).points} =>
        (⟨testHom d.map ≫ p.1, hcov p.1 p.2⟩ : {q // q ∈ (runDisc B'.chain L').points}))
      (runDisc B'.chain L').tuple ≫
    graphsComplementMap (testHom d.map) _ _ fun _ => rfl

omit [IsAlgClosed k] [Algebra.FiniteType k H] in
/-- It is the change of algebras on the curve. -/
theorem runComplementMap_ι :
    runComplementMap d hcov ≫ graphsComplementι (runDisc B.chain L).tuple =
      graphsComplementι (runDisc B'.chain L').tuple ≫ X ◁ testHom d.map := by
  rw [runComplementMap, Category.assoc, graphsComplementMap_ι]
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (graphsComplementRelabel_ι _ _))

variable (hν : f.map ≫ d.map = GlobalChain.Hom.map g ≫ f'.map)
  (hD₀ : f.operation.lift (B.node (n₀.offPoints L)) ≤
    (f'.operation.lift (B'.node (n₀'.offPoints L'))).lift (GlobalChain.Hom.operation g))

include hν in
omit [IsAlgClosed k] [Algebra.FiniteType k H] in
/-- It lies over the map of the chains on the curve. -/
theorem runComplementMap_toDomain :
    runComplementMap d hcov ≫ complementToDomain f n₀ L =
      (complementToDomain f' n₀' L' ≫
        GlobalChain.liftDomain (GlobalChain.Hom.operation g) (GlobalChain.Hom.map g)
          (GlobalChain.Hom.points_eq g) _) ≫ GlobalNode.restrictDomain A.points hD₀ := by
  refine graphsComplement.hom_ext ?_
  rw [Category.assoc, complementToDomain_ι, ← Category.assoc, runComplementMap_ι, Category.assoc,
    whiskerLeft_comm hν, Category.assoc, Category.assoc, GlobalNode.restrictDomain,
    GlobalNode.domainHom_ι, GlobalChain.liftDomain, ← Category.assoc (GlobalNode.domainHom _ _ _ _ _),
    GlobalNode.domainHom_ι, Category.assoc, LanglandsStatement.whiskerLeft_testHom_id,
    Category.comp_id]
  exact ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (complementToDomain_ι f' n₀' L')).trans (Category.assoc _ _ _))).symm

/-- **The map of the bundles off the graphs.** -/
def runOffMap : MapOver (runComplementMap d hcov) (offCurve f' n₀' L') (offCurve f n₀ L) :=
  (MapOver.ofPullback _ (complementToDomain f n₀ L)).lift
    (((MapOver.ofPullback _ (complementToDomain f' n₀' L')).comp (GlobalChain.Hom.torsor g _)).comp
      (A.restrict hD₀))
    (runComplementMap d hcov) (runComplementMap_toDomain f f' g d hcov hν hD₀)

omit [IsAlgClosed k] [Algebra.FiniteType k H] in
/-- It is the map of chains followed by restriction. -/
theorem runOffMap_fst :
    (runOffMap f f' g d hcov hν hD₀).hom ≫
        (MapOver.ofPullback _ (complementToDomain f n₀ L)).hom =
      ((MapOver.ofPullback _ (complementToDomain f' n₀' L')).hom ≫
        (GlobalChain.Hom.torsor g _).hom) ≫ (A.restrict hD₀).hom := by
  have e : (runOffMap f f' g d hcov hν hD₀).hom =
      ((MapOver.ofPullback _ (complementToDomain f n₀ L)).lift
        (((MapOver.ofPullback _ (complementToDomain f' n₀' L')).comp
          (GlobalChain.Hom.torsor g _)).comp (A.restrict hD₀))
        (runComplementMap d hcov) (runComplementMap_toDomain f f' g d hcov hν hD₀)).hom := by
    unfold runOffMap
    rfl
  exact (congrArg (fun z => z ≫ (MapOver.ofPullback _ (complementToDomain f n₀ L)).hom) e).trans
    (MapOver.lift_hom_fst _ _ _ _)

omit [IsAlgClosed k] [Algebra.FiniteType k H] in
/-- With restriction to a node it is the map of chains at that node. -/
theorem runOffMap_restrict {hL : L.Nonempty} {hL' : L'.Nonempty}
    (h : ChainNode.AgreesOff n n₀ L) (h' : ChainNode.AgreesOff n' n₀' L')
    (hD : f.operation.lift (B.node (n.around L)) ≤
      (f'.operation.lift (B'.node (n'.around L'))).lift (GlobalChain.Hom.operation g)) :
    (runOffMap f f' g d hcov hν hD₀).hom ≫
        (MapOver.ofPullback _ (complementToDomain f n₀ L)).hom ≫
          (A.restrict (f.operation.lift_mono (B.node_mono h.around_le)
            (B.node_support_nonempty hL))).hom =
      ((MapOver.ofPullback _ (complementToDomain f' n₀' L')).hom ≫
          (A'.restrict (f'.operation.lift_mono (B'.node_mono h'.around_le)
            (B'.node_support_nonempty hL'))).hom) ≫
        (GlobalChain.Hom.torsor g _).hom ≫ (A.restrict hD).hom := by
  rw [← Category.assoc, runOffMap_fst, Category.assoc, Category.assoc, Category.assoc,
    ← Category.assoc (A'.restrict _).hom, GlobalChain.Hom.naturality g, Category.assoc,
    A.restrict_trans, A.restrict_trans]

/-- **Maps of two sides of runs respect the lattices.** -/
theorem isLatticeHom_runSideHom {hL : L.Nonempty} {hL' : L'.Nonempty}
    (h : ChainNode.AgreesOff n n₀ L) (h' : ChainNode.AgreesOff n' n₀' L')
    (hD : f.operation.lift (B.node (n.around L)) ≤
      (f'.operation.lift (B'.node (n'.around L'))).lift (GlobalChain.Hom.operation g))
    (q : MapOver (functionsTestHom X d) (B'.chain.torsor (n'.around L'))
      (B.chain.torsor (n.around L)))
    (hq : q.hom ≫ (f.restriction (n.around L)).torsor.hom =
      (f'.restriction (n'.around L')).torsor.hom ≫ (GlobalChain.Hom.torsor g _).hom ≫
        (A.restrict hD).hom)
    (h₁ : ChainNode.AgreesOff n₁ n₀ L) (h₁' : ChainNode.AgreesOff n₁' n₀' L')
    (hD₁ : f.operation.lift (B.node (n₁.around L)) ≤
      (f'.operation.lift (B'.node (n₁'.around L'))).lift (GlobalChain.Hom.operation g))
    (q₁ : MapOver (functionsTestHom X d) (B'.chain.torsor (n₁'.around L'))
      (B.chain.torsor (n₁.around L)))
    (hq₁ : q₁.hom ≫ (f.restriction (n₁.around L)).torsor.hom =
      (f'.restriction (n₁'.around L')).torsor.hom ≫ (GlobalChain.Hom.torsor g _).hom ≫
        (A.restrict hD₁).hom)
    (hD₀ : f.operation.lift (B.node (n₀.offPoints L)) ≤
      (f'.operation.lift (B'.node (n₀'.offPoints L'))).lift (GlobalChain.Hom.operation g))
    (hcov : ∀ p ∈ (runDisc B.chain L).points,
      testHom d.map ≫ p ∈ (runDisc B'.chain L').points)
    {e M' N' : ℕ} (hl : (runSide f hL h).IsLattice (runSide f hL h₁) (adjointComodule k H) e M')
    (hl' : (runSide f' hL' h').IsLattice (runSide f' hL' h₁') (adjointComodule k H) e N') :
    IsLatticeHom (runSideHom f f' g d hν (hL := hL) (hL' := hL') h h' hD q hq)
      (runSideHom f f' g d hν (hL := hL) (hL' := hL') h₁ h₁' hD₁ q₁ hq₁) (adjointComodule k H)
      hl hl' :=
  isLatticeHom_of_fst (runSideHom f f' g d hν (hL := hL) (hL' := hL') h h' hD q hq)
    (runSideHom f f' g d hν (hL := hL) (hL' := hL') h₁ h₁' hD₁ q₁ hq₁) (adjointComodule k H)
    (runComplementMap_ι d hcov) (runOffMap f f' g d hcov hν hD₀)
    (baseCutFst f (n.around L) rfl) (baseCutFst f' (n'.around L') rfl)
    (baseCutFst f (n₁.around L) rfl) (baseCutFst f' (n₁'.around L') rfl)
    (baseCutMap f f' g d.map hν hD rfl rfl) rfl (baseCutMap f f' g d.map hν hD₁ rfl rfl) rfl
    (runSide_e_fst f h) (runSide_e_fst f' h') (baseCutMap_fst f f' g d.map hν hD)
    (comp_eq_of_heq (runOffMap_restrict f f' g d hcov hν hD₀ (hL := hL) (hL' := hL') h h' hD)
      rfl rfl rfl HEq.rfl HEq.rfl HEq.rfl)
    (runSide_e_fst f h₁) (runSide_e_fst f' h₁')
    (baseCutMap_fst f f' g d.map hν hD₁)
    (comp_eq_of_heq (runOffMap_restrict f f' g d hcov hν hD₀ (hL := hL) (hL' := hL') h₁ h₁' hD₁)
      rfl rfl rfl HEq.rfl HEq.rfl HEq.rfl) hl hl'
    (comap_pow_le (comap_graphsIdeal_le d) e)

end LanglandsTheory

end
