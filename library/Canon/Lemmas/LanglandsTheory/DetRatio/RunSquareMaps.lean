import Canon.Lemmas.ClassicalLanglands.GraphsIdeal
import Canon.Lemmas.LanglandsTheory.DetRatio.BaseCutMap
import Canon.Lemmas.LanglandsTheory.DetRatio.SideMaps

/-!
# Maps of the disc squares of runs

A map of the discs around the labels of two runs gives a map of their disc squares, and maps of
the bundles of two nodes on the discs, compatible with a map of chains on the curve, give maps of
their sides, which send sections at the nodes to their inverse images.

## Main definitions

* `LanglandsTheory.runSquareHom`, `LanglandsTheory.runSideHom`

## Main results

* `LanglandsTheory.comap_graphsIdeal_le`, `LanglandsTheory.discSections_runGlobal`
-/

noncomputable section

universe u w

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite
open AlgebraicGeometry.SchemeTorsor ClassicalLanglands HopfAlgebra LanglandsStatement
open LanglandsSpectral

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- The inverse image of the ideal of the graphs along a map of discs lies in that of the graphs of
the target. -/
theorem comap_graphsIdeal_le [IsProper X.hom] {D D' : PuncturedDiscData X} (d : D ⟶ D') :
    (graphsIdeal D.tuple).comap (X ◁ testHom d.map).left ≤ graphsIdeal D'.tuple := by
  classical
  rw [show (X ◁ testHom d.map).left = testMap (X := X) (testHom d.map) from rfl,
    comap_graphsIdeal]
  choose σ hσ hσe using fun q : {q // q ∈ D'.points} => d.exists_eq q.1 q.2
  let τ : {q // q ∈ D'.points} → {p // p ∈ D.points} := fun q => ⟨σ q, hσ q⟩
  have hinj : Function.Injective τ := fun q q' e => Subtype.ext ((hσe q).symm.trans
    ((congrArg (fun p => testHom d.map ≫ p) (congrArg Subtype.val e)).trans (hσe q')))
  simp only [graphsIdeal]
  rw [← Finset.prod_sdiff (Finset.subset_univ (Finset.univ.image τ)),
    Finset.prod_image fun a _ b _ e => hinj e]
  intro U
  rw [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply]
  refine Ideal.mul_le_right.trans (le_of_eq ?_)
  refine congrArg (fun J : (pullback X.hom (testScheme D'.algebra).hom).IdealSheafData =>
    J.ideal U) (Finset.prod_congr rfl fun q _ => ?_)
  exact congrArg (fun r : testScheme D'.algebra ⟶ X =>
    (pullback.lift r.left (𝟙 (testScheme D'.algebra).left) (by simp) :
      (testScheme D'.algebra).left ⟶ pullback X.hom (testScheme D'.algebra).hom).ker) (hσe q)

/-- A square of maps of torsors commutes when it does after maps out of its two lower corners. -/
theorem square_ext {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
    {Z Z' Y Y' Y₀ Y₀' : Over (Spec (CommRingCat.of k))} {Q : SchemeTorsor G Z}
    {Q' : SchemeTorsor G Z'} {P : SchemeTorsor G Y} {P' : SchemeTorsor G Y'}
    {P₀ : SchemeTorsor G Y₀} {P₀' : SchemeTorsor G Y₀'} {π : Z' ⟶ Z} {j : Z ⟶ Y} {j' : Z' ⟶ Y'}
    {σ : Y' ⟶ Y} {b : Y ⟶ Y₀} {b' : Y' ⟶ Y₀'} (q : MapOver π Q' Q) (m : MapOver j Q P)
    (m' : MapOver j' Q' P') (p : MapOver σ P' P) (e : MapOver b P P₀) (e' : MapOver b' P' P₀')
    (hb : π ≫ j = j' ≫ σ) {h : P₀'.tot ⟶ P₀.tot} {r : Q.tot ⟶ P₀.tot} {r' : Q'.tot ⟶ P₀'.tot}
    (hm : m.hom ≫ e.hom = r) (hm' : m'.hom ≫ e'.hom = r') (hp : p.hom ≫ e.hom = e'.hom ≫ h)
    (hq : q.hom ≫ r = r' ≫ h) : q.hom ≫ m.hom = m'.hom ≫ p.hom := by
  refine e.isPullback.hom_ext ?_ ?_
  · rw [Category.assoc, hm, hq, Category.assoc, hp, ← hm', Category.assoc]
  · rw [Category.assoc, Category.assoc, m.isPullback.w, p.isPullback.w, ← Category.assoc q.hom,
      q.isPullback.w, ← Category.assoc m'.hom, m'.isPullback.w, Category.assoc, Category.assoc, hb]

/-- A map of sides given by maps that agree after maps out of the bundles on the curves. -/
def sideHomOfFst {H : Type u} [CommRing H] [HopfAlgebra k H]
    {C S S' : Over (Spec (CommRingCat.of k))} {σ : S' ⟶ S} {c : DiscSquare H (C ⊗ S)}
    {c' : DiscSquare H (C ⊗ S')} (φ : DiscSquare.Hom σ c c') (F : c.Side) (F' : c'.Side)
    (p : MapOver (C ◁ σ) F'.P F.P) (q : MapOver φ.π F'.Q F.Q)
    {Y₀ Y₀' : Over (Spec (CommRingCat.of k))}
    {P₀ : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y₀}
    {P₀' : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y₀'}
    {b : C ⊗ S ⟶ Y₀} {b' : C ⊗ S' ⟶ Y₀'} (e : MapOver b F.P P₀) (e' : MapOver b' F'.P P₀')
    {h : P₀'.tot ⟶ P₀.tot} {r : F.Q.tot ⟶ P₀.tot} {r' : F'.Q.tot ⟶ P₀'.tot}
    (hm : F.m.hom ≫ e.hom = r) (hm' : F'.m.hom ≫ e'.hom = r')
    (hp : p.hom ≫ e.hom = e'.hom ≫ h) (hq : q.hom ≫ r = r' ≫ h) :
    DiscSquare.Side.Hom φ F F' where
  p := p
  q := q
  comm := square_ext q F.m F'.m p e e' φ.comm hm hm' hp hq

/-- The map of sections on the discs over the whole bases is that on all sections. -/
theorem discSections_eq {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    {R R' : CommAlgCat.{u} k} {ν : R ⟶ R'} {c : DiscSquare H (X ⊗ testScheme R)}
    {c' : DiscSquare H (X ⊗ testScheme R')} {φ : DiscSquare.Hom (testHom ν) c c'} {F : c.Side}
    {F' : c'.Side} (g : DiscSquare.Side.Hom φ F F')
    (x : Γ(F.Q.associatedBundle (adjointComodule k H), (⊤ : c.D.left.Opens))) :
    discSections g x =
      comparisonHom g.q (adjointComodule k H)
        (le_top : (⊤ : c'.D.left.Opens) ≤ φ.π.left ⁻¹ᵁ (⊤ : c.D.left.Opens)) x :=
  rfl

/-- The comparison of all sections on discs is restriction of sections of discs. -/
theorem comparisonHom_toGlobal [IsProper X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
    [Algebra.FiniteType k H] {D D' : PuncturedDiscData X}
    {P : SchemeTorsor (hopfGroup k H) (testScheme (PuncturedDiscData.functionsFunctor.obj D))}
    {P' : SchemeTorsor (hopfGroup k H) (testScheme (PuncturedDiscData.functionsFunctor.obj D'))}
    {d : D ⟶ D'} (e : MapOver (functionsTestHom X d) P' P)
    (h : (⊤ : (testScheme (PuncturedDiscData.functionsFunctor.obj D')).left.Opens) ≤
      (functionsTestHom X d).left ⁻¹ᵁ
        (⊤ : (testScheme (PuncturedDiscData.functionsFunctor.obj D)).left.Opens))
    (s : DiscSections D P) :
    comparisonHom e (adjointComodule k H) h (toGlobal s) =
      toGlobal (DiscSections.pullback d e s) :=
  (pullback_eq_comparisonHom (f := d) e s).symm

section Runs

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H]
  {A A' : GlobalChain.{u, w} X (hopfGroup k H)} {B B' : ColourChain.{u, w} X (hopfGroup k H)}
  (f : CrossChain A B) (f' : CrossChain A' B') (g : A ⟶ A')
  {L : Set (FactorisationOperation.Label B.chain.operation)}
  {L' : Set (FactorisationOperation.Label B'.chain.operation)}
  (d : runDisc B.chain L ⟶ runDisc B'.chain L')
  {n n₀ : ChainNode B.chain.operation} {n' n₀' : ChainNode B'.chain.operation}

omit [Algebra.FiniteType k H] in
/-- The maps of the discs to the curves commute with a map of discs. -/
theorem functionsTestHom_runDiscι :
    functionsTestHom X d ≫ runDiscι B L = runDiscι B' L' ≫ X ◁ testHom d.map :=
  (PuncturedDiscData.toDisc_comp (isDiscInclusion_runInclusion B L)
    (isDiscInclusion_runInclusion B' L') d).trans (Category.assoc _ _ _).symm

variable (n₀ n₀') in
/-- **The map of the disc squares of a map of discs.** -/
def runSquareHom :
    DiscSquare.Hom (testHom d.map) (runDiscSquare f L n₀) (runDiscSquare f' L' n₀') where
  π := functionsTestHom X d
  comm := functionsTestHom_runDiscι d
  ideal_le := comap_graphsIdeal_le d

omit [Algebra.FiniteType k H] in
/-- The bundle on the disc goes to that of the chain by the restriction. -/
theorem discToCut_fst :
    (discToCut f n L).hom ≫ (baseCutFst f (n.around L) rfl).hom =
      (f.restriction (n.around L)).torsor.hom :=
  MapOver.lift_hom_fst _ _ _ _

variable (hν : f.map ≫ d.map = GlobalChain.Hom.map g ≫ f'.map) {hL : L.Nonempty}
  {hL' : L'.Nonempty} (h : ChainNode.AgreesOff n n₀ L) (h' : ChainNode.AgreesOff n' n₀' L')
  (hD : f.operation.lift (B.node (n.around L)) ≤
    (f'.operation.lift (B'.node (n'.around L'))).lift (GlobalChain.Hom.operation g))
  (q : MapOver (functionsTestHom X d) (B'.chain.torsor (n'.around L'))
    (B.chain.torsor (n.around L)))
  (hq : q.hom ≫ (f.restriction (n.around L)).torsor.hom =
    (f'.restriction (n'.around L')).torsor.hom ≫ (GlobalChain.Hom.torsor g _).hom ≫
      (A.restrict hD).hom)

omit [Algebra.FiniteType k H] in
/-- After the map of a side from the disc, as after that from the disc to the curve. -/
theorem runSide_m_comp {Z : Over (Spec (CommRingCat.of k))}
    (z : (baseCut f (n.around L) rfl).tot ⟶ Z) :
    (runSide f hL h).m.hom ≫ z = (discToCut f n L).hom ≫ z :=
  rfl

omit [Algebra.FiniteType k H] in
/-- The bundle on the disc of a side goes to that of the chain by the restriction. -/
theorem runSide_m_fst :
    (runSide f hL h).m.hom ≫ (baseCutFst f (n.around L) rfl).hom =
      (f.restriction (n.around L)).torsor.hom :=
  (runSide_m_comp f h _).trans (discToCut_fst f)

/-- **The map of two sides of a map of bundles on the discs.** -/
def runSideHom : DiscSquare.Side.Hom (runSquareHom f f' d n₀ n₀') (runSide f hL h)
    (runSide f' hL' h') :=
  sideHomOfFst (runSquareHom f f' d n₀ n₀') (runSide f hL h) (runSide f' hL' h')
    (baseCutMap f f' g d.map hν hD rfl rfl) q (baseCutFst f (n.around L) rfl)
    (baseCutFst f' (n'.around L') rfl) (runSide_m_fst f h) (runSide_m_fst f' h')
    (baseCutMap_fst f f' g d.map hν hD) hq

omit [Algebra.FiniteType k H] in
/-- The morphism of points of a side map is that of the bundles over the algebras of the discs. -/
theorem sideMap_runSideHom :
    sideMap (runSideHom f f' g d hν (hL := hL) (hL' := hL') h h' hD q hq) =
      baseCutHom f f' g d.map hν hD rfl rfl :=
  rfl

/-- **Sections at a node go to their inverse images.** -/
theorem discSections_runGlobal (t : B.chain.SectionsOn L n) :
    discSections (runSideHom f f' g d hν (hL := hL) (hL' := hL') h h' hD q hq)
        (runBaseSection f hL h t) =
      runBaseSection f' hL' h' (DiscSections.pullback d q t) :=
  (discSections_eq (runSideHom f f' g d hν (hL := hL) (hL' := hL') (n₀' := n₀') h h' hD q hq)
    (runGlobal f hL h t)).trans ((comparisonHom_toGlobal (d := d)
      ((runSideHom f f' g d hν (hL := hL) (hL' := hL') (n₀ := n₀) (n₀' := n₀') h h' hD q hq).q) _
      t).trans (congrArg (fun e => toGlobal (DiscSections.pullback d e t))
        (show (runSideHom f f' g d hν (hL := hL) (hL' := hL') (n₀ := n₀) (n₀' := n₀') h h' hD q
          hq).q = q from rfl)))

end Runs

end LanglandsTheory

end
