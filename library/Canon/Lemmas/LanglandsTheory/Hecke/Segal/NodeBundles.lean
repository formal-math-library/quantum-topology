import Canon.Lemmas.LanglandsTheory.Hecke.Segal.ChainOfCuts
import Canon.Lemmas.LanglandsTheory.Hecke.Segal.CutFits

/-!
# The bundles at the nodes of a composite operation

The bundles at the cuts of a composite give bundles at all its nodes.  The bundles of the outer
part and of the inner part at the module at every node map to those at their lifts, and those of an
inner part at a colour at every node around all its labels map to them on the disc.

## Main definitions

* `LanglandsTheory.Segal.cutBundlesOf`
* `LanglandsTheory.Segal.discMap`, `LanglandsTheory.Segal.pieceMap`

## Main results

* `LanglandsTheory.Segal.exists_outerNodeMap`, `LanglandsTheory.Segal.exists_innerNodeMap`
-/

noncomputable section

universe u w v

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open ClassicalLanglands LanglandsStatement LanglandsSpectral
open AlgebraicGeometry.SchemeTorsor

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory.Segal

section Nodes

/-- Lifting commutes with forgetting the punctures. -/
theorem lift_cutUnder {ρ σ : ModuleOperation.{w}} (o : ρ ⟶ σ) (n : GlobalNode σ) :
    (cutUnder n).lift o = cutUnder (n.lift o) :=
  GlobalNode.ext rfl (Set.image_empty _)

/-- The cut under a node around all labels. -/
def cutOf {σ : FactorisationOperation.{w}} (m : ChainNode σ) : ChainNode σ :=
  ⟨Set.univ, ∅, m.inputs, m.isHecke, Set.empty_subset _, m.inputs_subset, m.mem_of_precedes⟩

/-- It restricts to the node. -/
theorem cutOf_le {σ : FactorisationOperation.{w}} (m : ChainNode σ) : cutOf m ≤ m :=
  ⟨Set.subset_univ _, fun _ h => h.elim, fun _ h => absurd Iff.rfl h⟩

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] (B₁ : ColourChain.{u, w} X G)
  {ρ : ModuleOperation.{w}} (o : CrossMap ρ B₁.operation)

/-- Nodes with the same inputs lift to the same inputs. -/
theorem lift_node_inputs {m m' : ChainNode B₁.chain.operation} (e : m.inputs = m'.inputs) :
    (o.lift (B₁.node m)).inputs = (o.lift (B₁.node m')).inputs := by
  obtain ⟨τ, c, hc⟩ := B₁
  obtain ⟨op, R, x, hx, t, r, r₁, r₂⟩ := c
  dsimp only at hc
  subst hc
  exact congrArg (fun U => o.inputsOver U ∪ _) e

/-- Nodes with the same punctures lift to the same punctures. -/
theorem lift_node_punctured {m m' : ChainNode B₁.chain.operation}
    (e : m.punctured = m'.punctured) :
    (o.lift (B₁.node m)).punctured = (o.lift (B₁.node m')).punctured :=
  congrArg (o.labelMap '' ·)
    (Set.ext fun i => by rw [B₁.mem_node_punctured, B₁.mem_node_punctured, e])

/-- The lift of the cut under a node is the cut under its lift. -/
theorem lift_cutOf (m : ChainNode B₁.chain.operation) :
    o.lift (B₁.node (cutOf m)) = cutUnder (o.lift (B₁.node m)) :=
  GlobalNode.ext (lift_node_inputs B₁ o rfl)
    (show o.labelMap '' (B₁.node (cutOf m)).punctured = ∅ from Set.image_eq_empty.2
      (Set.eq_empty_of_forall_notMem fun _ hi => B₁.mem_node_punctured.1 hi))

end Nodes

section Domains

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {ρ σ : ModuleOperation.{w}} {R R' : CommAlgCat.{u} k}
  {x : Fin ρ.tgt.size → (testScheme R ⟶ X)} {y : Fin σ.tgt.size → (testScheme R' ⟶ X)}
  (o : ρ ⟶ σ) (φ : R ⟶ R') (hy : ∀ i, y i = testHom φ ≫ x (ModuleOperation.labelMap o i))
  (n : GlobalNode σ)

/-- The part of the curve of a node of a part goes to that of its lift. -/
def partDomain : n.domain y ⟶ (n.lift o).domain x :=
  GlobalNode.domainHom x (n.lift o) n φ fun p hp => by
    obtain ⟨_, ⟨i, hi, rfl⟩, rfl⟩ := (GlobalNode.mem_puncturedPoints _).1 hp
    exact (GlobalNode.mem_puncturedPoints _).2 ⟨i, hi, hy i⟩

/-- It lies over the product of the curve with the test schemes. -/
@[reassoc]
theorem partDomain_domainι :
    partDomain o φ hy n ≫ domainι x (n.lift o) = domainι y n ≫ X ◁ testHom φ := by
  rw [partDomain, GlobalNode.domainHom_ι]

/-- Along an isomorphism of algebras it is an isomorphism. -/
theorem isIso_partDomain [IsIso φ] : IsIso (partDomain o φ hy n) := by
  refine isIso_domainHom _ fun q hq => ?_
  obtain ⟨i, hi, rfl⟩ := (GlobalNode.mem_puncturedPoints _).1 hq
  exact ⟨_, (GlobalNode.mem_puncturedPoints _).2 ⟨_, ⟨i, hi, rfl⟩, rfl⟩, (hy i).symm⟩

end Domains

section Product

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  {ρ : ModuleOperation.{w}} {R : CommAlgCat.{u} k} {x : Fin ρ.tgt.size → (testScheme R ⟶ X)}
  {M : SchemeTorsor G ((wholeNode ρ).domain x)}
  (N : GlobalCut ρ → SchemeTorsor G (X ⊗ testScheme R))
  (t : ∀ c, MapOver (domainι x (wholeNode ρ)) M (N c))

/-- The cut under a node, as a cut. -/
abbrev cutAt {ρ : ModuleOperation.{w}} (n : GlobalNode ρ) : GlobalCut ρ :=
  ⟨cutUnder n, rfl⟩

/-- Bundles on the product of the curve with the test scheme as bundles at the cuts. -/
def cutBundlesOf : CutBundles X G ρ R x where
  top := M
  bundle c := (N c).pullback (domainι x c.1)
  toBundle c := (MapOver.ofPullback _ _).lift (t c) _
    (restrictDomain_domainι x (le_wholeNode c.1))

/-- The bundle at a cut is the restriction of that on the product. -/
def cutBundleMap (c : GlobalCut ρ) :
    MapOver (domainι x c.1) ((cutBundlesOf N t).bundle c) (N c) :=
  MapOver.ofPullback (N c) (domainι x c.1)

/-- Its restriction off all labels is the given one. -/
theorem toBundle_cutBundleMap (c : GlobalCut ρ) :
    ((cutBundlesOf N t).toBundle c).hom ≫ (cutBundleMap N t c).hom = (t c).hom :=
  MapOver.lift_hom_fst (MapOver.ofPullback (N c) (domainι x c.1)) (t c) _
    (restrictDomain_domainι x (le_wholeNode c.1))

/-- A map out of the bundle of a cut extends to the node over it compatibly. -/
theorem topMap_compOver (T : CutBundles X G ρ R x) (n : GlobalNode ρ)
    {W : Over (Spec (CommRingCat.of k))} {Q : SchemeTorsor G W}
    {β : (cutUnder n).domain x ⟶ W} {β' : n.domain x ⟶ W} {β'' : (wholeNode ρ).domain x ⟶ W}
    (w : GlobalNode.restrictDomain x (cutUnder_le n) ≫ β = β')
    (e : MapOver β (T.bundle ⟨cutUnder n, rfl⟩) Q) (u : MapOver β'' T.top Q)
    (he : (T.toBundle ⟨cutUnder n, rfl⟩).hom ≫ e.hom = u.hom) :
    (T.topMap n).hom ≫ ((T.fromNode n).compOver e w).hom = u.hom :=
  ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ e.hom) (T.topMap_fromNode n))).trans he

/-- The bundle at a node is the restriction of that on the product at its cut. -/
def cutBundlesOfMap (n : GlobalNode ρ) :
    MapOver (domainι x n) ((cutBundlesOf N t).nodeTorsor n) (N (cutAt n)) :=
  ((cutBundlesOf N t).fromNode n).compOver (cutBundleMap N t (cutAt n))
    (restrictDomain_domainι x (cutUnder_le n))

/-- Its map of bundles. -/
theorem cutBundlesOfMap_hom (n : GlobalNode ρ) :
    (cutBundlesOfMap N t n).hom =
      ((cutBundlesOf N t).fromNode n).hom ≫ (cutBundleMap N t (cutAt n)).hom :=
  rfl

/-- It is compatible with the restrictions off all labels. -/
theorem topMap_cutBundlesOfMap (n : GlobalNode ρ) :
    ((cutBundlesOf N t).topMap n).hom ≫ (cutBundlesOfMap N t n).hom = (t (cutAt n)).hom :=
  (congrArg (((cutBundlesOf N t).topMap n).hom ≫ ·) (cutBundlesOfMap_hom N t n)).trans
    (topMap_compOver (cutBundlesOf N t) n (restrictDomain_domainι x (cutUnder_le n))
      (cutBundleMap N t (cutAt n)) (t (cutAt n)) (toBundle_cutBundleMap N t (cutAt n)))

omit [IsSmoothProjectiveCurve X.hom] in
/-- A lift through a map of bundles composes to a given lift of the composite. -/
theorem lift_comp_eq {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
    {W Y Y' Z : Over (Spec (CommRingCat.of k))} {R : SchemeTorsor G W} {M : SchemeTorsor G Y}
    {Q : SchemeTorsor G Y'} {P : SchemeTorsor G Z} {f : Y' ⟶ Z} {g : W ⟶ Y'} {b : W ⟶ Y}
    {β : Y ⟶ Z} (e : MapOver f Q P) (T : MapOver g R Q) (top : MapOver b R M)
    (a : MapOver β M P) {u : R.tot ⟶ P.tot} (hT : T.hom ≫ e.hom = u)
    (ha : top.hom ≫ a.hom = u) (j : Y ⟶ Y') (hj : j ≫ f = β) (hg : b ≫ j = g) :
    top.hom ≫ (e.lift a j hj).hom = T.hom :=
  congrArg MapOver.hom (MapOver.hom_ext_of_comp e
    (m := top.compOver (e.lift a j hj) hg) (m' := T)
    (((Category.assoc _ _ _).trans ((congrArg (top.hom ≫ ·)
      (MapOver.lift_hom_fst e a j hj)).trans ha)).trans hT.symm))

end Product

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {ρ : ModuleOperation.{w}}
  {P Q E : GlobalChain.{u, w} X (hopfGroup k H)} {ι : Type v}
  {B₀ E₀ : ι → ColourChain.{u, w} X (hopfGroup k H)}
  {x : Fin ρ.tgt.size → (testScheme P.algebra ⟶ X)} {oP : ρ ⟶ P.operation}
  {oQ : ρ ⟶ Q.operation} {oc : ∀ b, CrossMap ρ (B₀ b).operation} {pE : P ⟶ E} {qE : Q ⟶ E}
  [IsIso (GlobalChain.Hom.map pE)] [IsIso (GlobalChain.Hom.map qE)]
  {pc : ∀ b, CrossChain P (E₀ b)} {qc : ∀ b, B₀ b ⟶ E₀ b}
  [∀ b, IsIso (ChainPoint.Hom.map (ColourChain.Hom.chain (qc b)))]
  (h : IsCompositeOperation oP oQ oc pE qE pc qc)
  (hx : ∀ i, P.points i = x (ModuleOperation.labelMap oP i))

variable {N : GlobalCut ρ → SchemeTorsor (hopfGroup k H) (X ⊗ testScheme P.algebra)}
  {t : ∀ c, MapOver (domainι x (wholeNode ρ)) (topBundle hx) (N c)}
  (hN : ∀ c : GlobalCut ρ, Fits h hx c.1 (N c) (t c))

/-- Maps of bundles to one on the whole curve that extend the restriction off all labels come from
maps to the bundle at a node that do so. -/
theorem exists_lift_cutBundlesOfMap {n : GlobalNode ρ} {Y : Over (Spec (CommRingCat.of k))}
    {M : SchemeTorsor (hopfGroup k H) Y} {b : (wholeNode ρ).domain x ⟶ Y}
    (top : MapOver b (topBundle hx) M) {j : Y ⟶ n.domain x} {β : Y ⟶ X ⊗ testScheme P.algebra}
    (hj : j ≫ domainι x n = β) (hb : b ≫ β = domainι x (wholeNode ρ))
    (a : MapOver β M (N (cutAt n))) (ha : top.hom ≫ a.hom = (t (cutAt n)).hom) :
    ∃ m : MapOver j M ((cutBundlesOf N t).nodeTorsor n),
      top.hom ≫ m.hom = ((cutBundlesOf N t).topMap n).hom := by
  exact ⟨(cutBundlesOfMap N t n).lift a j hj, lift_comp_eq
    (cutBundlesOfMap N t n) ((cutBundlesOf N t).topMap n) top a
    (topMap_cutBundlesOfMap N t n) ha j hj (graphsComplement.hom_ext
      (by rw [Category.assoc, hj, hb, restrictDomain_domainι]))⟩

include hx in
/-- The points of the outer part, with the unchanged algebra. -/
theorem outerPoints (i : Fin P.operation.tgt.size) :
    P.points i = testHom (𝟙 P.algebra) ≫ x (ModuleOperation.labelMap oP i) := by
  simp [testHom, hx]

omit [∀ b, IsIso (ChainPoint.Hom.map (ColourChain.Hom.chain (qc b)))]
  [IsIso (GlobalChain.Hom.map pE)] in
include h hx in
/-- The points of the inner part at the module come from those of the whole. -/
theorem innerPoints (i : Fin Q.operation.tgt.size) :
    Q.points i =
      testHom (innerAlgebraMap pE qE) ≫ x (ModuleOperation.labelMap oQ i) := by
  obtain ⟨j, -, rfl⟩ := h.middle_whole.ge (Set.mem_univ i)
  have e : ModuleOperation.labelMap oP (ModuleOperation.labelMap (GlobalChain.Hom.operation pE) j) =
      ModuleOperation.labelMap oQ (ModuleOperation.labelMap (GlobalChain.Hom.operation qE) j) :=
    congrArg (fun o => ModuleOperation.labelMap o j) h.square
  rw [← e, ← hx, innerAlgebraMap, PuncturedDiscData.testHom_comp, Category.assoc,
    ← GlobalChain.Hom.points_eq pE, GlobalChain.Hom.points_eq qE, testHom_inv_comp]

include hN in
/-- The bundle of the outer part at a node maps to that at its lift. -/
theorem exists_outerNodeMap (p : GlobalNode P.operation) :
    ∃ m : MapOver (partDomain oP (𝟙 _) (outerPoints hx) p) (P.torsor p)
        ((cutBundlesOf N t).nodeTorsor (p.lift oP)),
      (topOuter hx p).hom ≫ m.hom = ((cutBundlesOf N t).topMap (p.lift oP)).hom := by
  obtain ⟨a, ha⟩ := (hN (cutAt (p.lift oP))).outer (cutUnder p) rfl (lift_cutUnder oP p)
  refine exists_lift_cutBundlesOfMap hx (N := N) (t := t) (topOuter hx p)
    (β := domainι P.points p) ?_
    (topOuter_base hx p)
    ((P.restrict (cutUnder_le p)).compOver a (restrictDomain_domainι P.points _)) ?_
  · rw [partDomain_domainι, whiskerLeft_testHom_id, Category.comp_id]
  · exact (topOuter_restrict_assoc hx _ a.hom).trans ha

include hN in
/-- The bundle of the inner part at the module at a node maps to that at its lift. -/
theorem exists_innerNodeMap (d : GlobalNode Q.operation) :
    ∃ m : MapOver (partDomain oQ (innerAlgebraMap pE qE) (innerPoints h hx) d) (Q.torsor d)
        ((cutBundlesOf N t).nodeTorsor (d.lift oQ)),
      (topInner hx pE h.middle_whole d).hom ≫ m.hom =
        ((cutBundlesOf N t).topMap (d.lift oQ)).hom := by
  obtain ⟨a, ha⟩ := (hN (cutAt (d.lift oQ))).inner (cutUnder d) rfl (lift_cutUnder oQ d)
  refine exists_lift_cutBundlesOfMap hx (N := N) (t := t) (topInner hx pE h.middle_whole d)
    (β := innerι pE qE d)
    (partDomain_domainι _ _ _ _) (topInner_base hx pE h.middle_whole d)
    ((Q.restrict (cutUnder_le d)).compOver a
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (restrictDomain_domainι Q.points _)))) ?_
  exact (topInner_restrict_assoc hx pE h.middle_whole _ a.hom).trans ha

section Colour

variable [IsAlgClosed k] (b : ι) (m : ChainNode (B₀ b).chain.operation)

/-- The bundle of the outer part off the labels of a colour maps to that at a cut over it. -/
def pieceMap :
    MapOver (domainι P.points (outerNode (pc b) (puncNode (h.isHecke b))))
      (P.torsor (outerNode (pc b) (puncNode (h.isHecke b)))) (N (cutAt (colourLift oc b m))) :=
  ((hN (cutAt (colourLift oc b m))).colour b (cutOf m) rfl rfl
    (lift_cutOf (B₀ b) (oc b) m)).choose

/-- The bundle of an inner part at a colour maps to that at the cut under a node on the disc. -/
def discMap :
    MapOver (colourι (pc b) (qc b) (h.isHecke b) (h.label_bijective b) m)
      ((B₀ b).chain.torsor m) (N (cutAt (colourLift oc b m))) :=
  ((B₀ b).chain.restrict (cutOf_le m)).compOver
    ((hN (cutAt (colourLift oc b m))).colour b (cutOf m) rfl rfl
      (lift_cutOf (B₀ b) (oc b) m)).choose_spec.choose
    (colourι_natural (pc b) (qc b) (h.isHecke b) (h.label_bijective b) (cutOf_le m))

omit [IsAlgClosed k] in
/-- The map from the outer part extends the restriction off all labels. -/
theorem topOuter_pieceMap :
    (topOuter hx (outerNode (pc b) (puncNode (h.isHecke b)))).hom ≫ (pieceMap h hx hN b m).hom =
      (t (cutAt (colourLift oc b m))).hom :=
  ((hN (cutAt (colourLift oc b m))).colour b (cutOf m) rfl rfl
    (lift_cutOf (B₀ b) (oc b) m)).choose_spec.choose_spec.1

/-- The two maps agree on the punctured disc. -/
theorem restriction_pieceMap (hs : m.support = Set.univ) :
    ((pc b).restriction (puncNode (h.isHecke b))).torsor.hom ≫ (pieceMap h hx hN b m).hom =
      (overlapMap (qc b) (h.isHecke b) (h.label_bijective b) hs).hom ≫
        (discMap h hx hN b m).hom := by
  refine ((hN (cutAt (colourLift oc b m))).colour b (cutOf m) rfl rfl
    (lift_cutOf (B₀ b) (oc b) m)).choose_spec.choose_spec.2.1.trans ?_
  show (_ ≫ _) ≫ _ = (_ ≫ _) ≫ _ ≫ _
  simp only [Category.assoc]
  rw [← Category.assoc ((B₀ b).chain.restrict _).hom, (B₀ b).chain.restrict_trans]

end Colour

end LanglandsTheory.Segal

end
