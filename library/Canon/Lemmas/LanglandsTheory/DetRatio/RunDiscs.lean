import Canon.LanglandsStatement.DetRatio
import Canon.Lemmas.LanglandsSpectral.HK.DiscBandFunctions
import Canon.Lemmas.LanglandsSpectral.HK.DiscGraphs
import Canon.Lemmas.LanglandsSpectral.HK.Segal.NodeDomains
import Canon.Lemmas.LanglandsSpectral.HK.DiscModification

/-!
# The discs of a run in the curve

The discs around the labels of a run, the curve off the graphs and the bundles on both, for a map
from a chain on the curve to a chain on discs.  The range of the punctured disc has a direct proof,
so that the kernel compares composites of maps and does not unfold them.

## Main definitions

* `LanglandsTheory.baseCut`, `LanglandsTheory.runDiscι`, `LanglandsTheory.runPuncturedι`
* `LanglandsTheory.offCurve`, `LanglandsTheory.discToCut`, `LanglandsTheory.offToCut`,
  `LanglandsTheory.puncturedToOff`

## Main results

* `LanglandsTheory.opensRange_runPunctureHom`, `LanglandsTheory.puncturedToOff_offToCut`
-/

noncomputable section

universe u w

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open AlgebraicGeometry.SchemeTorsor ClassicalLanglands LanglandsStatement LanglandsSpectral

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory

/-- In a composite of open immersions a point lies in the range of the first exactly when its
image lies in that of the composite. -/
theorem mem_opensRange_iff_of_comp_eq {U V W : Scheme.{u}} (a : U ⟶ V) (b : V ⟶ W) (c : U ⟶ W)
    [IsOpenImmersion a] [IsOpenImmersion b] [IsOpenImmersion c] (e : a ≫ b = c) (z : V) :
    z ∈ a.opensRange ↔ b z ∈ c.opensRange := by
  subst e
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y, Scheme.Hom.comp_apply a b y⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, b.isOpenEmbedding.injective ((Scheme.Hom.comp_apply a b y).symm.trans hy)⟩

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

/-- With the points and the algebra unchanged, restriction of punctured discs is the inclusion of
their affine schemes in the disc. -/
theorem functionsTestHom_comp_toDisc {R : CommAlgCat.{u} k} {s p q : Finset (testScheme R ⟶ X)}
    {hp : p ⊆ s} {hq : q ⊆ s}
    (f : (⟨R, s, p, hp⟩ : PuncturedDiscData X) ⟶ ⟨R, s, q, hq⟩) (hf : f.map = 𝟙 R)
    {i : Spec (discRing (⟨R, s, p, hp⟩ : PuncturedDiscData X).tuple) ⟶
      pullback X.hom (testScheme R).hom}
    (hi : IsDiscInclusion (⟨R, s, p, hp⟩ : PuncturedDiscData X).tuple i) :
    functionsTestHom X f ≫ PuncturedDiscData.toDisc hi =
      PuncturedDiscData.toDisc (D := (⟨R, s, q, hq⟩ : PuncturedDiscData X)) hi := by
  refine Over.OverMorphism.ext ?_
  show Spec.map (PuncturedDiscData.functionsMap f) ≫ _ = _
  refine (IsAffineOpen.SpecMap_appLE_fromSpec (Spec.map (PuncturedDiscData.isSubtuple f).discMap)
    (hi.isAffineOpen_puncturedAt (I := {r // r ∈ s})
      (⟨R, s, p, hp⟩ : PuncturedDiscData X).puncturedLabels)
    (hi.isAffineOpen_puncturedAt (I := {r // r ∈ s})
      (⟨R, s, q, hq⟩ : PuncturedDiscData X).puncturedLabels)
    (PuncturedDiscData.puncturedAt_le f)).trans ?_
  rw [(PuncturedDiscData.isSubtuple f).discMap_id
    (by rw [hf]; exact PuncturedDiscData.testHom_id R), Spec.map_id]
  exact Category.comp_id _

variable {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  {A : GlobalChain.{u, w} X G} {B : ColourChain.{u, w} X G} (f : CrossChain A B)
  {n n' : ChainNode B.chain.operation} {L : Set (FactorisationOperation.Label B.chain.operation)}

/-- The disc around the points with labels in a set. -/
abbrev runDisc (B : ChainPoint.{u, w} X G) (L : Set (FactorisationOperation.Label B.operation)) :
    PuncturedDiscData X where
  algebra := B.algebra
  points := ChainNode.pointsAt B.points L
  punctured := ChainNode.pointsAt B.points ∅
  punctured_subset q hq := by
    obtain ⟨_, hi, -⟩ := (ChainNode.mem_pointsAt _).1 hq
    exact hi.elim

omit [IsAlgClosed k] in
/-- Nothing of that disc is punctured. -/
theorem runDisc_punctured (B : ChainPoint.{u, w} X G)
    (L : Set (FactorisationOperation.Label B.operation)) : (runDisc B L).punctured = ∅ :=
  Finset.eq_empty_of_forall_notMem fun q hq => by
    obtain ⟨_, hi, -⟩ := (ChainNode.mem_pointsAt _).1 hq
    exact hi

/-- The bundle on the curve over the algebra of the discs under a node without punctures. -/
abbrev baseCut (n : ChainNode B.chain.operation) (hn : n.punctured = ∅) :
    SchemeTorsor G (X ⊗ testScheme B.chain.algebra) :=
  (f.cutPoint n hn).torsor.pullback (X ◁ testHom f.map)

/-- It maps to the bundle of the chain. -/
def baseCutFst (n : ChainNode B.chain.operation) (hn : n.punctured = ∅) :
    MapOver (X ◁ testHom f.map ≫
        GlobalNode.wholeCurve A.points _ (f.lift_punctured_eq_empty hn))
      (baseCut f n hn) (A.torsor (f.operation.lift (B.node n))) :=
  (MapOver.ofPullback _ _).comp (MapOver.ofPullback _ _)

section Discs

variable (B) (L)

/-- An inclusion of the disc around the points. -/
def runInclusion : Spec (discRing (runDisc B.chain L).tuple) ⟶
    pullback X.hom (testScheme B.chain.algebra).hom :=
  (exists_isDiscInclusion_of_curve (X := X) (S := testScheme B.chain.algebra)
    (runDisc B.chain L).tuple).choose

/-- It is an inclusion of the disc. -/
theorem isDiscInclusion_runInclusion :
    IsDiscInclusion (runDisc B.chain L).tuple (runInclusion B L) :=
  (exists_isDiscInclusion_of_curve (X := X) (S := testScheme B.chain.algebra)
    (runDisc B.chain L).tuple).choose_spec

/-- The map of the disc to the curve over the algebra of the discs. -/
def runDiscι : testScheme (PuncturedDiscData.functionsFunctor.obj (runDisc B.chain L)) ⟶
    X ⊗ testScheme B.chain.algebra :=
  PuncturedDiscData.toDisc (isDiscInclusion_runInclusion B L) ≫
    discTupleOverι (runInclusion B L)

/-- **The disc around the points is a disc along the ideal of their graphs.** -/
theorem isDiscAlong_runDiscι :
    IsDiscAlong (runDiscι B L) (graphsIdeal (runDisc B.chain L).tuple) :=
  isDiscAlong_toDisc _ (runDisc_punctured B.chain L)

/-- The part of the curve off the graphs of the points. -/
abbrev runComplement : Over (Spec (CommRingCat.of k)) :=
  graphsComplement (runDisc B.chain L).tuple

omit [IsAlgClosed k] in
/-- It is the complement of the support of their ideal. -/
theorem opensRange_runComplement :
    (graphsComplementι (runDisc B.chain L).tuple).left.opensRange =
      (graphsIdeal (runDisc B.chain L).tuple).support.compl :=
  (Scheme.Opens.opensRange_ι _).trans (TopologicalSpace.Opens.ext rfl)

/-- The punctured disc lands off the graphs. -/
theorem range_toDisc_punctureAll_subset :
    Set.range (PuncturedDiscData.toDisc (D := punctureAll (runDisc B.chain L))
        (isDiscInclusion_runInclusion B L) ≫ discTupleOverι (runInclusion B L)).left ⊆
      Set.range (graphsComplementι (runDisc B.chain L).tuple).left := by
  rintro _ ⟨z, rfl⟩
  refine (Set.ext_iff.1 (Scheme.Opens.range_ι _) _).2 ?_
  have hz : (PuncturedDiscData.toDisc (D := punctureAll (runDisc B.chain L))
      (isDiscInclusion_runInclusion B L)).left z ∈
      runInclusion B L ⁻¹ᵁ graphsComplementOpens ((runDisc B.chain L).tuple ∘ fun p => p) := by
    rw [(isDiscInclusion_runInclusion B L).preimage_graphsComplementOpens]
    have h := (PuncturedDiscData.opensRange_toDisc (D := punctureAll (runDisc B.chain L))
      (isDiscInclusion_runInclusion B L)).le (x := _) ⟨z, rfl⟩
    refine Eq.mp (congrArg (fun S => _ ∈ puncturedAt (runDisc B.chain L).tuple S) ?_) h
    exact Set.ext fun r => ⟨fun _ => ⟨r, rfl⟩, fun _ => ⟨⟨r, r.2⟩, rfl⟩⟩
  exact hz

/-- The map of the punctured disc to the curve off the graphs. -/
def runPuncturedι :
    testScheme (PuncturedDiscData.functionsFunctor.obj (punctureAll (runDisc B.chain L))) ⟶
      runComplement B L :=
  Over.homMk (IsOpenImmersion.lift (graphsComplementι (runDisc B.chain L).tuple).left
      (PuncturedDiscData.toDisc (D := punctureAll (runDisc B.chain L))
        (isDiscInclusion_runInclusion B L) ≫ discTupleOverι (runInclusion B L)).left
      (range_toDisc_punctureAll_subset B L))
    ((IsOpenImmersion.lift_fac_assoc _ _ _ _).trans (Over.w _))

/-- It is the inclusion of the punctured disc. -/
theorem runPuncturedι_ι :
    runPuncturedι B L ≫ graphsComplementι (runDisc B.chain L).tuple =
      PuncturedDiscData.toDisc (D := punctureAll (runDisc B.chain L))
        (isDiscInclusion_runInclusion B L) ≫ discTupleOverι (runInclusion B L) :=
  Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)

/-- The restriction to the disc with the points punctured. -/
def runHom : runDisc B.chain L ⟶ punctureAll (runDisc B.chain L) where
  map := 𝟙 B.chain.algebra
  exists_eq q hq := ⟨q, hq,
    (congrArg (· ≫ q) (PuncturedDiscData.testHom_id B.chain.algebra)).trans (Category.id_comp _)⟩
  mem_punctured p hp := by
    obtain ⟨_, hi, -⟩ := (ChainNode.mem_pointsAt _).1 hp
    exact hi.elim

/-- The inclusion of the punctured disc in the disc. -/
abbrev runPunctureHom :
    testScheme (PuncturedDiscData.functionsFunctor.obj (punctureAll (runDisc B.chain L))) ⟶
      testScheme (PuncturedDiscData.functionsFunctor.obj (runDisc B.chain L)) :=
  functionsTestHom X (runHom B L)

/-- It is the inclusion of the punctured disc. -/
theorem runPunctureHom_toDisc :
    runPunctureHom B L ≫ PuncturedDiscData.toDisc (D := runDisc B.chain L)
        (isDiscInclusion_runInclusion B L) =
      PuncturedDiscData.toDisc (D := punctureAll (runDisc B.chain L))
        (isDiscInclusion_runInclusion B L) :=
  functionsTestHom_comp_toDisc (R := B.chain.algebra) (runHom B L) rfl
    (isDiscInclusion_runInclusion B L)

/-- The square of the discs and the curve commutes. -/
theorem runSquare :
    runPuncturedι B L ≫ graphsComplementι (runDisc B.chain L).tuple =
      runPunctureHom B L ≫ runDiscι B L := by
  rw [runPuncturedι_ι, runDiscι, ← Category.assoc, runPunctureHom_toDisc]

/-- The inclusion of the punctured disc is open. -/
instance isOpenImmersion_runPunctureHom : IsOpenImmersion (runPunctureHom B L).left := by
  have : IsOpenImmersion ((runPunctureHom B L).left ≫
      (PuncturedDiscData.toDisc (D := runDisc B.chain L)
        (isDiscInclusion_runInclusion B L)).left) := by
    rw [← Over.comp_left, runPunctureHom_toDisc]
    infer_instance
  exact IsOpenImmersion.of_comp _
    (PuncturedDiscData.toDisc (D := runDisc B.chain L) (isDiscInclusion_runInclusion B L)).left

/-- **Its range is the disc off the graphs.** -/
theorem opensRange_runPunctureHom :
    (runPunctureHom B L).left.opensRange =
      (runDiscι B L).left ⁻¹ᵁ (graphsIdeal (runDisc B.chain L).tuple).support.compl := by
  have h₁ : (runDiscι B L).left =
      (PuncturedDiscData.toDisc (isDiscInclusion_runInclusion B L)).left ≫ runInclusion B L := by
    rw [runDiscι, Over.comp_left]
    rfl
  apply TopologicalSpace.Opens.ext
  ext z
  refine (mem_opensRange_iff_of_comp_eq _
    (PuncturedDiscData.toDisc (D := runDisc B.chain L) (isDiscInclusion_runInclusion B L)).left
    (PuncturedDiscData.toDisc (D := punctureAll (runDisc B.chain L))
      (isDiscInclusion_runInclusion B L)).left
    (by rw [← Over.comp_left, runPunctureHom_toDisc]) z).trans ?_
  rw [h₁, PuncturedDiscData.opensRange_toDisc]
  show _ ↔ (PuncturedDiscData.toDisc (isDiscInclusion_runInclusion B L)).left z ∈
    runInclusion B L ⁻¹ᵁ graphsComplementOpens ((runDisc B.chain L).tuple ∘ fun p => p)
  rw [(isDiscInclusion_runInclusion B L).preimage_graphsComplementOpens]
  refine Iff.of_eq (congrArg (fun S => _ ∈ puncturedAt (runDisc B.chain L).tuple S) ?_)
  exact Set.ext fun r => ⟨fun _ => ⟨r, rfl⟩, fun _ => ⟨⟨r, r.2⟩, rfl⟩⟩

end Discs

omit [IsAlgClosed k] in
/-- The labels of the curve punctured under a node around the labels go to the points. -/
theorem testHom_comp_mem_pointsAt {p : testScheme A.algebra ⟶ X}
    (hp : p ∈ (f.operation.lift (B.node (n.offPoints L))).puncturedPoints A.points) :
    testHom f.map ≫ p ∈ ChainNode.pointsAt B.chain.points L := by
  obtain ⟨_, ⟨i, hi, rfl⟩, rfl⟩ := (GlobalNode.mem_puncturedPoints _).1 hp
  exact (ChainNode.mem_pointsAt _).2 ⟨_, B.mem_node_punctured.1 hi, f.points_eq i⟩

variable (n L)

/-- The part of the curve off the graphs maps to that of the chain. -/
def complementToDomain :
    runComplement B L ⟶ (f.operation.lift (B.node (n.offPoints L))).domain A.points :=
  graphsComplementRelabel
      (fun p : {p // p ∈ (f.operation.lift (B.node (n.offPoints L))).puncturedPoints A.points} =>
        (⟨testHom f.map ≫ p.1, testHom_comp_mem_pointsAt f p.2⟩ :
          {q // q ∈ (runDisc B.chain L).points}))
      (runDisc B.chain L).tuple ≫
    graphsComplementMap (testHom f.map) _ _ fun _ => rfl

omit [IsAlgClosed k] in
/-- It is the change of algebras on the curve. -/
theorem complementToDomain_ι :
    complementToDomain f n L ≫ graphsComplementι _ =
      graphsComplementι _ ≫ X ◁ testHom f.map := by
  rw [complementToDomain, Category.assoc, graphsComplementMap_ι]
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (graphsComplementRelabel_ι _ _))

/-- The common bundle off the graphs. -/
abbrev offCurve : SchemeTorsor G (runComplement B L) :=
  (A.torsor (f.operation.lift (B.node (n.offPoints L)))).pullback (complementToDomain f n L)

/-- The map of the disc to the curve under a node is the given one. -/
theorem runDiscι_comp (n : ChainNode B.chain.operation) :
    runDiscι B L ≫ X ◁ testHom f.map ≫ GlobalNode.wholeCurve A.points _
        (f.lift_punctured_eq_empty (n := n.around L) rfl) =
      (f.restriction (n.around L)).base := by
  obtain ⟨i, hi, e⟩ := exists_eq_toDisc_comp (f.restriction (n.around L)).isDiscToCurve
  obtain rfl := hi.unique (isDiscInclusion_runInclusion B L)
  refine graphsComplement.hom_ext ?_
  rw [Category.assoc, Category.assoc, GlobalNode.wholeCurve_ι, Category.comp_id, e]
  rfl

/-- The bundle on the disc maps to that on the curve. -/
def discToCut : MapOver (runDiscι B L) (B.chain.torsor (n.around L)) (baseCut f (n.around L) rfl) :=
  (baseCutFst f (n.around L) rfl).lift (f.restriction (n.around L)).torsor (runDiscι B L)
    (runDiscι_comp f L n)

variable {n}

omit [IsAlgClosed k] in
/-- The inclusion of the part off the graphs lifts restriction of nodes. -/
theorem complementι_comp (h : n.around L ≤ n'.offPoints L) (hL : L.Nonempty) :
    graphsComplementι (runDisc B.chain L).tuple ≫ X ◁ testHom f.map ≫
        GlobalNode.wholeCurve A.points _ (f.lift_punctured_eq_empty (n := n.around L) rfl) =
      complementToDomain f n' L ≫
        GlobalNode.restrictDomain A.points (f.operation.lift_mono (B.node_mono h)
          (B.node_support_nonempty hL)) := by
  refine graphsComplement.hom_ext ?_
  rw [GlobalNode.restrictDomain, Category.assoc, Category.assoc, Category.assoc,
    GlobalNode.wholeCurve_ι, Category.comp_id, GlobalNode.domainHom_ι, whiskerLeft_testHom_id,
    Category.comp_id, complementToDomain_ι]

/-- The common bundle off the graphs maps to those on the curve. -/
def offToCut (h : n.around L ≤ n'.offPoints L) (hL : L.Nonempty) :
    MapOver (graphsComplementι (runDisc B.chain L).tuple) (offCurve f n' L)
      (baseCut f (n.around L) rfl) :=
  (baseCutFst f (n.around L) rfl).lift
    ((MapOver.ofPullback _ (complementToDomain f n' L)).comp
      (A.restrict (f.operation.lift_mono (B.node_mono h) (B.node_support_nonempty hL))))
    (graphsComplementι (runDisc B.chain L).tuple) (complementι_comp f L h hL)

variable (n')

/-- The map of the punctured disc to the part off the graphs is the given one. -/
theorem runPuncturedι_comp :
    runPuncturedι B L ≫ complementToDomain f n' L = (f.restriction (n'.offPoints L)).base := by
  obtain ⟨i, hi, e⟩ := exists_eq_toDisc_comp (f.restriction (n'.offPoints L)).isDiscToCurve
  obtain rfl := hi.unique (isDiscInclusion_runInclusion B L)
  refine graphsComplement.hom_ext ?_
  rw [Category.assoc, complementToDomain_ι, ← Category.assoc, runPuncturedι_ι, e]

/-- The bundle on the punctured disc maps to the common bundle off the graphs. -/
def puncturedToOff :
    MapOver (runPuncturedι B L) (B.chain.torsor (n'.offPoints L)) (offCurve f n' L) :=
  (MapOver.ofPullback _ (complementToDomain f n' L)).lift (f.restriction (n'.offPoints L)).torsor
    (runPuncturedι B L) (runPuncturedι_comp f n' L)

variable {n'}

/-- **The maps of bundles around the square commute.** -/
theorem puncturedToOff_offToCut (h : n.around L ≤ n'.offPoints L) (hL : L.Nonempty) :
    (puncturedToOff f n' L).hom ≫ (offToCut f L h hL).hom =
      (B.chain.restrict h).hom ≫ (discToCut f n L).hom := by
  refine (baseCutFst f (n.around L) rfl).isPullback.hom_ext ?_ ?_
  · simp only [discToCut, offToCut, puncturedToOff, Category.assoc, MapOver.lift_hom_fst]
    rw [f.naturality h hL]
    show _ ≫ (MapOver.ofPullback _ _).hom ≫ _ = _
    rw [← Category.assoc, MapOver.lift_hom_fst]
  · have e₁ := (puncturedToOff f n' L).isPullback.w
    have e₂ := (offToCut f L h hL).isPullback.w
    have e₃ := (discToCut f n L).isPullback.w
    have e₄ := (B.chain.restrict h).isPullback.w
    rw [Category.assoc, Category.assoc, e₂, e₃, ← Category.assoc, e₁, ← Category.assoc, e₄,
      Category.assoc, Category.assoc]
    exact congrArg (_ ≫ ·) (runSquare B L)

end LanglandsTheory

end
