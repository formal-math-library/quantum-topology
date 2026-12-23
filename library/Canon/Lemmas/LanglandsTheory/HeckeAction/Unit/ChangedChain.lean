import Canon.LanglandsStatement.RootedGlobalChain

/-!
# A chain on the curve read over another operation with the same labels of the module

Let two operations with the module as output have the same labels of the module, and let each node of the second
be read as a node of the first with the same punctured labels, monotonically.  A chain with roots
over the first gives one over the second: the bundle and the root at a node are those at the node
it is read as.  Maps of chains whose maps of operations move the labels equally and whose lifts
commute with the readings go to maps.  Over an operation in which no colour acts this makes from
a chain over an operation that forgets the colours one in which they act with trivial
modifications, whatever colours the inputs have and keep.

## Main definitions and results

* `LanglandsTheory.NodeReading`: a reading, with `NodeReading.idle` and `NodeReading.self`.
* `LanglandsTheory.changedChain`, `LanglandsTheory.changedMap`: the chains and maps.
* `LanglandsTheory.changedMap_id`, `LanglandsTheory.changedMap_comp`: their functoriality.
* `LanglandsTheory.changedChain_eq_self`, `LanglandsTheory.changedMap_heq`: where nothing changes.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory ClassicalLanglands InfinityCat
  LanglandsStatement

namespace LanglandsTheory

/-- A reading of the nodes over a morphism into a tuple with the labels of the module of an
operation as nodes over the operation. -/
structure NodeReading (ρ : ModuleOperation.{w}) {s : HeckeActionOperad.{w}} {t : FactorisationOperad.{w}}
    {v : MarkedFin.{w} Unit} (h : s ⟶ ⟨t, v, ρ.tgt.size⟩) where
  /-- The colours of the node read. -/
  inputs : GlobalNode (⟨s, ⟨t, v, ρ.tgt.size⟩, h⟩ : ModuleOperation.{w}) →
    Set (Fin ρ.src.points.index.card)
  inputs_subset : ∀ n, inputs n ⊆ ModuleOperation.actingInputs ρ
  mem_of_before : ∀ n a b, ρ.hom.before a b → b ∈ inputs n → a ∈ inputs n
  mem_punctured : ∀ n n', n ≤ n' → ∀ a, ¬ (a ∈ inputs n ↔ a ∈ inputs n') →
    ∀ j, ModuleOperation.Reaches ρ a j → j ∈ n'.punctured

namespace NodeReading

variable {ρ : ModuleOperation.{w}} {s : HeckeActionOperad.{w}} {t : FactorisationOperad.{w}}
  {v : MarkedFin.{w} Unit} {h : s ⟶ ⟨t, v, ρ.tgt.size⟩} (r : NodeReading ρ h)

/-- The node read. -/
def node (n : GlobalNode (⟨s, ⟨t, v, ρ.tgt.size⟩, h⟩ : ModuleOperation.{w})) : GlobalNode ρ where
  inputs := r.inputs n
  punctured := n.punctured
  inputs_subset := r.inputs_subset n
  mem_of_before := r.mem_of_before n

/-- Reading preserves restriction. -/
theorem node_mono {n n' : GlobalNode (⟨s, ⟨t, v, ρ.tgt.size⟩, h⟩ : ModuleOperation.{w})} (hn : n ≤ n') :
    r.node n ≤ r.node n' :=
  ⟨hn.1, r.mem_punctured n n' hn⟩

/-- The cut read. -/
def cut (c : GlobalCut (⟨s, ⟨t, v, ρ.tgt.size⟩, h⟩ : ModuleOperation.{w})) : GlobalCut ρ :=
  ⟨r.node c.1, c.2⟩

/-- Where no colour acts every node is read as the one without colours. -/
def idle (_hρ : ModuleOperation.actingInputs ρ = ∅) (h : s ⟶ ⟨t, v, ρ.tgt.size⟩) :
    NodeReading ρ h where
  inputs _ := ∅
  inputs_subset _ := Set.empty_subset _
  mem_of_before _ _ _ _ ha := ha.elim
  mem_punctured _ _ _ _ ha := absurd Iff.rfl ha

/-- The nodes as they are. -/
def self (ρ : ModuleOperation.{w}) : NodeReading ρ ρ.hom where
  inputs n := n.inputs
  inputs_subset n := n.inputs_subset
  mem_of_before n := n.mem_of_before
  mem_punctured _ _ hn := hn.2

/-- Readings of nodes as nodes without colours are the nodes as they are where no colour acts. -/
theorem idle_eq_self (hρ : ModuleOperation.actingInputs ρ = ∅) :
    idle hρ ρ.hom = self ρ := by
  have : (fun _ => ∅ : GlobalNode ρ → Set (Fin ρ.src.points.index.card)) = fun n => n.inputs :=
    funext fun n => ((Set.subset_empty_iff.1 (hρ ▸ n.inputs_subset))).symm
  unfold idle self
  congr

/-- Lifts commute with the readings without colours. -/
theorem idle_lift {ρ' : ModuleOperation.{w}} {s' : HeckeActionOperad.{w}}
    {t' : FactorisationOperad.{w}} {v' : MarkedFin.{w} Unit} {h' : s' ⟶ ⟨t', v', ρ'.tgt.size⟩}
    (hρ : ModuleOperation.actingInputs ρ = ∅) (hρ' : ModuleOperation.actingInputs ρ' = ∅)
    (g : ρ ⟶ ρ')
    (f : (⟨s, ⟨t, v, ρ.tgt.size⟩, h⟩ : ModuleOperation.{w}) ⟶ ⟨s', ⟨t', v', ρ'.tgt.size⟩, h'⟩)
    (hl : ∀ j, ModuleOperation.labelMap f j = ModuleOperation.labelMap g j)
    (n : GlobalNode (⟨s', ⟨t', v', ρ'.tgt.size⟩, h'⟩ : ModuleOperation.{w})) :
    (idle hρ h).node (n.lift f) = ((idle hρ' h').node n).lift g :=
  GlobalNode.ext (Set.subset_empty_iff.1 (hρ ▸ ((idle hρ' h').node n |>.lift g).inputs_subset)).symm
    (Set.image_congr fun j _ => hl j)

end NodeReading

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G]

variable {s sA sB sC : HeckeActionOperad.{w}} {t tA tB tC : FactorisationOperad.{w}}
  {v vA vB vC : MarkedFin.{w} Unit}

/-- The nodes read have the same domains. -/
theorem restrictDomain_node (A : GlobalChain.{u, w} X G)
    {h : s ⟶ ⟨t, v, A.operation.tgt.size⟩} (r : NodeReading A.operation h)
    {n n' : GlobalNode (⟨s, ⟨t, v, A.operation.tgt.size⟩, h⟩ : ModuleOperation.{w})}
    (hn : n ≤ n') :
    HEq (GlobalNode.restrictDomain A.points (r.node_mono hn))
      (GlobalNode.restrictDomain (ρ := ⟨s, ⟨t, v, A.operation.tgt.size⟩, h⟩) A.points hn) := by
  refine heq_of_eq (graphsComplement.hom_ext ?_)
  exact (GlobalNode.domainHom_ι A.points (r.node n) (r.node n') _ _).trans
    (GlobalNode.domainHom_ι (ρ := ⟨s, ⟨t, v, A.operation.tgt.size⟩, h⟩) A.points n n' _ _).symm

/-- The bundle of a chain read over another morphism at a node. -/
def changedTorsor (A : GlobalChain.{u, w} X G) {h : s ⟶ ⟨t, v, A.operation.tgt.size⟩}
    (r : NodeReading A.operation h)
    (n : GlobalNode (⟨s, ⟨t, v, A.operation.tgt.size⟩, h⟩ : ModuleOperation.{w})) :
    SchemeTorsor G (n.domain (ρ := ⟨s, ⟨t, v, A.operation.tgt.size⟩, h⟩) A.points) :=
  A.torsor (r.node n)

/-- The restriction of a chain read over another morphism. -/
def changedRestrict (A : GlobalChain.{u, w} X G)
    {h : s ⟶ ⟨t, v, A.operation.tgt.size⟩} (r : NodeReading A.operation h)
    {n n' : GlobalNode (⟨s, ⟨t, v, A.operation.tgt.size⟩, h⟩ : ModuleOperation.{w})}
    (hn : n ≤ n') :
    SchemeTorsor.MapOver
      (GlobalNode.restrictDomain (ρ := ⟨s, ⟨t, v, A.operation.tgt.size⟩, h⟩) A.points hn)
      (changedTorsor A r n') (changedTorsor A r n) where
  hom := show (A.torsor (r.node n')).tot ⟶ (A.torsor (r.node n)).tot from
    (A.restrict (r.node_mono hn)).hom
  isPullback := GlobalChain.isPullback_of_eq (eq_of_heq (restrictDomain_node A r hn))
    (A.restrict (r.node_mono hn)).isPullback
  act_hom := (A.restrict (r.node_mono hn)).act_hom

/-- The chain read over another morphism with the same labels. -/
def changedGlobalChain (A : GlobalChain.{u, w} X G) {h : s ⟶ ⟨t, v, A.operation.tgt.size⟩}
    (r : NodeReading A.operation h) : GlobalChain.{u, w} X G where
  operation := ⟨s, ⟨t, v, A.operation.tgt.size⟩, h⟩
  algebra := A.algebra
  points := A.points
  torsor n := changedTorsor A r n
  restrict hn := changedRestrict A r hn
  restrict_refl n := by unfold changedRestrict changedTorsor; exact A.restrict_refl (r.node n)
  restrict_trans hn hn' := by
    unfold changedRestrict changedTorsor; exact A.restrict_trans (r.node_mono hn) (r.node_mono hn')

section Maps

variable {A B C : GlobalChain.{u, w} X G} {hA : sA ⟶ ⟨tA, vA, A.operation.tgt.size⟩}
  {hB : sB ⟶ ⟨tB, vB, B.operation.tgt.size⟩} {hC : sC ⟶ ⟨tC, vC, C.operation.tgt.size⟩}
  {rA : NodeReading A.operation hA} {rB : NodeReading B.operation hB}
  {rC : NodeReading C.operation hC}

variable (g : GlobalChain.Hom A B)
  (f : (⟨sA, ⟨tA, vA, A.operation.tgt.size⟩, hA⟩ : ModuleOperation.{w}) ⟶
    ⟨sB, ⟨tB, vB, B.operation.tgt.size⟩, hB⟩)
  (hl : ∀ j, ModuleOperation.labelMap f j = ModuleOperation.labelMap g.operation j)
  (hn : ∀ n, rA.node (n.lift f) = (rB.node n).lift g.operation)

include hl in
/-- The points of a map read over other operations. -/
theorem changedPoints_eq (i : Fin B.operation.tgt.size) :
    B.points i = testHom g.map ≫
      A.points (ModuleOperation.labelMap (ρ := ⟨sA, ⟨tA, vA, A.operation.tgt.size⟩, hA⟩)
        (ρ' := ⟨sB, ⟨tB, vB, B.operation.tgt.size⟩, hB⟩) f i) :=
  (g.points_eq i).trans (congrArg (fun j => testHom g.map ≫ A.points j) (hl i).symm)

include hl hn in
/-- The base of a map of bundles read over other operations. -/
theorem changedLiftDomain
    (n : GlobalNode (⟨sB, ⟨tB, vB, B.operation.tgt.size⟩, hB⟩ : ModuleOperation.{w})) :
    HEq (GlobalChain.liftDomain g.operation g.map g.points_eq (rB.node n) ≫
        GlobalNode.restrictDomain A.points (hn n).le)
      (GlobalChain.liftDomain (A := changedGlobalChain A rA) (B := changedGlobalChain B rB)
        f g.map (changedPoints_eq g f hl) n) := by
  refine heq_of_eq (graphsComplement.hom_ext ?_)
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (GlobalChain.liftDomain g.operation g.map g.points_eq (rB.node n) ≫ ·)
    (GlobalNode.domainHom_ι A.points _ _ _ _)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ X ◁ testHom (𝟙 A.algebra))
    (GlobalNode.domainHom_ι A.points ((rB.node n).lift g.operation) (rB.node n) g.map _)).trans ?_
  refine Eq.trans ?_ (GlobalNode.domainHom_ι
    (ρ := ⟨sA, ⟨tA, vA, A.operation.tgt.size⟩, hA⟩)
    (ρ' := ⟨sB, ⟨tB, vB, B.operation.tgt.size⟩, hB⟩) A.points (n.lift f) n g.map _).symm
  simp [testHom]
  rfl

/-- The map of bundles of a map read over other operations at a node. -/
def changedMapTorsor
    (n : GlobalNode (⟨sB, ⟨tB, vB, B.operation.tgt.size⟩, hB⟩ : ModuleOperation.{w})) :
    SchemeTorsor.MapOver
      (GlobalChain.liftDomain (A := changedGlobalChain A rA) (B := changedGlobalChain B rB)
        f g.map (changedPoints_eq g f hl) n)
      (changedTorsor B rB n) (changedTorsor A rA (n.lift f)) where
  hom := show (B.torsor (rB.node n)).tot ⟶ (A.torsor (rA.node (n.lift f))).tot from
    (g.torsor (rB.node n)).hom ≫ (A.restrict (hn n).le).hom
  isPullback := GlobalChain.isPullback_of_eq (eq_of_heq (changedLiftDomain g f hl hn n))
    ((g.torsor (rB.node n)).comp (A.restrict (hn n).le)).isPullback
  act_hom := ((g.torsor (rB.node n)).comp (A.restrict (hn n).le)).act_hom

include hn in
/-- Maps of bundles read over other operations commute with restriction. -/
theorem changedNaturality
    {n n' : GlobalNode (⟨sB, ⟨tB, vB, B.operation.tgt.size⟩, hB⟩ : ModuleOperation.{w})}
    (h : n ≤ n') :
    (B.restrict (rB.node_mono h)).hom ≫
        ((g.torsor (rB.node n)).hom ≫ (A.restrict (hn n).le).hom) =
      ((g.torsor (rB.node n')).hom ≫ (A.restrict (hn n').le).hom) ≫
        (A.restrict (rA.node_mono (GlobalNode.lift_monotone f h))).hom :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (A.restrict (hn n).le).hom)
    (g.naturality (rB.node_mono h))).trans ((GlobalChain.comp_restrict _ _ _).trans
      (GlobalChain.comp_restrict (g.torsor (rB.node n')).hom _ _).symm))

/-- A map of chains read over other operations. -/
def changedGlobalMap : GlobalChain.Hom (changedGlobalChain A rA) (changedGlobalChain B rB) where
  operation := f
  map := g.map
  points_eq := changedPoints_eq g f hl
  torsor n := changedMapTorsor g f hl hn n
  naturality {n n'} h := by
    unfold changedMapTorsor changedGlobalChain changedRestrict changedTorsor
    exact changedNaturality g f hn h

/-- Bundles at cuts are mapped as those at the cuts read. -/
theorem cutMap_changed
    {D : GlobalCut (⟨sA, ⟨tA, vA, A.operation.tgt.size⟩, hA⟩ : ModuleOperation.{w})}
    {c : GlobalCut (⟨sB, ⟨tB, vB, B.operation.tgt.size⟩, hB⟩ : ModuleOperation.{w})}
    (h : D.1 ≤ c.1.lift f) (h' : (rA.cut D).1 ≤ (rB.cut c).1.lift g.operation) :
    GlobalChain.cutMap g h' =
      (show A.cutBundle (rA.cut D).1 (rA.cut D).2 ⟶ B.cutBundle (rB.cut c).1 (rB.cut c).2 from
        GlobalChain.cutMap (changedGlobalMap g f hl hn) (D := D) (c := c) h) := by
  refine BunPoint.Hom.ext (show g.map = (changedGlobalMap g f hl hn).map from rfl)
    (((A.torsor (rA.cut D).1).isPullback_pullbackFst _).hom_ext ?_ ?_)
  · refine (GlobalChain.cutMap_pullbackFst g h').trans (Eq.symm ?_)
    have e := GlobalChain.cutMap_pullbackFst (changedGlobalMap g f hl hn) (D := D) (c := c) h
    unfold changedGlobalMap changedMapTorsor changedGlobalChain changedRestrict changedTorsor at e
    refine e.trans ?_
    exact congrArg (((B.torsor (rB.cut c).1).pullbackFst _) ≫ ·)
      (GlobalChain.comp_restrict (g.torsor (rB.node c.1)).hom (rA.node_mono h) (hn c.1).le)
  · exact (GlobalChain.cutMap g h').torsor.isPullback.w.trans
      (GlobalChain.cutMap (changedGlobalMap g f hl hn) (D := D) (c := c) h).torsor.isPullback.w.symm

/-- The old bundles of the map of bundles of a map read over other operations. -/
theorem changedMapTorsor_hom
    (n : GlobalNode (⟨sB, ⟨tB, vB, B.operation.tgt.size⟩, hB⟩ : ModuleOperation.{w})) :
    (show (B.torsor (rB.node n)).tot ⟶ (A.torsor (rA.node (n.lift f))).tot from
      (changedMapTorsor g f hl hn n).hom) =
      (g.torsor (rB.node n)).hom ≫ (A.restrict (hn n).le).hom :=
  rfl

/-- The identity of a chain read over another operation at a node. -/
theorem changedId_hom
    (n : GlobalNode (⟨sA, ⟨tA, vA, A.operation.tgt.size⟩, hA⟩ : ModuleOperation.{w}))
    (h : rA.node (n.lift (𝟙 (⟨sA, ⟨tA, vA, A.operation.tgt.size⟩, hA⟩ : ModuleOperation.{w}))) =
      (rA.node n).lift (GlobalChain.Hom.id A).operation) :
    ((GlobalChain.Hom.id A).torsor (rA.node n)).hom ≫ (A.restrict h.le).hom =
      (A.restrict (rA.node_mono
        (GlobalNode.lift_id (ρ := ⟨sA, ⟨tA, vA, A.operation.tgt.size⟩, hA⟩) n).le)).hom :=
  A.restrict_trans _ _

omit g f hl hn in
/-- The identity read over other operations is the identity. -/
theorem changedGlobalMap_id (hl) (hn) :
    changedGlobalMap (rA := rA) (rB := rA) (GlobalChain.Hom.id A) (𝟙 _) hl hn =
      GlobalChain.Hom.id (changedGlobalChain A rA) := by
  refine GlobalChain.Hom.ext' (show (𝟙 _ : (changedGlobalChain A rA).operation ⟶ _) = 𝟙 _ from rfl)
    (show (𝟙 A.algebra) = 𝟙 A.algebra from rfl) fun n => ?_
  refine (GlobalChain.comp_restrict_self (A := changedGlobalChain A rA) _ _).trans ?_
  unfold changedGlobalMap changedMapTorsor GlobalChain.Hom.id changedGlobalChain changedRestrict
    changedTorsor
  exact changedId_hom n (hn n)

omit f hl hn in
/-- The bundle maps of a composite read over other operations at a node. -/
theorem changedComp_hom (g' : GlobalChain.Hom B C)
    {m : GlobalNode B.operation} {mC : GlobalNode C.operation} {mA mA' : GlobalNode A.operation}
    (h' : m ≤ mC.lift g'.operation) (h : mA ≤ m.lift g.operation) (hA' : mA' ≤ mA)
    (h'' : mA' ≤ mC.lift (GlobalChain.Hom.comp g g').operation) :
    ((GlobalChain.Hom.comp g g').torsor mC).hom ≫ (A.restrict h'').hom =
      (((g'.torsor mC).hom ≫ (B.restrict h').hom) ≫
        ((g.torsor m).hom ≫ (A.restrict h).hom)) ≫ (A.restrict hA').hom := by
  change (((g'.torsor mC).hom ≫ (g.torsor (mC.lift g'.operation)).hom) ≫
    (A.restrict _).hom) ≫ (A.restrict h'').hom = _
  simp only [Category.assoc]
  refine congrArg ((g'.torsor mC).hom ≫ ·) ?_
  rw [← Category.assoc (B.restrict h').hom, g.naturality h', Category.assoc]
  refine congrArg ((g.torsor (mC.lift g'.operation)).hom ≫ ·) ?_
  simp only [A.restrict_trans]
  exact A.restrict_trans _ _

omit f hl hn in
/-- Composites read over other operations are composites. -/
theorem changedGlobalMap_comp (g' : GlobalChain.Hom B C)
    (f : (changedGlobalChain A rA).operation ⟶ (changedGlobalChain B rB).operation)
    (f' : (changedGlobalChain B rB).operation ⟶ (changedGlobalChain C rC).operation)
    (hl hl' hl'' hn hn' hn'') :
    changedGlobalMap (rA := rA) (rB := rC) (GlobalChain.Hom.comp g g') (f ≫ f') hl'' hn'' =
      GlobalChain.Hom.comp (changedGlobalMap (rA := rA) (rB := rB) g f hl hn)
        (changedGlobalMap (rA := rB) (rB := rC) g' f' hl' hn') := by
  refine GlobalChain.Hom.ext'
    (show (f ≫ f' : (changedGlobalChain A rA).operation ⟶ _) = f ≫ f' from rfl)
    (show g.map ≫ g'.map = g.map ≫ g'.map from rfl) fun n => ?_
  refine (GlobalChain.comp_restrict_self (A := changedGlobalChain A rA) _ _).trans ?_
  unfold changedGlobalMap changedMapTorsor GlobalChain.Hom.comp changedGlobalChain changedRestrict
    changedTorsor
  exact changedComp_hom g g' (hn' n).le (hn (n.lift f')).le
    (rA.node_mono (GlobalNode.lift_comp f f' n).le) (hn'' n).le

end Maps

variable {L : StackLine (bunStack X G)}

/-- **A chain with roots read over another morphism with the same labels.** -/
def changedChain (A : RootedGlobalChain.{u, w} L)
    {h : s ⟶ ⟨t, v, A.chain.operation.tgt.size⟩}
    (r : NodeReading A.chain.operation h) : RootedGlobalChain.{u, w} L where
  chain := changedGlobalChain A.chain r
  root c := A.root (r.cut c)
  invertible c := A.invertible (r.cut c)
  square c := A.square (r.cut c)
  square_surjective c := A.square_surjective (r.cut c)

variable {A B C : RootedGlobalChain.{u, w} L}
  {hA : sA ⟶ ⟨tA, vA, A.chain.operation.tgt.size⟩}
  {hB : sB ⟶ ⟨tB, vB, B.chain.operation.tgt.size⟩}
  {hC : sC ⟶ ⟨tC, vC, C.chain.operation.tgt.size⟩}
  {rA : NodeReading A.chain.operation hA} {rB : NodeReading B.chain.operation hB}
  {rC : NodeReading C.chain.operation hC}

/-- **A map of chains with roots read over other operations.** -/
def changedMap (g : A ⟶ B)
    (f : (changedChain A rA).chain.operation ⟶ (changedChain B rB).chain.operation)
    (hl : ∀ j, ModuleOperation.labelMap f j = ModuleOperation.labelMap g.chain.operation j)
    (hn : ∀ n, rA.node (n.lift f) = (rB.node n).lift g.chain.operation) :
    changedChain A rA ⟶ changedChain B rB where
  chain := changedGlobalMap g.chain f hl hn
  root {D c} h := g.root (D := rA.cut D) (c := rB.cut c)
    (Subtype.ext ((congrArg rA.node (congrArg Subtype.val h)).trans (hn c.1)))
  root_point h :=
    (g.root_point _).trans (cutMap_changed g.chain f hl hn (congrArg Subtype.val h).le _)

/-- The identifications of roots at equal cuts are those at the cuts read. -/
theorem castPoint_changed {D c : GlobalCut (changedChain A rA).chain.operation} (e : D = c)
    (e' : rA.cut D = rA.cut c) :
    (RootedGlobalChain.castPoint (A := changedChain A rA) e).root =
      (RootedGlobalChain.castPoint (A := A) e').root := by
  subst e
  rfl

/-- The identity is read as the identity. -/
theorem changedMap_id (f : (changedChain A rA).chain.operation ⟶ (changedChain A rA).chain.operation)
    (hf : f = 𝟙 _) (hl) (hn) :
    changedMap (rA := rA) (rB := rA) (𝟙 A) f hl hn = 𝟙 (changedChain A rA) := by
  subst hf
  refine RootedGlobalChain.Hom.ext' (changedGlobalMap_id hl hn) fun {D c} h h' => ?_
  exact (castPoint_changed (RootedGlobalChain.eq_of_eq_lift_id h')
    (congrArg rA.cut (RootedGlobalChain.eq_of_eq_lift_id h'))).symm

/-- Composites are read as composites. -/
theorem changedMap_comp (g : A ⟶ B) (g' : B ⟶ C)
    (f : (changedChain A rA).chain.operation ⟶ (changedChain B rB).chain.operation)
    (f' : (changedChain B rB).chain.operation ⟶ (changedChain C rC).chain.operation)
    (f'' : (changedChain A rA).chain.operation ⟶ (changedChain C rC).chain.operation)
    (hf : f'' = f ≫ f') (hl hl' hl'' hn hn' hn'') :
    changedMap (rA := rA) (rB := rC) (g ≫ g') f'' hl'' hn'' =
      changedMap g f hl hn ≫ changedMap (rA := rB) g' f' hl' hn' := by
  subst hf
  refine RootedGlobalChain.Hom.ext'
    (changedGlobalMap_comp g.chain g'.chain f f' hl hl' hl'' hn hn' hn'') fun {D c} h h' => ?_
  exact congrArg SquareRootPoint.Hom.root (RootedGlobalChain.Hom.comp_root g g'
    (D := rA.cut D) (c := rC.cut c)
    (Subtype.ext ((congrArg rA.node (congrArg Subtype.val h')).trans
      ((congrArg rA.node (c.1.lift_comp f f')).trans ((hn (c.1.lift f')).trans
        ((congrArg (GlobalNode.lift g.chain.operation) (hn' c.1)).trans
          ((rC.cut c).1.lift_comp g.chain.operation g'.chain.operation).symm)))))
    ((Subtype.ext ((congrArg rA.node ((congrArg Subtype.val h').trans
      (c.1.lift_comp f f'))).trans (hn (c.1.lift f')))) :
        rA.cut D = (rB.cut (c.lift f')).lift g.chain.operation)
    ((Subtype.ext (hn' c.1)) : rB.cut (c.lift f') = (rC.cut c).lift g'.chain.operation))

/-- **Where nothing changes a chain is read as itself.** -/
theorem changedChain_eq_self (r : NodeReading A.chain.operation A.chain.operation.hom)
    (hr : r = NodeReading.self _) : changedChain A r = A := by
  subst hr
  rfl

/-- **Where nothing changes a map is read as itself.** -/
theorem changedMap_heq {r : NodeReading A.chain.operation A.chain.operation.hom}
    {r' : NodeReading B.chain.operation B.chain.operation.hom}
    (hr : r = NodeReading.self _) (hr' : r' = NodeReading.self _) (g : A ⟶ B)
    (f : (changedChain A r).chain.operation ⟶ (changedChain B r').chain.operation)
    (hf : f = g.chain.operation) (hl hn) :
    HEq (changedMap (rA := r) (rB := r') g f hl hn) g := by
  subst hr hr' hf
  refine heq_of_eq (RootedGlobalChain.Hom.ext'
    (GlobalChain.Hom.ext' rfl rfl fun n => ?_) fun {D c} h h' => rfl)
  exact (GlobalChain.comp_restrict _ _ _).trans (GlobalChain.comp_restrict_self _ _)

end LanglandsTheory

end
