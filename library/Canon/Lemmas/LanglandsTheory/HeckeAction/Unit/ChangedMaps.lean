import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.ChangedChain
import Canon.Lemmas.LanglandsTheory.UnitLocus.ActingCuts

/-!
# Maps of chains read over other operations

When every cut is read and the node where everything is punctured is read as itself, every map
between the chains read is that of exactly one map.  A chain all whose cuts agree with the last
one receives a map from the chain in which every node is read with all modifications made, over
the identity at the last cut.

## Main definitions and results

* `LanglandsTheory.changedGlobalMap_injective`, `LanglandsTheory.exists_changedGlobalMap_eq`
* `LanglandsTheory.NodeReading.allActed`: every node with all modifications made.
* `LanglandsTheory.exists_hom_allActed`: the map to a chain whose cuts agree.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory ClassicalLanglands InfinityCat
  LanglandsStatement LanglandsSpectral
open AlgebraicGeometry.SchemeTorsor

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory

/-- Over a morphism with the same labels, every node with all modifications made. -/
def NodeReading.allActed (ρ : ModuleOperation.{u + 1}) {s : HeckeActionOperad.{u + 1}}
    {t : FactorisationOperad.{u + 1}} {v : MarkedFin.{u + 1} Unit}
    (h : s ⟶ ⟨t, v, ρ.tgt.size⟩) : NodeReading ρ h where
  inputs _ := ModuleOperation.actingInputs ρ
  inputs_subset _ := subset_rfl
  mem_of_before _ a b hab _ := (ρ.hom.acting_of_before a b hab).1
  mem_punctured _ _ _ _ ha := absurd Iff.rfl ha

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {A B : GlobalChain.{u, u + 1} X (hopfGroup k H)}
  {sA sB : HeckeActionOperad.{u + 1}} {tA tB : FactorisationOperad.{u + 1}}
  {vA vB : MarkedFin.{u + 1} Unit}
  {hA : sA ⟶ ⟨tA, vA, A.operation.tgt.size⟩} {hB : sB ⟶ ⟨tB, vB, B.operation.tgt.size⟩}
  {rA : NodeReading A.operation hA} {rB : NodeReading B.operation hB}

omit [IsAlgClosed k] in
/-- Equal maps have equal maps of bundles. -/
theorem torsor_congr {A' B' : GlobalChain.{u, u + 1} X (hopfGroup k H)} {g g' : GlobalChain.Hom A' B'}
    (e : g = g') (n : GlobalNode B'.operation) :
    (g.torsor n).hom ≫ (A'.restrict (n := n.lift g'.operation) (n' := n.lift g.operation)
      (by rw [e])).hom = (g'.torsor n).hom := by
  subst e
  exact GlobalChain.comp_restrict_self _ _

/-- **A map is determined by the map it gives of the chains read**, when the node where
everything is punctured is read as itself. -/
theorem changedGlobalMap_injective
    (hW : rB.node (wholeNode (⟨sB, ⟨tB, vB, B.operation.tgt.size⟩, hB⟩ :
      ModuleOperation.{u + 1})) = wholeNode B.operation)
    {g g' : GlobalChain.Hom A B} (ho : g.operation = g'.operation)
    {f : (⟨sA, ⟨tA, vA, A.operation.tgt.size⟩, hA⟩ : ModuleOperation.{u + 1}) ⟶
      ⟨sB, ⟨tB, vB, B.operation.tgt.size⟩, hB⟩} {hl hl' hn hn'}
    (h : changedGlobalMap (rA := rA) (rB := rB) g f hl hn =
      changedGlobalMap (rA := rA) (rB := rB) g' f hl' hn') : g = g' := by
  refine globalHom_ext ho (congrArg GlobalChain.Hom.map h :) ?_
  let W : GlobalNode (⟨sB, ⟨tB, vB, B.operation.tgt.size⟩, hB⟩ : ModuleOperation.{u + 1}) :=
    wholeNode _
  have key : ∀ N, rB.node W = N → (g.torsor N).hom ≫
      (A.restrict (n := N.lift g'.operation) (n' := N.lift g.operation) (by rw [ho])).hom =
        (g'.torsor N).hom := by
    rintro _ rfl
    have e := torsor_congr h W
    have e' : ((g.torsor (rB.node W)).hom ≫ (A.restrict (hn W).le).hom) ≫
        (A.restrict (le_refl (rA.node (W.lift f)))).hom =
          (g'.torsor (rB.node W)).hom ≫ (A.restrict (hn' W).le).hom := e
    refine Eq.trans ?_ ((congrArg (· ≫ (A.restrict (hn' W).ge).hom) e').trans
      ((GlobalChain.comp_restrict _ _ _).trans (GlobalChain.comp_restrict_self _ _)))
    rw [GlobalChain.comp_restrict, GlobalChain.comp_restrict]
  exact key _ hW

omit [IsAlgClosed k] in
/-- The base of a map of the chains read. -/
theorem liftDomain_changedChain (φ : A.algebra ⟶ B.algebra)
    (f : (⟨sA, ⟨tA, vA, A.operation.tgt.size⟩, hA⟩ : ModuleOperation.{u + 1}) ⟶
      ⟨sB, ⟨tB, vB, B.operation.tgt.size⟩, hB⟩)
    (hp' : ∀ i, (changedGlobalChain B rB).points i =
      testHom φ ≫ (changedGlobalChain A rA).points (ModuleOperation.labelMap f i))
    (o : A.operation ⟶ B.operation)
    (hp : ∀ i, B.points i = testHom φ ≫ A.points (ModuleOperation.labelMap o i))
    (n : GlobalNode (⟨sB, ⟨tB, vB, B.operation.tgt.size⟩, hB⟩ : ModuleOperation.{u + 1}))
    (h : rA.node (n.lift f) ≤ (rB.node n).lift o) :
    HEq (GlobalChain.liftDomain o φ hp (rB.node n) ≫ GlobalNode.restrictDomain A.points h)
      (GlobalChain.liftDomain (A := changedGlobalChain A rA) (B := changedGlobalChain B rB) f φ hp'
        n) := by
  refine heq_of_eq (graphsComplement.hom_ext ?_)
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (GlobalChain.liftDomain o φ hp (rB.node n) ≫ ·)
    (GlobalNode.domainHom_ι A.points _ _ _ _)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ X ◁ testHom (𝟙 A.algebra))
    (GlobalNode.domainHom_ι A.points ((rB.node n).lift o) (rB.node n) φ _)).trans ?_
  refine Eq.trans ?_ (GlobalNode.domainHom_ι
    (ρ := ⟨sA, ⟨tA, vA, A.operation.tgt.size⟩, hA⟩)
    (ρ' := ⟨sB, ⟨tB, vB, B.operation.tgt.size⟩, hB⟩) A.points (n.lift f) n φ _).symm
  simp [testHom]
  rfl

/-- **Every map of the chains read is that of a map**, when moreover every cut is read. -/
theorem exists_changedGlobalMap_eq
    (hW : rB.node (wholeNode (⟨sB, ⟨tB, vB, B.operation.tgt.size⟩, hB⟩ :
      ModuleOperation.{u + 1})) = wholeNode B.operation)
    (hc : ∀ c : GlobalNode B.operation, c.punctured = ∅ →
      ∃ n : GlobalNode (⟨sB, ⟨tB, vB, B.operation.tgt.size⟩, hB⟩ : ModuleOperation.{u + 1}),
        rB.node n = c)
    (o : A.operation ⟶ B.operation)
    (G : GlobalChain.Hom (changedGlobalChain A rA) (changedGlobalChain B rB))
    (hl : ∀ j, ModuleOperation.labelMap G.operation j = ModuleOperation.labelMap o j)
    (hn : ∀ n, rA.node (n.lift G.operation) = (rB.node n).lift o) :
    ∃ (g : GlobalChain.Hom A B) (ho : g.operation = o),
      changedGlobalMap (rA := rA) (rB := rB) g G.operation (ho ▸ hl) (ho ▸ hn) = G := by
  have hp : ∀ i, B.points i = testHom G.map ≫ A.points (ModuleOperation.labelMap o i) := fun i =>
    (G.points_eq i).trans (congrArg (fun j => testHom G.map ≫ A.points j) (hl i))
  have hm : ∀ n, ∃ m : MapOver (GlobalChain.liftDomain o G.map hp (rB.node n))
      (B.torsor (rB.node n)) (A.torsor ((rB.node n).lift o)),
      m.hom = (show (B.torsor (rB.node n)).tot ⟶ (A.torsor (rA.node (n.lift G.operation))).tot from
        (G.torsor n).hom) ≫ (A.restrict (hn n).ge).hom := fun n => by
    let a : MapOver
        (GlobalChain.liftDomain o G.map hp (rB.node n) ≫ GlobalNode.restrictDomain A.points (hn n).le)
        (B.torsor (rB.node n)) (A.torsor (rA.node (n.lift G.operation))) :=
      { hom := show (B.torsor (rB.node n)).tot ⟶ (A.torsor (rA.node (n.lift G.operation))).tot from
          (G.torsor n).hom
        isPullback := GlobalChain.isPullback_of_eq (eq_of_heq (liftDomain_changedChain (A := A) (B := B) (rA := rA) (rB := rB) G.map
          G.operation G.points_eq o hp n (hn n).le)).symm (G.torsor n).isPullback
        act_hom := (G.torsor n).act_hom }
    have e : GlobalNode.restrictDomain A.points (hn n).le ≫
        GlobalNode.restrictDomain A.points (hn n).ge = 𝟙 (((rB.node n).lift o).domain A.points) :=
      graphsComplement.hom_ext (by
        simp [GlobalNode.restrictDomain, GlobalNode.domainHom_ι, testHom])
    have e' : (GlobalChain.liftDomain o G.map hp (rB.node n) ≫
          GlobalNode.restrictDomain A.points (hn n).le) ≫
        GlobalNode.restrictDomain A.points (hn n).ge = GlobalChain.liftDomain o G.map hp (rB.node n) := by
      rw [Category.assoc, e, Category.comp_id]
    exact ⟨a.compOver (A.restrict (hn n).ge) e', rfl⟩
  choose m hm using hm
  let W : GlobalNode (⟨sB, ⟨tB, vB, B.operation.tgt.size⟩, hB⟩ : ModuleOperation.{u + 1}) :=
    wholeNode _
  have compat : ∀ N (eN : rB.node W = N) n c (ec : rB.node n = c) (h : c ≤ N),
      (B.restrict h).hom ≫ (ec ▸ m n : MapOver (GlobalChain.liftDomain o G.map hp c)
        (B.torsor c) (A.torsor (c.lift o))).hom =
      (eN ▸ m W : MapOver (GlobalChain.liftDomain o G.map hp N)
        (B.torsor N) (A.torsor (N.lift o))).hom ≫
          (A.restrict (GlobalNode.lift_monotone o h)).hom := by
    rintro _ rfl n _ rfl h
    rw [hm, hm]
    let xn : (B.torsor (rB.node n)).tot ⟶ (A.torsor (rA.node (n.lift G.operation))).tot :=
      (G.torsor n).hom
    let xW : (B.torsor (rB.node W)).tot ⟶ (A.torsor (rA.node (W.lift G.operation))).tot :=
      (G.torsor W).hom
    have nat : (B.restrict h).hom ≫ xn = xW ≫ (A.restrict (rA.node_mono
        (GlobalNode.lift_monotone G.operation (le_wholeNode n)))).hom :=
      G.naturality (le_wholeNode n)
    show (B.restrict h).hom ≫ xn ≫ (A.restrict (hn n).ge).hom =
      (xW ≫ (A.restrict (hn W).ge).hom) ≫ _
    rw [← Category.assoc, nat, GlobalChain.comp_restrict, GlobalChain.comp_restrict]
  obtain ⟨g, ho, hgm, hgt⟩ := exists_torsor_of_cuts o G.map hp
    (hW ▸ m W : MapOver (GlobalChain.liftDomain o G.map hp (wholeNode B.operation))
      (B.torsor (wholeNode B.operation)) (A.torsor ((wholeNode B.operation).lift o)))
    fun c hc' => by
      obtain ⟨n, hn'⟩ := hc c hc'
      exact ⟨_, compat _ hW n c hn' (le_wholeNode c)⟩
  subst ho
  refine ⟨g, rfl, globalHom_ext rfl hgm ?_⟩
  have key : ∀ N (eN : rB.node W = N), (g.torsor N).hom ≫ (A.restrict le_rfl).hom =
      (eN ▸ m W : MapOver (GlobalChain.liftDomain g.operation G.map hp N)
        (B.torsor N) (A.torsor (N.lift g.operation))).hom →
      ((g.torsor (rB.node W)).hom ≫ (A.restrict (hn W).le).hom) ≫
        (A.restrict (le_refl (rA.node (W.lift G.operation)))).hom =
      (show (B.torsor (rB.node W)).tot ⟶ (A.torsor (rA.node (W.lift G.operation))).tot from
        (G.torsor W).hom) := by
    rintro _ rfl e
    rw [GlobalChain.comp_restrict_self, ← GlobalChain.comp_restrict_self (g.torsor _).hom le_rfl, e,
      hm, GlobalChain.comp_restrict, GlobalChain.comp_restrict_self]
  exact key _ hW hgt

omit [IsAlgClosed k] in
/-- A map of parts of the curve over its identity is the base of a map from the chain read with
all modifications made. -/
theorem heq_liftDomain_allActed {h : B.operation.src ⟶ B.operation.tgt}
    (o : (changedGlobalChain B (NodeReading.allActed B.operation h)).operation ⟶ B.operation)
    (hp : ∀ i, B.points i = testHom (𝟙 B.algebra) ≫
      (changedGlobalChain B (NodeReading.allActed B.operation h)).points
        (ModuleOperation.labelMap o i))
    (n : GlobalNode B.operation)
    (d : n.domain B.points ⟶
      ((NodeReading.allActed B.operation h).node (n.lift o)).domain B.points)
    (hd : d ≫ graphsComplementι _ = graphsComplementι _) :
    HEq d (GlobalChain.liftDomain (A := changedGlobalChain B (NodeReading.allActed B.operation h))
      o (𝟙 B.algebra) hp n) := by
  refine heq_of_eq (graphsComplement.hom_ext ?_)
  refine hd.trans (Eq.trans ?_ (GlobalNode.domainHom_ι
    (ρ := (changedGlobalChain B (NodeReading.allActed B.operation h)).operation)
    (ρ' := B.operation) B.points (n.lift o) n (𝟙 B.algebra) _).symm)
  simp [testHom]

/-- **A chain whose cuts agree with the last receives a map from the one with all modifications
made at every node**, over the identity at the last cut. -/
theorem exists_hom_allActed (B : GlobalChain.{u, u + 1} X (hopfGroup k H))
    {h : B.operation.src ⟶ B.operation.tgt} (e : h = B.operation.hom)
    (hagree : ∀ c : GlobalCut B.operation, UnitLocus.CutsAgree B (le_wholeNode c.1)
      (le_wholeNode (UnitLocus.endCut B.operation).1) (UnitLocus.endCut B.operation).2) :
    ∃ ψ : GlobalChain.Hom (changedGlobalChain B (NodeReading.allActed B.operation h)) B,
      ψ.operation = eqToHom (congrArg (ModuleOperation.mk B.operation.src B.operation.tgt) e) ∧
      ψ.map = 𝟙 B.algebra ∧
      ∀ (D : GlobalCut (changedGlobalChain B (NodeReading.allActed B.operation h)).operation)
        (_ : D.1.inputs = ModuleOperation.actingInputs B.operation)
        (hle : D.1 ≤ (UnitLocus.endCut B.operation).1.lift ψ.operation),
        HEq (GlobalChain.cutMap ψ (D := D) (c := UnitLocus.endCut B.operation) hle)
          (𝟙 (B.cutBundle (UnitLocus.endCut B.operation).1 (UnitLocus.endCut B.operation).2)) := by
  subst e
  let r := NodeReading.allActed B.operation B.operation.hom
  let A := changedGlobalChain B r
  let E := UnitLocus.endCut B.operation
  let o : A.operation ⟶ B.operation := 𝟙 _
  have hp : ∀ i, B.points i = testHom (𝟙 B.algebra) ≫ A.points (ModuleOperation.labelMap o i) :=
    fun i => by
      simp only [testHom]
      simp
      rfl
  have hE : ∀ c : GlobalCut B.operation, r.node (c.1.lift o) = E.1 := fun c =>
    GlobalNode.ext rfl (congrArg GlobalNode.punctured (c.1.lift_id) |>.trans c.2)
  let d₀ : (wholeNode B.operation).domain B.points ⟶
      (r.node ((wholeNode B.operation).lift o)).domain B.points :=
    GlobalNode.restrictDomain B.points (le_wholeNode (r.node ((wholeNode B.operation).lift o)))
  let top₀ : MapOver d₀ (B.torsor (wholeNode B.operation))
      (B.torsor (r.node ((wholeNode B.operation).lift o))) :=
    B.restrict (le_wholeNode (r.node ((wholeNode B.operation).lift o)))
  have hd₀ : d₀ ≫ graphsComplementι _ = graphsComplementι _ := by
    simp [d₀, GlobalNode.restrictDomain, GlobalNode.domainHom_ι, testHom]
  let top : MapOver (GlobalChain.liftDomain (A := A) (B := B) o (𝟙 B.algebra) hp
        (wholeNode B.operation))
      (B.torsor (wholeNode B.operation)) (changedTorsor B r ((wholeNode B.operation).lift o)) :=
    { hom := show (B.torsor (wholeNode B.operation)).tot ⟶
          (B.torsor (r.node ((wholeNode B.operation).lift o))).tot from top₀.hom
      isPullback := GlobalChain.isPullback_of_eq
        (eq_of_heq (heq_liftDomain_allActed o hp _ d₀ hd₀)) top₀.isPullback
      act_hom := top₀.act_hom }
  obtain ⟨ψ, ho, hm, ht⟩ := exists_torsor_of_cuts (A := A) (B := B) o (𝟙 _) hp top fun c hc => by
    obtain ⟨t, ht⟩ := hagree ⟨c, hc⟩
    let d : c.domain B.points ⟶ (r.node (c.lift o)).domain B.points :=
      UnitLocus.cutsHom B.points c E.2 ≫ GlobalNode.restrictDomain B.points (hE ⟨c, hc⟩).le
    let m₀ : MapOver d (B.torsor c) (B.torsor (r.node (c.lift o))) :=
      t.compOver (B.restrict (hE ⟨c, hc⟩).le) rfl
    have hd : d ≫ graphsComplementι _ = graphsComplementι _ := by
      simp [d, UnitLocus.cutsHom, GlobalNode.restrictDomain, GlobalNode.domainHom_ι, testHom]
    let m : MapOver (GlobalChain.liftDomain (A := A) (B := B) o (𝟙 B.algebra) hp c)
        (B.torsor c) (changedTorsor B r (c.lift o)) :=
      { hom := show (B.torsor c).tot ⟶ (B.torsor (r.node (c.lift o))).tot from m₀.hom
        isPullback := GlobalChain.isPullback_of_eq
          (eq_of_heq (heq_liftDomain_allActed o hp c d hd)) m₀.isPullback
        act_hom := m₀.act_hom }
    refine ⟨m, ?_⟩
    show (B.restrict (le_wholeNode c)).hom ≫ t.hom ≫ (B.restrict (hE ⟨c, hc⟩).le).hom =
      top₀.hom ≫ (B.restrict (r.node_mono (GlobalNode.lift_monotone o (le_wholeNode c)))).hom
    rw [← Category.assoc, ht, B.restrict_trans, B.restrict_trans]
  refine ⟨ψ, ho.trans (eqToHom_refl _ rfl).symm, hm, fun D hD hle => ?_⟩
  obtain rfl : D = E := Subtype.ext (GlobalNode.ext hD D.2)
  let W := wholeNode B.operation
  let a := (ψ.torsor E.1).compOver (A.restrict hle) rfl
  have hu : (B.restrict (le_wholeNode E.1)).hom ≫ a.hom =
      (B.restrict (le_wholeNode E.1)).hom := by
    have hW : W.lift o ≤ W.lift ψ.operation := by rw [ho]
    have hE' : E.1 ≤ W.lift o := (le_wholeNode E.1).trans (GlobalNode.lift_id W).ge
    show (B.restrict (le_wholeNode E.1)).hom ≫ (ψ.torsor E.1).hom ≫ (A.restrict hle).hom = _
    rw [← Category.assoc, ψ.naturality (le_wholeNode E.1), GlobalChain.comp_restrict,
      ← GlobalChain.comp_restrict (ψ.torsor W).hom hE' hW, ht]
    exact B.restrict_trans (r.node_mono hE') (le_wholeNode (r.node (W.lift o)))
  have ha : a.hom = 𝟙 _ := by
    have hb : GlobalChain.liftDomain (A := A) (B := B) ψ.operation ψ.map ψ.points_eq E.1 ≫
          GlobalNode.restrictDomain A.points hle ≍
        GlobalNode.restrictDomain B.points (le_refl E.1) := by
      refine heq_of_eq (graphsComplement.hom_ext ?_)
      refine (Category.assoc _ _ _).trans ?_
      refine (congrArg (GlobalChain.liftDomain (A := A) (B := B) ψ.operation ψ.map ψ.points_eq E.1
        ≫ ·) (GlobalNode.domainHom_ι A.points _ _ _ _)).trans ?_
      refine (Category.assoc _ _ _).symm.trans ?_
      refine (congrArg (· ≫ X ◁ testHom (𝟙 A.algebra)) (GlobalNode.domainHom_ι (ρ := A.operation)
        (ρ' := B.operation) A.points (E.1.lift ψ.operation) E.1 ψ.map _)).trans ?_
      refine Eq.trans ?_ (GlobalNode.domainHom_ι B.points E.1 E.1 (𝟙 B.algebra) _).symm
      rw [hm]
      simp [testHom]
      erw [CategoryTheory.Functor.map_id]
      simp
    let a' : MapOver (GlobalNode.restrictDomain B.points (le_refl E.1)) (B.torsor E.1)
        (B.torsor E.1) :=
      { hom := show (B.torsor E.1).tot ⟶ (B.torsor E.1).tot from a.hom
        isPullback := GlobalChain.isPullback_of_eq (eq_of_heq hb) a.isPullback
        act_hom := a.act_hom }
    exact (congrArg MapOver.hom (mapOver_eq_of_restrictDomain B.points (le_wholeNode E.1)
      (B.restrict (le_wholeNode E.1)) (m := a') (m' := B.restrict le_rfl)
      (hu.trans ((congrArg (_ ≫ ·) (B.restrict_refl E.1)).trans (Category.comp_id _)).symm))).trans
        (B.restrict_refl E.1)
  refine heq_of_eq (BunPoint.Hom.ext hm (((B.torsor E.1).isPullback_pullbackFst _).hom_ext ?_ ?_))
  · refine (GlobalChain.cutMap_pullbackFst ψ hle).trans ?_
    exact (congrArg (_ ≫ ·) ha).trans ((Category.comp_id _).trans (Category.id_comp _).symm)
  · refine (GlobalChain.cutMap ψ hle).torsor.isPullback.w.trans ?_
    change _ ≫ X ◁ testHom ψ.map = 𝟙 _ ≫ _
    rw [hm]
    simp [testHom]
    erw [CategoryTheory.Functor.map_id]
    simp
    rfl

end LanglandsTheory

end
