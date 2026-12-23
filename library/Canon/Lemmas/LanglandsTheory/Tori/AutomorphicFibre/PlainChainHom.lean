import Canon.LanglandsStatement.RootedGlobalChain
import Canon.LanglandsStatement.HeckeActionOperad.ModuleObject

/-!
# Chains with roots over the module without labels

An operation between tuples with the module without labels alone has one cut and no other node, so
a chain with roots over it is a bundle with a root, and a morphism of two of them is a morphism of
their bundles with roots.

## Main results

* `LanglandsTheory.PlainChain.hom_ext`: a morphism is determined by its map of bundles with roots.
* `LanglandsTheory.PlainChain.exists_hom`: every map of bundles with roots is one of a morphism.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry MonoidalCategory ClassicalLanglands LanglandsStatement
open LanglandsStatement.HeckeActionOperad (moduleObject)

namespace LanglandsTheory.PlainChain

/-- An operation between tuples with the module without labels alone. -/
def IsPlain (ρ : ModuleOperation.{w}) : Prop :=
  ρ.src = moduleObject 0 ∧ ρ.tgt = moduleObject 0

variable {ρ ρ' : ModuleOperation.{w}}

/-- Such an operation has one node. -/
theorem node_eq (h : IsPlain ρ) (n n' : GlobalNode ρ) : n = n' := by
  obtain ⟨s, t, f⟩ := ρ
  obtain ⟨hs, ht⟩ := h
  subst hs ht
  exact GlobalNode.ext (Set.ext fun a => Fin.elim0 a) (Set.ext fun i => Fin.elim0 i)

/-- Such an operation has one cut. -/
theorem cut_eq (h : IsPlain ρ) (c c' : GlobalCut ρ) : c = c' :=
  Subtype.ext (node_eq h c.1 c'.1)

/-- Between two of them there is one morphism of operations. -/
theorem existsUnique_operation (h : IsPlain ρ) (h' : IsPlain ρ') :
    ∃ o : ρ ⟶ ρ', ∀ o' : ρ ⟶ ρ', o' = o := by
  obtain ⟨s, t, f⟩ := ρ
  obtain ⟨s', t', f'⟩ := ρ'
  obtain ⟨hs, ht⟩ := h
  obtain ⟨hs', ht'⟩ := h'
  subst hs ht hs' ht'
  have key : ∀ g g' : moduleObject.{w} 0 ⟶ moduleObject.{w} 0, g = g' := fun g g' =>
    HeckeActionOperad.Hom.ext_of
      (FactorisationOperad.Hom.ext (funext fun a => a.elim0)
        (Function.hfunext rfl fun a => a.elim0) (funext fun b => b.elim0))
      (funext fun i => i.elim0) (fun a => a.elim0) (funext fun i => i.elim0) fun a => a.elim0
  obtain rfl := key f' f
  exact ⟨𝟙 _, fun o' => InfinityCat.Operation.Hom.ext (key _ _) (key _ _)⟩

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {L : StackLine (bunStack X G)}
  {A B : RootedGlobalChain.{u, w} L}

/-- The bundle at a node without punctured labels, from that on the whole curve. -/
theorem isIso_pullbackFst_wholeCurve (A : GlobalChain.{u, w} X G) (n : GlobalNode A.operation)
    (hn : n.punctured = ∅) : IsIso ((A.torsor n).pullbackFst (n.wholeCurve A.points hn)) := by
  have := GlobalNode.isIso_ι A.points hn
  have : IsIso (n.wholeCurve A.points hn) := IsIso.inv_isIso
  exact IsPullback.isIso_fst_of_isIso ((A.torsor n).isPullback_pullbackFst _) inferInstance

/-- **A morphism is determined by its map of bundles with roots.** -/
theorem hom_ext (hA : IsPlain A.chain.operation) (hB : IsPlain B.chain.operation) {f g : A ⟶ B}
    {D : GlobalCut A.chain.operation} {c : GlobalCut B.chain.operation}
    (h : D = c.lift f.chain.operation) (h' : D = c.lift g.chain.operation)
    (e : f.root h = g.root h') : f = g := by
  have hm : f.chain.map = g.chain.map :=
    congrArg BunPoint.Hom.map (((f.root_point h).symm.trans
      (congrArg SquareRootPoint.Hom.point e)).trans (g.root_point h'))
  obtain ⟨⟨o, φ, hp, t, hn⟩, r, hr⟩ := f
  obtain ⟨⟨o', φ', hp', t', hn'⟩, r', hr'⟩ := g
  dsimp only at hm e h h'
  subst hm
  obtain ⟨o₀, ho⟩ := existsUnique_operation hA hB
  obtain rfl : o = o' := (ho o).trans (ho o').symm
  have ht : t = t' := by
    funext n
    obtain rfl : n = c.1 := node_eq hB _ _
    obtain rfl : D = c.lift o := h
    have := isIso_pullbackFst_wholeCurve B.chain c.1 c.2
    refine SchemeTorsor.MapOver.ext ((cancel_epi ((B.chain.torsor c.1).pullbackFst
      (c.1.wholeCurve B.chain.points c.2))).1 ?_)
    have h₁ := GlobalChain.cutMap_pullbackFst (⟨o, φ, hp, t, hn⟩ : GlobalChain.Hom A.chain B.chain)
      (D := c.lift o) (c := c) le_rfl
    have h₂ := GlobalChain.cutMap_pullbackFst
      (⟨o, φ, hp', t', hn'⟩ : GlobalChain.Hom A.chain B.chain) (D := c.lift o) (c := c) le_rfl
    have e₁ := h₁.trans ((Category.assoc _ _ _).symm.trans (GlobalChain.comp_restrict_self _ _))
    have e₂ := h₂.trans ((Category.assoc _ _ _).symm.trans (GlobalChain.comp_restrict_self _ _))
    refine e₁.symm.trans (Eq.trans ?_ e₂)
    refine congrArg (fun x => (BunPoint.Hom.torsor x).hom ≫ _) ?_
    exact (hr _).symm.trans ((congrArg SquareRootPoint.Hom.point e).trans (hr' h'))
  subst ht
  refine RootedGlobalChain.Hom.ext' rfl fun {D' c'} k k' => ?_
  obtain rfl : D' = D := cut_eq hA _ _
  obtain rfl : c' = c := cut_eq hB _ _
  exact congrArg SquareRootPoint.Hom.root e

/-- The map of a bundle at a node without punctured labels back from the whole curve. -/
def fromWhole (A : GlobalChain.{u, w} X G) (n : GlobalNode A.operation) (hn : n.punctured = ∅) :
    SchemeTorsor.MapOver (graphsComplementι fun p : {p // p ∈ n.puncturedPoints A.points} => p.1)
      (A.torsor n) ((A.torsor n).pullback (n.wholeCurve A.points hn)) :=
  (SchemeTorsor.MapOver.ofPullback (A.torsor n) (n.wholeCurve A.points hn)).lift
    (SchemeTorsor.MapOver.idMap (A.torsor n) rfl) _
    (have := GlobalNode.isIso_ι A.points hn; IsIso.hom_inv_id _)

/-- It is inverse to the projection. -/
theorem pullbackFst_fromWhole (A : GlobalChain.{u, w} X G) (n : GlobalNode A.operation)
    (hn : n.punctured = ∅) :
    (A.torsor n).pullbackFst (n.wholeCurve A.points hn) ≫ (fromWhole A n hn).hom = 𝟙 _ := by
  refine ((A.torsor n).isPullback_pullbackFst _).hom_ext ?_ ?_
  · rw [Category.assoc, Category.id_comp]
    exact (congrArg (_ ≫ ·) (SchemeTorsor.MapOver.lift_hom_fst _ _ _ _)).trans
      (Category.comp_id _)
  · rw [Category.assoc, Category.id_comp, (fromWhole A n hn).isPullback.w, ← Category.assoc,
      SchemeTorsor.pullbackFst_proj, Category.assoc, GlobalNode.wholeCurve_ι, Category.comp_id]

/-- Nodes of such an operation restrict to each other. -/
theorem node_le (h : IsPlain ρ) (n n' : GlobalNode ρ) : n ≤ n' :=
  (node_eq h n n').le

/-- Such an operation has no labels. -/
theorem points_eq_of_isPlain (hB : IsPlain B.chain.operation)
    (o : A.chain.operation ⟶ B.chain.operation)
    (φ : A.chain.algebra ⟶ B.chain.algebra) (i : Fin B.chain.operation.tgt.size) :
    B.chain.points i = testHom φ ≫ A.chain.points (ModuleOperation.labelMap o i) :=
  Fin.elim0 (Fin.cast (congrArg HeckeActionOperad.size hB.2) i)

/-- A map of inverse images gives one of torsors, through a map back to the inverse image. -/
theorem exists_across {Y Y' Z Z' : Over (Spec (CommRingCat.of k))} {P : SchemeTorsor G Y}
    {Q : SchemeTorsor G Z} {wP : Y' ⟶ Y} {wQ : Z' ⟶ Z} {iQ : Z ⟶ Z'} {f : Z' ⟶ Y'}
    (e : SchemeTorsor.MapOver f (Q.pullback wQ) (P.pullback wP))
    (t : SchemeTorsor.MapOver iQ Q (Q.pullback wQ)) (h : Q.pullbackFst wQ ≫ t.hom = 𝟙 _) :
    ∃ a : SchemeTorsor.MapOver (iQ ≫ f ≫ wP) Q P,
      Q.pullbackFst wQ ≫ a.hom = e.hom ≫ P.pullbackFst wP :=
  ⟨t.compOver (e.compOver (SchemeTorsor.MapOver.ofPullback P wP) rfl) rfl,
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans (Category.id_comp _))⟩

/-- The maps of the parts of the curve of a map of bundles. -/
theorem liftDomain_eq (hA : IsPlain A.chain.operation) (hB : IsPlain B.chain.operation)
    (o : A.chain.operation ⟶ B.chain.operation) (φ : A.chain.algebra ⟶ B.chain.algebra)
    (D : GlobalCut A.chain.operation) (c : GlobalCut B.chain.operation)
    (n : GlobalNode B.chain.operation) :
    (GlobalNode.restrictDomain B.chain.points (node_le hB c.1 n) ≫
        (graphsComplementι (fun p : {p // p ∈ c.1.puncturedPoints B.chain.points} => p.1) ≫
          (X ◁ testHom φ) ≫ D.1.wholeCurve A.chain.points D.2)) ≫
        GlobalNode.restrictDomain A.chain.points (node_le hA (n.lift o) D.1) =
      GlobalChain.liftDomain o φ (points_eq_of_isPlain hB o φ) n := by
  have key : ∀ {P Q R S T U : Over (Spec (CommRingCat.of k))} (a : P ⟶ Q) (b : Q ⟶ R) (x : R ⟶ S)
      (v : S ⟶ T) (r : T ⟶ U) (i : U ⟶ S) (iT : T ⟶ S) (l : P ⟶ U) (iP : P ⟶ R),
      a ≫ b = iP → v ≫ iT = 𝟙 _ → r ≫ i = iT → l ≫ i = iP ≫ x →
        ((a ≫ b ≫ x ≫ v) ≫ r) ≫ i = l ≫ i := by
    intro P Q R S T U a b x v r i iT l iP e₁ e₂ e₃ e₄
    rw [Category.assoc, e₃, e₄, ← e₁, Category.assoc, Category.assoc, Category.assoc, e₂,
      Category.comp_id, Category.assoc]
  refine graphsComplement.hom_ext (key _ _ _ _ _ _ _ _ _ ?_ (GlobalNode.wholeCurve_ι _ _ D.2) ?_
    (GlobalNode.domainHom_ι _ _ _ _ _))
  · exact (GlobalNode.domainHom_ι _ _ _ _ _).trans (by simp [testHom])
  · exact (GlobalNode.domainHom_ι _ _ _ _ _).trans (by simp [testHom])

/-- The morphism of chains of a map of the bundles at a node of each. -/
def chainHom (hA : IsPlain A.chain.operation) (hB : IsPlain B.chain.operation)
    (o : A.chain.operation ⟶ B.chain.operation) (φ : A.chain.algebra ⟶ B.chain.algebra)
    {n₀ : GlobalNode A.chain.operation} {n₁ : GlobalNode B.chain.operation}
    {g : n₁.domain B.chain.points ⟶ n₀.domain A.chain.points}
    (t : SchemeTorsor.MapOver g (B.chain.torsor n₁) (A.chain.torsor n₀))
    (w : ∀ n, (GlobalNode.restrictDomain B.chain.points (node_le hB n₁ n) ≫ g) ≫
        GlobalNode.restrictDomain A.chain.points (node_le hA (n.lift o) n₀) =
      GlobalChain.liftDomain o φ (points_eq_of_isPlain hB o φ) n) :
    GlobalChain.Hom A.chain B.chain where
  operation := o
  map := φ
  points_eq := points_eq_of_isPlain hB o φ
  torsor n := ((B.chain.restrict (node_le hB n₁ n)).compOver t rfl).compOver
    (A.chain.restrict (node_le hA (n.lift o) n₀)) (w n)
  naturality {n n'} hn := by
    have key : ∀ {P' P Q R S T : Over (Spec (CommRingCat.of k))} (b : P' ⟶ P) (b₁ : P ⟶ Q)
        (b₂ : P' ⟶ Q) (x : Q ⟶ R) (r₁ : R ⟶ S) (r₂ : S ⟶ T) (r : R ⟶ T),
        b ≫ b₁ = b₂ → r₁ ≫ r₂ = r → b ≫ (b₁ ≫ x) ≫ r = ((b₂ ≫ x) ≫ r₁) ≫ r₂ := by
      intro P' P Q R S T b b₁ b₂ x r₁ r₂ r e₁ e₂
      simp only [← e₁, ← e₂, Category.assoc]
    exact key _ _ _ _ _ _ _ (B.chain.restrict_trans _ hn) (A.chain.restrict_trans _ _)

/-- Its map of bundles is that of the given map. -/
theorem cutMap_chainHom (hA : IsPlain A.chain.operation) (hB : IsPlain B.chain.operation)
    (o : A.chain.operation ⟶ B.chain.operation) (φ : A.chain.algebra ⟶ B.chain.algebra)
    (D : GlobalCut A.chain.operation) (c : GlobalCut B.chain.operation)
    {g : c.1.domain B.chain.points ⟶ D.1.domain A.chain.points}
    (t : SchemeTorsor.MapOver g (B.chain.torsor c.1) (A.chain.torsor D.1))
    (w : ∀ n, (GlobalNode.restrictDomain B.chain.points (node_le hB c.1 n) ≫ g) ≫
        GlobalNode.restrictDomain A.chain.points (node_le hA (n.lift o) D.1) =
      GlobalChain.liftDomain o φ (points_eq_of_isPlain hB o φ) n)
    (h : D.1 ≤ c.1.lift (chainHom hA hB o φ t w).operation) :
    (GlobalChain.cutMap (chainHom hA hB o φ t w) h).torsor.hom ≫
        (A.chain.torsor D.1).pullbackFst _ =
      (B.chain.torsor c.1).pullbackFst (c.1.wholeCurve B.chain.points c.2) ≫ t.hom := by
  refine (GlobalChain.cutMap_pullbackFst (chainHom hA hB o φ t w) h).trans ?_
  refine congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans ?_)
  refine (congrArg₂ (fun a b => (a ≫ t.hom) ≫ b) (B.chain.restrict_refl _)
    ((A.chain.restrict_trans h _).trans (A.chain.restrict_refl _))).trans ?_
  exact (Category.comp_id _).trans (Category.id_comp _)

omit [IsProper X.hom] in
/-- Maps from an inverse image are determined by their maps to the torsor. -/
theorem bunHom_ext_of_fst {Y : Over (Spec (CommRingCat.of k))} {P : SchemeTorsor G Y}
    {R : CommAlgCat.{u} k} {j : X ⊗ testScheme R ⟶ Y} {C : BunPoint X G}
    {v v' : (⟨R, P.pullback j⟩ : BunPoint X G) ⟶ C} (hm : v.map = v'.map)
    (h : v.torsor.hom ≫ P.pullbackFst j = v'.torsor.hom ≫ P.pullbackFst j) : v = v' := by
  obtain ⟨φ, T⟩ := v
  obtain ⟨φ', T'⟩ := v'
  change φ = φ' at hm
  subst hm
  obtain rfl : T = T' := SchemeTorsor.MapOver.hom_ext_of_comp
    (SchemeTorsor.MapOver.ofPullback P j) h
  rfl

/-- **Every map of bundles with roots is one of a morphism.** -/
theorem exists_hom (hA : IsPlain A.chain.operation) (hB : IsPlain B.chain.operation)
    (D : GlobalCut A.chain.operation) (c : GlobalCut B.chain.operation)
    (m : A.rootPoint D ⟶ B.rootPoint c) :
    ∃ (f : A ⟶ B) (h : D = c.lift f.chain.operation), f.root h = m := by
  obtain ⟨o, -⟩ := existsUnique_operation hA hB
  obtain ⟨t, ht⟩ := exists_across m.point.torsor (fromWhole B.chain c.1 c.2)
    (pullbackFst_fromWhole B.chain c.1 c.2)
  let F := chainHom hA hB o m.point.map t fun n => liftDomain_eq hA hB o m.point.map D c n
  have hcut : ∀ h : D.1 ≤ c.1.lift F.operation, GlobalChain.cutMap F h = m.point := fun h =>
    bunHom_ext_of_fst rfl ((cutMap_chainHom hA hB o m.point.map D c t _ h).trans ht)
  refine ⟨{
    chain := F
    root := fun {D' c'} _ => RootedGlobalChain.castPoint (cut_eq hA D' D) ≫ m ≫
      RootedGlobalChain.castPoint (cut_eq hB c c')
    root_point := fun {D' c'} k => by
      obtain rfl := cut_eq hA D' D
      obtain rfl := cut_eq hB c' c
      exact (congrArg SquareRootPoint.Hom.point
        ((Category.id_comp _).trans (Category.comp_id _))).trans (hcut _).symm },
    cut_eq hA _ _, (Category.id_comp _).trans (Category.comp_id _)⟩

end LanglandsTheory.PlainChain

end
