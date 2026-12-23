import Canon.ClassicalLanglands.TorsorMap
import Canon.LanglandsStatement.SatakeFunctor.ChainPoint
import Canon.LanglandsStatement.SatakeFunctor.IdentityOperation
import Canon.Lemmas.LanglandsTheory.Spherical.NodeMaps

/-!
# Chains of one modification

Over the identity of a colour with one cluster a chain of bundles at a tuple is two bundles on the
disc around the tuple with one bundle on the punctured disc that both restrict to: every such
triple is the start, the end and the punctured disc of a chain.

## Main definitions and results

* `LanglandsTheory.OneStepChains.startNode`, `endNode`, `offNode`: the three nodes.
* `LanglandsTheory.OneStepChains.chain`, `exists_isos`: every triple occurs.
* `LanglandsTheory.OneStepChains.exists_hom_chain`: every chain comes from its triple.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement
  LanglandsStatement.FactorisationOperation

namespace LanglandsTheory.OneStepChains

variable (m : ℕ)

/-- The identity of the colour with all labels in one cluster. -/
abbrev step : FactorisationOperation.{w} :=
  identity (FactorisationColour.whole m true)

/-- The disc around all labels before the modification. -/
def startNode : ChainNode (step.{w} m) where
  support := Set.univ
  punctured := ∅
  inputs := ∅
  isHecke := rfl
  punctured_subset := Set.empty_subset _
  inputs_subset := Set.empty_subset _
  mem_of_precedes := fun _ _ _ h => h.elim

/-- The disc around all labels after the modification. -/
def endNode : ChainNode (step.{w} m) where
  support := Set.univ
  punctured := ∅
  inputs := heckeInputs (step m)
  isHecke := rfl
  punctured_subset := Set.empty_subset _
  inputs_subset := subset_rfl
  mem_of_precedes := fun a b h => absurd h (not_precedes_identity _ a b)

/-- The disc punctured at all labels. -/
def offNode : ChainNode (step.{w} m) where
  support := Set.univ
  punctured := Set.univ
  inputs := heckeInputs (step m)
  isHecke := rfl
  punctured_subset := subset_rfl
  inputs_subset := subset_rfl
  mem_of_precedes := fun a b h => absurd h (not_precedes_identity _ a b)

variable {m}

/-- The start restricts to the punctured disc. -/
theorem start_le_off : startNode.{w} m ≤ offNode m :=
  ⟨subset_rfl, fun _ h => h.elim, fun _ _ _ _ _ => trivial⟩

/-- The end restricts to the punctured disc. -/
theorem end_le_off : endNode.{w} m ≤ offNode m :=
  ⟨subset_rfl, fun _ h => h.elim, fun _ _ _ _ _ => trivial⟩

/-- Every node is a restriction of the start or of the end. -/
theorem start_le_or_end_le (n : ChainNode (step.{w} m)) : startNode m ≤ n ∨ endNode m ≤ n := by
  have : Subsingleton (Fin (step.{w} m).src.index.card) := inferInstanceAs (Subsingleton (Fin 1))
  rcases n.inputs.eq_empty_or_nonempty with h | ⟨a, ha⟩
  · exact Or.inl ⟨Set.subset_univ _, fun _ hj => hj.elim, fun b hb =>
      absurd (iff_of_false (fun h' => h'.elim) (h ▸ fun h' => h'.elim)) hb⟩
  · exact Or.inr ⟨Set.subset_univ _, fun _ hj => hj.elim, fun b hb => absurd
      (iff_of_true (n.inputs_subset (Subsingleton.elim a b ▸ ha)) (Subsingleton.elim a b ▸ ha)) hb⟩

/-- A node to which both restrict is a restriction of the punctured disc. -/
theorem off_le {n : ChainNode (step.{w} m)} (h₀ : startNode m ≤ n) (h₁ : endNode m ≤ n) :
    offNode m ≤ n := by
  refine ⟨Set.subset_univ _, fun j _ hj => ?_, h₁.2.2⟩
  obtain ⟨a, ha, l, hk, hl⟩ := (step.{w} m).hom.exists_eq_label _ rfl j
  have hr : Reaches (step.{w} m) a j := ⟨ha, l, hl⟩
  by_cases hn : a ∈ n.inputs
  · exact h₀.2.2 a (fun h => (h.2 hn).elim) j hr hj
  · exact h₁.2.2 a (fun h => hn (h.1 ⟨hk, ha⟩)) j hr hj

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} {R : CommAlgCat.{u} k}
  (x : Label (step.{w} m) → (testScheme R ⟶ X))

/-- Labels in one cluster may lie anywhere. -/
theorem disjoint : IsClusterDisjoint X (colour (step.{w} m)) x :=
  fun _ _ h => absurd trivial h

variable [IsProper X.hom] {G : Over (Spec (CommRingCat.of k))} [GrpObj G]

/-- The map of test schemes of a restriction of nodes. -/
abbrev res {n n' : ChainNode (step.{w} m)} (h : n ≤ n') :
    testScheme (PuncturedDiscData.functionsFunctor.obj (n'.disc x)) ⟶
      testScheme (PuncturedDiscData.functionsFunctor.obj (n.disc x)) :=
  functionsTestHom X (ChainNode.discHom (disjoint x) h)

omit [GrpObj G] in
theorem res_res {n n' n'' : ChainNode (step.{w} m)} (h : n ≤ n') (h' : n' ≤ n'') :
    res x h' ≫ res x h = res x (h.trans h') :=
  ChainPoint.functionsTestHom_comp (ChainNode.discHom (disjoint x) h)
    (ChainNode.discHom (disjoint x) h') (ChainNode.discHom (disjoint x) (h.trans h'))
    (Category.id_comp _)

theorem res_refl (n : ChainNode (step.{w} m)) : res x (le_refl n) = 𝟙 _ := by
  rw [res, functionsTestHom, show ChainNode.discHom (disjoint x) (le_refl n) = 𝟙 (n.disc x) from
    PuncturedDiscData.Hom.ext rfl, CategoryTheory.Functor.map_id, PuncturedDiscData.testHom_id]

variable (E₀ : SchemeTorsor G (testScheme (PuncturedDiscData.functionsFunctor.obj
    ((startNode.{w} m).disc x))))
  (E₁ : SchemeTorsor G (testScheme (PuncturedDiscData.functionsFunctor.obj
    ((endNode.{w} m).disc x))))
  {E : SchemeTorsor G (testScheme (PuncturedDiscData.functionsFunctor.obj
    ((offNode.{w} m).disc x)))}
  (a₀ : SchemeTorsor.MapOver (res x start_le_off) E E₀)
  (a₁ : SchemeTorsor.MapOver (res x end_le_off) E E₁)

/-- A bundle at a node with its maps to the start, the end and the punctured disc. -/
structure Bundle (n : ChainNode (step.{w} m)) where
  /-- The bundle. -/
  tot : SchemeTorsor G (testScheme (PuncturedDiscData.functionsFunctor.obj (n.disc x)))
  /-- Its map to the start. -/
  toStart (h : startNode m ≤ n) : SchemeTorsor.MapOver (res x h) tot E₀
  /-- Its map to the end. -/
  toEnd (h : endNode m ≤ n) : SchemeTorsor.MapOver (res x h) tot E₁
  exists_off (h₀ : startNode m ≤ n) (h₁ : endNode m ≤ n) :
    ∃ e : SchemeTorsor.MapOver (res x (off_le h₀ h₁)) tot E,
      e.hom ≫ a₀.hom = (toStart h₀).hom ∧ e.hom ≫ a₁.hom = (toEnd h₁).hom

/-- There is a bundle at every node. -/
theorem nonempty_bundle (n : ChainNode (step.{w} m)) :
    Nonempty (Bundle x E₀ E₁ a₀ a₁ n) := by
  by_cases h₀ : startNode m ≤ n
  · let e := SchemeTorsor.MapOver.ofPullback E₀ (res x h₀)
    exact ⟨⟨E₀.pullback (res x h₀), fun _ => e,
      fun h₁ => (a₀.lift e (res x (off_le h₀ h₁)) (res_res x _ _)).compOver a₁ (res_res x _ _),
      fun h₀ h₁ => ⟨a₀.lift e (res x (off_le h₀ h₁)) (res_res x _ _),
        SchemeTorsor.MapOver.lift_hom_fst _ _ _ _, rfl⟩⟩⟩
  · have h₁ := (start_le_or_end_le n).resolve_left h₀
    exact ⟨⟨E₁.pullback (res x h₁), fun h => absurd h h₀,
      fun _ => SchemeTorsor.MapOver.ofPullback E₁ (res x h₁), fun h => absurd h h₀⟩⟩

/-- The chosen bundle. -/
def bundle (n : ChainNode (step.{w} m)) : Bundle x E₀ E₁ a₀ a₁ n :=
  (nonempty_bundle x E₀ E₁ a₀ a₁ n).some

/-- A map between chosen bundles that keeps the maps to the start and to the end. -/
def Keeps {n n' : ChainNode (step.{w} m)} (h : n ≤ n')
    (r : SchemeTorsor.MapOver (res x h) (bundle x E₀ E₁ a₀ a₁ n').tot (bundle x E₀ E₁ a₀ a₁ n).tot) :
    Prop :=
  (∀ h₀ : startNode m ≤ n, r.hom ≫ ((bundle x E₀ E₁ a₀ a₁ n).toStart h₀).hom =
      ((bundle x E₀ E₁ a₀ a₁ n').toStart (h₀.trans h)).hom) ∧
    ∀ h₁ : endNode m ≤ n, r.hom ≫ ((bundle x E₀ E₁ a₀ a₁ n).toEnd h₁).hom =
      ((bundle x E₀ E₁ a₀ a₁ n').toEnd (h₁.trans h)).hom

/-- A keeping map exists along every restriction. -/
theorem exists_keeps {n n' : ChainNode (step.{w} m)} (h : n ≤ n') :
    ∃ r, Keeps x E₀ E₁ a₀ a₁ h r := by
  let B := bundle x E₀ E₁ a₀ a₁
  by_cases h₀ : startNode m ≤ n
  · let r := ((B n).toStart h₀).lift ((B n').toStart (h₀.trans h)) (res x h) (res_res x _ _)
    have hr := SchemeTorsor.MapOver.lift_hom_fst ((B n).toStart h₀)
      ((B n').toStart (h₀.trans h)) (res x h) (res_res x _ _)
    refine ⟨r, fun _ => hr, fun h₁ => ?_⟩
    obtain ⟨e, he₀, he₁⟩ := (B n).exists_off h₀ h₁
    obtain ⟨e', he₀', he₁'⟩ := (B n').exists_off (h₀.trans h) (h₁.trans h)
    have key : r.compOver e (res_res x _ _) = e' := a₀.hom_ext_of_comp (by
      change (r.hom ≫ e.hom) ≫ a₀.hom = e'.hom ≫ a₀.hom
      rw [Category.assoc, he₀, he₀']
      exact hr)
    rw [← he₁, ← he₁', ← key]
    exact (Category.assoc _ _ _).symm
  · have h₁ := (start_le_or_end_le n).resolve_left h₀
    exact ⟨((B n).toEnd h₁).lift ((B n').toEnd (h₁.trans h)) (res x h) (res_res x _ _),
      fun h' => absurd h' h₀, fun _ => SchemeTorsor.MapOver.lift_hom_fst _ _ _ _⟩

variable {x E₀ E₁ a₀ a₁} in
/-- Keeping maps are unique. -/
theorem Keeps.unique {n n' : ChainNode (step.{w} m)} {h : n ≤ n'} {r r'}
    (hr : Keeps x E₀ E₁ a₀ a₁ h r) (hr' : Keeps x E₀ E₁ a₀ a₁ h r') : r = r' :=
  (start_le_or_end_le n).elim
    (fun h₀ => SchemeTorsor.MapOver.hom_ext_of_comp _ ((hr.1 h₀).trans (hr'.1 h₀).symm))
    fun h₁ => SchemeTorsor.MapOver.hom_ext_of_comp _ ((hr.2 h₁).trans (hr'.2 h₁).symm)

/-- The restriction between the chosen bundles. -/
def restriction {n n' : ChainNode (step.{w} m)} (h : n ≤ n') :
    SchemeTorsor.MapOver (res x h) (bundle x E₀ E₁ a₀ a₁ n').tot (bundle x E₀ E₁ a₀ a₁ n).tot :=
  (exists_keeps x E₀ E₁ a₀ a₁ h).choose

/-- The restriction keeps the maps to the start and to the end. -/
theorem keeps_restriction {n n' : ChainNode (step.{w} m)} (h : n ≤ n') :
    Keeps x E₀ E₁ a₀ a₁ h (restriction x E₀ E₁ a₀ a₁ h) :=
  (exists_keeps x E₀ E₁ a₀ a₁ h).choose_spec

/-- Restriction to the same node is the identity. -/
theorem restriction_refl (n : ChainNode (step.{w} m)) :
    (restriction x E₀ E₁ a₀ a₁ (le_refl n)).hom = 𝟙 _ :=
  congrArg (·.hom) (Keeps.unique (keeps_restriction x E₀ E₁ a₀ a₁ (le_refl n))
    (r' := SchemeTorsor.MapOver.idMap _ (res_refl x n))
    ⟨fun _ => Category.id_comp _, fun _ => Category.id_comp _⟩)

/-- Restrictions compose. -/
theorem restriction_trans {n n' n'' : ChainNode (step.{w} m)} (h : n ≤ n') (h' : n' ≤ n'') :
    (restriction x E₀ E₁ a₀ a₁ h').hom ≫ (restriction x E₀ E₁ a₀ a₁ h).hom =
      (restriction x E₀ E₁ a₀ a₁ (h.trans h')).hom :=
  congrArg (·.hom) (Keeps.unique
    (r := (restriction x E₀ E₁ a₀ a₁ h').compOver (restriction x E₀ E₁ a₀ a₁ h) (res_res x h h'))
    ⟨fun h₀ => (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) ((keeps_restriction x E₀ E₁ a₀ a₁ h).1 h₀)).trans
        ((keeps_restriction x E₀ E₁ a₀ a₁ h').1 (h₀.trans h))),
    fun h₁ => (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) ((keeps_restriction x E₀ E₁ a₀ a₁ h).2 h₁)).trans
        ((keeps_restriction x E₀ E₁ a₀ a₁ h').2 (h₁.trans h)))⟩
    (keeps_restriction x E₀ E₁ a₀ a₁ (h.trans h')))

/-- The chain of one modification of the triple. -/
@[reducible] def chain : ChainPoint.{u, w} X G where
  operation := step m
  algebra := R
  points := x
  disjoint := disjoint x
  torsor n := (bundle x E₀ E₁ a₀ a₁ n).tot
  restrict h := restriction x E₀ E₁ a₀ a₁ h
  restrict_refl := restriction_refl x E₀ E₁ a₀ a₁
  restrict_trans := restriction_trans x E₀ E₁ a₀ a₁

/-- **Every triple is a chain**: two bundles on the disc around the tuple with a bundle on the
punctured disc that restricts from both are the start, the end and the punctured disc of a chain
of one modification at the tuple. -/
theorem exists_isos :
    ∃ (e₀ : (chain x E₀ E₁ a₀ a₁).torsor (startNode m) ≅ E₀)
      (e₁ : (chain x E₀ E₁ a₀ a₁).torsor (endNode m) ≅ E₁)
      (e : (chain x E₀ E₁ a₀ a₁).torsor (offNode m) ≅ E),
      e.hom.hom ≫ a₀.hom = ((chain x E₀ E₁ a₀ a₁).restrict start_le_off).hom ≫ e₀.hom.hom ∧
        e.hom.hom ≫ a₁.hom = ((chain x E₀ E₁ a₀ a₁).restrict end_le_off).hom ≫ e₁.hom.hom := by
  obtain ⟨e, he₀, he₁⟩ :=
    (bundle x E₀ E₁ a₀ a₁ (offNode m)).exists_off start_le_off end_le_off
  refine ⟨((bundle x E₀ E₁ a₀ a₁ _).toStart le_rfl).toIso (res_refl x _),
    ((bundle x E₀ E₁ a₀ a₁ _).toEnd le_rfl).toIso (res_refl x _), e.toIso (res_refl x _), ?_, ?_⟩
  · rw [SchemeTorsor.MapOver.toIso_hom_hom, SchemeTorsor.MapOver.toIso_hom_hom]
    exact he₀.trans ((keeps_restriction x E₀ E₁ a₀ a₁ start_le_off).1 le_rfl).symm
  · rw [SchemeTorsor.MapOver.toIso_hom_hom, SchemeTorsor.MapOver.toIso_hom_hom]
    exact he₁.trans ((keeps_restriction x E₀ E₁ a₀ a₁ end_le_off).2 le_rfl).symm

/-- A square of restrictions carried to lifted nodes. -/
theorem restrict_square {A : ChainPoint.{u, w} X G} {W W' : Over (Spec (CommRingCat.of k))}
    {n n' q q' : ChainNode A.operation} (α : W ⟶ (A.torsor n').tot) (β : W' ⟶ (A.torsor n).tot)
    (γ : W ⟶ W') (h : n ≤ n') (v : q' ≤ n') (v' : q ≤ q') (s : q ≤ n)
    (e : α ≫ (A.restrict h).hom = γ ≫ β) :
    (α ≫ (A.restrict v).hom) ≫ (A.restrict v').hom = γ ≫ β ≫ (A.restrict s).hom := by
  rw [ChainPoint.comp_restrict, ← Category.assoc, ← e, ChainPoint.comp_restrict]

/-- **Every chain of one modification is that of its triple**: a morphism over identities goes to
the chain of its start, its end and its bundle on the punctured disc. -/
theorem exists_hom_chain
    (T : ∀ n : ChainNode (step.{w} m),
      SchemeTorsor G (testScheme (PuncturedDiscData.functionsFunctor.obj (n.disc x))))
    (r : ∀ {n n' : ChainNode (step.{w} m)} (h : n ≤ n'),
      SchemeTorsor.MapOver (res x h) (T n') (T n))
    (hr : ∀ n, (r (le_refl n)).hom = 𝟙 _)
    (ht : ∀ {n n' n'' : ChainNode (step.{w} m)} (h : n ≤ n') (h' : n' ≤ n''),
      (r h').hom ≫ (r h).hom = (r (h.trans h')).hom) :
    ∃ f : (⟨step m, R, x, disjoint x, T, r, hr, ht⟩ : ChainPoint.{u, w} X G) ⟶
        chain x (T (startNode m)) (T (endNode m)) (r start_le_off) (r end_le_off),
      ChainPoint.toOperation.map f = 𝟙 _ ∧ ChainPoint.toAlgebra.map f = 𝟙 _ := by
  let A : ChainPoint.{u, w} X G := ⟨step m, R, x, disjoint x, T, r, hr, ht⟩
  let B := chain x (T (startNode m)) (T (endNode m)) (r start_le_off) (r end_le_off)
  obtain ⟨e₀, e₁, e, h₀, h₁⟩ :=
    exists_isos x (T (startNode m)) (T (endNode m)) (r start_le_off) (r end_le_off)
  have hp : ∀ i, B.points i = testHom (𝟙 A.algebra) ≫ A.points (labelMap (𝟙 A.operation) i) :=
    fun i => by simp [A, B, testHom, labelMap_id]
  let θ : ∀ n : ChainNode (step.{w} m), (B.torsor n ≅ A.torsor n) →
      SchemeTorsor.MapOver
        (functionsTestHom X (ChainPoint.liftDiscHom (A := A) (B := B) (𝟙 _) (𝟙 _) hp n))
        (B.torsor n) (A.torsor (n.lift (𝟙 A.operation))) := fun n i =>
    (SchemeTorsor.MapOver.ofIso i).compOver (A.restrict (ChainNode.lift_id n).le)
      ((Category.id_comp _).trans (ChainPoint.functionsTestHom_congr rfl))
  obtain ⟨f, hf, hf', -⟩ := LanglandsTheory.exists_chainHom_of_nodes (A := A) (B := B)
    (o := 𝟙 A.operation) (g := 𝟙 A.algebra) (hp := hp) start_le_off end_le_off
    start_le_or_end_le (fun _ => off_le) (θ _ e₀) (θ _ e₁) (θ _ e)
    (restrict_square (A := A) e.hom.hom e₀.hom.hom _ start_le_off _ _ _ h₀)
    (restrict_square (A := A) e.hom.hom e₁.hom.hom _ end_le_off _ _ _ h₁)
  exact ⟨f, hf', hf⟩

end LanglandsTheory.OneStepChains

end
