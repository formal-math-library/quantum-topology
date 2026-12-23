import Canon.ClassicalLanglands.TorsorMap
import Canon.LanglandsStatement.SatakeFunctor.ChainPoint
import Canon.LanglandsStatement.SatakeFunctor.IdentityOperation
import Canon.Lemmas.LanglandsTheory.OneStepChains.Pair
import Canon.Lemmas.LanglandsSpectral.HK.ChainPointPush
import Canon.Lemmas.LanglandsStatement.ChainPointFixtures

/-!
# Chains of two modifications

Over the convolution of two inputs with one label each, a chain at a pair of points is three
bundles on the disc around both, a modification of the first to the second off the point of the
first step and one of the second to the third off the point of the second.  Every such tuple occurs
as a chain, and along the map to the one step with both labels the modification becomes the
composite of the two.

## Main definitions and results

* `LanglandsTheory.TwoStepChains.stage`, `mid`, `off`: the nodes of the three bundles, the two
  modifications and their composite.
* `LanglandsTheory.TwoStepChains.chain`, `exists_isos`: every tuple occurs.
* `LanglandsTheory.TwoStepChains.convolve`: the map to the one step with both labels.
* `LanglandsTheory.TwoStepChains.exists_composite`: along it the modifications compose.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement
  LanglandsStatement.FactorisationOperation

namespace LanglandsTheory.TwoStepChains

/-- The convolution of two inputs with one label each. -/
abbrev steps : FactorisationOperation.{w} :=
  ChainPoint.Sanity.pairConv

/-- Both inputs are of Hecke kind over the root. -/
theorem mem_heckeInputs (a : Fin steps.{w}.src.index.card) : a ∈ heckeInputs steps.{w} :=
  ⟨rfl, rfl⟩

/-- An input precedes another exactly when it is the earlier one. -/
theorem precedes_iff (a b : Fin steps.{w}.src.index.card) :
    Precedes steps.{w} a b ↔ a.val < b.val :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨(0 : Fin 2), h⟩⟩

/-- The disc around both points with the first `k` steps made. -/
def stage (k : Fin 3) : ChainNode steps.{w} where
  support := Set.univ
  punctured := ∅
  inputs := {a | a.val < k.val}
  isHecke := rfl
  punctured_subset := Set.empty_subset _
  inputs_subset := fun a _ => mem_heckeInputs a
  mem_of_precedes := fun a b h hb => ((precedes_iff a b).1 h).trans hb

/-- The disc around both points less that of the step `i`, before that step. -/
def mid (i : Fin 2) : ChainNode steps.{w} where
  support := Set.univ
  punctured := {j | j.val = i.val}
  inputs := {a | a.val < i.val}
  isHecke := rfl
  punctured_subset := Set.subset_univ _
  inputs_subset := fun a _ => mem_heckeInputs a
  mem_of_precedes := fun a b h hb => ((precedes_iff a b).1 h).trans hb

/-- The disc around both points less both, before the steps. -/
def off : ChainNode steps.{w} where
  support := Set.univ
  punctured := Set.univ
  inputs := ∅
  isHecke := rfl
  punctured_subset := subset_rfl
  inputs_subset := Set.empty_subset _
  mem_of_precedes := fun _ _ _ h => h.elim

/-- An input reaches the label with its number alone. -/
theorem reaches_iff (a : Fin steps.{w}.src.index.card) (j : Label steps.{w}) :
    Reaches steps.{w} a j ↔ j.val = a.val :=
  ⟨fun ⟨_, _, h⟩ => congrArg Fin.val h.symm,
    fun h => ⟨rfl, (0 : Fin 1), Fin.ext h.symm⟩⟩

/-- Both stages next to a step restrict to its punctured disc. -/
theorem stage_le_mid {i : Fin 2} {k : Fin 3} (h : k = i.castSucc ∨ k = i.succ) :
    stage.{w} k ≤ mid i := by
  refine ⟨subset_rfl, fun _ hj => hj.elim, fun a ha j hj _ => ?_⟩
  change j.val = i.val
  rw [(reaches_iff a j).1 hj]
  by_contra hne
  refine ha ?_
  change a.val < k.val ↔ a.val < i.val
  rcases h with rfl | rfl
  · exact Iff.rfl
  · rw [Fin.val_succ]; omega

/-- The stage before a step restricts to its punctured disc. -/
theorem before_le_mid (i : Fin 2) : stage.{w} i.castSucc ≤ mid i :=
  stage_le_mid (Or.inl rfl)

/-- The stage after a step restricts to its punctured disc. -/
theorem after_le_mid (i : Fin 2) : stage.{w} i.succ ≤ mid i :=
  stage_le_mid (Or.inr rfl)

/-- Every stage restricts to the disc less both points. -/
theorem stage_le_off (k : Fin 3) : stage.{w} k ≤ off :=
  ⟨subset_rfl, fun _ hj => hj.elim, fun _ _ _ _ _ => trivial⟩

/-- The punctured disc of each step restricts to the disc less both points. -/
theorem mid_le_off (i : Fin 2) : mid.{w} i ≤ off :=
  ⟨subset_rfl, fun _ _ _ => trivial, fun _ _ _ _ _ => trivial⟩

/-- Every node is a restriction of a stage. -/
theorem exists_stage_le (n : ChainNode steps.{w}) : ∃ k, stage k ≤ n := by
  suffices h : ∃ k : Fin 3, ∀ a : Fin 2, a.val < k.val ↔ a ∈ n.inputs by
    obtain ⟨k, hk⟩ := h
    exact ⟨k, Set.subset_univ _, fun _ hj => hj.elim, fun a ha => absurd (hk a) ha⟩
  by_cases h₁ : (1 : Fin 2) ∈ n.inputs
  · have h₀ : (0 : Fin 2) ∈ n.inputs :=
      n.mem_of_precedes _ _ ((precedes_iff (0 : Fin 2) (1 : Fin 2)).2 Nat.one_pos) h₁
    exact ⟨2, Fin.forall_fin_two.2 ⟨iff_of_true (by decide) h₀, iff_of_true (by decide) h₁⟩⟩
  by_cases h₀ : (0 : Fin 2) ∈ n.inputs
  · exact ⟨1, Fin.forall_fin_two.2 ⟨iff_of_true (by decide) h₀, iff_of_false (by decide) h₁⟩⟩
  · exact ⟨0, Fin.forall_fin_two.2 ⟨iff_of_false (by decide) h₀, iff_of_false (by decide) h₁⟩⟩

/-- A node below which both stages next to a step lie is below the punctured disc of the step. -/
theorem mid_le {i : Fin 2} {n : ChainNode steps.{w}} (h₀ : stage i.castSucc ≤ n)
    (h₁ : stage i.succ ≤ n) : mid i ≤ n := by
  refine ⟨Set.subset_univ _, fun j (hj : j.val = i.val) hn => ?_, h₀.2.2⟩
  have hi : ¬ i.val < i.val := lt_irrefl _
  by_cases h : (i : Fin 2) ∈ n.inputs
  · exact h₀.2.2 i (fun e => hi (e.2 h)) j ((reaches_iff _ _).2 hj) hn
  · exact h₁.2.2 i (fun e => h (e.1 (Nat.lt_succ_self i.val))) j ((reaches_iff _ _).2 hj) hn

/-- The stages below a node have no gap. -/
theorem middle_le {n : ChainNode steps.{w}} (h₀ : stage 0 ≤ n) (h₂ : stage 2 ≤ n) :
    stage 1 ≤ n := by
  refine ⟨Set.subset_univ _, fun _ hj => hj.elim, fun a ha j hj hn => ?_⟩
  by_cases ha₀ : a ∈ (stage.{w} 0).inputs ↔ a ∈ n.inputs
  · refine h₂.2.2 a (fun ha₂ => ha ?_) j hj hn
    have hlt : a.val < 2 := a.isLt
    have e : a.val < 0 ↔ a.val < 2 := ha₀.trans ha₂.symm
    exact absurd (e.2 hlt) (Nat.not_lt_zero _)
  · exact h₀.2.2 a ha₀ j hj hn

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} {R : CommAlgCat.{u} k}
  (x : Label steps.{w} → (testScheme R ⟶ X))

/-- Both labels are in one cluster, so the points may be any. -/
theorem disjoint : IsClusterDisjoint X (colour steps.{w}) x :=
  fun _ _ h => absurd trivial h

variable [IsProper X.hom] {G : Over (Spec (CommRingCat.of k))} [GrpObj G]

/-- The map of test schemes of a restriction of nodes. -/
abbrev res {n n' : ChainNode steps.{w}} (h : n ≤ n') :
    testScheme (PuncturedDiscData.functionsFunctor.obj (n'.disc x)) ⟶
      testScheme (PuncturedDiscData.functionsFunctor.obj (n.disc x)) :=
  functionsTestHom X (ChainNode.discHom (disjoint x) h)

omit [GrpObj G] in
theorem res_res {n n' n'' : ChainNode steps.{w}} (h : n ≤ n') (h' : n' ≤ n'') :
    res x h' ≫ res x h = res x (h.trans h') :=
  ChainPoint.functionsTestHom_comp (ChainNode.discHom (disjoint x) h)
    (ChainNode.discHom (disjoint x) h') (ChainNode.discHom (disjoint x) (h.trans h'))
    (Category.id_comp _)

theorem res_refl (n : ChainNode steps.{w}) : res x (le_refl n) = 𝟙 _ := by
  rw [res, functionsTestHom, show ChainNode.discHom (disjoint x) (le_refl n) = 𝟙 (n.disc x) from
    PuncturedDiscData.Hom.ext rfl, CategoryTheory.Functor.map_id, PuncturedDiscData.testHom_id]

/-- A bundle on the punctured disc or disc of a node. -/
abbrev BundleAt (G : Over (Spec (CommRingCat.of k))) [GrpObj G] (n : ChainNode steps.{w}) :=
  SchemeTorsor G (testScheme (PuncturedDiscData.functionsFunctor.obj (n.disc x)))

variable (E : ∀ j : Fin 3, BundleAt x G (stage j)) {F : ∀ i : Fin 2, BundleAt x G (mid i)}
  (a₀ : ∀ i, SchemeTorsor.MapOver (res x (before_le_mid i)) (F i) (E i.castSucc))
  (a₁ : ∀ i, SchemeTorsor.MapOver (res x (after_le_mid i)) (F i) (E i.succ))

/-- A bundle at a node with its maps to the stages and to the modifications. -/
structure Bundle (n : ChainNode steps.{w}) where
  /-- The bundle. -/
  tot : BundleAt x G n
  /-- Its map to a stage. -/
  toStage (j : Fin 3) (h : stage j ≤ n) : SchemeTorsor.MapOver (res x h) tot (E j)
  exists_mid (i : Fin 2) (h₀ : stage i.castSucc ≤ n) (h₁ : stage i.succ ≤ n) :
    ∃ e : SchemeTorsor.MapOver (res x (mid_le h₀ h₁)) tot (F i),
      e.hom ≫ (a₀ i).hom = (toStage _ h₀).hom ∧ e.hom ≫ (a₁ i).hom = (toStage _ h₁).hom

/-- There is a bundle at every node. -/
theorem nonempty_bundle (n : ChainNode steps.{w}) : Nonempty (Bundle x E a₀ a₁ n) := by
  by_cases h : stage 1 ≤ n
  · let e := SchemeTorsor.MapOver.ofPullback (E 1) (res x h)
    let f₀ (h₀ : stage 0 ≤ n) :=
      (a₁ 0).lift e (res x (mid_le (i := 0) h₀ h)) (res_res x _ _)
    let f₁ (h₂ : stage 2 ≤ n) :=
      (a₀ 1).lift e (res x (mid_le (i := 1) h h₂)) (res_res x _ _)
    refine ⟨{
      tot := (E 1).pullback (res x h)
      toStage := fun j => match j with
        | 0 => fun h₀ => (f₀ h₀).compOver (a₀ 0) (res_res x _ _)
        | 1 => fun _ => e
        | 2 => fun h₂ => (f₁ h₂).compOver (a₁ 1) (res_res x _ _)
      exists_mid := Fin.forall_fin_two.2
        ⟨fun h₀ _ => ⟨f₀ h₀, rfl, SchemeTorsor.MapOver.lift_hom_fst _ _ _ _⟩,
          fun _ h₂ => ⟨f₁ h₂, SchemeTorsor.MapOver.lift_hom_fst _ _ _ _, rfl⟩⟩ }⟩
  · obtain ⟨c, hc⟩ := exists_stage_le n
    have huniq : ∀ j, stage j ≤ n → j = c := by
      intro j hj
      have h1 : ∀ l, stage l ≤ n → l ≠ 1 := fun l hl e => h (e ▸ hl)
      rcases (show j = c ∨ (j = 0 ∧ c = 2) ∨ (j = 2 ∧ c = 0) by
          have := h1 j hj; have := h1 c hc; fin_cases j <;> fin_cases c <;> simp_all) with
        e | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact e
      · exact absurd (middle_le hj hc) h
      · exact absurd (middle_le hc hj) h
    refine ⟨{
      tot := (E c).pullback (res x hc)
      toStage := fun j hj => by
        obtain rfl := huniq j hj
        exact SchemeTorsor.MapOver.ofPullback _ _
      exists_mid := fun i h₀ h₁ =>
        absurd ((huniq _ h₀).trans (huniq _ h₁).symm) i.castSucc_lt_succ.ne }⟩

/-- The chosen bundle. -/
def bundle (n : ChainNode steps.{w}) : Bundle x E a₀ a₁ n :=
  (nonempty_bundle x E a₀ a₁ n).some

/-- A map between chosen bundles that keeps the maps to the stages. -/
def Keeps {n n' : ChainNode steps.{w}} (h : n ≤ n')
    (r : SchemeTorsor.MapOver (res x h) (bundle x E a₀ a₁ n').tot (bundle x E a₀ a₁ n).tot) :
    Prop :=
  ∀ j (hj : stage j ≤ n), r.hom ≫ ((bundle x E a₀ a₁ n).toStage j hj).hom =
    ((bundle x E a₀ a₁ n').toStage j (hj.trans h)).hom

variable {x E a₀ a₁} in
/-- What is kept at the end of a step is kept at its start. -/
theorem keeps_before {n n' : ChainNode steps.{w}} {h : n ≤ n'} {i : Fin 2}
    {r : SchemeTorsor.MapOver (res x h) (bundle x E a₀ a₁ n').tot (bundle x E a₀ a₁ n).tot}
    (h₀ : stage i.castSucc ≤ n) (h₁ : stage i.succ ≤ n)
    (hr : r.hom ≫ ((bundle x E a₀ a₁ n).toStage _ h₁).hom =
      ((bundle x E a₀ a₁ n').toStage _ (h₁.trans h)).hom) :
    r.hom ≫ ((bundle x E a₀ a₁ n).toStage _ h₀).hom =
      ((bundle x E a₀ a₁ n').toStage _ (h₀.trans h)).hom := by
  obtain ⟨e, he₀, he₁⟩ := (bundle x E a₀ a₁ n).exists_mid i h₀ h₁
  obtain ⟨e', he₀', he₁'⟩ := (bundle x E a₀ a₁ n').exists_mid i (h₀.trans h) (h₁.trans h)
  have key : r.compOver e (res_res x _ _) = e' := (a₁ i).hom_ext_of_comp (by
    change (r.hom ≫ e.hom) ≫ (a₁ i).hom = e'.hom ≫ (a₁ i).hom
    rw [Category.assoc, he₁, he₁']
    exact hr)
  rw [← he₀, ← he₀', ← key]
  exact (Category.assoc _ _ _).symm

variable {x E a₀ a₁} in
/-- What is kept at the start of a step is kept at its end. -/
theorem keeps_after {n n' : ChainNode steps.{w}} {h : n ≤ n'} {i : Fin 2}
    {r : SchemeTorsor.MapOver (res x h) (bundle x E a₀ a₁ n').tot (bundle x E a₀ a₁ n).tot}
    (h₀ : stage i.castSucc ≤ n) (h₁ : stage i.succ ≤ n)
    (hr : r.hom ≫ ((bundle x E a₀ a₁ n).toStage _ h₀).hom =
      ((bundle x E a₀ a₁ n').toStage _ (h₀.trans h)).hom) :
    r.hom ≫ ((bundle x E a₀ a₁ n).toStage _ h₁).hom =
      ((bundle x E a₀ a₁ n').toStage _ (h₁.trans h)).hom := by
  obtain ⟨e, he₀, he₁⟩ := (bundle x E a₀ a₁ n).exists_mid i h₀ h₁
  obtain ⟨e', he₀', he₁'⟩ := (bundle x E a₀ a₁ n').exists_mid i (h₀.trans h) (h₁.trans h)
  have key : r.compOver e (res_res x _ _) = e' := (a₀ i).hom_ext_of_comp (by
    change (r.hom ≫ e.hom) ≫ (a₀ i).hom = e'.hom ≫ (a₀ i).hom
    rw [Category.assoc, he₀, he₀']
    exact hr)
  rw [← he₁, ← he₁', ← key]
  exact (Category.assoc _ _ _).symm

/-- A keeping map exists along every restriction. -/
theorem exists_keeps {n n' : ChainNode steps.{w}} (h : n ≤ n') :
    ∃ r, Keeps x E a₀ a₁ h r := by
  let B := bundle x E a₀ a₁
  obtain ⟨c, hc, hc'⟩ : ∃ c, stage.{w} c ≤ n ∧ (stage.{w} 1 ≤ n → c = 1) := by
    by_cases h1 : stage.{w} 1 ≤ n
    · exact ⟨1, h1, fun _ => rfl⟩
    · exact (exists_stage_le n).imp fun _ hc => ⟨hc, fun e => absurd e h1⟩
  let r := ((B n).toStage c hc).lift ((B n').toStage c (hc.trans h)) (res x h) (res_res x _ _)
  have hr := SchemeTorsor.MapOver.lift_hom_fst ((B n).toStage c hc)
    ((B n').toStage c (hc.trans h)) (res x h) (res_res x _ _)
  refine ⟨r, fun j hj => ?_⟩
  fin_cases c <;> fin_cases j
  · exact hr
  · exact absurd (hc' hj) (by decide)
  · exact absurd (hc' (middle_le hc hj)) (by decide)
  · exact keeps_before (i := 0) hj hc hr
  · exact hr
  · exact keeps_after (i := 1) hc hj hr
  · exact absurd (hc' (middle_le hj hc)) (by decide)
  · exact absurd (hc' hj) (by decide)
  · exact hr

variable {x E a₀ a₁} in
/-- Keeping maps are unique. -/
theorem Keeps.unique {n n' : ChainNode steps.{w}} {h : n ≤ n'} {r r'}
    (hr : Keeps x E a₀ a₁ h r) (hr' : Keeps x E a₀ a₁ h r') : r = r' :=
  (exists_stage_le n).elim fun c hc =>
    SchemeTorsor.MapOver.hom_ext_of_comp _ ((hr c hc).trans (hr' c hc).symm)

/-- The restriction between the chosen bundles. -/
def restriction {n n' : ChainNode steps.{w}} (h : n ≤ n') :
    SchemeTorsor.MapOver (res x h) (bundle x E a₀ a₁ n').tot (bundle x E a₀ a₁ n).tot :=
  (exists_keeps x E a₀ a₁ h).choose

/-- The restriction keeps the maps to the stages. -/
theorem keeps_restriction {n n' : ChainNode steps.{w}} (h : n ≤ n') :
    Keeps x E a₀ a₁ h (restriction x E a₀ a₁ h) :=
  (exists_keeps x E a₀ a₁ h).choose_spec

/-- Restriction to the same node is the identity. -/
theorem restriction_refl (n : ChainNode steps.{w}) :
    (restriction x E a₀ a₁ (le_refl n)).hom = 𝟙 _ :=
  congrArg (·.hom) (Keeps.unique (keeps_restriction x E a₀ a₁ (le_refl n))
    (r' := SchemeTorsor.MapOver.idMap _ (res_refl x n)) fun _ _ => Category.id_comp _)

/-- Restrictions compose. -/
theorem restriction_trans {n n' n'' : ChainNode steps.{w}} (h : n ≤ n') (h' : n' ≤ n'') :
    (restriction x E a₀ a₁ h').hom ≫ (restriction x E a₀ a₁ h).hom =
      (restriction x E a₀ a₁ (h.trans h')).hom :=
  congrArg (·.hom) (Keeps.unique
    (r := (restriction x E a₀ a₁ h').compOver (restriction x E a₀ a₁ h) (res_res x h h'))
    (fun j hj => (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (keeps_restriction x E a₀ a₁ h j hj)).trans
        (keeps_restriction x E a₀ a₁ h' j (hj.trans h))))
    (keeps_restriction x E a₀ a₁ (h.trans h')))

/-- The chain of two modifications of the tuple. -/
@[reducible] def chain : ChainPoint.{u, w} X G where
  operation := steps
  algebra := R
  points := x
  disjoint := disjoint x
  torsor n := (bundle x E a₀ a₁ n).tot
  restrict h := restriction x E a₀ a₁ h
  restrict_refl := restriction_refl x E a₀ a₁
  restrict_trans := restriction_trans x E a₀ a₁

/-- The isomorphism of the bundle at a stage with the given one. -/
def stageIso (j : Fin 3) : (chain x E a₀ a₁).torsor (stage j) ≅ E j :=
  ((bundle x E a₀ a₁ _).toStage j le_rfl).toIso (res_refl x _)

/-- The map of the bundle at a stage followed by restriction is the map to the stage. -/
theorem restrict_stageIso (j : Fin 3) {n : ChainNode steps.{w}} (h : stage j ≤ n) :
    ((chain x E a₀ a₁).restrict h).hom ≫ (stageIso x E a₀ a₁ j).hom.hom =
      ((bundle x E a₀ a₁ n).toStage j h).hom := by
  rw [stageIso, SchemeTorsor.MapOver.toIso_hom_hom]
  exact keeps_restriction x E a₀ a₁ h j le_rfl

/-- **Every tuple is a chain**: three bundles on the disc around the two points with the two
modifications off one point each are the stages and the punctured discs of a chain of two
modifications at the points. -/
theorem exists_isos :
    ∃ (e : ∀ j, (chain x E a₀ a₁).torsor (stage j) ≅ E j)
      (f : ∀ i, (chain x E a₀ a₁).torsor (mid i) ≅ F i), ∀ i,
        (f i).hom.hom ≫ (a₀ i).hom =
            ((chain x E a₀ a₁).restrict (before_le_mid i)).hom ≫ (e i.castSucc).hom.hom ∧
          (f i).hom.hom ≫ (a₁ i).hom =
            ((chain x E a₀ a₁).restrict (after_le_mid i)).hom ≫ (e i.succ).hom.hom := by
  choose f hf₀ hf₁ using fun i =>
    (bundle x E a₀ a₁ (mid i)).exists_mid i (before_le_mid i) (after_le_mid i)
  refine ⟨stageIso x E a₀ a₁, fun i => (f i).toIso (res_refl x _), fun i => ?_⟩
  rw [SchemeTorsor.MapOver.toIso_hom_hom, restrict_stageIso, restrict_stageIso]
  exact ⟨hf₀ i, hf₁ i⟩

/-- The map of the convolution to the one step with both labels. -/
def convolve : steps.{w} ⟶ OneStepChains.step.{w} 1 where
  pre := steps.{w}.hom
  post := 𝟙 steps.{w}.tgt
  fac := (congrArg (steps.{w}.hom ≫ ·) (Category.id_comp _)).trans (Category.comp_id _)
  map_root := rfl

/-- The map to one step takes each label to itself. -/
theorem labelMap_convolve_image (s : Set (Fin 2)) : labelMap convolve.{w} '' s = s := by
  have : ∀ j : Fin 2, labelMap convolve.{w} j = j := fun j => Fin.ext rfl
  exact (Set.image_congr fun j _ => this j).trans (Set.image_id' s)

/-- The two steps lie below the one. -/
theorem convolve_inputsBelow (a : Fin steps.{w}.src.index.card) : a ∈ inputsBelow convolve.{w} :=
  ⟨rfl, (0 : Fin 1), trivial, rfl, rfl⟩

/-- The one step lifts to the stages before and after both, and to the disc less both points. -/
theorem lift_convolve :
    (OneStepChains.startNode.{w} 1).lift convolve = stage 0 ∧
      (OneStepChains.endNode.{w} 1).lift convolve = stage 2 ∧
      ((OneStepChains.offNode.{w} 1).lift convolve).punctured = Set.univ := by
  refine ⟨ChainNode.ext (labelMap_convolve_image _) (Set.image_empty _) (Set.ext fun a => ?_),
    ChainNode.ext (labelMap_convolve_image _) (Set.image_empty _) (Set.ext fun a => ?_),
    labelMap_convolve_image _⟩
  · exact iff_of_false (fun h => h.elim (fun ⟨_, _, h, _⟩ => h.elim)
      fun h => h.1 (convolve_inputsBelow a)) (Nat.not_lt_zero _)
  · exact iff_of_true (Or.inl ⟨rfl, (0 : Fin 1), ⟨rfl, rfl⟩, rfl, rfl⟩) a.isLt

/-- A node with both labels punctured is restricted to from every stage and punctured disc of a
step. -/
theorem le_of_punctured {n : ChainNode steps.{w}} (hn : n.punctured = Set.univ) :
    (∀ j, stage j ≤ n) ∧ ∀ i, mid i ≤ n :=
  ⟨fun _ => ⟨Set.subset_univ _, fun _ hj => hj.elim, fun _ _ _ _ _ => hn ▸ trivial⟩,
    fun _ => ⟨Set.subset_univ _, fun _ _ _ => hn ▸ trivial, fun _ _ _ _ _ => hn ▸ trivial⟩⟩

/-- **Along the map to one step the modifications compose**: the image of the chain has as start
the first bundle, as end the third, and their modification off both points factors through the
second as the one modification followed by the other. -/
theorem exists_composite :
    let P := LanglandsSpectral.ChainPoint.pushMap (chain x E a₀ a₁) convolve (𝟙 R)
    let r := LanglandsSpectral.ChainPoint.pushRestrict (chain x E a₀ a₁) convolve (𝟙 R)
    let o := (OneStepChains.offNode.{w} 1).lift convolve
    ∃ (b₀ : SchemeTorsor.MapOver (res x ((le_of_punctured lift_convolve.2.2).2 0))
          ((chain x E a₀ a₁).torsor o) (F 0))
      (b₁ : SchemeTorsor.MapOver (res x ((le_of_punctured lift_convolve.2.2).2 1))
          ((chain x E a₀ a₁).torsor o) (F 1)),
      b₀.hom ≫ (a₁ 0).hom = b₁.hom ≫ (a₀ 1).hom ∧
        (P (OneStepChains.offNode 1)).hom ≫ b₀.hom ≫ (a₀ 0).hom =
          (r _ _ OneStepChains.start_le_off).hom ≫ (P (OneStepChains.startNode 1)).hom ≫
            ((chain x E a₀ a₁).restrict lift_convolve.1.ge).hom ≫
              (stageIso x E a₀ a₁ 0).hom.hom ∧
        (P (OneStepChains.offNode 1)).hom ≫ b₁.hom ≫ (a₁ 1).hom =
          (r _ _ OneStepChains.end_le_off).hom ≫ (P (OneStepChains.endNode 1)).hom ≫
            ((chain x E a₀ a₁).restrict lift_convolve.2.1.ge).hom ≫
              (stageIso x E a₀ a₁ 2).hom.hom := by
  intro P r o
  obtain ⟨hs, -⟩ := le_of_punctured (n := o) lift_convolve.2.2
  obtain ⟨b₀, hb₀, hb₀'⟩ := (bundle x E a₀ a₁ o).exists_mid 0 (hs _) (hs _)
  obtain ⟨b₁, hb₁, hb₁'⟩ := (bundle x E a₀ a₁ o).exists_mid 1 (hs _) (hs _)
  refine ⟨b₀, b₁, hb₀'.trans hb₁.symm, ?_, ?_⟩
  · rw [reassoc_of% LanglandsSpectral.ChainPoint.pushRestrict_hom_fst,
      reassoc_of% (chain x E a₀ a₁).restrict_trans]
    exact congrArg (_ ≫ ·) (hb₀.trans (restrict_stageIso x E a₀ a₁ 0 (hs 0)).symm)
  · rw [reassoc_of% LanglandsSpectral.ChainPoint.pushRestrict_hom_fst,
      reassoc_of% (chain x E a₀ a₁).restrict_trans]
    exact congrArg (_ ≫ ·) (hb₁'.trans (restrict_stageIso x E a₀ a₁ 2 (hs 2)).symm)

end LanglandsTheory.TwoStepChains

end
