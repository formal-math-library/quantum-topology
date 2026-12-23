import Canon.Lemmas.LanglandsStatement.HeckeStackChains.CutMaps
import Canon.Lemmas.LanglandsStatement.HeckeStackChains.LinkedModifications
import Canon.Lemmas.SatakeTheory.HeckeKernel.FibreProducts

/-!
# The chains by which two Hecke colours act in turn are pairs of modifications

Over an operation with the module as output by which two Hecke colours act in turn, a chain on the
curve is a pair of modifications of which the second starts from the bundle where the first ends: a
point of the fibre product of two Hecke stacks over the stack of bundles.

## Main definitions

* `LanglandsStatement.HeckeStackChains.IsPairOfSteps`: two Hecke colours act in turn, at some labels
  and then at others.

## Main results

* `LanglandsStatement.HeckeStackChains.exists_isEquivalence_fiberProduct`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory ClassicalLanglands
  LanglandsStatement LanglandsSpectral LanglandsTheory.Hecke LanglandsTheory.SegalSquare DerivedGeometry
  SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel
open AlgebraicGeometry.SchemeTorsor (MapOver)

namespace LanglandsStatement.HeckeStackChains

section Nodes

variable {ρ : ModuleOperation.{u + 1}} {ι ι' : Type u} {l : ι → Fin ρ.tgt.size}
  {l' : ι' → Fin ρ.tgt.size}

/-- The cut before the last modification. -/
def beforeLast (ρ : ModuleOperation.{u + 1}) : GlobalCut ρ :=
  ⟨{ inputs := {a | ∃ b, ρ.hom.before a b}
     punctured := ∅
     inputs_subset := fun a ⟨b, h⟩ => (ρ.hom.acting_of_before a b h).1
     mem_of_before := fun _ b h _ => ⟨b, h⟩ }, rfl⟩

/-- Two Hecke colours act, the first at some labels and then the second at others. -/
structure IsPairOfSteps (l : ι → Fin ρ.tgt.size) (l' : ι' → Fin ρ.tgt.size) : Prop where
  exists_actingInputs : ∃ a b, ρ.hom.before a b ∧ ModuleOperation.actingInputs ρ = {a, b} ∧
    (∀ j, ModuleOperation.Reaches ρ a j ↔ j ∈ Set.range l) ∧
      ∀ j, ModuleOperation.Reaches ρ b j ↔ j ∈ Set.range l'

/-- The first of two colours is the one before the last modification. -/
theorem inputs_beforeLast {a b : Fin ρ.src.points.index.card} (h : ρ.hom.before a b)
    (hact : ModuleOperation.actingInputs ρ = {a, b}) : (beforeLast ρ).1.inputs = {a} := by
  refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨b, h⟩, fun c ⟨d, hcd⟩ => ?_⟩
  have hc : c ∈ ModuleOperation.actingInputs ρ := (ρ.hom.acting_of_before c d hcd).1
  have hd : d ∈ ModuleOperation.actingInputs ρ := (ρ.hom.acting_of_before c d hcd).2
  rw [hact] at hc hd
  rcases hc with rfl | rfl
  · rfl
  · rcases hd with rfl | rfl
    · exact absurd (ρ.hom.before_trans _ _ _ h hcd) (ρ.hom.before_irrefl _)
    · exact absurd hcd (ρ.hom.before_irrefl _)

namespace IsPairOfSteps

variable (h : IsPairOfSteps l l')
include h

/-- There are three cuts. -/
theorem eq_start_or (c : GlobalCut ρ) :
    c = GlobalCut.start ρ ∨ c = beforeLast ρ ∨ c = finish ρ := by
  obtain ⟨a, b, hab, hact, -, -⟩ := h.exists_actingInputs
  have hsub : c.1.inputs ⊆ {a, b} := c.1.inputs_subset.trans hact.le
  by_cases hb : b ∈ c.1.inputs
  · refine Or.inr (Or.inr (Subtype.ext (GlobalNode.ext (hsub.antisymm ?_ |>.trans hact.symm) c.2)))
    rintro _ (rfl | rfl)
    exacts [c.1.mem_of_before _ _ hab hb, hb]
  by_cases ha : a ∈ c.1.inputs
  · refine Or.inr (Or.inl (Subtype.ext (GlobalNode.ext
      (Eq.trans ?_ (inputs_beforeLast hab hact).symm) c.2)))
    exact Set.eq_singleton_iff_unique_mem.2 ⟨ha, fun x hx => (hsub hx).resolve_right fun e =>
      hb (Set.mem_singleton_iff.1 e ▸ hx)⟩
  · refine Or.inl (eq_start_of_inputs_eq_empty c (Set.eq_empty_of_forall_notMem fun x hx => ?_))
    rcases hsub hx with rfl | rfl
    exacts [ha hx, hb hx]

/-- The cut between the modifications restricts to the node off the labels of the first. -/
theorem beforeLast_le_offNode : (beforeLast ρ).1 ≤ offNode l := by
  obtain ⟨a, b, hab, hact, ha, -⟩ := h.exists_actingInputs
  refine ⟨Set.empty_subset _, fun x hx j hj => (ha j).1 ?_⟩
  by_cases hxa : x ∈ (beforeLast ρ).1.inputs
  · rw [inputs_beforeLast hab hact] at hxa
    exact Set.mem_singleton_iff.1 hxa ▸ hj
  · exact absurd (iff_of_false hxa fun h' => h'.elim) hx

/-- The end restricts to the node before the last modification off the labels of the second. -/
theorem finish_le : (finish ρ).1 ≤ withPunctured (beforeLast ρ).1 (Set.range l') := by
  obtain ⟨a, b, hab, hact, -, hb⟩ := h.exists_actingInputs
  refine ⟨Set.empty_subset _, fun x hx j hj => (hb j).1 ?_⟩
  have hx' : ¬ (x ∈ ModuleOperation.actingInputs ρ ↔ x ∈ (beforeLast ρ).1.inputs) := hx
  rw [inputs_beforeLast hab hact, hact] at hx'
  by_cases hxb : x = b
  · exact hxb ▸ hj
  · exact absurd ⟨fun e => e.resolve_right hxb, Or.inl⟩ hx'

/-- Each of the two colours makes one step. -/
theorem step {c n : GlobalNode ρ} {a : Fin ρ.src.points.index.card} (hc : c.punctured = ∅)
    (ha : a ∉ c.inputs) (hn : n.inputs = insert a c.inputs)
    (hp : n.punctured = {j | ModuleOperation.Reaches ρ a j}) :
    (⟨c, hc⟩ = GlobalCut.start ρ ∧ cutOf n = beforeLast ρ ∧ n.punctured = Set.range l) ∨
      ⟨c, hc⟩ = beforeLast ρ ∧ cutOf n = finish ρ ∧ n.punctured = Set.range l' := by
  obtain ⟨x, y, hxy, hact, hx, hy⟩ := h.exists_actingInputs
  have hsub : c.inputs ⊆ {x, y} := c.inputs_subset.trans hact.le
  have han : a ∈ n.inputs := hn.ge (Set.mem_insert a c.inputs)
  have hne : x ≠ y := fun e => ρ.hom.before_irrefl y (e ▸ hxy)
  rcases hact.le (n.inputs_subset han) with rfl | rfl
  · have hce : c.inputs = ∅ := Set.eq_empty_of_forall_notMem fun z hz => by
      rcases hsub hz with rfl | rfl
      exacts [ha hz, ha (c.mem_of_before _ _ hxy hz)]
    refine Or.inl ⟨eq_start_of_inputs_eq_empty ⟨c, hc⟩ hce, cutOf_eq ?_, hp.trans (Set.ext hx)⟩
    rw [hn, hce, inputs_beforeLast hxy hact]
    exact insert_empty_eq a
  · have hxc : x ∈ c.inputs :=
      (hn.le (n.mem_of_before _ _ hxy han)).resolve_left hne
    have hce : c.inputs = {x} := Set.eq_singleton_iff_unique_mem.2 ⟨hxc, fun z hz =>
      (hsub hz).resolve_right fun e => ha (Set.mem_singleton_iff.1 e ▸ hz)⟩
    refine Or.inr ⟨Subtype.ext (GlobalNode.ext (hce.trans (inputs_beforeLast hxy hact).symm) hc),
      cutOf_eq ?_, hp.trans (Set.ext hy)⟩
    rw [hn, hce]
    exact (Set.pair_comm _ _).trans hact.symm

end IsPairOfSteps

end Nodes

section Chains

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {ρ : ModuleOperation.{u + 1}} {ι ι' : Type u} [Fintype ι] [Fintype ι'] {l : ι → Fin ρ.tgt.size}
  {l' : ι' → Fin ρ.tgt.size} {R : CommAlgCat.{u} k} {x : Fin ρ.tgt.size → (testScheme R ⟶ X)}
  {S Q Q' W : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme R)}
  {M : SchemeTorsor (hopfGroup k H) ((wholeNode ρ).domain x)}

open Classical in
/-- The bundle at a cut of two modifications, with its map from one off all labels. -/
def pairBundle (s : MapOver (domainι x (wholeNode ρ)) M S)
    (q : MapOver (domainι x (wholeNode ρ)) M Q) (w : MapOver (domainι x (wholeNode ρ)) M W)
    (c : GlobalCut ρ) :
    Σ P : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme R), MapOver (domainι x (wholeNode ρ)) M P :=
  if c = GlobalCut.start ρ then ⟨S, s⟩ else if c = beforeLast ρ then ⟨Q, q⟩ else ⟨W, w⟩

/-- Three bundles under one off all labels, as bundles at the cuts of two modifications. -/
def pairData (s : MapOver (domainι x (wholeNode ρ)) M S) (q : MapOver (domainι x (wholeNode ρ)) M Q)
    (w : MapOver (domainι x (wholeNode ρ)) M W) : CutData X H x where
  top := M
  bundle c := (pairBundle s q w c).1
  toBundle c := (pairBundle s q w c).2

omit [IsSmoothProjectiveCurve X.hom] [Fintype ι] [Fintype ι'] in
/-- The bundles at the three cuts are the given ones. -/
theorem exists_pairData (h : IsPairOfSteps l l') (s : MapOver (domainι x (wholeNode ρ)) M S)
    (q : MapOver (domainι x (wholeNode ρ)) M Q) (w : MapOver (domainι x (wholeNode ρ)) M W) :
    (∃ e : MapOver (𝟙 _) ((pairData s q w).bundle (GlobalCut.start ρ)) S,
        ((pairData s q w).toBundle (GlobalCut.start ρ)).hom ≫ e.hom = s.hom) ∧
      (∃ e : MapOver (𝟙 _) ((pairData s q w).bundle (beforeLast ρ)) Q,
        ((pairData s q w).toBundle (beforeLast ρ)).hom ≫ e.hom = q.hom) ∧
      ∃ e : MapOver (𝟙 _) ((pairData s q w).bundle (finish ρ)) W,
        ((pairData s q w).toBundle (finish ρ)).hom ≫ e.hom = w.hom := by
  obtain ⟨a, b, hab, hact, -, -⟩ := h.exists_actingInputs
  have hne : a ≠ b := fun e => ρ.hom.before_irrefl b (e ▸ hab)
  have h₁ : beforeLast ρ ≠ GlobalCut.start ρ := fun e => by
    have : a ∈ (beforeLast ρ).1.inputs := ⟨b, hab⟩
    rw [e] at this
    exact this
  have h₂ : finish ρ ≠ GlobalCut.start ρ := fun e => by
    have : a ∈ (finish ρ).1.inputs := hact.ge (Or.inl rfl)
    rw [e] at this
    exact this
  have h₃ : finish ρ ≠ beforeLast ρ := fun e => by
    have : b ∈ (finish ρ).1.inputs := hact.ge (Or.inr rfl)
    rw [e, inputs_beforeLast hab hact] at this
    exact hne (Set.mem_singleton_iff.1 this).symm
  exact ⟨exists_mapOver_of_sigma_eq (if_pos rfl),
    exists_mapOver_of_sigma_eq ((if_neg h₁).trans (if_pos rfl)),
    exists_mapOver_of_sigma_eq ((if_neg h₂).trans (if_neg h₃))⟩

/- Properness is assumed by itself, so that the chain has it as a variable. -/
set_option linter.overlappingInstances false

/-- **Two modifications are those of a chain** when the second starts from the bundle where the
first ends. -/
theorem exists_chain_of_pair [IsProper X.hom] [IsAlgClosed k] (h : IsPairOfSteps l l')
    (β : S.pullback (offLabels l x) ≅ Q.pullback (offLabels l x))
    (γ : Q'.pullback (offLabels l' x) ≅ W.pullback (offLabels l' x))
    (u : MapOver (X ◁ testHom (𝟙 R)) Q' Q) :
    ∃ (T : CutData X H x) (r : ∀ {n n' : GlobalNode ρ} (h : n ≤ n'),
        MapOver (GlobalNode.restrictDomain x h) (T.nodeTorsor n') (T.nodeTorsor n))
      (hr : IsRestriction T @r)
      (g : (⟨R, fun i => x (l i), S, Q, β⟩ : HeckePoint X (hopfGroup k H) ι) ⟶
        chainPoint (A := T.chainOf @r hr) (d := GlobalCut.start ρ) (c := beforeLast ρ)
          (start_le_offNode l) h.beforeLast_le_offNode subset_rfl)
      (g' : (⟨R, fun i => x (l' i), Q', W, γ⟩ : HeckePoint X (hopfGroup k H) ι') ⟶
        chainPoint (A := T.chainOf @r hr) (d := beforeLast ρ) (c := finish ρ)
          (cutUnder_le (withPunctured (beforeLast ρ).1 (Set.range l'))) h.finish_le subset_rfl),
      HeckePoint.Hom.map g = 𝟙 R ∧ HeckePoint.Hom.map g' = 𝟙 R ∧
        (HeckePoint.Hom.target g).hom = (HeckePoint.Hom.source g').hom ≫ u.hom := by
  have hu : X ◁ testHom (𝟙 R) = 𝟙 (X ⊗ testScheme R) := by simp [testHom]
  let q : MapOver (domainι x (wholeNode ρ)) (Q'.pullback (domainι x (wholeNode ρ))) Q' :=
    MapOver.ofPullback Q' _
  let w : MapOver (domainι x (wholeNode ρ)) (Q'.pullback (domainι x (wholeNode ρ))) W :=
    (stepTop γ).compOver (MapOver.ofPullback W _) (topToStep_ι l' x)
  let v : MapOver (domainι x (wholeNode ρ)) (Q'.pullback (domainι x (wholeNode ρ))) Q :=
    q.compOver u ((congrArg (_ ≫ ·) hu).trans (Category.comp_id _))
  let v' := (MapOver.ofPullback Q (offLabels l x)).lift v (topToStep l x) (topToStep_ι l x)
  let t := v'.compOver (MapOver.ofIso β.symm) (Category.comp_id _)
  let s : MapOver (domainι x (wholeNode ρ)) (Q'.pullback (domainι x (wholeNode ρ))) S :=
    t.compOver (MapOver.ofPullback S _) (topToStep_ι l x)
  obtain ⟨⟨e₀, he₀⟩, ⟨e₁, he₁⟩, ⟨e₂, he₂⟩⟩ := exists_pairData h s q w
  let T := pairData s q w
  have m₁ : Modifies T β e₀ (e₁.compOver u ((Category.id_comp _).trans hu)) := by
    have hβ : β.inv.hom ≫ β.hom.hom = 𝟙 _ := by
      rw [← SchemeTorsor.comp_hom, β.inv_hom_id, SchemeTorsor.id_hom]
    have ht : t.hom ≫ β.hom.hom = v'.hom :=
      (Category.assoc _ _ _).trans ((congrArg (v'.hom ≫ ·) hβ).trans (Category.comp_id _))
    refine ⟨t, he₀, ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ u.hom) he₁)).trans ?_⟩
    exact (MapOver.lift_hom_fst (MapOver.ofPullback Q (offLabels l x)) v (topToStep l x)
      (topToStep_ι l x)).symm.trans ((congrArg (· ≫ Q.pullbackFst (offLabels l x)) ht).symm.trans
        (Category.assoc _ _ _))
  have m₂ : Modifies T γ e₁ e₂ :=
    ⟨stepSource l' Q', he₁.trans (stepSource_fst l' Q').symm, he₂.trans (stepTop_fst γ)⟩
  obtain ⟨r, hr⟩ := T.exists_isRestriction fun c n a hc ha hn hp => by
    rcases h.step hc ha hn hp with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩
    · obtain ⟨e', he'⟩ : ∃ e' : MapOver (𝟙 _) (T.bundle (cutOf n)) Q, Modifies T β e₀ e' := by
        rw [h₂]
        exact ⟨_, m₁⟩
      exact h₁ ▸ he'.linked h₃.ge
    · obtain ⟨e', he'⟩ : ∃ e' : MapOver (𝟙 _) (T.bundle (cutOf n)) W, Modifies T γ e₁ e' := by
        rw [h₂]
        exact ⟨_, m₂⟩
      exact h₁ ▸ he'.linked h₃.ge
  obtain ⟨g, hg, -, hgt⟩ := m₁.exists_hom hr (start_le_offNode l) h.beforeLast_le_offNode
    subset_rfl subset_rfl (T.topMap_fromNode (GlobalCut.start ρ).1)
    (T.topMap_fromNode (beforeLast ρ).1)
  obtain ⟨g', hg', hgs, -⟩ := m₂.exists_hom hr
    (cutUnder_le (withPunctured (beforeLast ρ).1 (Set.range l'))) h.finish_le subset_rfl subset_rfl
    (T.topMap_fromNode (beforeLast ρ).1) (T.topMap_fromNode (finish ρ).1)
  refine ⟨T, @r, hr, g, g', hg, hg', hgt.trans (Eq.trans ?_ (congrArg (· ≫ u.hom) hgs).symm)⟩
  exact (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm

end Chains

section Equivalence

open DerivedGeometry.ClassicalPrestack (fiberProduct FiberProductPoint)

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {ρ : ModuleOperation.{u + 1}} {ι ι' : Type u} [Fintype ι] [Fintype ι'] {l : ι → Fin ρ.tgt.size}
  {l' : ι' → Fin ρ.tgt.size} (h : IsPairOfSteps l l')

variable (X H) in
/-- The two modifications of a chain. -/
def toPair : (curveFibre X (hopfGroup k H) ρ).toBasedCategory ⥤ᵇ
    (fiberProduct (heckeModified X (hopfGroup k H) ι)
      (heckeSource X (hopfGroup k H) ι')).toBasedCategory :=
  pairLift (modification X (hopfGroup k H) (start_le_offNode l) h.beforeLast_le_offNode subset_rfl)
    (modification X (hopfGroup k H) (cutUnder_le (withPunctured (beforeLast ρ).1 (Set.range l')))
      h.finish_le subset_rfl) (𝟙 (cutFunctor (beforeLast ρ)))

variable [IsAlgClosed k]

/-- A morphism of chains is determined by those of its modifications. -/
theorem faithful_toPair : (toPair X H h).toFunctor.Faithful where
  map_injective e := (faithful_modification (start_le_offNode l) h.beforeLast_le_offNode
    subset_rfl).map_injective (congrArg FiberProductPoint.Hom.fst e)

/-- Every pair of morphisms of the two modifications is that of one of chains. -/
theorem full_toPair (hl : ∀ j, j ∈ Set.range l ∨ j ∈ Set.range l') :
    (toPair X H h).toFunctor.Full where
  map_surjective {a b} m := by
    have hop : a.1.operation = b.1.operation := (operation_eq a).trans (operation_eq b).symm
    have hm : (heckeModified X (hopfGroup k H) ι).map m.fst =
        (heckeSource X (hopfGroup k H) ι').map m.snd :=
      (Category.comp_id _).symm.trans (m.w.trans (Category.id_comp _))
    have key : ∀ c : GlobalCut ρ, cutAt a c = (cutAt b c).lift (eqToHom hop) := fun c => by
      rw [cutAt, cutAt, lift_lift, eqToHom_trans]
    have key' : ∀ N : GlobalNode ρ, nodeAt a N = (nodeAt b N).lift (eqToHom hop) := fun N => by
      rw [← GlobalNode.lift_comp, eqToHom_trans]
    have hcuts : ∀ c : GlobalCut b.1.operation, c = cutAt b (GlobalCut.start ρ) ∨
        c = cutAt b (beforeLast ρ) ∨ c = cutAt b (finish ρ) := fun c => by
      obtain ⟨d, rfl⟩ := exists_cutAt_eq b c
      rcases h.eq_start_or d with rfl | rfl | rfl
      exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]
    have hlab : ∀ j, labelAt a j = ModuleOperation.labelMap (eqToHom hop) (labelAt b j) := fun j =>
      congrArg (fun f => ModuleOperation.labelMap f j) (eqToHom_trans hop (operation_eq b)).symm
    have hp : ∀ i, b.1.points i = testHom (HeckePoint.Hom.map m.fst) ≫
        a.1.points (ModuleOperation.labelMap (eqToHom hop) i) := by
      intro i
      obtain ⟨j, rfl⟩ := labelAt_surjective b i
      rcases hl j with ⟨i', rfl⟩ | ⟨i', rfl⟩
      · exact (HeckePoint.Hom.points_eq m.fst i').trans
          (congrArg (fun n => _ ≫ a.1.points n) (hlab _))
      · have e : HeckePoint.Hom.map m.snd = HeckePoint.Hom.map m.fst :=
          (congrArg BunPoint.Hom.map hm).symm
        exact (HeckePoint.Hom.points_eq m.snd i').trans ((congrArg (fun n => _ ≫ a.1.points n)
          (hlab _)).trans (congrArg (fun z => testHom z ≫ a.1.points _) e))
    obtain ⟨f, hf, hf'⟩ := exists_chainHom_of_two (eqToHom hop) hcuts (key _) (key _) (key _)
      (key' _) (key' _) (by rintro _ ⟨i, rfl⟩; exact ⟨l i, ⟨i, rfl⟩, rfl⟩)
      (by rintro _ ⟨i, rfl⟩; exact ⟨l' i, ⟨i, rfl⟩, rfl⟩) m.fst m.snd hm hp
    let φ : a ⟶ b := ⟨f, IsHomLift.of_fac' _ _ _ a.2 b.2 (hf.trans (by simp; rfl))⟩
    have e := hf' (congrArg Subtype.val (cutAt_lift φ _)).le
      (congrArg Subtype.val (cutAt_lift φ _)).le (congrArg Subtype.val (cutAt_lift φ _)).le
      (nodeAt_lift φ _).le (nodeAt_lift φ _).le (fun i => labelAt_eq φ (l i))
      fun i => labelAt_eq φ (l' i)
    exact ⟨φ, FiberProductPoint.Hom.ext e.1 e.2⟩

omit [IsAlgClosed k] in
/-- Morphisms to the points of two modifications of a chain at equal cuts. -/
theorem exists_homs_of_eq {A : GlobalChain.{u, u + 1} X (hopfGroup k H)}
    {m n : ι → Fin A.operation.tgt.size} {m' n' : ι' → Fin A.operation.tgt.size}
    {d c e d' c' e' : GlobalCut A.operation} {N M N' M' : GlobalNode A.operation} (ed : d' = d)
    (ec : c' = c) (ee : e' = e) (eN : N' = N) (eM : M' = M) (em : n = m) (em' : n' = m')
    {hd : d.1 ≤ N} {hc : c.1 ≤ N} {hl : N.punctured ⊆ Set.range m} {hc' : c.1 ≤ M} {he : e.1 ≤ M}
    {hl' : M.punctured ⊆ Set.range m'} (kd : d'.1 ≤ N') (kc : c'.1 ≤ N')
    (kl : N'.punctured ⊆ Set.range n) (kc' : c'.1 ≤ M') (ke : e'.1 ≤ M')
    (kl' : M'.punctured ⊆ Set.range n') {P : HeckePoint X (hopfGroup k H) ι}
    {P' : HeckePoint X (hopfGroup k H) ι'} {φ : P.algebra ⟶ A.algebra} {φ' : P'.algebra ⟶ A.algebra}
    {u : P'.source.tot ⟶ P.target.tot}
    (h : ∃ (g : P ⟶ chainPoint hd hc hl) (g' : P' ⟶ chainPoint hc' he hl'),
      HeckePoint.Hom.map g = φ ∧ HeckePoint.Hom.map g' = φ' ∧
        (HeckePoint.Hom.target g).hom = (HeckePoint.Hom.source g').hom ≫ u) :
    ∃ (g : P ⟶ chainPoint kd kc kl) (g' : P' ⟶ chainPoint kc' ke kl'),
      HeckePoint.Hom.map g = φ ∧ HeckePoint.Hom.map g' = φ' ∧
        (HeckePoint.Hom.target g).hom = (HeckePoint.Hom.source g').hom ≫ u := by
  subst ed ec ee eN eM em em'
  exact h

/-- Every pair of modifications is that of a chain. -/
theorem essSurj_toPair (hl : Function.Bijective (Sum.elim l l')) :
    (toPair X H h).toFunctor.EssSurj where
  mem_essImage := by
    let Y := fiberProduct (heckeModified X (hopfGroup k H) ι) (heckeSource X (hopfGroup k H) ι')
    rintro ⟨⟨R, x₁, S, Q, β⟩, ⟨R', x₂, Q', W, γ⟩, iso, hiso⟩
    obtain rfl : R' = R := FiberProductPoint.base_eq
      (⟨⟨R, x₁, S, Q, β⟩, ⟨R', x₂, Q', W, γ⟩, iso, hiso⟩ : Y.obj)
    obtain ⟨x, rfl, rfl⟩ := exists_joined_tuple hl x₁ x₂
    have hmap : BunPoint.Hom.map iso.hom = 𝟙 R' := by
      have e := @IsHomLift.fac' _ _ _ _ (bunStack X (hopfGroup k H)).p _ _ _ _ _ iso.hom hiso
      exact e.trans (by simp; rfl)
    obtain ⟨u, hu⟩ : ∃ u : MapOver (X ◁ testHom (𝟙 R')) Q' Q,
        u.hom = (BunPoint.Hom.torsor iso.hom).hom := by
      rw [← hmap]
      exact ⟨_, rfl⟩
    obtain ⟨T, r, hr, g, g', hg, hg', hm⟩ := exists_chain_of_pair h β γ u
    let a : (curveFibre X (hopfGroup k H) ρ).obj := ⟨T.chainOf @r hr, rfl⟩
    obtain ⟨p, p', hp, hp', hpm⟩ := exists_homs_of_eq (A := T.chainOf @r hr)
      (lift_id (GlobalCut.start ρ)) (lift_id (beforeLast ρ)) (lift_id (finish ρ))
      (GlobalNode.lift_id (offNode l))
      (GlobalNode.lift_id (withPunctured (beforeLast ρ).1 (Set.range l'))) rfl rfl
      (GlobalNode.lift_monotone (eqToHom (operation_eq a)) (start_le_offNode l))
      (GlobalNode.lift_monotone _ h.beforeLast_le_offNode) (nodeAt_punctured_subset subset_rfl a)
      (GlobalNode.lift_monotone _ (cutUnder_le (withPunctured (beforeLast ρ).1 (Set.range l'))))
      (GlobalNode.lift_monotone _ h.finish_le) (nodeAt_punctured_subset subset_rfl a)
      ⟨g, g', hg, hg', hm⟩
    have hw : (heckeModified X (hopfGroup k H) ι).map p ≫
        𝟙 ((cutFunctor (beforeLast ρ)).obj a) =
          iso.hom ≫ (heckeSource X (hopfGroup k H) ι').map p' :=
      (Category.comp_id _).trans (BunPoint.Hom.ext
        (hp.trans (((Category.comp_id _).symm.trans (congrArg (_ ≫ ·) hp'.symm)).trans
          (congrArg (· ≫ _) hmap.symm))) (hpm.trans (congrArg (_ ≫ ·) hu)))
    let m : (⟨⟨R', fun i => x (l i), S, Q, β⟩, ⟨R', fun i => x (l' i), Q', W, γ⟩, iso, hiso⟩ :
        Y.obj) ⟶ (toPair X H h).obj a := ⟨p, p', hw⟩
    have : Y.p.IsHomLift (𝟙 R') m := IsHomLift.of_fac' _ _ _ rfl rfl (hp.trans (by simp; rfl))
    have := LanglandsTheory.BunPicard.isIso_of_isHomLift_id Y m (R := R')
    exact ⟨a, ⟨(@asIso _ _ _ _ m this).symm⟩⟩

include h in
/-- **The chains by which two Hecke colours act in turn are the fibre product of two Hecke stacks**
over the stack of bundles: the first modification, at some of the points, ends where the second one,
at the others, starts. -/
theorem exists_isEquivalence_fiberProduct (hl : Function.Bijective (Sum.elim l l')) :
    ∃ F : (curveFibre X (hopfGroup k H) ρ).toBasedCategory ⥤ᵇ
        (fiberProduct (heckeModified X (hopfGroup k H) ι)
          (heckeSource X (hopfGroup k H) ι')).toBasedCategory,
      F.toFunctor.IsEquivalence ∧
        F.comp ((ClassicalPrestack.fiberProductFst _ _).comp (heckeSource X (hopfGroup k H) ι)) =
          cutFunctor (GlobalCut.start ρ) ∧
        F.comp ((ClassicalPrestack.fiberProductSnd _ _).comp (heckeModified X (hopfGroup k H) ι')) =
          cutFunctor (finish ρ) ∧
        F.comp ((ClassicalPrestack.fiberProductFst _ _).comp (heckePoints X (hopfGroup k H) ι)) =
          (tupleFunctor X (hopfGroup k H) ρ).comp (pointsStackMap X fun i => ⟨l i⟩) ∧
        F.comp ((ClassicalPrestack.fiberProductSnd _ _).comp (heckePoints X (hopfGroup k H) ι')) =
          (tupleFunctor X (hopfGroup k H) ρ).comp (pointsStackMap X fun i => ⟨l' i⟩) :=
  ⟨toPair X H h,
    { faithful := faithful_toPair h
      full := full_toPair h fun j => by
        obtain ⟨i | i, rfl⟩ := hl.2 j
        exacts [Or.inl ⟨i, rfl⟩, Or.inr ⟨i, rfl⟩]
      essSurj := essSurj_toPair h hl }, rfl, rfl, rfl, rfl⟩

end Equivalence

end LanglandsStatement.HeckeStackChains

end
