import Canon.LanglandsStatement.GlobalCut
import Canon.LanglandsStatement.HeckeActionOperad.ModuleObject

/-!
# Maps of operations that the nodes cannot see

A map to a part of an operation with the module as output is node bijective when the nodes of the
part are those of the whole with their order and the labels of the modules correspond.  So it is
when no colour acts and the labels correspond, as along an operation that forgets colours.  The
maps between parts of such an operation are then identities or node bijective.

## Main definitions and results

* `LanglandsTheory.IsNodeBijective`, with `LanglandsTheory.IsNodeBijective.nodeBack`,
  `LanglandsTheory.IsNodeBijective.of_actingInputs_eq_empty`.
* `LanglandsTheory.KeepsNodes`: identities and node bijective arrows of operations.
* `LanglandsTheory.keepsNodes_subOperation`: the maps between parts of an operation that forgets
  colours keep the nodes.
-/

universe w

open CategoryTheory InfinityCat LanglandsStatement LanglandsStatement.HeckeActionOperad
  LanglandsStatement.ModuleOperation

noncomputable section

namespace LanglandsTheory

variable {ρ ρ' : ModuleOperation.{w}}

/-- The nodes of the part are those of the whole and the labels correspond. -/
structure IsNodeBijective (o : ρ ⟶ ρ') : Prop where
  /-- The nodes correspond. -/
  bijective_lift : Function.Bijective (GlobalNode.lift o)
  /-- Their order is the same. -/
  le_of_lift_le : ∀ {n m : GlobalNode ρ'}, n.lift o ≤ m.lift o → n ≤ m
  /-- The labels correspond. -/
  bijective_labelMap : Function.Bijective (labelMap o)

namespace IsNodeBijective

variable {o : ρ ⟶ ρ'} (h : IsNodeBijective o)

/-- The node of the part over a node of the whole. -/
def nodeBack (n : GlobalNode ρ) : GlobalNode ρ' :=
  (Equiv.ofBijective _ h.bijective_lift).symm n

@[simp]
theorem lift_nodeBack (n : GlobalNode ρ) : (h.nodeBack n).lift o = n :=
  Equiv.apply_symm_apply (Equiv.ofBijective _ h.bijective_lift) n

@[simp]
theorem nodeBack_lift (n : GlobalNode ρ') : h.nodeBack (n.lift o) = n :=
  Equiv.symm_apply_apply (Equiv.ofBijective _ h.bijective_lift) n

theorem nodeBack_monotone : Monotone h.nodeBack := fun n m hnm =>
  h.le_of_lift_le (by rwa [h.lift_nodeBack, h.lift_nodeBack])

/-- The label of the part over a label of the whole. -/
def labelBack (j : Fin ρ.tgt.size) : Fin ρ'.tgt.size :=
  (Equiv.ofBijective _ h.bijective_labelMap).symm j

@[simp]
theorem labelMap_labelBack (j : Fin ρ.tgt.size) : labelMap o (h.labelBack j) = j :=
  Equiv.apply_symm_apply (Equiv.ofBijective _ h.bijective_labelMap) j

@[simp]
theorem labelBack_labelMap (i : Fin ρ'.tgt.size) : h.labelBack (labelMap o i) = i :=
  Equiv.symm_apply_apply (Equiv.ofBijective _ h.bijective_labelMap) i

/-- The punctured labels of the node of the part lie over those of the node of the whole. -/
theorem labelMap_mem {n : GlobalNode ρ} {i : Fin ρ'.tgt.size}
    (hi : i ∈ (h.nodeBack n).punctured) : labelMap o i ∈ n.punctured :=
  (congrArg GlobalNode.punctured (h.lift_nodeBack n)).le ⟨i, hi, rfl⟩

/-- The cut of the part over a cut of the whole. -/
def cutBack (D : GlobalCut ρ) : GlobalCut ρ' :=
  ⟨h.nodeBack D.1, Set.eq_empty_iff_forall_notMem.2 fun _ hi =>
    (Set.eq_empty_iff_forall_notMem.1 D.2) _ (h.labelMap_mem hi)⟩

theorem lift_cutBack (D : GlobalCut ρ) : (h.cutBack D).lift o = D :=
  Subtype.ext (h.lift_nodeBack D.1)

theorem cutBack_lift (c : GlobalCut ρ') : h.cutBack (c.lift o) = c :=
  Subtype.ext (h.nodeBack_lift c.1)

/-- **Without acting colours the nodes are the sets of punctured labels**, so a map along which
the labels correspond is node bijective. -/
theorem of_actingInputs_eq_empty (o : ρ ⟶ ρ') (hρ : actingInputs ρ = ∅)
    (hρ' : actingInputs ρ' = ∅) (hl : Function.Bijective (labelMap o)) : IsNodeBijective o := by
  have hin : ∀ {σ : ModuleOperation.{w}} (_ : actingInputs σ = ∅) (n : GlobalNode σ),
      n.inputs = ∅ := fun hσ n => Set.subset_empty_iff.1 (hσ ▸ n.inputs_subset)
  refine ⟨⟨fun n m e => ?_, fun n => ?_⟩, fun {n m} hnm => ⟨?_, fun a ha => ?_⟩, hl⟩
  · refine GlobalNode.ext ((hin hρ' n).trans (hin hρ' m).symm) ?_
    exact hl.1.image_injective (congrArg GlobalNode.punctured e)
  · refine ⟨⟨∅, labelMap o ⁻¹' n.punctured, Set.empty_subset _, fun _ _ _ h => h.elim⟩, ?_⟩
    exact GlobalNode.ext ((hin hρ _).trans (hin hρ n).symm) (Set.image_preimage_eq _ hl.2)
  · exact (Set.image_subset_image_iff hl.1).1 hnm.1
  · rw [hin hρ' n, hin hρ' m] at ha
    exact absurd Iff.rfl ha

end IsNodeBijective

/-- An arrow of operations keeps the nodes: it is an identity or a node bijective map of
operations with the module as output. -/
def KeepsNodes (a : Arrow (Operation HeckeActionOperad.toFinPtd.{w})) : Prop :=
  (∃ σ, a = Arrow.mk (𝟙 σ)) ∨
    ∃ (σ σ' : ModuleOperation.{w}) (o : σ ⟶ σ'), IsNodeBijective o ∧
      a = Arrow.mk (ModuleOperation.toOperation.map o)

/-- A map between parts over the same levels is an identity. -/
theorem keepsNodes_of_levels {n : ℕ} {σ : ComposableArrows HeckeActionOperad.{w} n}
    {x y : SubOperation HeckeActionOperad.toFinPtd σ} (g : x ⟶ y) (hf : x.first = y.first)
    (hl : y.last = x.last) : KeepsNodes (Arrow.mk ((SubOperation.toOperation σ).map g)) := by
  obtain ⟨i, l, j, hil, hlj, r⟩ := x
  obtain ⟨i', l', j', hil', hlj', r'⟩ := y
  obtain rfl : i = i' := hf
  obtain rfl : j' = j := hl
  obtain rfl : r' = r := by
    have h := g.map_root
    rw [show homOfLE g.last_le = 𝟙 _ from rfl, σ.map_id, positionMap_id] at h
    exact Option.some_injective _ h
  refine Or.inl ⟨(SubOperation.toOperation σ).obj ⟨i, l, j', hil, hlj, r'⟩,
    congrArg Arrow.mk (?_ : (SubOperation.toOperation σ).map g = 𝟙 _)⟩
  exact Operation.Hom.ext (σ.map_id _) (σ.map_id _)

variable {X : HeckeActionOperad.{w}} {t : ℕ} (f : X ⟶ moduleObject t)
  (hact : ∀ a, f.act a = none) (hscalars : ∀ i, f.scalars i ≠ MarkedPos.marked ())

include hact hscalars in
/-- Only the module goes to the module. -/
theorem eq_modulePosition_of_positionsMap (p : Fin X.positions) (q : Fin (moduleObject.{w} t).positions)
    (h : positionsMap f p = some q) : p = modulePosition X := by
  induction p using Fin.addCases with
  | left a =>
    simp only [positionsMap, Fin.addCases_left, hact a, Option.isSome_none, Bool.false_eq_true,
      if_false] at h
    rcases hb : f.points.index a with _ | b
    · rw [hb] at h
      exact nomatch h
    · exact Fin.elim0 b
  | right i =>
    induction i using Fin.lastCases with
    | last => rfl
    | cast j =>
      simp only [positionsMap, Fin.addCases_right, MarkedPos.keepMap, Fin.lastCases_castSucc] at h
      rcases hj : f.scalars j with _ | a | c
      · rw [hj] at h
        exact nomatch h
      · exact absurd hj (hscalars j)
      · exact Fin.elim0 c

include hact hscalars in
/-- **The maps between parts of an operation that forgets colours keep the nodes.** -/
theorem keepsNodes_subOperation (hlabel : Function.Bijective f.label)
    {x y : SubOperation HeckeActionOperad.toFinPtd (ComposableArrows.mk₁ f)} (g : x ⟶ y) :
    KeepsNodes (Arrow.mk ((SubOperation.toOperation (ComposableArrows.mk₁ f)).map g)) := by
  by_cases hlev : x.first = y.first ∧ y.last = x.last
  · exact keepsNodes_of_levels g hlev.1 hlev.2
  obtain ⟨i, l, j, hil, hlj, r⟩ := x
  obtain ⟨i', l', j', hil', hlj', r'⟩ := y
  obtain rfl : i = 0 := by
    refine (Fin.exists_fin_two.1 ⟨i, rfl⟩).elim id fun e => ?_
    exact absurd ⟨le_antisymm g.first_le (e ▸ Fin.le_last i'),
      le_antisymm g.last_le ((le_of_le_of_eq (Fin.le_last j) e.symm).trans
        (g.first_le.trans (hil'.trans hlj')))⟩ hlev
  obtain rfl : j = 1 := by
    refine (Fin.exists_fin_two.1 ⟨j, rfl⟩).elim (fun e => ?_) id
    exact absurd ⟨le_antisymm g.first_le ((hil'.trans hlj').trans (g.last_le.trans e.le)),
      le_antisymm g.last_le (e.le.trans (Fin.zero_le _))⟩ hlev
  obtain rfl : r = modulePosition (moduleObject.{w} t) :=
    Subsingleton.elim (α := Fin 1) r _
  obtain rfl : r' = modulePosition ((ComposableArrows.mk₁ f).obj j') := by
    fin_cases j'
    · exact eq_modulePosition_of_positionsMap f hact hscalars r' _ g.map_root
    · exact Subsingleton.elim (α := Fin 1) r' _
  let σ : ModuleOperation.{w} := ⟨X, moduleObject t, f⟩
  let σ' : ModuleOperation.{w} := ⟨(ComposableArrows.mk₁ f).obj i',
    (ComposableArrows.mk₁ f).obj j', (ComposableArrows.mk₁ f).map (homOfLE (hil'.trans hlj'))⟩
  let o : σ ⟶ σ' := (SubOperation.toOperation (ComposableArrows.mk₁ f)).map g
  refine Or.inr ⟨σ, σ', o, IsNodeBijective.of_actingInputs_eq_empty o ?_ ?_ ?_, rfl⟩
  · exact Set.eq_empty_iff_forall_notMem.2 fun a ha => by
      obtain ⟨ha, -⟩ := ha
      rw [show σ.hom.act a = none from hact a] at ha
      exact nomatch ha
  · refine Set.eq_empty_iff_forall_notMem.2 fun a ha => ?_
    obtain ⟨ha, -⟩ := ha
    fin_cases i' <;> fin_cases j'
    · exact nomatch ha
    · exact nomatch (congrArg Option.isSome (hact a)).symm.trans ha
    · exact absurd (hil'.trans hlj') (by decide)
    · exact nomatch ha
  · fin_cases j'
    · exact hlabel
    · exact Function.bijective_id

end LanglandsTheory

end
