import Canon.LanglandsStatement.SatakeFunctor.RootSet

/-!
# Parts with the same nodes and runs

A map to a part of an operation whose labels are those of the whole and whose Hecke inputs have
one input of the whole over each has the same nodes and the same runs, with their splittings.

## Main definitions

* `LanglandsTheory.Hecke.IsBijectivePart`: maps with the same labels, nodes and runs.

## Main results

* `LanglandsTheory.Hecke.isBijectivePart_of_inputs`: the criterion.
-/

universe w

open CategoryTheory InfinityCat LanglandsStatement LanglandsStatement.FactorisationOperation

namespace LanglandsTheory.Hecke

variable {ρ ρ' : FactorisationOperation.{w}}

/-- A map to a part with the same labels and clusters, under which nodes, their order, runs and
their splittings correspond. -/
structure IsBijectivePart (o : ρ ⟶ ρ') : Prop where
  /-- The labels correspond. -/
  bijective_labelMap : Function.Bijective (labelMap o)
  /-- Labels of one cluster of the part are in one cluster. -/
  cluster : ∀ i j, (colour ρ').cluster i j → (colour ρ).cluster (labelMap o i) (labelMap o j)
  /-- Every node lies over one of the part. -/
  exists_lift : ∀ n : ChainNode ρ, ∃ m : ChainNode ρ', m.lift o = n
  /-- The lift reflects restriction. -/
  le_of_lift_le : ∀ {n m : ChainNode ρ'}, n.lift o ≤ m.lift o → n ≤ m
  /-- Every run lies over one of the part. -/
  exists_comap : ∀ D : RootSet ρ, ∃ D' : RootSet ρ', RootSet.IsComap o D D'
  /-- The splittings are those of the part. -/
  isSplit : ∀ {D₁ D₂ D₃ : RootSet ρ} {E₁ E₂ E₃ : RootSet ρ'}, RootSet.IsSplit D₁ D₂ D₃ →
    RootSet.IsComap o D₁ E₁ → RootSet.IsComap o D₂ E₂ → RootSet.IsComap o D₃ E₃ →
      RootSet.IsSplit E₁ E₂ E₃

section Criterion

variable {o : ρ ⟶ ρ'}

/-- Every Hecke input of a part has, at each of its labels, an input of the whole over it. -/
theorem exists_above {a' : Fin ρ'.src.index.card} (ha' : a' ∈ heckeInputs ρ')
    (i' : (ρ'.src.colour a').Label) :
    ∃ a ∈ heckeInputs ρ, ∃ (h : o.pre.index a = some a') (i : (ρ.src.colour a).Label),
      o.pre.label a a' h i = i' := by
  obtain ⟨a, h, i, hk, e⟩ := o.pre.exists_eq_label a' ha'.1 i'
  exact ⟨a, inputsBelow_subset ⟨hk, a', trivial, h, ha'.2⟩, h, i, e⟩

/-- An input over a Hecke input of the part reaches the image of a label that this reaches, when it
is the only one over it. -/
theorem reaches_above
    (hinj : ∀ {a b a'}, a ∈ heckeInputs ρ → b ∈ heckeInputs ρ → o.pre.index a = some a' →
      o.pre.index b = some a' → a = b)
    {a : Fin ρ.src.index.card} {a' : Fin ρ'.src.index.card} (ha : a ∈ heckeInputs ρ)
    (h : o.pre.index a = some a') (ha' : a' ∈ heckeInputs ρ') {j : Label ρ'}
    (hj : Reaches ρ' a' j) : Reaches ρ a (labelMap o j) := by
  obtain ⟨hρ', i', rfl⟩ := hj
  obtain ⟨b, hb, hbf, i, rfl⟩ := exists_above (o := o) ha' i'
  obtain rfl := hinj ha hb h hbf
  exact ⟨ha.2, i, label_eq hbf hρ' ha.2 i⟩

variable
  (hinj : ∀ {a b a'}, a ∈ heckeInputs ρ → b ∈ heckeInputs ρ → o.pre.index a = some a' →
    o.pre.index b = some a' → a = b)
  (hcluster : ∀ i j, (colour ρ').cluster i j → (colour ρ).cluster (labelMap o i) (labelMap o j))

include hinj hcluster in
/-- Inputs over compared inputs are compared in the same way. -/
theorem precedes_above {a b : Fin ρ.src.index.card} {a' b' : Fin ρ'.src.index.card}
    (ha : a ∈ heckeInputs ρ) (hb : b ∈ heckeInputs ρ) (haf : o.pre.index a = some a')
    (hbf : o.pre.index b = some b') (h : Precedes ρ' a' b') : Precedes ρ a b := by
  obtain ⟨ha', hb'⟩ := mem_heckeInputs_of_precedes h
  obtain ⟨j, hj⟩ := h
  obtain ⟨⟨-, hρa, ia, hia⟩, ⟨-, hρb, ib, hib⟩⟩ := ρ'.hom.meets_of_before _ j a' b' hj
  obtain ⟨hra, ia', hia'⟩ := reaches_above hinj ha haf ha' ⟨hρa, ia, rfl⟩
  obtain ⟨hrb, ib', hib'⟩ := reaches_above hinj hb hbf hb' ⟨hρb, ib, rfl⟩
  have hne : a ≠ b := fun e => ρ'.hom.before_irrefl _ j a'
    (Option.some_injective _ ((e ▸ haf).symm.trans hbf) ▸ hj)
  rcases ρ.hom.before_total ρ.root (labelMap o j) a b
      ⟨ha.1, hra, ia', by rw [hia']; exact hcluster _ _ hia⟩
      ⟨hb.1, hrb, ib', by rw [hib']; exact hcluster _ _ hib⟩ hne with h | h
  · exact ⟨_, h⟩
  · obtain ⟨j', hj'⟩ := precedes_of_below hbf hb'.2 haf ha'.2
      (fun e => ρ'.hom.before_irrefl _ j a' (e ▸ hj)) ⟨_, h⟩
    exact absurd ((Relation.TransGen.single ⟨_, j, hj⟩).tail ⟨_, j', hj'⟩) (ρ'.hom.acyclic a')

include hinj hcluster in
/-- Chains of compared inputs of the part lift to the inputs over them. -/
theorem transGen_above {a' c' : Fin ρ'.src.index.card}
    (h : Relation.TransGen (Precedes ρ') a' c') :
    ∀ {a c : Fin ρ.src.index.card}, a ∈ heckeInputs ρ → c ∈ heckeInputs ρ →
      o.pre.index a = some a' → o.pre.index c = some c' →
        Relation.TransGen (Precedes ρ) a c := by
  induction h with
  | single h =>
    exact fun ha hc haf hcf => .single (precedes_above hinj hcluster ha hc haf hcf h)
  | @tail x y _ h ih =>
    intro a c ha hc haf hcf
    have hx := (mem_heckeInputs_of_precedes h).1
    obtain ⟨b, hb, hbf, -⟩ := exists_above (o := o) hx 0
    exact (ih ha hb haf hbf).tail (precedes_above hinj hcluster hb hc hbf hcf h)

include hinj hcluster in
/-- **A map to a part is bijective** when the labels correspond with their clusters, every Hecke
input is below it, and distinct ones have distinct images. -/
theorem isBijectivePart_of_inputs (hl : Function.Bijective (labelMap o))
    (hkind : (colour ρ).isHecke = true → (colour ρ').isHecke = true)
    (hbelow : inputsBelow o = heckeInputs ρ) : IsBijectivePart o := by
  -- the membership in the inputs over a set
  have mem : ∀ (U : Set (Fin ρ'.src.index.card)) {a a'}, a ∈ heckeInputs ρ →
      o.pre.index a = some a' → a' ∈ heckeInputs ρ' → (a ∈ inputsOver o U ↔ a' ∈ U) :=
    fun U {a a'} ha h ha' => ⟨fun ⟨_, x, hx, hxf, _⟩ =>
      Option.some_injective _ (h.symm.trans hxf) ▸ hx, fun hx => ⟨ha.1, a', hx, h, ha'.2⟩⟩
  have image : ∀ {a}, a ∈ heckeInputs ρ → ∃ a', o.pre.index a = some a' ∧ a' ∈ heckeInputs ρ' :=
    fun {a} ha => by
    obtain ⟨hk, a', -, hf, hr⟩ := hbelow.ge ha
    exact ⟨a', hf, mem_heckeInputs_pre hk hf hr⟩
  have lift_inputs : ∀ m : ChainNode ρ', (m.lift o).inputs = inputsOver o m.inputs := fun m =>
    (congrArg (inputsOver o m.inputs ∪ ·) (Set.eq_empty_of_forall_notMem
      (s := predecessors ρ (inputsBelow o)) fun a ⟨ha, b, _, hab⟩ => by
        obtain ⟨c, hc, -⟩ := Relation.TransGen.head'_iff.1 hab
        exact ha (hbelow.ge (mem_heckeInputs_of_precedes hc).1))).trans (Set.union_empty _)
  -- the inputs under a set of inputs
  have under : ∀ {S : Set (Fin ρ.src.index.card)}, S ⊆ heckeInputs ρ →
      inputsOver o {a' | ∃ a ∈ S, o.pre.index a = some a'} = S := fun {S} hS => by
    ext a
    refine ⟨fun ⟨hk, x, ⟨b, hb, hbf⟩, haf, hxr⟩ => ?_, fun ha => ?_⟩
    · exact hinj (inputsBelow_subset ⟨hk, x, trivial, haf, hxr⟩) (hS hb) haf hbf ▸ hb
    · obtain ⟨a', haf, ha'⟩ := image (hS ha)
      exact (mem _ (hS ha) haf ha').2 ⟨a, ha, haf⟩
  have subset : ∀ {S : Set (Fin ρ.src.index.card)}, S ⊆ heckeInputs ρ →
      {a' | ∃ a ∈ S, o.pre.index a = some a'} ⊆ heckeInputs ρ' := fun {S} hS a' ⟨a, ha, haf⟩ => by
    obtain ⟨b', hbf, hb'⟩ := image (hS ha)
    exact Option.some_injective _ (hbf.symm.trans haf) ▸ hb'
  have carrier : ∀ {D : RootSet ρ} {E : RootSet ρ'}, RootSet.IsComap o D E → ∀ {a a'},
      a ∈ heckeInputs ρ → o.pre.index a = some a' → a' ∈ heckeInputs ρ' →
        (a ∈ D.carrier ↔ a' ∈ E.carrier) := fun {D E} h {a a'} ha haf ha' => by
    rw [h]
    exact mem _ ha haf ha'
  refine ⟨hl, hcluster, fun n => ?_,
    fun {n m} h => ⟨?_, fun j hj hn => ?_, fun a' ha j hj hn => ?_⟩,
    fun D => ?_, fun {D₁ D₂ D₃ E₁ E₂ E₃} h h₁ h₂ h₃ => ?_⟩
  · refine ⟨⟨labelMap o ⁻¹' n.support, labelMap o ⁻¹' n.punctured,
      {a' | ∃ a ∈ n.inputs, o.pre.index a = some a'}, hkind n.isHecke,
      Set.preimage_mono n.punctured_subset, subset n.inputs_subset, ?_⟩, ?_⟩
    · rintro a' b' h ⟨b, hb, hbf⟩
      obtain ⟨a, ha, haf, -⟩ := exists_above (o := o) (mem_heckeInputs_of_precedes h).1 0
      exact ⟨a, n.mem_of_precedes a b
        (precedes_above hinj hcluster ha (n.inputs_subset hb) haf hbf h) hb, haf⟩
    · refine ChainNode.ext (Set.image_preimage_eq _ hl.2) (Set.image_preimage_eq _ hl.2) ?_
      rw [lift_inputs]
      exact under n.inputs_subset
  · exact fun i hi => hl.1.mem_set_image.1 (h.1 (Set.mem_image_of_mem _ hi))
  · obtain ⟨i, hi, hc⟩ := hn
    exact hl.1.mem_set_image.1 (h.2.1 _ (Set.mem_image_of_mem _ hj)
      ⟨_, Set.mem_image_of_mem _ hi, hcluster _ _ hc⟩)
  · have ha' : a' ∈ heckeInputs ρ' := by
      by_contra hh
      exact ha (iff_of_false (fun e => hh (n.inputs_subset e)) fun e => hh (m.inputs_subset e))
    obtain ⟨a, haρ, haf, -⟩ := exists_above (o := o) ha' 0
    obtain ⟨i, hi, hc⟩ := hn
    refine hl.1.mem_set_image.1 (h.2.2 a (fun e => ha ?_) _ (reaches_above hinj haρ haf ha' hj)
      ⟨_, Set.mem_image_of_mem _ hi, hcluster _ _ hc⟩)
    rwa [lift_inputs, lift_inputs, mem _ haρ haf ha', mem _ haρ haf ha'] at e
  · refine ⟨⟨{a' | ∃ a ∈ D.carrier, o.pre.index a = some a'}, subset D.subset_heckeInputs, ?_, ?_⟩,
      (under D.subset_heckeInputs).symm⟩
    · obtain ⟨a, ha⟩ := D.nonempty
      obtain ⟨a', haf, -⟩ := image (D.subset_heckeInputs ha)
      exact ⟨a', a, ha, haf⟩
    · rintro a' b' c' ⟨a, ha, haf⟩ ⟨b, hb, hbf⟩ h₁ h₂
      obtain ⟨x, hx, -⟩ := Relation.TransGen.head'_iff.1 h₂
      obtain ⟨c, hc, hcf, -⟩ := exists_above (o := o) (mem_heckeInputs_of_precedes hx).1 0
      exact ⟨c, D.mem_of_between ha hb
        (transGen_above hinj hcluster h₁ (D.subset_heckeInputs ha) hc haf hcf)
        (transGen_above hinj hcluster h₂ hc (D.subset_heckeInputs hb) hcf hbf), hcf⟩
  · refine ⟨Set.ext fun a' => ?_, Set.disjoint_left.2 fun a' e₁ e₂ => ?_,
      fun {a' b'} e₁ e₂ hba => ?_⟩
    · by_cases ha' : a' ∈ heckeInputs ρ'
      · obtain ⟨a, ha, haf, -⟩ := exists_above (o := o) ha' 0
        rw [Set.mem_union, ← carrier h₁ ha haf ha', ← carrier h₂ ha haf ha',
          ← carrier h₃ ha haf ha',
          ← h.union_eq, Set.mem_union]
      · exact iff_of_false (fun e => ha' (e.elim (fun e => E₁.subset_heckeInputs e)
          fun e => E₂.subset_heckeInputs e)) fun e => ha' (E₃.subset_heckeInputs e)
    · obtain ⟨a, ha, haf, -⟩ := exists_above (o := o) (E₁.subset_heckeInputs e₁) 0
      exact Set.disjoint_left.1 h.disjoint
        ((carrier h₁ ha haf (E₁.subset_heckeInputs e₁)).2 e₁)
        ((carrier h₂ ha haf (E₂.subset_heckeInputs e₂)).2 e₂)
    · obtain ⟨a, ha, haf, -⟩ := exists_above (o := o) (E₁.subset_heckeInputs e₁) 0
      obtain ⟨b, hb, hbf, -⟩ := exists_above (o := o) (E₂.subset_heckeInputs e₂) 0
      exact h.not_precedes ((carrier h₁ ha haf (E₁.subset_heckeInputs e₁)).2 e₁)
        ((carrier h₂ hb hbf (E₂.subset_heckeInputs e₂)).2 e₂)
        (precedes_above hinj hcluster hb ha hbf haf hba)

end Criterion

end LanglandsTheory.Hecke
