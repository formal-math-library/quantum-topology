import Canon.LanglandsStatement.CrossNode

/-!
# Which modifications are made at a node on the curve under a node of a part

A part whose output is a colour that acts consists of colours that act in a row.  At the node on
the curve under a node of the part, every colour before this row has acted and none after it; of
the colours in the row those have acted whose images have in the part.  So the node on the curve
determines that of the part up to its disc, and one such node restricts to another exactly when
the nodes of the part do, unless labels of the part meet.

## Main results

* `MainEquivalence.CrossNodes.mem_lift_iff_of_index`
* `MainEquivalence.CrossNodes.mem_lift_iff_forall_before`
* `MainEquivalence.CrossNodes.lift_eq_lift_iff`
* `MainEquivalence.CrossNodes.lift_le_lift_iff`
-/

universe w

open LanglandsStatement LanglandsStatement.HeckeActionOperad

namespace MainEquivalence.CrossNodes

variable {ρ : ModuleOperation.{w}} {τ : ColourOperation.{w}} (f : CrossMap ρ τ)
  {n n' : ChainNode (ColourOperation.toFactorisation.obj τ)} {a : Fin ρ.src.points.index.card}

/-- **A colour of the row has acted** exactly when its image has in the part. -/
theorem mem_lift_iff_of_index (ha : a ∈ f.inputsBelow) {a' : Fin τ.src.points.index.card}
    (h : f.pre.points.index a = some a') : a ∈ (f.lift n).inputs ↔ a' ∈ n.inputs := by
  obtain ⟨hk, b, hab, hb⟩ := ha
  obtain rfl : a' = b := Option.some_injective _ (h.symm.trans hab)
  constructor
  · rintro (⟨-, c, hc, hac, -⟩ | ⟨hn, -⟩)
    · exact Option.some_injective _ (h.symm.trans hac) ▸ hc
    · exact absurd ⟨hk, a', h, hb⟩ hn
  · exact fun hn => Or.inl ⟨hk, a', hn, h, hb⟩

/-- **Another colour has acted** exactly when it acts before every colour of the row. -/
theorem mem_lift_iff_forall_before (ha : a ∉ f.inputsBelow) :
    a ∈ (f.lift n).inputs ↔ ∀ c ∈ f.inputsBelow, ρ.hom.before a c := by
  constructor
  · rintro (h | ⟨-, d, hd, had⟩) c hc
    · exact absurd (f.inputsOver_subset _ h) ha
    · rcases ρ.hom.before_total a c (ρ.hom.acting_of_before a d had).1 (f.inputsBelow_subset hc)
        (fun e => ha (e ▸ hc)) with h | h
      · exact h
      · exact absurd (f.mem_inputsBelow_of_between hc hd h had) ha
  · intro h
    obtain ⟨c, hc⟩ := f.inputsBelow_nonempty n.isHecke
    exact Or.inr ⟨ha, c, hc, h c hc⟩

/-- **The node on the curve** records which modifications of the part are made and which points of
the curve are punctured, and nothing else. -/
theorem lift_eq_lift_iff : f.lift n = f.lift n' ↔
    n.inputs = n'.inputs ∧ f.labelMap '' n.punctured = f.labelMap '' n'.punctured := by
  refine ⟨fun h => ⟨?_, congrArg GlobalNode.punctured h⟩, fun h => GlobalNode.ext ?_ h.2⟩
  · have key : ∀ {m m' : ChainNode (ColourOperation.toFactorisation.obj τ)},
        f.lift m = f.lift m' → m.inputs ⊆ m'.inputs := fun {m m'} h a' ha' => by
      obtain ⟨hk, hr⟩ := m.inputs_subset ha'
      obtain ⟨a, haa, -, hak, -⟩ := f.pre.points.exists_eq_label a' hk 0
      have ha : a ∈ f.inputsBelow := ⟨hak, a', haa, hr⟩
      exact (mem_lift_iff_of_index f ha haa).1 (h ▸ (mem_lift_iff_of_index f ha haa).2 ha')
    exact (key h).antisymm (key h.symm)
  · change f.inputsOver n.inputs ∪ _ = f.inputsOver n'.inputs ∪ _
    rw [h.1]

/-- The image of a label that a colour of the row reaches in the part is reached on the curve. -/
theorem reaches_labelMap {a' : Fin τ.src.points.index.card} (h : f.pre.points.index a = some a')
    (h' : τ.hom.points.index a' = some τ.root) (i : (ρ.src.points.colour a).Label) :
    ModuleOperation.Reaches ρ a
      (f.labelMap (τ.hom.points.label a' τ.root h' (f.pre.points.label a a' h i))) := by
  refine ⟨fun x => f.labelMap (τ.hom.points.label a' τ.root h' (f.pre.points.label a a' h x)),
    ?_, i, rfl⟩
  have e : compAct f.pre (τ.hom.comp f.post) a = some fun x =>
      f.labelMap (τ.hom.points.label a' τ.root h' (f.pre.points.label a a' h x)) := by
    rw [compAct_of_index f.pre _ h]
    change (compAct τ.hom f.post a').map _ = _
    rw [compAct_of_index τ.hom f.post h', f.act_post]
    rfl
  rw [f.fac_hom]
  exact e

/-- **Nodes of a part restrict to each other exactly as those on the curve do**, if the labels of
the part stay different in the module. -/
theorem lift_le_lift_iff (hl : Function.Injective f.labelMap) (hs : n'.support ⊆ n.support)
    (hn : n'.support.Nonempty) : f.lift n ≤ f.lift n' ↔ n ≤ n' := by
  refine ⟨fun h => ⟨hs, fun j hj _ => ?_, fun a' ha' j hj _ => ?_⟩, fun h => f.lift_mono h hn⟩
  · obtain ⟨i, hi, e⟩ := h.1 (Set.mem_image_of_mem _ hj)
    exact hl e ▸ hi
  · obtain ⟨hk, hr⟩ : a' ∈ FactorisationOperation.heckeInputs _ := by
      by_cases hm : a' ∈ n.inputs
      · exact n.inputs_subset hm
      · exact n'.inputs_subset (by_contra fun hm' => ha' (iff_of_false hm hm'))
    obtain ⟨h', l, rfl⟩ := hj
    obtain ⟨a, haa, i, hak, rfl⟩ := f.pre.points.exists_eq_label a' hk l
    have ha : a ∈ f.inputsBelow := ⟨hak, a', haa, hr⟩
    obtain ⟨i', hi', e⟩ := h.2 a (fun e => ha' ((mem_lift_iff_of_index f ha haa).symm.trans
      (e.trans (mem_lift_iff_of_index f ha haa)))) _ (reaches_labelMap f haa h' i)
    exact hl e ▸ hi'

end MainEquivalence.CrossNodes
