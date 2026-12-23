import Canon.LanglandsStatement.GlobalCut

/-!
# The number of cuts of a chain of modifications

The Hecke colours that act on the module do so in a linear order, and a cut is an initial segment
of them.  So `n` modifications have `n + 1` cuts: one before all of them and one just after each.
The identity of a tuple has one cut, whatever other colours the tuple has.

## Main results

* `FurtherNotions.GlobalCut.card_globalCut`;
* `FurtherNotions.GlobalCut.inputs_subset_total`.
-/

universe w

open CategoryTheory LanglandsStatement HeckeActionOperad ModuleOperation

noncomputable section

namespace FurtherNotions.GlobalCut

variable (ρ : ModuleOperation.{w})

/-- The cut before every modification. -/
def cutBefore : GlobalCut ρ :=
  ⟨⟨∅, ∅, Set.empty_subset _, fun _ _ _ h => h⟩, rfl⟩

variable {ρ}

/-- The cut just after the modification of a colour. -/
def cutAfter (a : actingInputs ρ) : GlobalCut ρ :=
  ⟨⟨{b | b = a ∨ ρ.hom.before b a}, ∅, by
    rintro b (rfl | h)
    · exact a.2
    · exact (ρ.hom.acting_of_before _ _ h).1, by
    rintro b c h (rfl | h')
    · exact Or.inr h
    · exact Or.inr (ρ.hom.before_trans _ _ _ h h')⟩, rfl⟩

/-- A cut is known by the modifications that it has. -/
theorem cut_ext {c c' : GlobalCut ρ} (h : c.1.inputs = c'.1.inputs) : c = c' :=
  Subtype.ext (GlobalNode.ext h (c.2.trans c'.2.symm))

/-- Every cut but the first is just after one modification. -/
theorem exists_eq_cutAfter {c : GlobalCut ρ} (hc : c.1.inputs.Nonempty) : ∃ a, c = cutAfter a := by
  have : IsTrans _ (Function.swap ρ.hom.before) :=
    ⟨fun _ _ _ h h' => ρ.hom.before_trans _ _ _ h' h⟩
  have : Std.Irrefl (Function.swap ρ.hom.before) := ⟨fun _ h => ρ.hom.before_irrefl _ h⟩
  obtain ⟨a, ha, hmax⟩ := (Finite.wellFounded_of_trans_of_irrefl
    (Function.swap ρ.hom.before)).has_min c.1.inputs hc
  refine ⟨⟨a, c.1.inputs_subset ha⟩, cut_ext (Set.ext fun b => ⟨fun hb => ?_, ?_⟩)⟩
  · by_contra h
    obtain ⟨hne, h⟩ := not_or.1 h
    exact (ρ.hom.before_total b a (c.1.inputs_subset hb) (c.1.inputs_subset ha) hne).elim h
      (hmax b hb)
  · rintro (rfl | h)
    · exact ha
    · exact c.1.mem_of_before _ _ h ha

variable (ρ) in
/-- **A chain of `n` modifications has `n + 1` cuts.** -/
theorem card_globalCut : Nat.card (GlobalCut ρ) = (actingInputs ρ).ncard + 1 := by
  let F : Option (actingInputs ρ) → GlobalCut ρ := fun o => o.elim (cutBefore ρ) cutAfter
  have hF : Function.Bijective F := by
    constructor
    · have h0 : ∀ a : actingInputs ρ, cutBefore ρ ≠ cutAfter a := fun a h =>
        Set.notMem_empty a.1 ((Set.ext_iff.1 (congrArg (fun c : GlobalCut ρ => c.1.inputs) h)
          a.1).2 (Or.inl rfl))
      rintro (_ | a) (_ | b) h
      · rfl
      · exact absurd h (h0 b)
      · exact absurd h.symm (h0 a)
      · have hs := congrArg (fun c : GlobalCut ρ => c.1.inputs) h
        have hab : a.1 ∈ (cutAfter b).1.inputs := hs ▸ Or.inl rfl
        have hba : b.1 ∈ (cutAfter a).1.inputs := hs.symm ▸ Or.inl rfl
        refine congrArg some (Subtype.ext ?_)
        rcases hab with h | h
        · exact h
        · rcases hba with h' | h'
          · exact h'.symm
          · exact absurd (ρ.hom.before_trans _ _ _ h h') (ρ.hom.before_irrefl _)
    · intro c
      rcases c.1.inputs.eq_empty_or_nonempty with h | h
      · exact ⟨none, cut_ext h.symm⟩
      · obtain ⟨a, rfl⟩ := exists_eq_cutAfter h
        exact ⟨some a, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective F hF), Finite.card_option, Nat.card_coe_set_eq]

/-- Of two cuts one contains the modifications of the other. -/
theorem inputs_subset_total (c c' : GlobalCut ρ) :
    c.1.inputs ⊆ c'.1.inputs ∨ c'.1.inputs ⊆ c.1.inputs := by
  by_contra h
  obtain ⟨h, h'⟩ := not_or.1 h
  obtain ⟨a, ha, ha'⟩ := Set.not_subset.1 h
  obtain ⟨b, hb, hb'⟩ := Set.not_subset.1 h'
  rcases ρ.hom.before_total a b (c.1.inputs_subset ha) (c'.1.inputs_subset hb)
    (fun e => hb' (e ▸ ha)) with hab | hab
  · exact ha' (c'.1.mem_of_before _ _ hab hb)
  · exact hb' (c.1.mem_of_before _ _ hab ha)

/-- Nothing is modified by the identity of a tuple, whatever colours it has besides the module. -/
theorem card_globalCut_id (X : HeckeActionOperad.{w}) :
    Nat.card (GlobalCut (⟨X, X, 𝟙 X⟩ : ModuleOperation.{w})) = 1 := by
  have h : actingInputs (⟨X, X, 𝟙 X⟩ : ModuleOperation.{w}) = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ ha => nomatch ha.1
  rw [card_globalCut, h, Set.ncard_empty]

end FurtherNotions.GlobalCut
