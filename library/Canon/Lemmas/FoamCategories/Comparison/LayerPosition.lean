/-
The words before a layer of a diagram in the word of its stage.
-/
import Canon.Lemmas.FoamCategories.Comparison.DiagramForms
import Canon.Lemmas.FoamCategories.Comparison.StageChain
import Canon.Lemmas.FoamCategories.Comparison.StepSigns

/-!
# Where a layer of a diagram stands in the word of its stage

The stage of a concatenation of layers has the words of the parts one after the other.  So at
every tuple of states the thick word of the letters of the layers before a layer of a diagram is
the word of the stage layers before the first stage layer of that layer.

* `FoamCat.layerWords_append`: the words of a concatenation.
* `FoamCat.thickWord_beforeLetters`: **the words before a layer**.
* `FoamCat.beforeLetters_mirrorStateEquiv`: the mirrored diagram has the same letters there.
* `FoamCat.stageIndex_states`: the stage layer of a layer and its states.
-/

noncomputable section

namespace FoamCat

open KacMoody Diagram.Layered

variable {n : ℕ}

/-- The words of the layers of a concatenation are those of its two parts. -/
theorem layerWords_append : ∀ (ls ls' : List (TokenLayer n)) (τ : StageStates (ls ++ ls')),
    List.ofFn (fun i : Fin (ls ++ ls').length => TokenLayer.word _ (τ i)) =
      List.ofFn (fun i : Fin ls.length => TokenLayer.word _ ((stageStatesAppend ls ls' τ).1 i)) ++
        List.ofFn fun i : Fin ls'.length => TokenLayer.word _ ((stageStatesAppend ls ls' τ).2 i)
  | [], _, _ => rfl
  | l :: ls, ls', τ => by
    refine (List.ofFn_succ (f := fun i : Fin ((ls ++ ls').length + 1) =>
      TokenLayer.word _ (τ i))).trans ?_
    refine (congrArg (List.cons _) (layerWords_append ls ls' fun i => τ i.succ)).trans ?_
    refine ((List.cons_append ..).symm.trans ?_)
    refine congrArg₂ (· ++ ·) ?_ rfl
    exact (List.ofFn_succ (f := fun i : Fin (ls.length + 1) =>
      TokenLayer.word _ ((stageStatesAppend (l :: ls) ls' τ).1 i))).symm

/-- **The thick word of the letters before a layer is the word of the stage before its first stage
layer**, and the letters lead to the stage below that layer. -/
theorem thickWord_beforeLetters (hn : 0 < n) {m : ℕ} (s : ℕ) :
    ∀ {ls : List (LinkLayer n)} {u v : List (Strand n)}, IsTanglePath u ls v → FitsStage s ls →
    ∀ σ, (∀ i, TokenLayer.Fitting _ (diagramStateEquiv s ls σ i)) →
    (stageObject s u).length = m → ∀ c : Fin ls.length,
    wordLabels n (beforeLetters s ls σ c) (stageObject s u) =
        some (stageObject s (ls[(c : ℕ)].dom Strand.reverse PEmpty.elim)) ∧
      thickWord (nodeWord m (beforeLetters s ls σ c)) (labelsWeight m (stageObject s u)) =
        wordsBefore (diagramStateEquiv s ls σ) (stageIndex s ls c)
  | [], _, _, _, _, _, _, _, c => c.elim0
  | l :: ls, u, v, h, hf, σ, hfit, hm, ⟨0, _⟩ => by
    obtain ⟨rfl, -⟩ := h
    exact ⟨rfl, rfl⟩
  | l :: ls, u, v, h, hf, σ, hfit, hm, ⟨c + 1, hc⟩ => by
    obtain ⟨rfl, h⟩ := h
    obtain ⟨hd, hcod⟩ := hf l List.mem_cons_self
    have e : stageStatesAppend (layerTokens s l) (stageLayers s ls)
        (diagramStateEquiv s (l :: ls) σ) =
        (layerStateEquiv s l (σ ⟨0, Nat.succ_pos _⟩),
          diagramStateEquiv s ls fun i => σ i.succ) :=
      Equiv.apply_symm_apply _ _
    obtain ⟨h₁, h₂⟩ := (fitting_stageStatesAppend (layerTokens s l) (stageLayers s ls) _).1 hfit
    rw [e] at h₁ h₂
    obtain ⟨hw, ht⟩ := thickWord_stateLetters hn s l _ hd hcod h₁ hm
    obtain ⟨hw', ht'⟩ := thickWord_beforeLetters hn s h
      (fun l' hl' => hf l' (List.mem_cons_of_mem l hl')) _ h₂ (weight_of_wordLabels hm hw).2
      ⟨c, Nat.lt_of_succ_lt_succ hc⟩
    refine ⟨?_, ?_⟩
    · rw [beforeLetters, wordLabels_append, hw, Option.bind_some, hw']
      rfl
    · rw [beforeLetters, thickWord_nodeWord_append hm hw, ht, ht', wordsBefore, wordsBefore,
        stageWord_eq_flatten, ← List.flatten_append, ← List.reverse_append]
      refine congrArg (fun L : List (List WebStep) => L.reverse.flatten) ?_
      have hw := layerWords_append (layerTokens s l) (stageLayers s ls)
        (diagramStateEquiv s (l :: ls) σ)
      rw [e] at hw
      refine Eq.trans ?_ (congrArg (List.take _) hw).symm
      rw [List.take_append, List.length_ofFn]
      refine congrArg₂ (· ++ ·) (List.take_of_length_le ?_).symm (congrArg (List.take · _) ?_)
      · rw [List.length_ofFn]
        exact Nat.le_add_left _ _
      · exact (Nat.add_sub_cancel _ _).symm

/-- The mirrored diagram has the same letters before a layer. -/
theorem beforeLetters_mirrorStateEquiv (s : ℕ) : ∀ (ls : List (LinkLayer n)) (σ : PathState ls)
    (c : Fin ls.length) (hc : (c : ℕ) < (ls.map mirrorLayer).length),
    beforeLetters s (ls.map mirrorLayer) (mirrorStateEquiv ls σ) ⟨c, hc⟩ =
      beforeLetters s ls σ c
  | [], _, c, _ => c.elim0
  | _ :: _, _, ⟨0, _⟩, _ => rfl
  | l :: ls, σ, ⟨c + 1, hlt⟩, hc => congrArg₂ (· ++ ·)
      (beforeLetters_mirrorStateEquiv s ls (fun i => σ i.succ) ⟨c, Nat.lt_of_succ_lt_succ hlt⟩
        (Nat.lt_of_succ_lt_succ hc))
      (stateLetters_layerMirrorEquiv s l _)

/-- **The stage layer of a layer and its states** at two tuples are the first token layer of the
layer and its states. -/
theorem stageIndex_states (s : ℕ) : ∀ (ls : List (LinkLayer n)) (σ σ' : PathState ls)
    (c : Fin ls.length),
    (⟨_, diagramStateEquiv s ls σ (stageIndex s ls c),
        diagramStateEquiv s ls σ' (stageIndex s ls c)⟩ :
      Σ l : TokenLayer n, TokenLayer.State l × TokenLayer.State l) =
      ⟨_, ((layerStateEquiv s (ls[(c : ℕ)])).toFun (σ c)) ⟨0, length_layerTokens_pos s _⟩,
        ((layerStateEquiv s (ls[(c : ℕ)])).toFun (σ' c)) ⟨0, length_layerTokens_pos s _⟩⟩
  | [], _, _, c => c.elim0
  | l :: ls, σ, σ', ⟨c, hc⟩ => by
    have e : ∀ σ : PathState (l :: ls), stageStatesAppend (layerTokens s l) (stageLayers s ls)
        (diagramStateEquiv s (l :: ls) σ) =
        (layerStateEquiv s l (σ ⟨0, Nat.succ_pos _⟩),
          diagramStateEquiv s ls fun i => σ i.succ) :=
      fun σ => Equiv.apply_symm_apply _ _
    cases c with
    | zero =>
      have E := stageStatesAppend_fst_apply (fun l t t' => (⟨l, t, t'⟩ :
          Σ l : TokenLayer n, TokenLayer.State l × TokenLayer.State l)) (layerTokens s l)
        (stageLayers s ls) (diagramStateEquiv s (l :: ls) σ) (diagramStateEquiv s (l :: ls) σ')
        ⟨0, length_layerTokens_pos s l⟩ (stageIndex s (l :: ls) ⟨0, hc⟩).isLt
      rw [e, e] at E
      exact E.symm
    | succ c =>
      have E := stageStatesAppend_snd_apply (fun l t t' => (⟨l, t, t'⟩ :
          Σ l : TokenLayer n, TokenLayer.State l × TokenLayer.State l)) (layerTokens s l)
        (stageLayers s ls) (diagramStateEquiv s (l :: ls) σ) (diagramStateEquiv s (l :: ls) σ')
        (stageIndex s ls ⟨c, Nat.lt_of_succ_lt_succ hc⟩)
        (stageIndex s (l :: ls) ⟨c + 1, hc⟩).isLt
      rw [e, e] at E
      exact E.symm.trans (stageIndex_states s ls (fun i => σ i.succ) (fun i => σ' i.succ)
        ⟨c, Nat.lt_of_succ_lt_succ hc⟩)

end FoamCat

end
