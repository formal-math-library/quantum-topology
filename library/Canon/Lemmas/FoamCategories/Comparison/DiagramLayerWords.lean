/-
The thick words around a crossing of a diagram in the word of its stage.
-/
import Canon.Lemmas.FoamCategories.Comparison.LayerPosition
import Canon.Lemmas.FoamCategories.Comparison.PathValue

/-!
# The words around a layer

In the word of a summand of the mirror diagram the thick words of the letters before a crossing,
of its own letters and of the letters after it are the words before, at and after the stage layer
of that crossing.

* `FoamCat.mirrorStateEquiv_states`: the layer and the states at a place of the mirror diagram.
* `FoamCat.thickWord_around_layer`: **the words before, at and after a crossing**.
-/

open PresentedBicategory KacMoody Diagram.Layered

noncomputable section

namespace FoamCat

variable {n : ℕ}

/-- The layer of the mirror diagram at a place and the states there of two mirrored tuples. -/
theorem mirrorStateEquiv_states : ∀ (ls : List (LinkLayer n)) (σ σ' : PathState ls)
    (c : Fin ls.length) (hc : (c : ℕ) < (ls.map mirrorLayer).length),
    (⟨_, mirrorStateEquiv ls σ ⟨c, hc⟩, mirrorStateEquiv ls σ' ⟨c, hc⟩⟩ :
        Σ l : LinkLayer n, LayerState l × LayerState l) =
      ⟨mirrorLayer ls[(c : ℕ)], (layerMirrorEquiv ls[(c : ℕ)]).toFun (σ c),
        (layerMirrorEquiv ls[(c : ℕ)]).toFun (σ' c)⟩
  | [], _, _, c, _ => c.elim0
  | _ :: _, _, _, ⟨0, _⟩, _ => rfl
  | _ :: ls, σ, σ', ⟨c + 1, hc⟩, hc' => mirrorStateEquiv_states ls (fun i => σ i.succ)
      (fun i => σ' i.succ) ⟨c, Nat.lt_of_succ_lt_succ hc⟩ (Nat.lt_of_succ_lt_succ hc')

/-- The word of a crossing layer at a state is the thick word of its letters. -/
theorem thickWord_stateLetters_crossing (hn : 0 < n) {s : ℕ} (l : LinkLayer n) (t : LayerState l)
    (hcross : ∃ t', layerDegree l t' ≠ layerDegree l t)
    (hd : (l.dom Strand.reverse PEmpty.elim).length ≤ 2 * s)
    (hc : (l.cod Strand.reverse PEmpty.elim).length ≤ 2 * s)
    (hlen : (stageObject s (l.dom Strand.reverse PEmpty.elim)).length = 2 * s)
    (hfit : TokenLayer.Fitting _ (layerStateEquiv s l t ⟨0, length_layerTokens_pos s l⟩)) :
    (mirrorLayer l).dom Strand.reverse PEmpty.elim = l.dom Strand.reverse PEmpty.elim ∧
      thickWord (nodeWord (2 * s) (stateLetters s l t))
          (stageWeight s (l.dom Strand.reverse PEmpty.elim)) =
        TokenLayer.word _ (layerStateEquiv s l t ⟨0, length_layerTokens_pos s l⟩) := by
  obtain ⟨p, g | z | z | ⟨x, y, over⟩, q⟩ := l
  · exact g.elim
  · obtain ⟨t', ht'⟩ := hcross
    exact absurd rfl ht'
  · obtain ⟨t', ht'⟩ := hcross
    exact absurd rfl ht'
  · refine ⟨rfl, ?_⟩
    exact (thickWord_stateLetters hn s _ t hd hc
      (fun i => match i with | ⟨0, _⟩ => hfit) hlen).2.trans (List.nil_append _)

/-- **The words around a crossing of a diagram.**  In the word of a summand of the mirror diagram
the thick word of the letters before a crossing is the word of the stage before the stage layer of
the crossing, that of its letters is the word of that layer and the rest is the word after it. -/
theorem thickWord_around_layer (hn : 0 < n) {s : ℕ} {D : LinkDiagram n} (hf : FitsStage s D.1)
    (σ : PathState D.1) (hσ : ∀ i, TokenLayer.Fitting _ (diagramStateEquiv s D.1 σ i))
    (c : Fin D.1.length) (hc : (c : ℕ) < (mirrorDiagram D).1.length)
    (hcross : ∃ t : LayerState D.1[(c : ℕ)], layerDegree _ t ≠ layerDegree _ (σ c))
    {pre suf : List (ℤˣ × Fin (2 * s - 1) × ℕ)}
    (hW : nodeWord (2 * s) (diagramLetters s (mirrorDiagram D).1 (mirrorStateEquiv D.1 σ)) =
      pre ++ nodeWord (2 * s) (stateLetters s _ (mirrorStateEquiv D.1 σ ⟨c, hc⟩)) ++ suf)
    (hsuf : suf = nodeWord (2 * s)
      (beforeLetters s (mirrorDiagram D).1 (mirrorStateEquiv D.1 σ) ⟨c, hc⟩)) :
    let mu := stageWeight s ((mirrorDiagram D).1[(c : ℕ)].dom Strand.reverse PEmpty.elim)
    let A := nodeWord (2 * s) (stateLetters s _ (mirrorStateEquiv D.1 σ ⟨c, hc⟩))
    thickWord suf (stageWeight s ([] : List (Strand n))) =
        wordsBefore (diagramStateEquiv s D.1 σ) (stageIndex s D.1 c) ∧
      thickWord A mu = TokenLayer.word _ (diagramStateEquiv s D.1 σ (stageIndex s D.1 c)) ∧
      thickWord pre (wordAct (act (glRoot (2 * s))) (plainWord A) mu) =
        wordsFrom (diagramStateEquiv s D.1 σ) (stageIndex s D.1 c + 1) := by
  intro mu A
  have hlen : (stageObject s ([] : List (Strand n))).length = 2 * s := by
    simp [stageObject]
    omega
  obtain ⟨hd, hcod⟩ := hf _ (List.getElem_mem c.isLt)
  have hS := stageIndex_states s D.1 σ σ c
  have hword : TokenLayer.word _ (diagramStateEquiv s D.1 σ (stageIndex s D.1 c)) =
      TokenLayer.word _ ((layerStateEquiv s (D.1[(c : ℕ)])).toFun (σ c)
        ⟨0, length_layerTokens_pos s _⟩) :=
    congrArg (fun q : Σ l : TokenLayer n, TokenLayer.State l × TokenLayer.State l =>
      TokenLayer.word q.1 q.2.1) hS
  have hfit : TokenLayer.Fitting _
      ((layerStateEquiv s (D.1[(c : ℕ)])).toFun (σ c) ⟨0, length_layerTokens_pos s _⟩) :=
    (congrArg (fun q : Σ l : TokenLayer n, TokenLayer.State l × TokenLayer.State l =>
      TokenLayer.Fitting q.1 q.2.1) hS).mp (hσ _)
  obtain ⟨hlab, hbefore⟩ := thickWord_beforeLetters hn s D.2 hf σ hσ hlen c
  have hsuf' : suf = nodeWord (2 * s) (beforeLetters s D.1 σ c) :=
    hsuf.trans (congrArg _ (beforeLetters_mirrorStateEquiv s D.1 σ c hc))
  have hlen' := (weight_of_wordLabels hlen hlab).2
  obtain ⟨hdom, hA⟩ := thickWord_stateLetters_crossing hn D.1[(c : ℕ)] (σ c) hcross hd hcod hlen'
    hfit
  have hM := mirrorStateEquiv_states D.1 σ σ c hc
  have hA' : A = nodeWord (2 * s) (stateLetters s _ (σ c)) :=
    congrArg (nodeWord (2 * s)) ((congrArg
      (fun q : Σ l : LinkLayer n, LayerState l × LayerState l => stateLetters s q.1 q.2.1)
        hM).trans (stateLetters_layerMirrorEquiv s _ (σ c)))
  have hmu : mu = stageWeight s (D.1[(c : ℕ)].dom Strand.reverse PEmpty.elim) :=
    congrArg (stageWeight s) ((congrArg (fun q : Σ l : LinkLayer n, LayerState l × LayerState l =>
      q.1.dom Strand.reverse PEmpty.elim) hM).trans hdom)
  have hact : wordAct (act (glRoot (2 * s))) (plainWord suf)
      (stageWeight s ([] : List (Strand n))) = mu :=
    hmu ▸ hsuf' ▸ (wordAct_plainWord_nodeWord _ hlen rfl hlab :)
  have h₁ : thickWord suf (stageWeight s ([] : List (Strand n))) =
      wordsBefore (diagramStateEquiv s D.1 σ) (stageIndex s D.1 c) :=
    hsuf' ▸ hbefore
  have h₂ : thickWord A mu =
      TokenLayer.word _ (diagramStateEquiv s D.1 σ (stageIndex s D.1 c)) := by
    rw [hA', hmu, hA, hword]
    rfl
  refine ⟨h₁, h₂, ?_⟩
  have hwhole := (mirrorWord_spec (M := n) hn le_rfl hf (mirrorStateEquiv D.1 σ)
    (((mirrorStateEquiv D.1).symm_apply_apply σ).symm ▸ hσ)).2.2
  rw [(mirrorStateEquiv D.1).symm_apply_apply, hW, thickWord_append, thickWord_append, hact,
    stageWord_eq_append _ (stageIndex s D.1 c), h₁, h₂] at hwhole
  exact List.append_cancel_right (List.append_cancel_right hwhole)

end FoamCat

end
