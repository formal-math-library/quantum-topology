/-
The drawing that follows a motion through its stages.
-/
import Canon.Lemmas.FloerLinks.SameLink.CutDraws
import Canon.Lemmas.FloerLinks.SameLink.GermMotion
import Canon.Lemmas.FloerLinks.SameLink.Path
import Canon.Lemmas.FloerLinks.SameLink.RepairedPosition

/-!
# Following a motion

The repaired images of a cut diagram under the stages of a motion, and the interpolations between
them, are diagrams, so paths of positions lead from the cut diagram to the last image.

## Main results

* `FloerLinks.SameLink.exists_followed`: the statement.
-/

open Set AffineMap GlFoam FoamCat Knot
open scoped Manifold ContDiff

noncomputable section

namespace FloerLinks.SameLink

variable {D : DrawnDiagram}

/-- Between two stages the new places move linearly. -/
theorem movedPoint_stageMap (l : List (ℝ × ℝ → ℝ × ℝ)) (j : ℕ) (t : ℝ)
    (p m : ℕ → Fin D.numCrossings → ℝ × ℝ) (η : ℝ) (e : Fin D.numEdges) (a : ℝ) :
    movedPoint D (stageMap l j t) ((1 - t) • p j + t • p (j + 1))
      ((1 - t) • m j + t • m (j + 1)) η e a =
    (1 - t) • movedPoint D (motion (l.take j)) (p j) (m j) η e a +
      t • movedPoint D (motion (l.take (j + 1))) (p (j + 1)) (m (j + 1)) η e a := by
  unfold movedPoint
  split_ifs with h
  · simp only [stageMap, mid, Pi.add_apply, Pi.smul_apply]
    module
  · simp only [stageMap]

/-- With both halves along the segment nothing moves. -/
theorem movedPoint_id {p m : Fin D.numCrossings → ℝ × ℝ}
    (h : ∀ c, p c = D.head (D.underEdge c) - D.tail (D.underEdge c) ∧
      m c = D.head (D.underEdge c) - D.tail (D.underEdge c))
    (η : ℝ) (e : Fin D.numEdges) (a : ℝ) : movedPoint D (fun x => x) p m η e a = point D e a := by
  by_cases hex : ∃ c, D.underEdge c = e ∧ |a - underParam D c| ≤ η
  · obtain ⟨c, rfl, hc⟩ := hex
    obtain ⟨hp, hm⟩ := h c
    rw [movedPoint_inner hc, mid, hp, hm,
      show crossPt D c = point D (D.underEdge c) (underParam D c) from point_overParam c,
      point_eq, point_eq]
    module
  · exact movedPoint_outer fun c hc => not_le.1 fun h' => hex ⟨c, hc.symm, h'⟩

variable {n : ℕ} {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {N : ℕ}

/-- **Following a motion.**  The drawing of a cut diagram leads to one at the last stage that
follows it. -/
theorem exists_followed (hD : D.IsUncoloured) (hA : CrossingsApart D) {k : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (hd : Draws D L k) (l : List (ℝ × ℝ → ℝ × ℝ)) {S : Fin D.numEdges → Finset ℝ}
    {r R ρ η : ℝ} {v p m : ℕ → Fin D.numCrossings → ℝ × ℝ}
    (H : ∀ j ≤ l.length, ∀ t ∈ Icc (0 : ℝ) 1, RepairData D S (stageMap l j t) r R ρ η
      ((1 - t) • v j + t • v (j + 1)) ((1 - t) • p j + t • p (j + 1))
      ((1 - t) • m j + t • m (j + 1)))
    (h₀ : ∀ c, p 0 c = D.head (D.underEdge c) - D.tail (D.underEdge c) ∧
      m 0 c = D.head (D.underEdge c) - D.tail (D.underEdge c)) :
    ∃ (hF : RepairData D S (motion l) r R ρ η (v l.length) (p l.length) (m l.length))
      (kn : (ℝ × ℝ) ≃ₜ (ℝ × ℝ))
      (hdn : Draws (reposition (cutDiagram D S hF.cuts.toIsCuts) _ hF.isPosition) L kn),
      IsFollowedBy (cutDiagram D S hF.cuts.toIsCuts) (cutDiagram D S hF.cuts.toIsCuts).tail
        (fun q => movedPoint D (motion l) (p l.length) (m l.length) η (parent q) (start q)) k kn ∧
      Drawing.IsJoined N
        ⟨_, k, isUncoloured_cutDiagram hD, crossingsApart_cutDiagram hA,
          draws_cutDiagram hF.cuts.toIsCuts hd⟩
        (⟨_, kn, isUncoloured_reposition (isUncoloured_cutDiagram hD),
          crossingsApart_reposition (crossingsApart_cutDiagram hA), hdn⟩ : Drawing L) := by
  have hF : RepairData D S (motion l) r R ρ η (v l.length) (p l.length) (m l.length) := by
    have h := H l.length le_rfl 0 (left_mem_Icc.2 zero_le_one)
    have e : stageMap l l.length 0 = motion l := by
      funext x
      rw [stageMap, List.take_length]
      simp
    simpa only [e, sub_zero, one_smul, zero_smul, add_zero] using h
  have hS := hF.cuts.toIsCuts
  set C := cutDiagram D S hS with hC
  set T : ℕ → Fin C.numEdges → ℝ × ℝ := fun j q =>
    movedPoint D (motion (l.take j)) (p j) (m j) η (parent q) (start q) with hT
  suffices key : ∀ j ≤ l.length, ∀ U, U = T j → ∃ (hU : IsPosition C U)
      (k' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (hd' : Draws (reposition C U hU) L k'),
      IsFollowedBy C C.tail U k k' ∧ Drawing.IsJoined N
        ⟨_, k, isUncoloured_cutDiagram hD, crossingsApart_cutDiagram hA, draws_cutDiagram hS hd⟩
        (⟨_, k', isUncoloured_reposition (isUncoloured_cutDiagram hD),
          crossingsApart_reposition (crossingsApart_cutDiagram hA), hd'⟩ : Drawing L) by
    obtain ⟨hU, kn, hdn, hf, hj⟩ := key l.length le_rfl
      (fun q => movedPoint D (motion l) (p l.length) (m l.length) η (parent q) (start q))
      (funext fun q => by simp only [hT, List.take_length])
    exact ⟨hF, kn, hdn, hf, hj⟩
  intro j
  induction j with
  | zero =>
    intro _ U hU
    obtain rfl : U = C.tail := hU.trans <| funext fun q => by
      show movedPoint D (motion (l.take 0)) (p 0) (m 0) η (parent q) (start q) =
        point D (parent q) (start q)
      rw [List.take_zero, show motion ([] : List (ℝ × ℝ → ℝ × ℝ)) = fun x => x from
        funext motion_nil]
      exact movedPoint_id h₀ η _ _
    refine ⟨isPosition_tail C, k, (reposition_tail C).symm ▸ draws_cutDiagram hS hd,
      IsFollowedBy.refl C _ k, ?_⟩
    have same : ∀ (E : DrawnDiagram) (_ : E = C) (hu : E.IsUncoloured) (ha : CrossingsApart E)
        (hE : Draws E L k), Drawing.IsJoined N
          ⟨_, k, isUncoloured_cutDiagram hD, crossingsApart_cutDiagram hA,
            draws_cutDiagram hS hd⟩ (⟨E, k, hu, ha, hE⟩ : Drawing L) := by
      rintro E rfl hu ha hE
      exact Drawing.IsJoined.refl _
    exact same _ (reposition_tail C) _ _ _
  | succ j ih =>
    intro hj U hU
    set Tp : ℝ → Fin C.numEdges → ℝ × ℝ := fun t q => (1 - t) • T j q + t • T (j + 1) q with hTp
    have hpos : ∀ t ∈ Icc (0 : ℝ) 1, IsPosition C (Tp t) := fun t ht => by
      have h := (H j (by omega) t ht).isPosition
      rwa [show Tp t = fun q => movedPoint D (stageMap l j t) ((1 - t) • p j + t • p (j + 1))
        ((1 - t) • m j + t • m (j + 1)) η (parent q) (start q) from
        funext fun q => (movedPoint_stageMap l j t p m η (parent q) (start q)).symm]
    obtain ⟨hU₁, k₁, hd₁, hf₁, hj₁⟩ := ih (by omega) (Tp 0) (funext fun q => by simp [hTp])
    obtain ⟨k₂, hd₂, hf₂, hj₂⟩ := exists_isJoined_of_path (N := N)
      (isUncoloured_cutDiagram hD) (crossingsApart_cutDiagram hA) Tp zero_le_one
      (by fun_prop) hpos k₁ hd₁
    obtain rfl : U = Tp 1 := hU.trans (funext fun q => by simp [hTp])
    exact ⟨hpos 1 (right_mem_Icc.2 zero_le_one), k₂, hd₂, hf₁.trans hf₂, hj₁.trans hj₂⟩

end FloerLinks.SameLink
