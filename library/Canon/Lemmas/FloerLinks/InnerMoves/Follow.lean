/-
Placements that follow a path of positions.
-/
import Canon.Lemmas.FloerLinks.SameLink.Events

/-!
# Following a path of positions

Along a continuous path of positions of the corners of a diagram every placement at the start is
followed by one at the end, no link being asked for.

## Main results

* `FloerLinks.InnerMoves.exists_isFollowedBy_of_path`: the statement.
-/

open Set AffineMap GlFoam FoamCat

noncomputable section

namespace FloerLinks.InnerMoves

open SameLink SmallMove

variable {D : DrawnDiagram}

/-- Near any position every placement is followed. -/
theorem exists_isFollowedBy_of_near {T₀ : Fin D.numEdges → ℝ × ℝ} (hT₀ : IsPosition D T₀) :
    ∃ η > 0, ∀ T T' : Fin D.numEdges → ℝ × ℝ, IsPosition D T → IsPosition D T' →
      (∀ e, ‖T e - T₀ e‖ < η) → (∀ e, ‖T' e - T₀ e‖ < η) →
      ∀ k, ∃ k', IsFollowedBy D T T' k k' := by
  obtain ⟨η, hη, hsegs⟩ := exists_isotopy_segments (reposition D T₀ hT₀)
  refine ⟨η, hη, fun T T' hT hT' hn hn' k => ?_⟩
  obtain ⟨θ, hθ⟩ := hsegs (reposition D T hT) (reposition D T' hT') (Equiv.refl _) (Equiv.refl _)
    (Equiv.refl _) (Equiv.refl _) (fun _ => rfl) (fun _ => rfl) (fun e => ⟨hn e, hn _⟩)
    (fun _ => rfl) (fun _ => rfl) (fun e => ⟨hn' e, hn' _⟩)
  have hκ := (splitParam_spec (D := reposition D T₀ hT₀) (D' := reposition D T hT) (Equiv.refl _)
    (Equiv.refl _) (fun _ => rfl) fun _ => rfl).1
  have hl := (splitParam_spec (D := reposition D T₀ hT₀) (D' := reposition D T' hT') (Equiv.refl _)
    (Equiv.refl _) (fun _ => rfl) fun _ => rfl).1
  refine ⟨(θ.toFun 1).symm.trans k, fun e => ?_⟩
  refine ⟨_, (continuous_kinkMap _ _).continuousOn,
    (strictMono_kinkMap (hl e) (hκ e)).strictMonoOn _, kinkMap_zero (hl e),
    kinkMap_one (hl e), fun s hs => ?_⟩
  have h := hθ e _ (mapsTo_of_ends ((strictMono_kinkMap (hl e) (hκ e)).strictMonoOn _)
    (kinkMap_zero (hl e)) (kinkMap_one (hl e)) hs)
  rw [kinkMap_kinkMap (hκ e) (hl e) hs] at h
  exact congrArg k ((θ.toFun 1).symm_apply_eq.2 h.symm)

/-- **Paths.**  Along a path of positions every placement is followed. -/
theorem exists_isFollowedBy_of_path {T : ℝ → Fin D.numEdges → ℝ × ℝ}
    (hcont : ContinuousOn T (Icc 0 1)) (hT : ∀ t ∈ Icc (0 : ℝ) 1, IsPosition D (T t))
    (k : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) : ∃ k', IsFollowedBy D (T 0) (T 1) k k' := by
  have key := isPreconnected_Icc.induction₂ (s := Icc (0 : ℝ) 1)
    (fun x y => (∀ k, ∃ k', IsFollowedBy D (T x) (T y) k k') ∧
      ∀ k, ∃ k', IsFollowedBy D (T y) (T x) k k') (fun x hx => ?_)
    (fun x y z _ _ _ h h' => ⟨fun k => ?_, fun k => ?_⟩) (fun x y _ _ h => ⟨h.2, h.1⟩)
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  · exact key.1 k
  · obtain ⟨η, hη, hnear⟩ := exists_isFollowedBy_of_near (hT x hx)
    filter_upwards [hcont x hx (Metric.ball_mem_nhds (T x) hη), self_mem_nhdsWithin] with y hy hyI
    have hd : ∀ e, ‖T y e - T x e‖ < η := fun e =>
      (norm_le_pi_norm (T y - T x) e).trans_lt (mem_ball_iff_norm.1 hy)
    have h0 : ∀ e, ‖T x e - T x e‖ < η := fun e => by simpa using hη
    exact ⟨hnear _ _ (hT x hx) (hT y hyI) h0 hd, hnear _ _ (hT y hyI) (hT x hx) hd h0⟩
  · obtain ⟨k₁, h₁⟩ := h.1 k
    obtain ⟨k₂, h₂⟩ := h'.1 k₁
    exact ⟨k₂, h₁.trans h₂⟩
  · obtain ⟨k₁, h₁⟩ := h'.2 k
    obtain ⟨k₂, h₂⟩ := h.2 k₁
    exact ⟨k₂, h₁.trans h₂⟩

end FloerLinks.InnerMoves
