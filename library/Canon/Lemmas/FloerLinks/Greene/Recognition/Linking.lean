/-
Winding numbers on the circle and the linking number read by circle maps of a knot complement.
-/
import Canon.Lemmas.FloerLinks.Greene.Recognition.Setting
import Canon.Lemmas.Knot.CircleWinding

/-!
# Winding and linking

The winding of a closed curve on the circle is unique and does not change in a homotopy of closed
curves, so the linking number with a knot does not change in a homotopy in its complement.

## Main results

* `FloerLinks.Greene.exists_hasWinding`, `FloerLinks.Greene.HasWinding.unique`: every
  closed curve on the circle has one winding.
* `FloerLinks.Greene.HasWinding.of_homotopy`: it is a homotopy invariant.
* `FloerLinks.Greene.HasLinking.of_homotopy`: so is the linking number with a knot.
-/

open Metric Set
open scoped Manifold ContDiff Real unitInterval

noncomputable section

namespace FloerLinks.Greene

/-- A curve has one winding. -/
theorem HasWinding.unique {f : ℝ → Circle} {d e : ℤ} (hd : HasWinding f d)
    (he : HasWinding f e) : d = e := by
  obtain ⟨l, hl, hle, hl2⟩ := hd
  obtain ⟨m, hm, hme, hm2⟩ := he
  obtain ⟨j, hj⟩ := Circle.exists_int_forall_eq_add hl hm fun t => (hle t).trans (hme t).symm
  have h : (d : ℝ) * (2 * π) = e * (2 * π) := by linarith [hj 0, hj (2 * π)]
  exact_mod_cast mul_right_cancel₀ (by positivity) h

/-- Every closed curve has a winding. -/
theorem exists_hasWinding {f : ℝ → Circle} (hf : Continuous f) (h : f (2 * π) = f 0) :
    ∃ d, HasWinding f d := by
  obtain ⟨G, hG⟩ := Circle.exists_lift_plane ⟨fun p => f p.1, hf.comp continuous_fst⟩
  obtain ⟨d, hd⟩ := Circle.exp_eq_exp.1
    (((hG (2 * π, 0)).trans h).trans (hG (0, 0)).symm)
  exact ⟨d, fun t => G (t, 0), G.continuous.comp (continuous_id.prodMk continuous_const),
    fun t => hG (t, 0), hd⟩

/-- **The winding does not change in a homotopy of closed curves.** -/
theorem HasWinding.of_homotopy (F : C(I × ℝ, Circle)) (hper : ∀ s, F (s, 2 * π) = F (s, 0))
    {d : ℤ} (h : HasWinding (fun t => F (0, t)) d) : HasWinding (fun t => F (1, t)) d := by
  let q : ℝ → I := fun s => Set.projIcc 0 1 zero_le_one s
  obtain ⟨G, hG⟩ := Circle.exists_lift_plane
    ⟨fun p : ℝ × ℝ => F (q p.1, p.2),
      F.continuous.comp ((continuous_projIcc.comp continuous_fst).prodMk continuous_snd)⟩
  have hGc : ∀ t : ℝ, Continuous fun s => G (s, t) := fun t =>
    G.continuous.comp (continuous_id.prodMk continuous_const)
  obtain ⟨j, hj⟩ := Circle.exists_int_forall_eq_add (hGc (2 * π)) (hGc 0) fun s =>
    ((hG (s, 2 * π)).trans (hper _)).trans (hG (s, 0)).symm
  have h0 : HasWinding (fun t => F (0, t)) j :=
    ⟨fun t => G (0, t), G.continuous.comp (continuous_const.prodMk continuous_id),
      fun t => (hG (0, t)).trans (by simp [q]), hj 0⟩
  rw [h.unique h0]
  exact ⟨fun t => G (1, t), G.continuous.comp (continuous_const.prodMk continuous_id),
    fun t => (hG (1, t)).trans (by simp [q]), hj 1⟩

variable {k : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- **The linking number does not change in a homotopy in the complement.** -/
theorem HasLinking.of_homotopy
    (F : C(I × ℝ, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hper : ∀ s, F (s, 2 * π) = F (s, 0)) (hoff : ∀ x, F x ∉ k.carrier) {d : ℤ}
    (h : HasLinking k (fun t => F (0, t)) d) : HasLinking k (fun t => F (1, t)) d := by
  intro U hU Θ hΘ γ' hγ'
  let F' : I × ℝ → k.complement := fun x => ⟨F x, hoff x⟩
  have h0 := h U hU Θ hΘ (fun t => F' (0, t)) fun t => rfl
  have h1 := HasWinding.of_homotopy
    ⟨fun x => Θ (F' x), Θ.continuous.comp (F.continuous.subtype_mk _)⟩
    (fun s => congrArg Θ (Subtype.ext (hper s))) h0
  have e : (fun t => Θ (γ' t)) = fun t => Θ (F' (1, t)) :=
    funext fun t => congrArg Θ (Subtype.ext (hγ' t))
  rw [e]
  exact h1

end FloerLinks.Greene

end
