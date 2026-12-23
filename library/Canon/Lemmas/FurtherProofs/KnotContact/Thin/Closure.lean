/-
Thin knots from strands.
-/
import Canon.Lemmas.Braid.ClosedBraid.SumKnot
import Canon.Lemmas.Braid.ConfLoop.Trans
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Ripple

/-!
# The thin knot of some strands

Strands that form one cycle close up to a thin knot, whose isotopy class is that of any knot that
follows homotopic strands.

## Main results

* `KnotContact.Thin.exists_isKnot`
* `KnotContact.Thin.IsKnot.isotopicB`
-/

open scoped ContDiff Manifold

namespace KnotContact.Thin

open Braid Braid.ClosedBraid

variable {n : ℕ} {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}

/-- Strands may be shrunk to the unit circle. -/
theorem confHomotopic_shrink (h : IsConfLoop ρ r z) {ε : ℝ} (hε : 0 < ε) :
    ConfHomotopic ρ (fun i θ => 1 + ε * r i θ) (fun i θ => ε * z i θ) r z := by
  refine ⟨fun u i θ => (1 - u) + ((1 - u) * ε + u) * r i θ,
    fun u i θ => 0 + ((1 - u) * ε + u) * z i θ, fun i => ?_, fun i => ?_, fun u hu => ?_,
    ?_, ?_, ?_, ?_⟩
  · have := h.contDiff_r i
    fun_prop
  · have := h.contDiff_z i
    fun_prop
  · have h1 : 0 < (1 - u) * ε + u := by
      rcases hu.1.eq_or_lt with rfl | h0
      · simpa using hε
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [hu.2]) hε.le) h0
    exact isConfLoop_wave h contDiff_const contDiff_const contDiff_const contDiff_id
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => h1.ne')
      fun i θ => add_pos_of_nonneg_of_pos (by linarith [hu.2]) (mul_pos h1 (h.pos i θ))
  all_goals
    funext i θ
    simp

/-- Strands that form one cycle close up to a knot that starts at any of them. -/
theorem exists_knot (h : IsConfLoop ρ r z) (hρ : ∀ i j, ρ.SameCycle i j) (i : Fin n) :
    ∃ K : SpaceKnot, ∀ t, K 0 t = cyl (r i (n * t), z i (n * t)) (n * t) := by
  have hf : ∀ k, ∃! _ : Fin 1, ρ.SameCycle i k := fun k =>
    ⟨0, hρ i k, fun _ _ => Subsingleton.elim _ _⟩
  refine ⟨strandLink ρ (fun k θ => (r k θ, z k θ)) (fun _ => i) hf
    (fun k => (h.contDiff_r k).prodMk (h.contDiff_z k))
    (fun k θ => Prod.ext (h.shift_r k θ) (h.shift_z k θ))
    (fun θ k l hkl => h.inj θ k l (congrArg Prod.fst hkl) (congrArg Prod.snd hkl)) h.pos,
    fun t => ?_⟩
  refine (strandLink_apply _ _ _ _ _ _ _ _ _ _).trans ?_
  rw [minimalPeriod_eq_of_forall_sameCycle hρ]

/-- Strands that form one cycle close up to a thin knot. -/
theorem exists_isKnot (h : IsConfLoop ρ r z) (hρ : ∀ i j, ρ.SameCycle i j) (hn : 0 < n) {ε : ℝ}
    (hε : 0 < ε) : ∃ K : SpaceKnot, IsKnot r z ε K := by
  obtain ⟨K, hK⟩ := exists_knot (confHomotopic_shrink h hε).symm.isConfLoop_right hρ ⟨0, hn⟩
  exact ⟨K, _, hK⟩

/-- The thin knot of strands is isotopic to the knot that follows them, or homotopic strands. -/
theorem IsKnot.isotopicB {r' z' : Fin n → ℝ → ℝ} (h : ConfHomotopic ρ r z r' z')
    (hρ : ∀ i j, ρ.SameCycle i j) {ε : ℝ} (hε : 0 < ε) {K L : SpaceKnot} (hK : IsKnot r' z' ε K)
    (hL : ∃ i, ∀ t, L 0 t = cyl (r i (n * t), z i (n * t)) (n * t)) : K.IsotopicB L := by
  obtain ⟨i, hi⟩ := hK
  obtain ⟨j, hj⟩ := hL
  have hc := confHomotopic_shrink h.isConfLoop_right hε
  have hc' := hc.symm.isConfLoop_right
  obtain ⟨K', hK'⟩ := exists_knot hc' hρ j
  obtain ⟨k, rfl⟩ := hρ i j
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 i.pos.ne'
  -- the parameter is turned so that the knots start at one strand
  have h1 : K.IsotopicB K' := by
    refine Knot.Link.isotopic_shift (fun _ => k * (2 * Real.pi) / n) fun c t => ?_
    obtain rfl := Subsingleton.elim c 0
    rw [hK', hi, mul_add, mul_div_cancel₀ _ hn, point, hc'.shift_r_int k i, hc'.shift_z_int k i,
      cyl_add_int_mul_two_pi]
  refine h1.trans (isotopic_of_confHomotopic (hc.trans h.symm) (fun _ => (ρ ^ k) i)
    (fun l => ⟨0, hρ _ l, fun _ _ => Subsingleton.elim _ _⟩) K' L (fun c t => ?_) fun c t => ?_)
  all_goals
    obtain rfl := Subsingleton.elim c 0
    rw [minimalPeriod_eq_of_forall_sameCycle hρ]
  exacts [hK' t, hj t]

end KnotContact.Thin
