/-
The boundary of the band model misses the cores.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Frames.Proofs.Bands.Cores

/-!
# The boundary of the band model and the cores

The boundary chain runs along sides of bands of height `0` or `1` and along the odd arcs of the
circle, none of which meets a core: a core reaches the circle only in the middles of the arcs `2`
and `6`.

## Main results

* `FloerTheory.AbsoluteGrading.Bands.chain_notMem_cores`: the boundary misses the cores.
-/

open Set Real Surface.BandModel

noncomputable section

namespace FloerTheory.AbsoluteGrading.Bands

variable {g : ℕ}

/-- An odd arc misses every chord. -/
theorem arc_notMem_cores (i : Fin g) {k : ℕ} (hk : k = 1 ∨ k = 3 ∨ k = 5 ∨ k = 7)
    (s : unitInterval) : arc g i k s ∉ cores g := by
  rw [arc_apply]
  intro h
  obtain ⟨j, hj⟩ := (disc_mem_cores_iff (Circle.norm_coe _).le).1 h
  rw [chordSide_exp] at hj
  have hg := i.pos
  have hc : |(k : ℝ) + s - 9 / 2| ≤ 9 / 2 := by
    rw [abs_le]
    rcases hk with rfl | rfl | rfl | rfl <;> push_cast <;> constructor <;>
      linarith [s.2.1, s.2.2]
  rw [show step g * (8 * (i : ℝ) + k + s) - capAngle g j =
    step g * (8 * ((i : ℝ) - j) + ((k : ℝ) + s - 9 / 2)) by unfold capAngle; ring] at hj
  rcases eq_or_ne i j with rfl | hne
  · rw [sub_self, mul_zero, zero_add] at hj
    have h1g : (1 : ℝ) ≤ g := by exact_mod_cast hg
    rcases hk with rfl | rfl | rfl | rfl
    · linarith [cos_step_lt hg (x := ((1 : ℕ) : ℝ) + s - 9 / 2)
        (lt_abs.2 (.inr (by push_cast; linarith [s.2.2])))
        (abs_lt.2 ⟨by push_cast; linarith [s.2.1], by push_cast; linarith [s.2.2]⟩)]
    · linarith [lt_cos_step hg (x := ((3 : ℕ) : ℝ) + s - 9 / 2)
        (abs_lt.2 ⟨by push_cast; linarith [s.2.1], by push_cast; linarith [s.2.2]⟩)]
    · linarith [lt_cos_step hg (x := ((5 : ℕ) : ℝ) + s - 9 / 2)
        (abs_lt.2 ⟨by push_cast; linarith [s.2.1], by push_cast; linarith [s.2.2]⟩)]
    · linarith [cos_step_lt hg (x := ((7 : ℕ) : ℝ) + s - 9 / 2)
        (lt_abs.2 (.inl (by push_cast; linarith [s.2.1])))
        (abs_lt.2 ⟨by push_cast; linarith [s.2.1], by push_cast; linarith [s.2.2]⟩)]
  · obtain ⟨h2, h3⟩ := bounds_of_ne hne hc
    linarith [cos_step_lt hg h2 h3]

/-- **The boundary misses the cores.** -/
theorem chain_notMem_cores {c : C(unitInterval, ℂ × ℝ)} (hc : c ∈ chain g) (s : unitInterval) :
    c s ∉ cores g := by
  obtain ⟨i, -, hi⟩ := List.mem_flatMap.1 hc
  have hV : ∀ σ : unitInterval, (σ = 0 ∨ σ = 1) → ∀ t, bandV g i (σ, t) ∉ cores g :=
    fun σ hσ t h => by
    have h' := bandV_mem_cores_iff.1 h
    rcases hσ with rfl | rfl <;> simpa [middle] using congrArg Subtype.val h'
  simp only [handleChain, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bandH_notMem_cores _ _
  · exact arc_notMem_cores i (by norm_num) s
  · exact hV 0 (.inl rfl) _
  · exact arc_notMem_cores i (by norm_num) s
  · exact bandH_notMem_cores _ _
  · exact arc_notMem_cores i (by norm_num) s
  · exact hV 1 (.inr rfl) _
  · exact arc_notMem_cores i (by norm_num) s

end FloerTheory.AbsoluteGrading.Bands
