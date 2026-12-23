/-
The closed braid read off a loop of configurations beside a vertical line.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Braiding.LoopPush
import Canon.Lemmas.FloerLinks.GrigsbyNi.Braiding.Reading
import Canon.Lemmas.Braid.ClosedBraid.Closure
import Canon.Lemmas.Braid.ClosedBraid.Reads

/-!
# The closed braid of a loop in standard position

A loop of configurations that is in standard position at angle zero has, up to an annular isotopy
of the images under the map about a line between two of the slots, the form of the closed braid of
the word it reads.

## Main results

* `FloerLinks.GrigsbyNi.Braiding.exists_word_form`: the closed braid.
-/

open Braid Braid.ClosedBraid Knot Set Real
open scoped ContDiff Manifold

noncomputable section

namespace FloerLinks.GrigsbyNi.Braiding

variable {N l n' : ℕ} {π' : Equiv.Perm (Fin N)}

/-- Near the standard position the slots are given by the radii. -/
theorem eq_refl_of_standard {r : Fin N → ℝ} (hr : ∀ k : Fin N, |r k - ((N : ℝ) - (k : ℕ))| < 1 / 4)
    {e : Fin N ≃ Fin N} (he : ∀ a b, e a < e b → r b < r a) : e = Equiv.refl _ := by
  have hmono : StrictMono e.symm := by
    intro i j hij
    have h := he (e.symm i) (e.symm j) (by simpa using hij)
    obtain ⟨h1, h2⟩ := abs_lt.1 (hr (e.symm i))
    obtain ⟨h3, h4⟩ := abs_lt.1 (hr (e.symm j))
    refine lt_of_le_of_ne ?_ (e.symm.injective.ne hij.ne)
    rw [Fin.le_def]
    have : ((e.symm i : ℕ) : ℝ) < (e.symm j : ℕ) + 1 := by linarith
    exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
  refine Equiv.ext fun a => ?_
  have h : e.symm (e a) = e a := le_antisymm hmono.apply_le hmono.le_apply
  rw [Equiv.symm_apply_apply] at h
  simp [← h]

/-- The base configurations near standard position miss the line between two slots. -/
theorem baseOff_zero_of_near {x y : ℝ} {k : Fin N} (h : |x - ((N : ℝ) - (k : ℕ))| < 1 / 4) :
    BaseOff ((N : ℝ) - n' + 1 / 2) 0 x y := by
  intro heq
  rw [zero_mul, sub_eq_zero] at heq
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  rcases Nat.lt_or_ge (k : ℕ) n' with hk | hk
  · have : ((k : ℕ) : ℝ) + 1 ≤ n' := by exact_mod_cast hk
    linarith
  · have : (n' : ℝ) ≤ (k : ℕ) := by exact_mod_cast hk
    linarith

/-- **The word of a loop in standard position.** -/
theorem exists_word_form (hn : n' ≤ N) {r z : Fin N → ℝ → ℝ} (hc : IsConfLoop π' r z)
    (hbase : ∀ k : Fin N, r k 0 = (N : ℝ) - (k : ℕ) ∧ z k 0 = 0) {f : Fin l → Fin N}
    (hf : ∀ k, ∃! c, π'.SameCycle (f c) k) {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l}
    (hK : IsLoopPush ((N : ℝ) - n' + 1 / 2) 0 π' r z f K) (hKa : K.IsAnnular) :
    ∃ (w : List (Fin (N - 1) × Bool)) (hw : ∀ k, ∃! c, (strandPerm w).SameCycle (f c) k)
      (K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l),
      (∀ c t, K' c t = pushMap ((N : ℝ) - n' + 1 / 2) 0 (closedBraid w f hw c t)) ∧
      K'.IsAnnular ∧ K.AnnularIsotopic K' := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · refine ⟨[], fun k => k.elim0, K, fun c => (f c).elim0, hKa, Equiv.refl _, fun _ => K,
      fun i => (f i).elim0, ?_, rfl, fun _ => hKa⟩
    ext i
    exact (f i).elim0
  have hA : 0 < (N : ℝ) - n' + 1 / 2 := by
    have : (n' : ℝ) ≤ N := by exact_mod_cast hn
    linarith
  obtain ⟨e, w, r₁, z₁, hc₁, hpat, hclose, hread⟩ :=
    exists_near_readsOn hN hc (c := 1 / 4) (by norm_num)
  have hr₁ : ∀ k : Fin N, |r₁ k 0 - ((N : ℝ) - (k : ℕ))| < 1 / 4 := fun k =>
    (hbase k).1 ▸ (hclose k 0).1
  obtain rfl := eq_refl_of_standard hr₁ hread.idle_start
  obtain rfl : π' = strandPerm w := Equiv.ext fun a => by
    have h1 := ReadsOn.monodromy_eq hc₁ hread a
    have h2 := ReadsOn.monodromy_eq (isConfLoop_strandPos w) (readsOn_strandPos w) a
    simpa using h1.trans h2.symm
  have hcl : ∀ {x : ℝ} {k : Fin N}, |x - ((N : ℝ) - (k : ℕ))| < 1 / 4 → ∀ u ∈ Icc (0 : ℝ) 1,
      |(1 - u) * x + u * ((N : ℝ) - (k : ℕ)) - ((N : ℝ) - (k : ℕ))| < 1 / 4 := fun {x k} h u hu => by
    rw [show (1 - u) * x + u * ((N : ℝ) - (k : ℕ)) - ((N : ℝ) - (k : ℕ)) =
      (1 - u) * (x - ((N : ℝ) - (k : ℕ))) by ring, abs_mul, abs_of_nonneg (sub_nonneg.2 hu.2)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [hu.1])).trans_lt h
  -- to the loop that reads the word
  obtain ⟨K₁, hK₁, -, hiso₁⟩ := exists_segment_move hc hc₁ (fun θ k j h => hpat θ k j h) hA le_rfl
    hA le_rfl (fun u hu k => by
      rw [show (1 - u) * ((N : ℝ) - n' + 1 / 2) + u * ((N : ℝ) - n' + 1 / 2) =
        (N : ℝ) - n' + 1 / 2 by ring, mul_zero, mul_zero, add_zero, (hbase k).1]
      have := hcl (hr₁ k) (1 - u) ⟨sub_nonneg.2 hu.2, by linarith [hu.1]⟩
      refine baseOff_zero_of_near (k := k) ?_
      rwa [sub_sub_cancel, add_comm] at this) hf hK
  -- to the closed braid at another speed
  obtain ⟨φ, hφ, hφ0, hφ1, hφp⟩ := ReadsOn.exists_reparam hread (readsOn_strandPos w)
  obtain ⟨Φ, hΦ, hΦs, hΦe⟩ := exists_reparam_extension hφ hφ0 hφ1
  have hΦ0 : Φ 0 = 0 := (hΦe 0 ⟨le_rfl, two_pi_pos⟩).trans (hφ0 0 le_rfl)
  have hc₂ := (isConfLoop_strandPos w).comp_reparam hΦ hΦs
  have hpat₂ : ∀ θ k j, k ≠ j →
      0 < (r₁ k θ - r₁ j θ) * ((strandPos w k (Φ θ)).1 - (strandPos w j (Φ θ)).1) ∨
        0 < (z₁ k θ - z₁ j θ) * ((strandPos w k (Φ θ)).2 - (strandPos w j (Φ θ)).2) := by
    intro θ k j hkj
    refine @forall_of_forall_Ico _ (strandPerm w) (fun k j θ =>
      0 < (r₁ k θ - r₁ j θ) * ((strandPos w k (Φ θ)).1 - (strandPos w j (Φ θ)).1) ∨
        0 < (z₁ k θ - z₁ j θ) * ((strandPos w k (Φ θ)).2 - (strandPos w j (Φ θ)).2))
      (fun k j θ => by simp only [hc₁.shift_r, hc₁.shift_z, hΦs, strandPos_add_two_pi])
      (fun θ hθ a b hab => ?_) θ k j hkj
    have h := hφp θ ⟨hθ.1, hθ.2.le⟩ a b hab
    rw [← hΦe θ hθ] at h
    exact h
  obtain ⟨K₂, hK₂, -, hiso₂⟩ := exists_segment_move hc₁ hc₂ hpat₂ hA le_rfl hA le_rfl
    (fun u hu k => by
      rw [show (1 - u) * ((N : ℝ) - n' + 1 / 2) + u * ((N : ℝ) - n' + 1 / 2) =
        (N : ℝ) - n' + 1 / 2 by ring, mul_zero, mul_zero, add_zero, hΦ0, strandPos_zero]
      exact baseOff_zero_of_near (hcl (hr₁ k) u hu)) hf hK₁
  -- to the closed braid
  have hψ : ContDiff ℝ ∞ fun p : ℝ × ℝ => (1 - p.1) * Φ p.2 + p.1 * p.2 :=
    ((contDiff_const.sub contDiff_fst).mul (hΦ.comp contDiff_snd)).add
      (contDiff_fst.mul contDiff_snd)
  obtain ⟨K₃, hK₃, hKa₃, hiso₃⟩ := exists_loopPush (π' := strandPerm w)
    (a := fun _ => (N : ℝ) - n' + 1 / 2) (ε := fun _ => 0) contDiff_const contDiff_const
    (fun _ _ => hA) (fun _ _ => le_rfl)
    (R := fun u k θ => (strandPos w k ((1 - u) * Φ θ + u * θ)).1)
    (Z := fun u k θ => (strandPos w k ((1 - u) * Φ θ + u * θ)).2)
    (fun k => ((isConfLoop_strandPos w).contDiff_r k).comp hψ)
    (fun k => ((isConfLoop_strandPos w).contDiff_z k).comp hψ)
    (fun u _ => (isConfLoop_strandPos w).comp_reparam (φ := fun θ => (1 - u) * Φ θ + u * θ)
      ((contDiff_const.mul hΦ).add (contDiff_const.mul contDiff_id))
      fun θ => by rw [hΦs]; ring)
    (fun u _ k => by
      simp only [hΦ0, mul_zero, add_zero, strandPos_zero]
      exact baseOff_zero_of_near (k := k) (by norm_num)) hf (K := K₂)
    (fun c t => by simpa using hK₂ c t)
  refine ⟨w, hf, K₃, fun c t => ?_, hKa₃, hiso₁.trans (hiso₂.trans hiso₃)⟩
  rw [hK₃ c t, closedBraid_apply]
  simp

end FloerLinks.GrigsbyNi.Braiding

end
