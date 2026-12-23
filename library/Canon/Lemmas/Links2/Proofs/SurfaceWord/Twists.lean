/-
Twists and exchanges of handles in the stabiliser of the surface word, in the proofs and in the
library.
-/
import Canon.Lemmas.FiniteTypeFoundations.JohnsonKernel.Words
import Canon.Lemmas.Links2.Proofs.SurfaceWord.Stabilizer

/-!
# Twists and exchanges in the stabiliser of the surface word

## Main results

* `Published2.Links.SurfaceWord.stabilizerEquiv_alpha`: the twists about the curves `a i`.
* `Published2.Links.SurfaceWord.stabilizerEquiv_beta`: the twists about the curves `b i`.
* `Published2.Links.SurfaceWord.stabilizerEquiv_gamma`: the twists about the curves that join two
  neighbouring handles.
* `Published2.Links.SurfaceWord.stabilizerEquiv_exchange`: the exchanges of two neighbours.
* `Published2.Links.SurfaceWord.stabilizerEquiv_tail`: the extension to a new first handle.
-/

open FiniteTypeFoundations
open Published2.SurfaceWord
open Surface.Johnson (wordStabilizer)

namespace Published2.Links.SurfaceWord

variable {g n : ℕ}

/-- **The twists about `b i` agree** for every handle. -/
theorem stabilizerEquiv_beta (i : Fin g) :
    stabilizerEquiv g (JohnsonKernel.beta i) = twist i :=
  stabilizer_ext (fun j => (JohnsonKernel.alpha_beta_gen i j).2.2.1.trans (twist_a i j).symm)
    fun j => (JohnsonKernel.alpha_beta_gen i j).2.2.2.trans (twist_b i j).symm

/-- **The twists about `a i` agree** up to the direction: for every handle the twist `b i ↦ b i a i`
of the proofs is the inverse of the official positive twist. -/
theorem stabilizerEquiv_alpha (i : Fin g) :
    stabilizerEquiv g (JohnsonKernel.alpha i) = (twistA i)⁻¹ := by
  have hA (j : Fin g) : (stabilizerEquiv g (JohnsonKernel.alpha i)).1 (a j) = a j :=
    (JohnsonKernel.alpha_beta_gen i j).1
  have hB (j : Fin g) : (stabilizerEquiv g (JohnsonKernel.alpha i)).1 (b j) =
      if j = i then b j * a j else b j := (JohnsonKernel.alpha_beta_gen i j).2.1
  refine eq_inv_of_mul_eq_one_left (stabilizer_ext (fun j => ?_) fun j => ?_)
  · rw [Subgroup.coe_mul, MulAut.mul_apply, twistA_a, hA]
    rfl
  · rw [Subgroup.coe_mul, MulAut.mul_apply, twistA_b]
    by_cases h : j = i
    · rw [if_pos h, map_mul, map_inv, hA, hB, if_pos h]
      exact mul_inv_cancel_right _ _
    · rw [if_neg h, hB, if_neg h]
      rfl

/-- A handle is the handle `k`, the next one, or another one. -/
theorem eq_or_eq_or_ne (k : Fin n) (j : Fin (n + 1)) :
    j = k.castSucc ∨ j = k.succ ∨ j ≠ k.castSucc ∧ j ≠ k.succ := by
  tauto

/-- **The twists about the joining curves agree** for all pairs of neighbouring handles. -/
theorem stabilizerEquiv_gamma (k : Fin n) :
    stabilizerEquiv (n + 1) (JohnsonKernel.gamma k) =
      twistC (i := k) (Nat.succ_le_succ k.isLt) := by
  have h : (k.castSucc : ℕ) + 2 ≤ n + 1 := Nat.succ_le_succ k.isLt
  have hk : k.succ.1 = k.castSucc.1 + 1 := rfl
  have hne : k.castSucc ≠ k.succ := (Fin.castSucc_lt_succ (i := k)).ne
  refine stabilizer_ext (fun j => ?_) fun j => ?_ <;>
    refine (JohnsonKernel.gamma_gen k _).trans ?_ <;> rw [JohnsonKernel.joinImages] <;>
    obtain rfl | rfl | ⟨h₁, h₂⟩ := eq_or_eq_or_ne k j
  · refine Eq.trans ?_ (twistC_fst_a h).symm
    simp [hne]
  · refine Eq.trans ?_ (twistC_snd_a h hk).symm
    simp [JohnsonKernel.joinWord, joiningCurve]
  · refine Eq.trans ?_ (twistC_of_ne h hk h₁ h₂).1.symm
    simp [h₂]
  · refine Eq.trans ?_ (twistC_fst_b h hk).symm
    simp [JohnsonKernel.joinWord, joiningCurve]
  · refine Eq.trans ?_ (twistC_snd_b h hk).symm
    simp [JohnsonKernel.joinWord, joiningCurve, hne.symm]
  · refine Eq.trans ?_ (twistC_of_ne h hk h₁ h₂).2.symm
    simp [h₁, h₂]

/-- **The exchanges agree** for all pairs of neighbouring handles. -/
theorem stabilizerEquiv_exchange (k : Fin n) :
    stabilizerEquiv (n + 1) (JohnsonKernel.exchange k) = Published2.SurfaceWord.exchange k := by
  refine stabilizer_ext (fun j => (JohnsonKernel.exchange_gen k (.inl j)).trans ?_)
    fun j => (JohnsonKernel.exchange_gen k (.inr j)).trans ?_
  · rw [exchange_a]
    by_cases h : j = k.castSucc <;> simp [JohnsonKernel.exchangeImages, h]
  · rw [exchange_b]
    by_cases h : j = k.castSucc <;> simp [JohnsonKernel.exchangeImages, h]

/-- The generators of the later handles are those of the subsurface that begins with the second
handle. -/
theorem behind_eq_handles : JohnsonKernel.behind n = handles (p := 1) (Nat.add_comm 1 n).le := by
  funext x
  rcases x with i | i
  · exact congrArg Sum.inl (Fin.ext (Nat.add_comm _ _))
  · exact congrArg Sum.inr (Fin.ext (Nat.add_comm _ _))

/-- **The extensions agree**: the extension of an automorphism by the identity on a new first handle
is the official map for the subsurface that consists of the other handles. -/
theorem stabilizerEquiv_tail (α : wordStabilizer n) :
    stabilizerEquiv (n + 1) (JohnsonKernel.tail n α) =
      subsurface (p := 1) (Nat.add_comm 1 n).le (stabilizerEquiv n α) := by
  have h (x : Fin n ⊕ Fin n) := subsurface_of (p := 1) (Nat.add_comm 1 n).le (stabilizerEquiv n α) x
  have h0 := subsurface_of_outside (p := 1) (Nat.add_comm 1 n).le (stabilizerEquiv n α)
    (i := 0) (.inl Nat.one_pos)
  rw [← behind_eq_handles] at h
  refine stabilizer_ext (fun j => ?_) fun j => ?_ <;> induction j using Fin.cases with
    | zero => ?_
    | succ i => ?_
  · exact (JohnsonKernel.tail_gen_zero α).1.trans h0.1.symm
  · exact (JohnsonKernel.tail_gen_succ α i).1.trans (h (.inl i)).symm
  · exact (JohnsonKernel.tail_gen_zero α).2.trans h0.2.symm
  · exact (JohnsonKernel.tail_gen_succ α i).2.trans (h (.inr i)).symm

end Published2.Links.SurfaceWord
