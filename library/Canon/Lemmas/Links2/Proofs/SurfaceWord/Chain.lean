/-
The twists about a chain of curves, in the proofs and in the library.
-/
import Canon.Lemmas.FiniteTypeFoundations.MoritaCore.ThirdTerm
import Canon.Lemmas.Links2.Proofs.SurfaceWord.Stabilizer

/-!
# The generators of Humphries

The proofs give the twists about a chain of curves by tables of words, in genus three and in genus
two.  They are the inverses of the official positive twists.

## Main results

* `Published2.Links.SurfaceWord.stabilizerEquiv_chain`: the twists in genus three.
* `Published2.Links.SurfaceWord.chainAut_eq`: the same for the automorphisms of the free group.
* `Published2.Links.SurfaceWord.stabilizerEquiv_pairTwist`: the twists in genus two.
-/

open FiniteTypeFoundations.MoritaCore
open Published2.SurfaceWord
open Surface.Johnson (wordStabilizer)

namespace Published2.Links.SurfaceWord

variable {g : ℕ}

/-- The table with `b i ↦ b i * (a i)⁻¹` belongs to the positive twist about `a i`. -/
theorem stabilizerEquiv_eq_twistA {α : wordStabilizer g} {i : Fin g}
    (h : Represents (α : MulAut _) (tableA i false)) : stabilizerEquiv g α = twistA i := by
  refine stabilizer_ext (fun j => (h (.inl j)).trans ?_) fun j => (h (.inr j)).trans ?_ <;>
    rw [tableA]
  · rw [if_neg Sum.inl_ne_inr, twistA_a]
    rfl
  · rw [twistA_b]
    by_cases hj : j = i
    · subst hj
      rw [if_pos rfl, if_pos rfl]
      rfl
    · rw [if_neg (Sum.inr_injective.ne hj), if_neg hj]
      rfl

/-- The table with `a i ↦ a i * b i` belongs to the positive twist about `b i`. -/
theorem stabilizerEquiv_eq_twist {α : wordStabilizer g} {i : Fin g}
    (h : Represents (α : MulAut _) (tableB i false)) : stabilizerEquiv g α = twist i := by
  refine stabilizer_ext (fun j => (h (.inl j)).trans ?_) fun j => (h (.inr j)).trans ?_ <;>
    rw [tableB]
  · rw [twist_a]
    by_cases hj : j = i
    · subst hj
      rw [if_pos rfl, if_pos rfl]
      rfl
    · rw [if_neg (Sum.inl_injective.ne hj), if_neg hj]
      rfl
  · rw [if_neg Sum.inr_ne_inl, twist_b]
    rfl

/-- The table with `b i ↦ q * b i`, `a j ↦ q * a j * q⁻¹` and `b j ↦ b j * q⁻¹` belongs to the
positive twist about the curve `q` that joins the handles `i` and `j = i + 1`. -/
theorem stabilizerEquiv_eq_twistC {α : wordStabilizer g} {i j : Fin g} (hi : i.1 + 2 ≤ g)
    (hj : j.1 = i.1 + 1) (h : Represents (α : MulAut _) (tableQ i j false)) :
    stabilizerEquiv g α = twistC hi := by
  have hne : i ≠ j := fun e => by simp [e] at hj
  refine stabilizer_ext (fun l => (h (.inl l)).trans ?_) fun l => (h (.inr l)).trans ?_ <;>
    rw [tableQ]
  · rw [if_neg Sum.inl_ne_inr]
    by_cases hl : l = j
    · subst hl
      rw [if_pos rfl]
      exact (twistC_snd_a hi hj).symm
    · rw [if_neg (Sum.inl_injective.ne hl), if_neg Sum.inl_ne_inr]
      by_cases hl' : l = i
      · subst hl'
        exact (twistC_fst_a hi).symm
      · exact (twistC_of_ne hi hj hl' hl).1.symm
  · by_cases hl' : l = i
    · subst hl'
      rw [if_pos rfl]
      exact (twistC_fst_b hi hj).symm
    · rw [if_neg (Sum.inr_injective.ne hl'), if_neg Sum.inr_ne_inl]
      by_cases hl : l = j
      · subst hl
        rw [if_pos rfl]
        exact (twistC_snd_b hi hj).symm
      · rw [if_neg (Sum.inr_injective.ne hl)]
        exact (twistC_of_ne hi hj hl' hl).2.symm

/-- The generators of Humphries with even labels. -/
theorem humphriesTwist_even {n : ℕ} (h : n < g) : humphriesTwist g (2 * n + 2) = twist ⟨n, h⟩ := by
  simp [humphriesTwist, h]

/-- The generators of Humphries with odd labels from three on. -/
theorem humphriesTwist_odd {n : ℕ} (h : n + 2 ≤ g) : humphriesTwist g (2 * n + 3) = twistC h := by
  have h2 : (2 * n + 1) / 2 = n := by omega
  have h1 : ¬ Even (2 * n + 1) := by simp
  simp only [humphriesTwist, if_neg h1, h2, dif_pos h]

/-- There are no generators of Humphries with labels above `2 g`. -/
theorem humphriesTwist_of_lt {n : ℕ} (h : 2 * g ≤ n) (h0 : 0 < n) :
    humphriesTwist g (n + 1) = 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h0
  rw [humphriesTwist]
  split_ifs with h1 <;> first | rfl | (rw [Nat.even_iff] at h1; omega)

/-- **The twists about the chain agree** up to the direction, for every label: the twists of the
proofs in genus three are the inverses of the official generators of Humphries. -/
theorem stabilizerEquiv_chain (n : ℕ) :
    stabilizerEquiv 3 (chain n) = (humphriesTwist 3 n)⁻¹ := by
  by_cases hn : n < 7
  · have h : Represents ((chain n)⁻¹ : wordStabilizer 3).1 (chainTable ⟨n, hn⟩ false) := by
      rw [chain, dif_pos hn]
      exact represents_chainAut_inv ⟨n, hn⟩
    rw [← inv_eq_iff_eq_inv, ← map_inv]
    match n with
    | 0 => exact stabilizerEquiv_eq_twistA h
    | 1 => exact stabilizerEquiv_eq_twistA h
    | 2 => exact (stabilizerEquiv_eq_twist h).trans (humphriesTwist_even (n := 0) _).symm
    | 3 =>
      exact (stabilizerEquiv_eq_twistC (Nat.le_succ 2) rfl h).trans
        (humphriesTwist_odd (n := 0) _).symm
    | 4 => exact (stabilizerEquiv_eq_twist h).trans (humphriesTwist_even (n := 1) _).symm
    | 5 => exact (stabilizerEquiv_eq_twistC le_rfl rfl h).trans (humphriesTwist_odd (n := 1) _).symm
    | 6 => exact (stabilizerEquiv_eq_twist h).trans (humphriesTwist_even (n := 2) _).symm
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt (not_lt.1 hn)
    rw [chain, dif_neg hn, map_one, humphriesTwist_of_lt (by omega) (by omega), inv_one]

/-- The same for the automorphisms of the free group: a twist of the chain is the inverse of the
generator of Humphries with its label. -/
theorem chainAut_eq (i : Fin 7) : chainAut i = (humphriesTwist 3 i)⁻¹.1 := by
  rw [← stabilizerEquiv_chain, chain, dif_pos i.2]
  rfl

/-- **The twists in genus two agree** up to the direction: the five twists of the proofs are the
inverses of the official generators of Humphries with the labels `1`, `0`, `2`, `4` and `3`. -/
theorem stabilizerEquiv_pairTwist (i : Fin 5) :
    stabilizerEquiv 2 (pairTwist i) = (humphriesTwist 2 (![1, 0, 2, 4, 3] i))⁻¹ := by
  have h : Represents ((pairTwist i)⁻¹ : wordStabilizer 2).1 (pairTable i false) := fun x =>
    FreeGroup.lift_apply_of (f := fun x => FreeGroup.mk (pairTable i false x))
  rw [← inv_eq_iff_eq_inv, ← map_inv]
  match i with
  | 0 => exact stabilizerEquiv_eq_twistA h
  | 1 => exact stabilizerEquiv_eq_twistA h
  | 2 => exact (stabilizerEquiv_eq_twist h).trans (humphriesTwist_even (n := 0) _).symm
  | 3 => exact (stabilizerEquiv_eq_twist h).trans (humphriesTwist_even (n := 1) _).symm
  | 4 => exact (stabilizerEquiv_eq_twistC le_rfl rfl h).trans (humphriesTwist_odd (n := 0) _).symm

end Published2.Links.SurfaceWord
