/-
The symmetriser of the Hecke category does not depend on the chosen reduced words.
-/
import Canon.Lemmas.Hecke.PermBraid
import Canon.Skein.Hecke.Category

/-!
# The symmetriser and the choice of reduced words

The coupon relation of the Hecke category is stated with a chosen word of least length for each
permutation.  By Matsumoto's lemma two such words of one permutation give the same positive braid,
so the symmetriser `g_N`, and with it the Hecke category, does not depend on the choice.

## Main results

* `Braid.BraidGroup.prod_map_σ_eq`: words of least length of one permutation give one braid.
* `Homfly.positiveBraid_reducedWord`: the positive braid of any word of least length of a
  permutation is that of the chosen one.
* `Homfly.symmetriser_eq`: the symmetriser along any choice of words of least length.
-/

open CategoryTheory MonoidalCategory HeckeAlgebra

universe w

noncomputable section

/-- Matsumoto's lemma in the braid group: two words of least length of one permutation give the
same braid. -/
theorem Braid.BraidGroup.prod_map_σ_eq {n : ℕ} {π : Equiv.Perm (Fin n)}
    {u v : List (Fin (n - 1))} (hu : wordPerm u = π) (hv : wordPerm v = π)
    (hlu : u.length = permLength π) (hlv : v.length = permLength π) :
    (u.map Braid.BraidGroup.σ).prod = (v.map Braid.BraidGroup.σ).prod := by
  rcases n with _ | p
  · have hnil : ∀ a : List (Fin (0 - 1)), a = [] := fun a => by
      rcases a with _ | ⟨i, a⟩
      · rfl
      · exact i.elim0
    rw [hnil u, hnil v]
  · have red : ∀ a : List (Fin (p + 1 - 1)), wordPerm a = π → a.length = permLength π →
        Garside.Perm.IsReduced (m := p) a := fun a ha hla => by
      rw [Garside.Perm.IsReduced, hla, permLength_eq_invCount, ← ha]
      rfl
    exact Garside.Perm.matsumoto (m := p) (σ := Braid.BraidGroup.σ (n := p + 1))
      (fun i j h => Braid.BraidGroup.σ_comm h) (fun i j h => Braid.BraidGroup.σ_braid h)
      (red _ hu hlu) (red _ hv hlv) (hu.trans hv.symm)

namespace Homfly

/-- The chosen word may be replaced by any word of least length in the positive braid on upward
bands. -/
theorem positiveBraid_reducedWord {N : ℕ} {π : Equiv.Perm (Fin N)} {w : List (Fin (N - 1))}
    (hw : wordPerm w = π) (hl : w.length = permLength π) :
    positiveBraid (reducedWord π) = positiveBraid w := by
  obtain ⟨hl', hw'⟩ := reducedWord_spec π w hw
  unfold positiveBraid
  rw [Braid.BraidGroup.prod_map_σ_eq hw' hw hl' hl]

/-- The symmetriser, summed along any choice of words of least length for the permutations: the
coupon relations of the Hecke category do not depend on the choice made in their definition. -/
theorem symmetriser_eq {k : Type w} [Field k] (x : kˣ) {N : ℕ}
    (w : Equiv.Perm (Fin N) → List (Fin (N - 1))) (hw : ∀ π, wordPerm (w π) = π)
    (hl : ∀ π, (w π).length = permLength π) :
    symmetriser x N =
      ∑ π, jonesWenzlCoeff x N N π • FreeLinear.single (positiveBraid (w π)) :=
  Finset.sum_congr rfl fun π _ =>
    congrArg (fun b => jonesWenzlCoeff x N N π • FreeLinear.single b)
      (positiveBraid_reducedWord (hw π) (hl π))

/-- Every permutation has a word of least length, so the chosen one is never the default. -/
theorem exists_word_permLength {N : ℕ} (π : Equiv.Perm (Fin N)) :
    ∃ w : List (Fin (N - 1)), wordPerm w = π ∧ w.length = permLength π := by
  rcases N with _ | p
  · exact ⟨[], Subsingleton.elim _ _, permLength_one.symm.trans
      (congrArg permLength (Subsingleton.elim _ _))⟩
  · obtain ⟨w, hw, -⟩ := Garside.Perm.exists_isReduced π
    exact ⟨_, (reducedWord_spec π w hw).2, (reducedWord_spec π w hw).1⟩

end Homfly
