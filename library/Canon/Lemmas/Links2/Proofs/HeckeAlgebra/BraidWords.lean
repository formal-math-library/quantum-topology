import Canon.Hecke.BraidHom
import Canon.Lemmas.Braid.ExponentSum
import Canon.Lemmas.LMOV.Configuration.Ordinary
import Canon.Lemmas.Links2.Proofs.HeckeAlgebra.Crossings
import Mathlib.GroupTheory.NoncommCoprod

/-!
# Braid words in the Hecke algebra

The proof of the integrality theorem of Labastida, Mariño, Ooguri and Vafa takes a braid word to an
element of the Hecke algebra `H_q(N)` at `q = s²`, in which a crossing is `s⁻¹ T i`.  This element
is the image of the braid of the word under the official homomorphism from the braid group, up to
the power of `s` that belongs to the exponent sum of the braid.

## Main results

* `Published2.Links.HeckeBraidWords.wordElt_eq`: the element of a word is the image of its braid
  under the homomorphism whose crossings are `s⁻¹ T i`.
* `Published2.Links.HeckeBraidWords.braidHom_eq`: the image of the braid of a word under the
  homomorphism that sends each generator `σ i` to `T i`.
-/

open Braid LMOV.Cable LMOV.Configuration LMOV.Congruence

namespace Published2.Links.HeckeBraidWords

variable {R : Type*} [CommRing R] (s : Rˣ) (N : ℕ)

/-- The braid on `N` strands of a word whose letters are natural numbers: the letter `(i, true)` is
the generator `σ i`, the letter `(i, false)` is its inverse, and both are trivial for `i ≥ N - 1`.
-/
def braid (x : List (ℕ × Bool)) : BraidGroup N :=
  (x.map fun l => cond l.2 (BraidGroup.σNat N l.1) (BraidGroup.σNat N l.1)⁻¹).prod

/-- The braid of a word on bundles of one strand. -/
theorem wordBraid_eq (x : List (ℕ × Bool)) : wordBraid N x (fun _ => 1) = braid N x := by
  induction x with
  | nil => rfl
  | cons l x ih =>
    obtain ⟨i, b⟩ := l
    have h1 : offset (fun _ => 1) i = i := by simp [offset]
    rw [wordBraid, letterBraid_ones N i b rfl rfl, h1, braid, List.map_cons, List.prod_cons]
    exact congrArg _ ih

/-- **The element of a braid word** is the image of its braid under the official homomorphism from
the braid group that sends each generator to the crossing `s⁻¹ T i`. -/
theorem wordElt_eq (x : List (ℕ × Bool)) :
    wordElt s N x = HeckeA.crossingHom s 1 N (braid N x) := by
  rw [wordElt, wordBraid_eq, HeckeCrossing.crossHom_eq]

/-- The two official homomorphisms from the braid group to the Hecke algebra, with values `T i` and
`s⁻¹ T i` on the generators, differ by `s` to the exponent sum. -/
theorem braidHom_apply_eq [Invertible ((s : R) ^ 2)] (β : BraidGroup N) :
    HeckeAlgebraB.braidHom ((s : R) ^ 2 - 1) ((s : R) ^ 2) N β =
      ((s ^ Multiplicative.toAdd (BraidGroup.exponentSum N β) : Rˣ) : R) •
        (HeckeA.crossingHom s 1 N β : Hk s N) := by
  have h : HeckeAlgebraB.braidUnitHom ((s : R) ^ 2 - 1) ((s : R) ^ 2) N =
      (MonoidHom.noncommCoprod (Units.map (algebraMap R (Hk s N) : R →* Hk s N))
        (HeckeA.crossingHom s 1 N) fun r x => Units.ext (Algebra.commutes (r : R) _)).comp
          (((zpowersHom Rˣ s).comp (BraidGroup.exponentSum N)).prod (MonoidHom.id _)) := by
    refine BraidGroup.hom_ext fun i => Units.ext ?_
    simp only [HeckeAlgebraB.braidUnitHom, HeckeA.crossingHom, BraidGroup.lift_σ,
      MonoidHom.comp_apply, MonoidHom.prod_apply, MonoidHom.id_apply, MonoidHom.noncommCoprod_apply,
      BraidGroup.exponentSum_σ, zpowersHom_apply, toAdd_ofAdd, zpow_one, Units.val_mul,
      Units.coe_map]
    refine .trans ?_ (Algebra.smul_def _ _)
    rw [HeckeA.crossing, smul_smul, Units.val_one, one_mul, Units.mul_inv, one_smul]
    rfl
  refine (congrArg Units.val (DFunLike.congr_fun h β)).trans ?_
  exact (Algebra.smul_def _ _).symm

/-- **The image of a braid under the official homomorphism that sends each generator `σ i` to
`T i`** is the element of the braid word, multiplied by `s` to the exponent sum of the braid. -/
theorem braidHom_eq [Invertible ((s : R) ^ 2)] (x : List (ℕ × Bool)) :
    HeckeAlgebraB.braidHom ((s : R) ^ 2 - 1) ((s : R) ^ 2) N (braid N x) =
      ((s ^ Multiplicative.toAdd (BraidGroup.exponentSum N (braid N x)) : Rˣ) : R) •
        wordElt s N x := by
  rw [braidHom_apply_eq, wordElt_eq]

end Published2.Links.HeckeBraidWords
