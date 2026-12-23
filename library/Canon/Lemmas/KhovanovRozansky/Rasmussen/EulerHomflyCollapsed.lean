import Canon.Lemmas.KhovanovRozansky.Rasmussen.EulerCharacteristic
import Canon.Lemmas.Soergel.Hochschild
import Canon.Lemmas.Soergel.EulerFinite

/-!
# The Euler characteristic of the collapsed triply graded homology

In each quantum degree the Euler characteristic of the collapsed triply graded homology of a
braid word is, up to a sign, a finite sum over the Hochschild degrees of Euler characteristics
of the triply graded homology defined from Hochschild homology.

## Main results

* `KhovanovRozansky.Rasmussen.finrank_collapsedHHH_eq_sum`: the dimension of the collapsed
  homology in a bidegree as a sum of dimensions of the triply graded homology.
* `KhovanovRozansky.Rasmussen.finsum_negOnePow_finrank_collapsedHHH_eq_sum`: the Euler
  characteristic of the collapsed homology in a quantum degree.
-/

open Module

namespace KhovanovRozansky
namespace Rasmussen

variable (n : ℕ) {m : ℕ} (w : List (Fin (m - 1) × Bool))

/-- For a polynomial degree `p` and a Hochschild degree `I`, only finitely many homological
degrees `k` carry triply graded homology of the Rouquier complex of a braid word, also after an
injective change `f` of the homological degree and with any coefficients `c`. -/
theorem finite_support_mul_finrank_tripleHomology (I p : ℤ) (f : ℤ → ℤ) (hf : f.Injective)
    (c : ℤ → ℤ) :
    (Function.support fun k => c k * (finrank ℚ (Soergel.tripleHomology
      (Soergel.rouquierEH ℚ m w) I p (f k)) : ℤ)).Finite := by
  refine (((Soergel.finite_tripleHomology_rouquierEH (K := ℚ) w).2.1 p).preimage
    (f := fun k => (I, f k)) (fun a _ b _ h => hf (Prod.mk.inj h).2)).subset fun k hk => ?_
  by_contra hN
  refine hk ?_
  have hN' : ¬ Nontrivial (Soergel.tripleHomology (Soergel.rouquierEH ℚ m w) I p (f k)) := hN
  rw [not_nontrivial_iff_subsingleton] at hN'
  simp only [finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero]

/-- The dimension of the collapsed triply graded homology of a braid word on `m` strands in the
bidegree `(i, j)`: the sum over the Hochschild degrees `I = 0, …, m` of the dimensions of the
triply graded homology defined from Hochschild homology, in polynomial degree
`j - m + n (2 I - m - e)` and homological degree `i + e + m - I`, where `e` is the writhe. -/
theorem finrank_collapsedHHH_eq_sum (i j : ℤ) :
    finrank ℚ (collapsedHHH n w i j) = ∑ I ∈ Finset.range (m + 1),
      finrank ℚ (Soergel.tripleHomology (Soergel.rouquierEH ℚ m w) I
        (j - m + n * (2 * I - m - writhe w)) (i + writhe w + m - I)) := by
  have key : ∀ {I I' p p' k k' : ℤ}, I = I' → p = p' → k = k' →
      finrank ℚ (Soergel.tripleHomology (Soergel.rouquierEH ℚ m w) I p k) =
        finrank ℚ (Soergel.tripleHomology (Soergel.rouquierEH ℚ m w) I' p' k') := by
    rintro _ _ _ _ _ _ rfl rfl rfl
    rfl
  let c : ℤ → ℤ := fun h => j - 2 * h - m - n * (writhe w - m + 2 * h)
  let b : ℤ → ℤ := fun h => i + writhe w + h
  have e := fun h : ℤ => Soergel.HHH.equivTripleHomology (Soergel.rouquierEH ℚ m w) (c h) h (b h)
  have : ∀ h : ℤ, Module.Finite ℚ (Soergel.HHH (Soergel.rouquierEH ℚ m w) (c h) h (b h)) :=
    fun h =>
      have := (Soergel.finite_tripleHomology_rouquierEH (K := ℚ) w).1 ((m : ℤ) - h)
        (c h + 2 * h) (b h)
      Module.Finite.equiv (e h).symm
  have hsub : ∀ h : ℤ, h ∉ Finset.Icc (0 : ℤ) m →
      Subsingleton (Soergel.HHH (Soergel.rouquierEH ℚ m w) (c h) h (b h)) := by
    intro h hh
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hh
    have := Soergel.subsingleton_hochschildHomology_of_degree (Soergel.rouquierEH ℚ m w)
      (i := (m : ℤ) - h) (c h + 2 * h) (b h) (by omega)
    have := Soergel.subsingleton_tripleHomology (Soergel.rouquierEH ℚ m w) ((m : ℤ) - h)
      (c h + 2 * h) (b h)
    exact (e h).toEquiv.subsingleton
  rw [finrank_collapsedHHH_eq n w i j c b (fun _ => rfl) (fun _ => rfl),
    Module.finrank_directSum_of_subsingleton _ (Finset.Icc (0 : ℤ) m) hsub]
  refine Finset.sum_bij' (fun h _ => ((m : ℤ) - h).toNat) (fun I _ => (m : ℤ) - I) ?_ ?_ ?_ ?_ ?_
  · intro h hh
    rw [Finset.mem_Icc] at hh
    rw [Finset.mem_range]
    omega
  · intro I hI
    rw [Finset.mem_range] at hI
    rw [Finset.mem_Icc]
    omega
  · intro h hh
    rw [Finset.mem_Icc] at hh
    omega
  · intro I hI
    rw [Finset.mem_range] at hI
    omega
  · intro h hh
    rw [Finset.mem_Icc] at hh
    have hI : (((m : ℤ) - h).toNat : ℤ) = m - h := Int.toNat_of_nonneg (by omega)
    rw [(e h).finrank_eq]
    refine key hI.symm ?_ ?_
    · rw [hI]
      simp only [c]
      ring
    · rw [hI]
      simp only [b]
      ring

/-- **The Euler characteristic of the collapsed triply graded homology.** In the quantum degree
`j` the alternating sum over the homological degrees of the dimensions of the collapsed triply
graded homology of a braid word on `m` strands with writhe `e` is `(-1) ^ (e + m)` times the sum
over the Hochschild degrees `I = 0, …, m` of the alternating sums, over the homological degrees
`k`, of `(-1) ^ (I + k)` times the dimensions of the triply graded homology defined from
Hochschild homology in polynomial degree `j - m + n (2 I - m - e)`. -/
theorem finsum_negOnePow_finrank_collapsedHHH_eq_sum (j : ℤ) :
    ∑ᶠ i : ℤ, (i.negOnePow : ℤ) * (finrank ℚ (collapsedHHH n w i j) : ℤ) =
      ((writhe w + m).negOnePow : ℤ) * ∑ I ∈ Finset.range (m + 1), ∑ᶠ k : ℤ,
        ((((I : ℤ) + k).negOnePow : ℤ) * (finrank ℚ (Soergel.tripleHomology
          (Soergel.rouquierEH ℚ m w) I (j - m + n * (2 * I - m - writhe w)) k) : ℤ)) := by
  simp only [finrank_collapsedHHH_eq_sum n w _ j, Nat.cast_sum, Finset.mul_sum]
  rw [finsum_sum_comm (Finset.range (m + 1)) (fun (i : ℤ) (I : ℕ) => (i.negOnePow : ℤ) *
      (finrank ℚ (Soergel.tripleHomology (Soergel.rouquierEH ℚ m w) I
        (j - m + n * (2 * I - m - writhe w)) (i + writhe w + m - I)) : ℤ))
    fun I _ => finite_support_mul_finrank_tripleHomology w I _
      (fun i => i + writhe w + m - I) (fun a b h => by simpa using h) fun i => (i.negOnePow : ℤ)]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [mul_finsum]
  conv_rhs => rw [← finsum_comp_equiv (Equiv.addRight (writhe w + m - I))]
  refine finsum_congr fun i => ?_
  have hs : ((writhe w + m).negOnePow : ℤ) *
      ((((I : ℤ) + (i + (writhe w + m - I))).negOnePow : ℤˣ) : ℤ) = (i.negOnePow : ℤ) := by
    rw [show (I : ℤ) + (i + (writhe w + m - I)) = i + (writhe w + m) by ring,
      Int.negOnePow_add i, Units.val_mul, mul_left_comm, ← Units.val_mul,
      Int.units_mul_self, Units.val_one, mul_one]
  simp only [Equiv.coe_addRight]
  rw [← mul_assoc, hs, show i + writhe w + m - I = i + (writhe w + m - I) by ring]
  rfl

end Rasmussen
end KhovanovRozansky
