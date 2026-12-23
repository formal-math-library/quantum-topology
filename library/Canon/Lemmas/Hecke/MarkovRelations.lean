import Canon.Lemmas.Hecke.MarkovFactor
import Canon.Lemmas.Hecke.SequenceTrace

/-!
# The factor and the index of a sequence with the Hecke relations and a Markov trace

Let `D` be tracial data with faithful trace and `u 0, u 1, …` elements of its algebra with the
Hecke relations, the adjoint of each being its inverse, and with `tr (w * u n) = z * tr w` for
`w` in the algebra of the indices below `n`. The von Neumann algebra of all the indices is a
factor of type II₁, and for `z = q ^ k (q - 1) / (q ^ k - 1)` the algebra of the positive
indices has in it the index `(q ^ k - 1)² / (q ^ (k - 1) (q - 1)²)`.

## Main results

* `HeckeAlgebraB.MarkovSequence.isIIOneFactor_of_relations`: the factor.
* `HeckeAlgebraB.MarkovSequence.jonesIndex_of_relations`: the index.
-/

open scoped InnerProductSpace ComplexConjugate

namespace HeckeAlgebraB

namespace MarkovSequence

universe u

variable {H₀ : Type u} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
  {D : TracialData H₀} {q : ℂ} {g : ℕ → D.alg}

section factor

variable (hq0 : q ≠ 0)
  (hq : ∀ i, g i * g i = (q - 1) • g i + q • 1)
  (hb : ∀ i, g i * g (i + 1) * g i = g (i + 1) * g i * g (i + 1))
  (hc : ∀ i j, i + 2 ≤ j → g i * g j = g j * g i)
  (hstar : ∀ i, star (g i) = q⁻¹ • (g i - (q - 1) • 1))

include hq0 hq hb hc hstar

/-- A unitary of the algebra of all the indices moves those below `k` to those from `j` on. -/
theorem exists_shift_unitary (k j : ℕ) :
    ∃ w ∈ Algebra.adjoin ℂ (Set.range g), star w * w = 1 ∧ w * star w = 1 ∧
      ∀ a ∈ Algebra.adjoin ℂ (g '' Set.Iio k),
        w * a * star w ∈ Algebra.adjoin ℂ (g '' Set.Ici j) := by
  obtain ⟨w, hw, -, hw', hsh⟩ := Sequence.exists_shift hq hb hc hq0 k j
  have h1 : star (w : D.alg) * w = 1 := Sequence.star_mul_self hq hstar hq0 hw'
  have e : star (w : D.alg) = (w⁻¹ : (D.alg)ˣ) := by
    rw [← mul_one (star (w : D.alg)), ← Units.mul_inv w, ← mul_assoc, h1, one_mul]
  exact ⟨w, hw, h1, by rw [e, Units.mul_inv], fun a ha => by rw [e]; exact hsh a ha⟩

variable {z : ℂ} (hright : ∀ n, ∀ w ∈ Algebra.adjoin ℂ (g '' Set.Iio n),
    D.tr (w * g n) = z * D.tr w)
  (hfaith : ∀ a : D.alg, D.tr (star a * a) = 0 → a = 0)

include hright hfaith

/-- **The factor.** The von Neumann algebra of all the indices is a factor of type II₁. -/
theorem isIIOneFactor_of_relations (hz : (q - 1) * z + q ≠ z * z) :
    (D.subAlg (starGens g Set.univ)).IsIIOneFactor := by
  refine isIIOneFactor hstar (fun k a ha b hb' => Sequence.tr_mul hq hb hc D.tr D.tr_one
    D.tr_mul_comm hright ha hb') (exists_shift_unitary hq0 hq hb hc hstar) hq (fun i => ?_) hz
    hfaith
  have h := hright i 1 (one_mem _)
  rwa [one_mul, D.tr_one, mul_one] at h

/-- **The factor of the positive indices.** -/
theorem isIIOneFactor_succ_of_relations (hz : (q - 1) * z + q ≠ z * z) :
    (D.subAlg (starGens g (Set.Ici 1))).IsIIOneFactor := by
  have e : starGens (fun i => g (i + 1)) Set.univ = starGens g (Set.Ici 1) := by
    simp only [starGens]
    congr 1
    ext a
    constructor
    · rintro ⟨i, -, rfl⟩
      exact ⟨i + 1, Set.mem_Ici.2 (Nat.le_add_left 1 i), rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i - 1, Set.mem_univ _, by simp only [Nat.sub_add_cancel (Set.mem_Ici.1 hi)]⟩
  rw [← e]
  refine isIIOneFactor_of_relations hq0 (fun i => hq _) (fun i => hb _)
    (fun i j h => hc _ _ (by omega)) (fun i => hstar _) (fun n w hw => hright (n + 1) w ?_)
    hfaith hz
  refine Algebra.adjoin_mono ?_ hw
  rintro _ ⟨i, hi, rfl⟩
  exact ⟨i + 1, Set.mem_Iio.2 (by simp only [Set.mem_Iio] at hi; omega), rfl⟩

end factor

variable {k : ℕ}

/-- **The index.** For `z = q ^ k (q - 1) / (q ^ k - 1)` the index of the algebra of the positive
indices is `(q ^ k - 1)² / (q ^ (k - 1) (q - 1)²)`. -/
theorem jonesIndex_of_relations (hq0 : q ≠ 0) (hk : 2 ≤ k)
    (hpow : ∀ m, 1 ≤ m → m ≤ k → q ^ m ≠ 1)
    (hq : ∀ i, g i * g i = (q - 1) • g i + q • 1)
    (hb : ∀ i, g i * g (i + 1) * g i = g (i + 1) * g i * g (i + 1))
    (hc : ∀ i j, i + 2 ≤ j → g i * g j = g j * g i)
    (hstar : ∀ i, star (g i) = q⁻¹ • (g i - (q - 1) • 1))
    (hright : ∀ n, ∀ w ∈ Algebra.adjoin ℂ (g '' Set.Iio n),
      D.tr (w * g n) = SignStep.zParam q k * D.tr w)
    (hfaith : ∀ a : D.alg, D.tr (star a * a) = 0 → a = 0)
    (hN : (D.subAlg (starGens g (Set.Ici 1))).IsFactorB) {r : ℝ} (hr : r ≠ 0)
    (hrq : (r : ℂ)⁻¹ = q ^ (k - 1) * (q - 1) ^ 2 / (q ^ k - 1) ^ 2) :
    VonNeumannAlgebra.jonesIndex (D.subAlg (starGens g (Set.Ici 1)))
      (D.subAlg (starGens g Set.univ)) = ENNReal.ofReal r := by
  have hleft : ∀ a, ∀ y ∈ Algebra.adjoin ℂ (g '' Set.Ici (a + 1)),
      D.tr (g a * y) = SignStep.zParam q k * D.tr y := fun a y hy =>
    Sequence.tr_mul_left hq hb hc D.tr D.tr_one D.tr_mul_comm hright hy
  obtain ⟨P, hP, hPP, hP0, habs, P', hP', hPP', htr⟩ :=
    SignStep.exists_index_idem hq0 hpow hq hb hc D.tr D.tr_one D.tr_mul_comm hleft hstar hfaith
      hk hright
  refine jonesIndex_succ hstar (fun k a ha b hb' => Sequence.tr_mul hq hb hc D.tr D.tr_one
    D.tr_mul_comm hright ha hb') (exists_shift_unitary hq0 hq hb hc hstar) hr hN hP hPP hP0 habs
    hP' hPP' fun y hy => ?_
  rw [htr y hy, hrq]

end MarkovSequence

end HeckeAlgebraB
