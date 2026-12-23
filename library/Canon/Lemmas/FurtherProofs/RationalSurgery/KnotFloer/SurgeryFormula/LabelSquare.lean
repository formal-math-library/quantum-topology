/-
A square into a middle complex with the same copies, label by label.
-/
import Canon.Lemmas.KnotFloer.SurgeryFormula.WeightedNaturality
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.CyclicLevels

/-!
# A square that keeps the copies

Composites of split counts are split: before them with counts that keep the label, after them with
copies of one map.  So a map of middle complexes that keeps the labels gives a square of cones
with the identity of the copies as soon as each of the two split maps agrees with the one after it
up to a homotopy of its own.

## Main results

* `KnotFloer.SurgeryFormula.convolve_splitCoeff_copiesCoeff`,
  `KnotFloer.SurgeryFormula.convolve_splitCoeff`: composites of split counts.
* `KnotFloer.SurgeryFormula.isNaturalitySquare_split`: the square.
-/

noncomputable section

open HeegaardFloer FloerAnalysis FloerAnalysis.FlavourLevels

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula

variable {X G₂ G₀ : Type*} {m : ℕ} {step : ℤ}

/-- Split counts followed by the differential of the copies are split. -/
theorem convolve_splitCoeff_copiesCoeff [NeZero m] [Finite G₀] (lab : X → ℤ)
    (a b : X → G₀ → ℤ → ZMod 2) (d : G₀ → G₀ → ℤ → ZMod 2) (x : X) (q : G₀ × ZMod m) (n : ℤ) :
    convolve (splitCoeff lab a b m step) (copiesCoeff d m) x q n =
      splitCoeff lab (convolve a d) (convolve b d) m step x q n := by
  classical
  have := Fintype.ofFinite G₀
  obtain ⟨z, t⟩ := q
  simp only [convolve, splitCoeff, copiesCoeff, finsum_eq_sum_of_fintype, Fintype.sum_prod_type]
  refine (Finset.sum_congr rfl fun y _ => Finset.sum_eq_single t
    (fun s _ hs => Finset.sum_eq_zero fun k _ => by rw [if_neg hs, mul_zero])
    fun h => absurd (Finset.mem_univ _) h).trans ?_
  simp only [if_true, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib]
  split_ifs <;> simp

/-- Split counts after counts that keep the label are split. -/
theorem convolve_splitCoeff [Finite G₂] {lab : X → ℤ} {lab' : G₂ → ℤ}
    {c : X → G₂ → ℤ → ZMod 2} (hc : ∀ x y n, c x y n ≠ 0 → lab' y = lab x)
    (a b : G₂ → G₀ → ℤ → ZMod 2) (x : X) (q : G₀ × ZMod m) (n : ℤ) :
    convolve c (splitCoeff lab' a b m step) x q n =
      splitCoeff lab (convolve c a) (convolve c b) m step x q n := by
  classical
  have := Fintype.ofFinite G₂
  refine (finsum_congr fun y => Finset.sum_congr rfl fun k _ => ?_ :
    convolve c (splitCoeff lab' a b m step) x q n =
      ∑ᶠ y, ∑ k ∈ Finset.Icc 0 n, c x y k *
        ((if q.2 = ((lab x : ℤ) : ZMod m) then a y q.1 (n - k) else 0) +
          if q.2 = ((lab x + step : ℤ) : ZMod m) then b y q.1 (n - k) else 0)).trans ?_
  · rcases eq_or_ne (c x y k) 0 with h | h
    · rw [h, zero_mul, zero_mul]
    · simp only [splitCoeff, hc x y k h]
  · simp only [convolve, splitCoeff, finsum_eq_sum_of_fintype, mul_add, mul_ite, mul_zero,
      Finset.sum_add_distrib]
    split_ifs <;> simp

variable [NeZero m] [Finite X] [Finite G₂] [Finite G₀] {D : Set ℤ}
  {b₂ : X → X → ℤ → ZMod 2} {c₂ : G₂ → G₂ → ℤ → ZMod 2} {c₀ : G₀ → G₀ → ℤ → ZMod 2}
  {lab₂ : X → ℤ} {lab : G₂ → ℤ} {ev eh : X → G₀ → ℤ → ZMod 2}
  {fv fh : G₂ → G₀ → ℤ → ZMod 2} {gm : X → G₂ → ℤ → ZMod 2} {Hv Hh : X → G₀ → ℤ → ZMod 2}

/-- **The square.**  A chain map of middle complexes that keeps the labels and carries each of
the two split maps to the one of the source up to a homotopy gives a square with the identity of
the copies. -/
theorem isNaturalitySquare_split
    (nb : ∀ x y n, n < 0 → b₂ x y n = 0) (nc : ∀ x y n, n < 0 → c₂ x y n = 0)
    (n₀ : ∀ x y n, n < 0 → c₀ x y n = 0) (nev : ∀ x y n, n < 0 → ev x y n = 0)
    (neh : ∀ x y n, n < 0 → eh x y n = 0) (nfv : ∀ x y n, n < 0 → fv x y n = 0)
    (nfh : ∀ x y n, n < 0 → fh x y n = 0) (ng : ∀ x y n, n < 0 → gm x y n = 0)
    (nHv : ∀ x y n, n < 0 → Hv x y n = 0) (nHh : ∀ x y n, n < 0 → Hh x y n = 0)
    (hb : ∀ x y n, b₂ x y n ≠ 0 → lab₂ x = lab₂ y) (hc : ∀ x y n, c₂ x y n ≠ 0 → lab x = lab y)
    (hgm : ∀ x y n, gm x y n ≠ 0 → lab y = lab₂ x)
    (hev : ∀ x y n, n ∈ D → convolve b₂ ev x y n = convolve ev c₀ x y n)
    (heh : ∀ x y n, n ∈ D → convolve b₂ eh x y n = convolve eh c₀ x y n)
    (hfv : ∀ x y n, n ∈ D → convolve c₂ fv x y n = convolve fv c₀ x y n)
    (hfh : ∀ x y n, n ∈ D → convolve c₂ fh x y n = convolve fh c₀ x y n)
    (hg : ∀ x y n, n ∈ D → convolve b₂ gm x y n = convolve gm c₂ x y n)
    (hv : ∀ x y n, n ∈ D → 0 ≤ n →
      convolve gm fv x y n + ev x y n = convolve b₂ Hv x y n + convolve Hv c₀ x y n)
    (hh : ∀ x y n, n ∈ D → 0 ≤ n →
      convolve gm fh x y n + eh x y n = convolve b₂ Hh x y n + convolve Hh c₀ x y n) :
    IsNaturalitySquare D b₂ (copiesCoeff c₀ m) (splitCoeff lab₂ ev eh m step) c₂
      (copiesCoeff c₀ m) (splitCoeff lab fv fh m step) gm
      (mapCoeff (ZMod 2) (id : G₀ × ZMod m → G₀ × ZMod m))
      (splitCoeff lab₂ Hv Hh m step) where
  neg_source p q n hn := by
    rcases p with x | x <;> rcases q with y | y <;>
      simp [coneCoeff, copiesCoeff, splitCoeff, nb _ _ n hn, n₀ _ _ n hn, nev _ _ n hn,
        neh _ _ n hn]
  neg_target p q n hn := by
    rcases p with x | x <;> rcases q with y | y <;>
      simp [coneCoeff, copiesCoeff, splitCoeff, nc _ _ n hn, n₀ _ _ n hn, nfv _ _ n hn,
        nfh _ _ n hn]
  neg_square p q n hn := by
    rcases p with x | x <;> rcases q with y | y <;>
      simp [squareCoeff, mapCoeff, splitCoeff, ng _ _ n hn, nHv _ _ n hn, nHh _ _ n hn, hn.ne]
  comm_source x q n hn := by
    rw [convolve_splitCoeff (fun x y k h => (hb x y k h).symm),
      convolve_splitCoeff_copiesCoeff]
    simp only [splitCoeff, hev x q.1 n hn, heh x q.1 n hn]
  comm_target x q n hn := by
    rw [convolve_splitCoeff (fun x y k h => (hc x y k h).symm),
      convolve_splitCoeff_copiesCoeff]
    simp only [splitCoeff, hfv x q.1 n hn, hfh x q.1 n hn]
  comm_left := hg
  comm_right q q' n _ := by
    rcases lt_or_ge n 0 with h | h
    · rw [convolve_of_neg _ _ _ _ h, convolve_of_neg _ _ _ _ h]
    · rw [convolve_mapCoeff_left _ _ _ _ h]
      exact convolve_mapCoeff_right (Equiv.refl _) _ _ _ h
  null x q n hn := by
    rcases lt_or_ge n 0 with h | h
    · simp [convolve_of_neg (hn := h)]
    · rw [show convolve (splitCoeff lab₂ ev eh m step)
          (mapCoeff (ZMod 2) (id : G₀ × ZMod m → G₀ × ZMod m)) x q n =
          splitCoeff lab₂ ev eh m step x q n from convolve_mapCoeff_right (Equiv.refl _) _ _ _ h,
        convolve_splitCoeff hgm, convolve_splitCoeff (fun x y k h => (hb x y k h).symm),
        convolve_splitCoeff_copiesCoeff]
      simp only [splitCoeff]
      split_ifs
      · rw [add_add_add_comm, hv x q.1 n hn h, hh x q.1 n hn h, add_add_add_comm]
      · simp only [add_zero]
        exact hv x q.1 n hn h
      · simp only [zero_add]
        exact hh x q.1 n hn h
      · simp only [add_zero]

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
