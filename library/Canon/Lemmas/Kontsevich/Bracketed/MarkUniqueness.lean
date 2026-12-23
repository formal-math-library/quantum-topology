/-
Labels of the regions of a string link by marks are determined by those on the top line.
-/
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Beside.Basic
import Canon.Lemmas.Kontsevich.Bracketed.Marks
import Canon.Lemmas.Kontsevich.Bracketed.RegionUniqueness

/-!
# Labels of the regions by marks are determined on the top line

Marks in degree `d` do not see the terms of a series of words of degree larger than `d`.  So a mark
that is divisible by all powers of the variable is zero, and labels by marks with constant term `1`
are determined by those on the top line.

## Main results

* `FiniteTypeFoundations.QTangleDecomposition.mark_eq_zero_of_pow_dvd`
* `FiniteTypeFoundations.QTangleDecomposition.IsRegionLabelling.eq_of_top`
-/

open StrandChord Jacobi Jacobi.Forest Kontsevich

noncomputable section

namespace FiniteTypeFoundations.QTangleDecomposition

variable {K : Type*} [CommRing K] [Algebra ℚ K] {m : ℕ} {D : QTangleDecomposition (Fin m)}
  {Φ : CompletedChordAlgebra K (Fin 3)}

/-- A series of words is zero as a mark when it lies in the ideal. -/
theorem mark_eq_zero_iff {r : PowerSeries (FreeAlgebra K D.Strand)} :
    D.mark Φ r = 0 ↔ r ∈ D.markIdeal Φ := by
  rw [TwoSidedIdeal.mem_iff, ← RingCon.eq]
  rfl

/-- Being in the ideal of marks is decided by the terms of all degrees. -/
theorem mem_markIdeal_of_forall_pow {r : PowerSeries (FreeAlgebra K D.Strand)}
    (h : ∀ k, ∃ a, r - PowerSeries.X ^ k * a ∈ D.markIdeal Φ) : r ∈ D.markIdeal Φ := by
  simp only [markIdeal, TwoSidedIdeal.mem_mk', Set.mem_ofPred] at h ⊢
  intro p q d
  obtain ⟨a, ha⟩ := h (d + 1)
  have h1 := ha p q d
  have h2 : p * (r - PowerSeries.X ^ (d + 1) * a) * q =
      p * r * q - PowerSeries.X ^ (d + 1) * (p * a * q) := by
    have h3 : p * (PowerSeries.X ^ (d + 1) * a) = PowerSeries.X ^ (d + 1) * (p * a) := by
      rw [← mul_assoc, ((PowerSeries.commute_X p).pow_right (d + 1)).eq, mul_assoc]
    rw [mul_sub, h3, sub_mul]
    simp only [mul_assoc]
  have h3 : PowerSeries.coeff d (PowerSeries.map D.starHom.toRingHom
      (PowerSeries.X ^ (d + 1) * (p * a * q)) * D.starLevels Φ) = 0 := by
    rw [map_mul (PowerSeries.map _), map_pow, PowerSeries.map_X, mul_assoc,
      PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
  rwa [h2, markValue, map_sub, sub_mul, map_sub, h3, sub_zero] at h1

/-- A mark that is divisible by all powers of the variable is zero. -/
theorem mark_eq_zero_of_pow_dvd {r : D.MarkRing Φ} (h : ∀ k, D.mark Φ PowerSeries.X ^ k ∣ r) :
    r = 0 := by
  obtain ⟨r, rfl⟩ := (D.markIdeal Φ).ringCon.mk'_surjective r
  refine mark_eq_zero_iff.2 (mem_markIdeal_of_forall_pow fun k => ?_)
  obtain ⟨a, ha⟩ := h k
  obtain ⟨a, rfl⟩ := (D.markIdeal Φ).ringCon.mk'_surjective a
  refine ⟨a, mark_eq_zero_iff.1 ?_⟩
  rw [map_sub, map_mul, map_pow, sub_eq_zero]
  exact ha

/-- **Labels of the regions by marks with constant term `1` are determined by those on the top
line**, when every string begins there. -/
theorem IsRegionLabelling.eq_of_top
    (htop : ∀ x, ∃ i : Fin m, (D.walk x).head? = some (0, (i : ℕ)))
    {g g' : ℕ → ℕ → (D.MarkRing Φ)ˣ} (hg : D.IsRegionLabelling g) (hg' : D.IsRegionLabelling g')
    (h1 : ∀ j i, ∃ a, ((g j i : (D.MarkRing Φ)ˣ) : D.MarkRing Φ) = D.mark Φ (1 + PowerSeries.X * a))
    (h1' : ∀ j i, ∃ a, ((g' j i : (D.MarkRing Φ)ˣ) : D.MarkRing Φ) =
      D.mark Φ (1 + PowerSeries.X * a))
    (h : ∀ i ≤ m, g 0 i = g' 0 i) {j : ℕ} (hj : j ≤ D.levels.length) {i : ℕ}
    (hi : i ≤ (D.cutWord j).length) : g j i = g' j i := by
  have hT : ∀ a, Commute (D.mark Φ PowerSeries.X) a := fun a => by
    obtain ⟨a, rfl⟩ := (D.markIdeal Φ).ringCon.mk'_surjective a
    exact ((PowerSeries.commute_X a).symm).map (D.mark Φ)
  have hd : ∀ {u : D.MarkRing Φ}, (∃ a, u = D.mark Φ (1 + PowerSeries.X * a)) →
      D.mark Φ PowerSeries.X ∣ u - 1 := by
    rintro u ⟨a, rfl⟩
    exact ⟨D.mark Φ a, by rw [map_add, map_one, map_mul, add_sub_cancel_left]⟩
  refine Units.ext (sub_eq_zero.1 (mark_eq_zero_of_pow_dvd fun k =>
    hg'.pow_dvd_sub hT hg (fun j i => hd (h1' j i)) (fun j i => hd (h1 j i)) (fun x s hs => ?_) k hj
      ?_))
  · obtain ⟨i, hi⟩ := htop x
    obtain rfl := Option.some_injective _ (hs.symm.trans hi)
    rw [meridian, meridian, h _ i.2.le, h _ i.2]
  · refine hi.trans_eq ?_
    have h2 := List.getD_map (f := Level.signList) (d := (1 : NonAssocWord Bool)) (n := j)
      (l := D.top :: D.levels.map Level.bottom)
    rw [cutWord, ← length_signList, QTangle.dirs, ← h2]
    rfl

end FiniteTypeFoundations.QTangleDecomposition
