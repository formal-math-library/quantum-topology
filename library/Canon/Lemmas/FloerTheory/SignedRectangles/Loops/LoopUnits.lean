/-
Lemmas only: the loops of the auxiliary quadruple on its lenses, with signs.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Plus.AuxPoints

/-!
# Loops on the two lenses of a band, with signs

Over any commutative ring a loop at one of the two families of a pair is one or minus one on one
lens of its band and zero on all other lenses.  On non-negative discs a loop off the pair has the
value zero, and on the auxiliary family and the longitude the two loops have opposite values
(Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*,
Section 9.1).

## Main results

* `FloerTheory.SignedRectangles.exists_lensValue_eq_of_isAuxTable`: a functional that reads a loop.
* `FloerTheory.SignedRectangles.exists_lensValue_auxLoopValues_eq`: the loops of the list of points.
* `FloerTheory.SignedRectangles.sum_exponent_auxLoop_eq_zero`: a loop off a pair.
* `FloerTheory.SignedRectangles.sum_exponent_auxLoop_true`: the two kinds of loops are opposite.
-/

open Set Function Manifold Manifold3 HeegaardFloer HeegaardFloer.CurveFamily
  FloerAnalysis FloerAnalysis.Surgery FloerAnalysis.Isotopy FloerAnalysis.Isotopy.LensTable
open FloerAnalysis.Degeneration (Gen Cls exponent)
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerTheory.SignedRectangles

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ} (F : TriangleFrame S t)
  {ε : ℝ} {hε : 0 < ε} {hε' : ε ≤ 1} {Λ : Type*} [CommRing Λ]

/-- **A loop at one of the families of a pair meets one lens of its band**: on it the value is
one or minus one, on every other lens zero, with the side and the unit the same in all bands. -/
theorem exists_lensValue_eq_of_isAuxTable {a b : Fin 4}
    {T : RegionTable (range ∘ F.auxFamilies hε hε' a) (range ∘ F.auxFamilies hε hε' b)
      (F.auxMarked ε a b) (Fin t × Bool) ((Fin t × Bool) ⊕ ↥(F.auxMeets hε hε' a b))}
    (h : F.IsAuxTable T) (hε20 : ε < 1 / 20) (hab : a < b) {c : Fin 4} (hc : c = a ∨ c = b) :
    ∃ (side : Bool) (u : Λˣ), ∀ {l : ℕ} {w : Fin l → S} {m : Fin l → Λ} {i : Fin t},
      (∀ g : S → ℤ, ∑ k, g (w k) • m k = (F.loopJump ε i c g : Λ)) → ∀ (j : Fin t) (s : Bool),
        lensValue T w m (j, s) = if (j, s) = (i, side) then (u : Λ) else 0 := by
  classical
  have hy := abs_le.1 (abs_auxGraphs_le hε c (2 * π / 3))
  have hgap := lt_abs.1 (abs_auxGraphs_sub_gt hε hab.ne)
  refine ⟨decide (auxGraphs ε a (2 * π / 3) < auxGraphs ε b (2 * π / 3)),
    if decide (auxGraphs ε a (2 * π / 3) < auxGraphs ε b (2 * π / 3)) = decide (c = a) then 1
    else -1, fun {l w m i} hm j s => ?_⟩
  have hpt : ∀ r, |r| ≤ ε / 10 → (F.loopPoint ε i r c ∈ T.region (j, s) ↔ j = i ∧
      if s then auxGraphs ε a (2 * π / 3) < auxGraphs ε c (2 * π / 3) + r ∧
          auxGraphs ε c (2 * π / 3) + r < auxGraphs ε b (2 * π / 3)
      else auxGraphs ε b (2 * π / 3) < auxGraphs ε c (2 * π / 3) + r ∧
          auxGraphs ε c (2 * π / 3) + r < auxGraphs ε a (2 * π / 3)) := fun r hr => by
    have hr' := abs_le.1 hr
    rw [h.region]
    exact F.band_mem_auxBand_lens_iff hε hε20 hab (abs_lt.2 ⟨by linarith, by linarith⟩) s
  have hpos : |ε / 10| ≤ ε / 10 := (abs_of_pos (by linarith : (0 : ℝ) < ε / 10)).le
  have hneg : |-(ε / 10)| ≤ ε / 10 := by rwa [abs_neg]
  have hsum : lensValue T w m (j, s) =
      (F.loopJump ε i c fun x => if x ∈ T.region (j, s) then 1 else 0 : Λ) := by
    rw [← hm]
    simp only [lensValue, ite_smul, one_smul, zero_smul]
  simp only [hsum, TriangleFrame.loopJump, hpt _ hpos, hpt _ hneg, Prod.mk.injEq]
  by_cases hj : j = i
  · subst hj
    rcases hgap with hlt | hlt
    · rw [decide_eq_false (show ¬ auxGraphs ε a (2 * π / 3) < auxGraphs ε b (2 * π / 3) by
        linarith)]
      rcases hc with hc | hc <;> simp only [hc] <;> cases s <;>
        simp [hab.ne'] <;> split_ifs <;> norm_num <;>
        (clear hpt hpos hneg hm hsum; grind)
    · rw [decide_eq_true (show auxGraphs ε a (2 * π / 3) < auxGraphs ε b (2 * π / 3) by linarith)]
      rcases hc with hc | hc <;> simp only [hc] <;> cases s <;>
        simp [hab.ne'] <;> split_ifs <;> norm_num <;>
        (clear hpt hpos hneg hm hsum; grind)
  · simp [hj]

/-- **The loops of the list of points on the lenses of a pair.** -/
theorem exists_lensValue_auxLoopValues_eq {a b : Fin 4}
    {T : RegionTable (range ∘ F.auxFamilies hε hε' a) (range ∘ F.auxFamilies hε hε' b)
      (F.auxMarked ε a b) (Fin t × Bool) ((Fin t × Bool) ⊕ ↥(F.auxMeets hε hε' a b))}
    (h : F.IsAuxTable T) (hε20 : ε < 1 / 20) (hab : a < b) {third : Bool}
    (hc : auxLoopFamily third = a ∨ auxLoopFamily third = b) :
    ∃ (side : Bool) (u : Λˣ), ∀ (i j : Fin t) (s : Bool),
      lensValue T (F.auxPoints ε) (auxLoopValues third i : Fin (auxCount t) → Λ) (j, s) =
        if (j, s) = (i, side) then (u : Λ) else 0 := by
  obtain ⟨side, u, hu⟩ := exists_lensValue_eq_of_isAuxTable (Λ := Λ) F h hε20 hab hc
  exact ⟨side, u, fun i => hu (F.sum_auxLoopValues ε third i)⟩

variable [RiemannSurface S] [Nonempty S]

/-- **A loop off a pair has the value zero** on the non-negative classes. -/
theorem sum_exponent_auxLoop_eq_zero (hε8 : ε < 1 / 8) (hr : ε ≤ F.radius) {i j : Fin 4}
    {third : Bool} (hi : auxLoopFamily third ≠ i) (hj : auxLoopFamily third ≠ j)
    {x y : Gen (F.auxFamilies hε hε' i) (F.auxFamilies hε hε' j)}
    (φ : Cls (F.auxFamilies hε hε' i) (F.auxFamilies hε hε' j) x y)
    (hnn : ∀ k r, IsClassMultiplicity (range ∘ F.auxFamilies hε hε' i)
      (range ∘ F.auxFamilies hε hε' j) (F.auxPoints ε k) φ r → 0 ≤ r) (n : Fin t) :
    ∑ k, exponent (F.auxFamilies hε hε' i) (F.auxFamilies hε hε' j) (F.auxPoints ε) φ k •
      (auxLoopValues third n k : Λ) = 0 :=
  F.sum_exponent_loop_eq_zero hε hε' hε8 hr (F.auxPoints_notMem hε hε' hε8 hr)
    (F.sum_auxLoopValues ε third n) hi hj φ hnn

/-- **On the auxiliary family and the longitude the two loops are opposite** on the non-negative
classes. -/
theorem sum_exponent_auxLoop_true (hε8 : ε < 1 / 8) (hr : ε ≤ F.radius)
    {x y : Gen (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 3)}
    (φ : Cls (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 3) x y)
    (hnn : ∀ k r, IsClassMultiplicity (range ∘ F.auxFamilies hε hε' 0)
      (range ∘ F.auxFamilies hε hε' 3) (F.auxPoints ε k) φ r → 0 ≤ r) (n : Fin t) :
    ∑ k, exponent (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 3) (F.auxPoints ε) φ k •
        (auxLoopValues true n k : Λ) =
      -∑ k, exponent (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 3) (F.auxPoints ε) φ k •
        (auxLoopValues false n k : Λ) :=
  eq_neg_of_add_eq_zero_right (F.sum_exponent_loop_add hε hε' hε8 hr
    (F.auxPoints_notMem hε hε' hε8 hr) (F.sum_auxLoopValues (Λ := Λ) ε false n)
    (F.sum_auxLoopValues (Λ := Λ) ε true n) φ hnn)

end FloerTheory.SignedRectangles

end
