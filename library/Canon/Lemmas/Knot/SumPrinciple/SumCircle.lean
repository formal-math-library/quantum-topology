/-
The sum principle at a presented sphere, in the form of sum circles.
-/
import Canon.Lemmas.Knot.SumPrinciple.Rooms
import Canon.Lemmas.Knot.SumPrinciple.Transport

/-!
# Sum circles at a presented sphere

Let `S` be a presented sphere of `ℝ³` and let `A`, `B` be two sets that do not meet `S`, thought
of as its two sides.  A trivial knot `c` that has a framed chart at `S` is a *sum circle* for `A`,
`B` (`Knot.IsPresentedSphere.isSumCircle`): every knot that is cut by `A`, `B` with closing
circle `c` is a connected sum of its two closures by `c`.  This is the sum principle at a
presented sphere (`Knot.isConnectedSum_of_isPresentedSphere`): a knot that agrees with `c` near
the two crossing parameters and meets `S` only there has the framed chart of `c`.

The image of the unit circle under a flattening chart `τ` of `S` is such a knot
(`Knot.exists_link_comp_unknotCurve`, `Knot.isFramedChart_comp_unknotCurve`), so it is a sum
circle for any two sets that do not meet `S` (`Knot.IsPresentedSphere.isSumCircle_of_chart`).
-/

open scoped Manifold ContDiff Topology

namespace Knot

variable {S A B : Set (EuclideanSpace ℝ (Fin 3))}
  {τ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
  {j : ℝ → EuclideanSpace ℝ (Fin 3)} {c : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}

/-- The image of the unit circle under a smooth injective map of `ℝ³` with positive Jacobian
determinant is a trivial knot. -/
theorem exists_link_comp_unknotCurve (hτ : ContDiff ℝ ∞ τ) (hinj : Function.Injective τ)
    (hdet : ∀ x, 0 < (fderiv ℝ τ x).det) :
    ∃ c : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      (∀ t, c 0 t = τ (unknotCurve t)) ∧ c.IsotopicB unknot := by
  obtain ⟨c, hc, hcu⟩ := Link.exists_comp_isotopic_of_det_pos hτ hinj hdet unknot
  exact ⟨c, fun t => hc 0 t, hcu⟩

/-- A smooth injective map of `ℝ³` with positive Jacobian determinant that sends exactly the
plane `x = 0` into `S` is a framed chart at `S` of the image of the unit circle. -/
theorem isFramedChart_comp_unknotCurve (hτ : ContDiff ℝ ∞ τ) (hinj : Function.Injective τ)
    (hdet : ∀ x, 0 < (fderiv ℝ τ x).det) (hτS : ∀ x, τ x ∈ S ↔ x 0 = 0)
    (hj : ∀ t, j t = τ (unknotCurve t)) : IsFramedChart S j τ :=
  ⟨hτ, hinj, hdet, hτS, ⟨1, one_pos, fun t _ => hj t⟩, fun t ht => by
    rwa [hj, hτS, unknotCurve_apply_zero] at ht⟩

/-- A curve that agrees near the parameters with `cos t = 0` with a curve that has a framed chart
at `S`, and that meets `S` only at these parameters, has the same framed chart. -/
theorem IsFramedChart.of_eventuallyEq {j' : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsFramedChart S j τ) (hj : Function.Periodic j (2 * Real.pi))
    (hj' : Function.Periodic j' (2 * Real.pi)) (hjj' : ∀ t, Real.cos t = 0 → j' =ᶠ[𝓝 t] j)
    (hS : ∀ t, j' t ∈ S → Real.cos t = 0) : IsFramedChart S j' τ := by
  obtain ⟨hτ, hinj, hdet, hτS, ⟨η, hη, hjτ⟩, -⟩ := h
  obtain ⟨η', hη', hjj⟩ := exists_pos_forall_abs_cos_lt_eq hj' hj hjj'
  refine ⟨hτ, hinj, hdet, hτS, ⟨min η η', lt_min hη hη', fun t ht => ?_⟩, hS⟩
  rw [hjj t (lt_of_lt_of_le ht (min_le_right _ _)), hjτ t (lt_of_lt_of_le ht (min_le_left _ _))]

/-- **The sum principle at a presented sphere, for a sum circle.**  Let `S` be a presented sphere
and let `A`, `B` be sets that do not meet `S`.  A trivial knot `c` with a framed chart at `S` is
a sum circle for `A`, `B`: every knot cut by `A`, `B` with closing circle `c` is a connected sum
of its left closure and its right closure by `c`. -/
theorem IsPresentedSphere.isSumCircle (hS : IsPresentedSphere S) (hA : Disjoint A S)
    (hB : Disjoint B S) (hc : IsFramedChart S (c 0) τ) (hcu : c.IsotopicB unknot) :
    IsSumCircle A B (c 0) := by
  intro k x y hcut hx hy
  obtain ⟨η, hη, hkc⟩ :=
    exists_pos_forall_abs_cos_lt_eq (k.periodic 0) (c.periodic 0) hcut.eventuallyEq
  have hkS : ∀ t, k 0 t ∈ S → Real.cos t = 0 := by
    intro t ht
    by_contra h0
    rcases lt_or_gt_of_ne h0 with h1 | h1
    · exact Set.disjoint_left.1 hA (hcut.mem_left t h1) ht
    · exact Set.disjoint_left.1 hB (hcut.mem_right t h1) ht
  exact isConnectedSum_of_isPresentedSphere hS
    (hc.of_eventuallyEq (c.periodic 0) (k.periodic 0) hcut.eventuallyEq hkS) hη hkc hc.2.2.2.2.2
    hcu hx hy

/-- **The image of the unit circle under a flattening chart is a sum circle.**  Let `S` be a
presented sphere, let `A`, `B` be sets that do not meet `S`, and let `τ` be a smooth injective map
of `ℝ³` with positive Jacobian determinant that sends exactly the plane `x = 0` into `S`.  A knot
that is the image of the unit circle under `τ` is a sum circle for `A`, `B`. -/
theorem IsPresentedSphere.isSumCircle_of_chart (hS : IsPresentedSphere S) (hA : Disjoint A S)
    (hB : Disjoint B S) (hτ : ContDiff ℝ ∞ τ) (hinj : Function.Injective τ)
    (hdet : ∀ x, 0 < (fderiv ℝ τ x).det) (hτS : ∀ x, τ x ∈ S ↔ x 0 = 0)
    (hc : ∀ t, c 0 t = τ (unknotCurve t)) : IsSumCircle A B (c 0) := by
  obtain ⟨c', hc', hcu⟩ := exists_link_comp_unknotCurve hτ hinj hdet
  obtain rfl : c' = c := Link.ext fun i t => by
    obtain rfl : i = 0 := Subsingleton.elim i 0
    rw [hc', hc]
  exact hS.isSumCircle hA hB (isFramedChart_comp_unknotCurve hτ hinj hdet hτS hc) hcu

end Knot
