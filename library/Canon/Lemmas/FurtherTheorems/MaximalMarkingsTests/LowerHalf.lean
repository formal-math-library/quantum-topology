/-
The lower half of the standard pair of pants is contractible.
-/
import Canon.Lemmas.BordismPresentation.Markings.OneHoledTorus.Coordinates
import Mathlib.Topology.Homotopy.Contractible

/-!
# The lower half of the standard pair of pants

The points of the standard pair of pants in the closed lower half plane form a disc: they can be
pushed down to the outer circle, and then along it.

## Main results

* `FurtherTheorems.MaximalMarkings.OneHoledTorus.contractibleSpace_lowerHalf`
-/

open Set Surface.Planar BordismPresentation.OneHoledTorus

noncomputable section

namespace FurtherTheorems.MaximalMarkings.OneHoledTorus

/-- The part of the standard pair of pants in the closed lower half plane. -/
def lowerHalf : Set ℂ :=
  holedDisc 2 pantsHoles ∩ {z | z.im ≤ 0}

/-- The lower half is closed under pushing points down to the outer circle. -/
theorem mk_mem_lowerHalf {z : ℂ} (hz : z ∈ lowerHalf) {y : ℝ} (hy : y ≤ z.im)
    (hy' : z.re ^ 2 + y ^ 2 ≤ 4) : (⟨z.re, y⟩ : ℂ) ∈ lowerHalf := by
  obtain ⟨hz, hi⟩ := hz
  obtain ⟨-, h⟩ := mem_holedDisc_iff.1 hz
  have hi : z.im ≤ 0 := hi
  refine ⟨mem_holedDisc_iff.2 ⟨?_, ?_⟩, hy.trans hi⟩
  · show z.re ^ 2 + y ^ 2 + 3 / 4 ≤ _
    linarith
  · refine h.trans ?_
    show z.re ^ 2 + z.im ^ 2 + 3 / 4 ≤ z.re ^ 2 + y ^ 2 + 3 / 4
    nlinarith

/-- **The lower half of the pair of pants is contractible.** -/
instance contractibleSpace_lowerHalf : ContractibleSpace lowerHalf := by
  have hsq : ∀ z ∈ lowerHalf, z.re ^ 2 + z.im ^ 2 ≤ 4 := fun z hz => by
    have h := (mem_holedDisc_iff.1 hz.1).1
    unfold weight at h
    linarith
  -- the lower half of the outer circle
  have harc : ∀ x : ℝ, (⟨max (-2) (min 2 x), -√(4 - max (-2) (min 2 x) ^ 2)⟩ : ℂ) ∈ lowerHalf := by
    intro x
    set c := max (-2) (min 2 x)
    have h1 : -2 ≤ c := le_max_left _ _
    have h2 : c ≤ 2 := max_le (by norm_num) (min_le_left _ _)
    have h3 : √(4 - c ^ 2) ^ 2 = 4 - c ^ 2 := Real.sq_sqrt (by nlinarith)
    refine ⟨mem_holedDisc_iff.2 ⟨?_, ?_⟩, neg_nonpos.2 (Real.sqrt_nonneg _)⟩
    · show c ^ 2 + (-√(4 - c ^ 2)) ^ 2 + 3 / 4 ≤ _
      rw [neg_sq, h3]
      linarith
    · show 2 * |c| ≤ c ^ 2 + (-√(4 - c ^ 2)) ^ 2 + 3 / 4
      rw [neg_sq, h3]
      linarith [abs_le.2 ⟨h1, h2⟩]
  let arc : C(ℝ, lowerHalf) := ⟨fun x => ⟨_, harc x⟩, Continuous.subtype_mk
    (Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop :
      Continuous fun x : ℝ => (max (-2) (min 2 x), -√(4 - max (-2) (min 2 x) ^ 2)))) harc⟩
  let re : C(lowerHalf, ℝ) := ⟨fun z => (z : ℂ).re, by fun_prop⟩
  obtain ⟨y, hy⟩ := ((id_nullhomotopic ℝ).comp_left re).comp_right arc
  refine (contractible_iff_id_nullhomotopic _).2 ⟨y, .trans ?_ hy⟩
  have hpush : ∀ p : unitInterval × lowerHalf, (⟨(p.2 : ℂ).re, (1 - (p.1 : ℝ)) * (p.2 : ℂ).im +
      p.1 * -√(4 - (p.2 : ℂ).re ^ 2)⟩ : ℂ) ∈ lowerHalf := by
    rintro ⟨⟨t, h0, h1⟩, z, hz⟩
    have h := hsq z hz
    have hi : z.im ≤ 0 := hz.2
    have h2 : √(4 - z.re ^ 2) ^ 2 = 4 - z.re ^ 2 := Real.sq_sqrt (by nlinarith [sq_nonneg z.im])
    have h3 := Real.sqrt_nonneg (4 - z.re ^ 2)
    have h4 : -√(4 - z.re ^ 2) ≤ z.im := by nlinarith
    refine mk_mem_lowerHalf hz ?_ ?_
    · show (1 - t) * z.im + t * -√(4 - z.re ^ 2) ≤ z.im
      nlinarith
    · show z.re ^ 2 + ((1 - t) * z.im + t * -√(4 - z.re ^ 2)) ^ 2 ≤ 4
      have h5 : -√(4 - z.re ^ 2) ≤ (1 - t) * z.im + t * -√(4 - z.re ^ 2) := by nlinarith
      have h6 : (1 - t) * z.im + t * -√(4 - z.re ^ 2) ≤ 0 := by nlinarith
      nlinarith
  refine ⟨⟨⟨fun p => ⟨_, hpush p⟩, ?_⟩, fun z => ?_, fun z => ?_⟩⟩
  · exact Continuous.subtype_mk (Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop :
      Continuous fun p : unitInterval × lowerHalf => ((p.2 : ℂ).re, (1 - (p.1 : ℝ)) * (p.2 : ℂ).im +
        p.1 * -√(4 - (p.2 : ℂ).re ^ 2)))) hpush
  · refine Subtype.ext (Complex.ext rfl ?_)
    show (1 - (0 : ℝ)) * (z : ℂ).im + 0 * -√(4 - (z : ℂ).re ^ 2) = (z : ℂ).im
    ring
  · have h := hsq z z.2
    have h1 : |(z : ℂ).re| ≤ 2 :=
      abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (z : ℂ).im]) zero_le_two
    obtain ⟨h2, h3⟩ := abs_le.1 h1
    have hc : max (-2) (min 2 (z : ℂ).re) = (z : ℂ).re := by rw [min_eq_right h3, max_eq_right h2]
    refine Subtype.ext (Complex.ext hc.symm ?_)
    show (1 - (1 : ℝ)) * (z : ℂ).im + 1 * -√(4 - (z : ℂ).re ^ 2) =
      -√(4 - max (-2) (min 2 (z : ℂ).re) ^ 2)
    rw [hc]
    ring

end FurtherTheorems.MaximalMarkings.OneHoledTorus
