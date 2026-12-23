/-
The number of turns of a winding curve.
-/
import Canon.Lemmas.Links2.DehnTwist.ReverseBand
import Canon.Published2.WindingTriple

/-!
# The number of turns of a winding curve

A curve that winds around the meridian in a winding region does so a definite number of times.  When
the circles of the region are run in the opposite direction, this number changes its sign.

## Main definitions

* `Published2.WindingTriple.WindingRegion.reverse`: the region with reversed circles.

## Main results

* `Published2.WindingTriple.WindingRegion.IsWindingCurve.unique`: the number of turns is unique.
* `Published2.WindingTriple.WindingRegion.IsWindingCurve.disjoint`: the curve misses the other
  circles.
* `Published2.WindingTriple.WindingRegion.IsWindingFamily.reverse`: the winding families of the
  reversed region.
-/

open scoped Manifold ContDiff Real
open Set Published2.Links

noncomputable section

namespace Published2.WindingTriple.WindingRegion

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [IsManifold 𝓘(ℝ, ℂ) ∞ S] {d : ℕ} {a b : Fin d → Circle → S} (R : WindingRegion a b)

variable {R} in
/-- The number of turns of a winding curve is unique. -/
theorem IsWindingCurve.unique {c : Circle → S} {m n : ℤ} (hm : R.IsWindingCurve m c)
    (hn : R.IsWindingCurve n c) : m = n := by
  obtain ⟨-, -, f, hf, -, hf0, hf1, hfc⟩ := hm
  obtain ⟨-, -, g, hg, -, hg0, hg1, hgc⟩ := hn
  have key : ∀ t ∈ Icc (0 : ℝ) 1, 2 * π * m * f t - 2 * π * n * g t ∈
      (AddSubgroup.zmultiples (2 * π) : Set ℝ) := fun t ht => by
    obtain ⟨t', h⟩ := (hfc.symm.trans hgc).subset (mem_range_self (⟨t, ht⟩ : Icc (0 : ℝ) 1))
    obtain ⟨h1, rfl⟩ := Prod.ext_iff.1 (R.band.isEmbedding.injective h)
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (mul_left_cancel h1)
    exact ⟨-k, by simp at hk ⊢; linarith⟩
  have h := isPreconnected_Icc.constant_of_mapsTo
    (T := (AddSubgroup.zmultiples (2 * π) : Set ℝ))
    ⟨inferInstanceAs (DiscreteTopology (AddSubgroup.zmultiples (2 * π)))⟩
    (by fun_prop : Continuous fun t => 2 * π * m * f t - 2 * π * n * g t).continuousOn key
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  simp only [hf0, hg0, hf1, hg1, mul_zero, sub_self, mul_one] at h
  have := mul_left_cancel₀ Real.two_pi_pos.ne' (sub_eq_zero.1 h.symm)
  exact_mod_cast this

variable {R} in
/-- A winding curve misses the circles other than the meridian. -/
theorem IsWindingCurve.disjoint {n : ℤ} {c : Circle → S} (h : R.IsWindingCurve n c) {j : Fin d}
    (hj : j ≠ R.meridian) : Disjoint (range c) (range (b j)) :=
  disjoint_left.2 fun x hx hx' => by
    have h1 : x ∉ range R.band := fun h => disjoint_left.1 (R.disjoint_band j hj) h hx'
    exact disjoint_left.1 (R.disjoint_longitude j hj) (h.2.1.subset ⟨hx, h1⟩).1 hx'

/-- The common points of a set with the region, when they form segments. -/
private theorem image_reverseBand (Z : Set Circle) :
    R.band '' (Z ×ˢ univ) = reverseBand R.band '' ((Inv.inv ⁻¹' Z) ×ˢ univ) := by
  ext x
  constructor
  · rintro ⟨⟨z, t⟩, ⟨hz, -⟩, rfl⟩
    exact ⟨(z⁻¹, t), ⟨by simpa using hz, mem_univ _⟩, congrArg R.band (Prod.ext (inv_inv z) rfl)⟩
  · rintro ⟨⟨z, t⟩, ⟨hz, -⟩, rfl⟩
    exact ⟨(z⁻¹, t), ⟨hz, mem_univ _⟩, rfl⟩

/-- The winding region with reversed circles. -/
def reverse : WindingRegion a b where
  meridian := R.meridian
  band := reverseBand R.band
  longitude := R.longitude
  angle := R.angle⁻¹
  range_core := ((Equiv.inv Circle).surjective.range_comp R.band.core).trans R.range_core
  disjoint_band j hj := range_reverseBand R.band ▸ R.disjoint_band j hj
  exists_inter_band i := by
    obtain ⟨Z, hZ, h⟩ := R.exists_inter_band i
    exact ⟨_, hZ.preimage inv_injective.injOn, by rw [range_reverseBand, h, image_reverseBand]⟩
  isSmoothEmbedding_longitude := R.isSmoothEmbedding_longitude
  disjoint_longitude := R.disjoint_longitude
  longitude_inter_band := by
    rw [range_reverseBand, R.longitude_inter_band, image_reverseBand]
    exact congrArg (fun Z : Set Circle => reverseBand R.band '' (Z ×ˢ univ))
      (Set.ext fun _ => inv_eq_iff_eq_inv)

variable {R}

/-- A curve that winds `n` times winds `-n` times around the reversed circles. -/
theorem IsWindingCurve.reverse {n : ℤ} {c : Circle → S} (h : R.IsWindingCurve n c) :
    R.reverse.IsWindingCurve (-n) c := by
  obtain ⟨h1, h2, f, hf, hm, f0, f1, h3⟩ := h
  have e : range R.reverse.band = range R.band := range_reverseBand R.band
  refine ⟨h1, by rw [e, h2]; rfl, f, hf, hm, f0, f1, ?_⟩
  rw [e, h3]
  refine congrArg range (funext fun t => congrArg R.band (Prod.ext ?_ rfl))
  change _ = (R.angle⁻¹ * Circle.exp (2 * π * ((-n : ℤ) : ℝ) * f t))⁻¹
  rw [mul_inv, inv_inv, ← Circle.exp_neg]
  push_cast
  ring_nf

/-- A winding family with `n` turns is one with `-n` turns around the reversed circles. -/
theorem IsWindingFamily.reverse {n : ℤ} {avoid : Set S} {c : Fin d → Circle → S}
    (h : R.IsWindingFamily avoid n c) : R.reverse.IsWindingFamily avoid (-n) c :=
  ⟨h.1.reverse, h.2⟩

end Published2.WindingTriple.WindingRegion
