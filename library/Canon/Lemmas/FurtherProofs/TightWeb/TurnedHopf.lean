/-
The two circles of a Hopf link exchanged.
-/
import Canon.Lemmas.Kirby.FennRourkeWitness
import Canon.Lemmas.FurtherProofs.TightWeb.TorusCut

/-!
# Turned Hopf links

The exchange of the two circles of the Hopf link in the three-sphere turns the tori round them.  So
the angles of the tubes of a Hopf link may be exchanged.

## Main results

* `FurtherProofs.TightWeb.swapDiffeomorph_hopfCollar`: the exchange of the circles.
* `FurtherProofs.TightWeb.IsHopfCut.exists_turn`: the tubes of a Hopf link turned round.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace FurtherProofs.TightWeb

open Kirby (swapDiffeomorph)

theorem coe_swapDiffeomorph (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (swapDiffeomorph x).1 = !₂[x.1 2, x.1 3, x.1 0, x.1 1] :=
  Manifold.swapPairs_apply x.1

theorem swapDiffeomorph_swapDiffeomorph (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    swapDiffeomorph (swapDiffeomorph x) = x := by
  refine Subtype.ext ?_
  rw [coe_swapDiffeomorph, coe_swapDiffeomorph]
  ext i
  fin_cases i <;> rfl

/-- The exchange of the two circles turns the tori round them. -/
theorem swapDiffeomorph_hopfCollar (z : Circle × Circle) (x : ℝ) :
    swapDiffeomorph (hopfCollar (z, x)) = hopfCollar (z.swap, -x) := by
  refine Subtype.ext ?_
  have h1 : √(Real.exp (-x) ^ 2 + 1) = Real.exp (-x) * √(Real.exp x ^ 2 + 1) := by
    rw [← Real.sqrt_sq (Real.exp_pos (-x)).le, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq
      (Real.exp_pos (-x)).le, mul_add, ← mul_pow, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    ring_nf
  rw [coe_swapDiffeomorph]
  simp only [hopfCollar, h1]
  generalize √(Real.exp x ^ 2 + 1) = S
  have h2 := (Real.exp_pos x).ne'
  ext i
  fin_cases i <;> simp [Real.exp_neg] <;> field_simp

theorem swapDiffeomorph_mem_hopfCap_iff {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} :
    swapDiffeomorph x ∈ hopfCap ↔ x ∈ hopfCap := by
  simp [hopfCap, coe_swapDiffeomorph, add_comm]

theorem swapDiffeomorph_mem_hopfLink_iff {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} :
    swapDiffeomorph x ∈ hopfLink ↔ x ∈ hopfLink := by
  simp [hopfLink, coe_swapDiffeomorph, or_comm]

variable {N ι μ : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {L : Set N} {oN : Manifold.Orientation (𝓡 3) N}
  {V : ι ⊕ Bool → Circle × ℂ → N} {m m' : ι ⊕ Bool → μ × Bool}
  {h : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → N}

/-- The tubes of a Hopf link turned round. -/
theorem IsHopfCut.turn (hh : IsHopfCut L oN V m h)
    (hm : ∀ s, (m' (.inr s)).2 = !(m (.inr s)).2) :
    IsHopfCut L oN V m' (h ∘ swapDiffeomorph) where
  injOn x hx y hy hxy := swapDiffeomorph.injective (hh.injOn
    (swapDiffeomorph_mem_hopfCap_iff.2 hx) (swapDiffeomorph_mem_hopfCap_iff.2 hy) hxy)
  isLocalDiffeomorphAt x hx := (swapDiffeomorph.isLocalDiffeomorph x).comp _ _
    (hh.isLocalDiffeomorphAt _ (swapDiffeomorph_mem_hopfCap_iff.2 hx))
  preservesAt x hx := (hh.preservesAt _ (swapDiffeomorph_mem_hopfCap_iff.2 hx)).comp
    (Kirby.preserves_swapDiffeomorph x)
    ((hh.isLocalDiffeomorphAt _ (swapDiffeomorph_mem_hopfCap_iff.2 hx)).mdifferentiableAt (by simp))
    ((swapDiffeomorph.isLocalDiffeomorph x).mdifferentiableAt (by simp))
  disjoint x hx := hh.disjoint _ (swapDiffeomorph_mem_hopfCap_iff.2 hx)
  range_core := by
    rw [hh.range_core, image_comp]
    congr 2
    ext x
    refine ⟨fun hx => ⟨_, swapDiffeomorph_mem_hopfLink_iff.2 hx,
      swapDiffeomorph_swapDiffeomorph x⟩, ?_⟩
    rintro ⟨x, hx, rfl⟩
    exact swapDiffeomorph_mem_hopfLink_iff.2 hx
  apply_tube s a b r hr := by
    obtain ⟨x, hx, h1, ⟨z, t⟩, ⟨hz, -⟩, rfl⟩ := hh.apply_tube s a b r hr
    refine ⟨_, swapDiffeomorph_mem_hopfCap_iff.2 hx, h1.trans (congrArg h
      (swapDiffeomorph_swapDiffeomorph _).symm), (z.swap, -t), ⟨?_, trivial⟩,
      (swapDiffeomorph_hopfCollar z t).symm⟩
    rw [mem_singleton_iff] at hz ⊢
    change z = _ at hz
    rw [hz, hm]
    cases (m (.inr s)).2 <;> rfl

/-- **The tubes of a Hopf link turned round** if `t` holds. -/
theorem IsHopfCut.exists_turn (hh : IsHopfCut L oN V m h) {t : Bool}
    (hm : ∀ s, (m' (.inr s)).2 = ((m (.inr s)).2 ^^ t)) :
    ∃ h', IsHopfCut L oN V m' h' ∧ ∀ z x, hopfCollar (z, x) ∈ hopfCap →
      ∃ y, hopfCollar (if t then z.swap else z, y) ∈ hopfCap ∧
        h' (hopfCollar (z, x)) = h (hopfCollar (if t then z.swap else z, y)) := by
  cases t
  · refine ⟨h, { hh with apply_tube := fun s a b r hr => ?_ }, fun z x hx => ⟨x, hx, rfl⟩⟩
    rw [hm, Bool.xor_false]
    exact hh.apply_tube s a b r hr
  · refine ⟨_, hh.turn fun s => (hm s).trans (Bool.xor_true _), fun z x hx => ⟨-x, ?_, ?_⟩⟩
    · exact swapDiffeomorph_hopfCollar z x ▸ swapDiffeomorph_mem_hopfCap_iff.2 hx
    · exact congrArg h (swapDiffeomorph_hopfCollar z x)

end FurtherProofs.TightWeb

end
