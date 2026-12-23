/-
Sites with flat elliptic discs in three-space.
-/
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Twist
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Flat sites

A flat site in three-space is the affine map whose circle is a horizontal ellipse with axes parallel
to the coordinates, and whose cylinder stands on it.

## Main definitions

* `FurtherProofs.HaydenSundberg.flatSite`

## Main results

* `FurtherProofs.HaydenSundberg.isTwistSites_flatSite`: flat sites with separated boxes.
-/

noncomputable section

open Set Metric Topology Function
open scoped Manifold ContDiff

namespace FurtherProofs.HaydenSundberg

/-- The flat site with centre `c` and half-axes `a 0`, `a 1`, of height `a 2`. -/
def flatSite (c a : Fin 3 → ℝ) (p : ℂ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[c 0 + a 0 * p.1.re, c 1 + a 1 * p.1.im, c 2 + a 2 * p.2]

variable {c a : Fin 3 → ℝ}

/-- A flat site as a diffeomorphism. -/
def flatSiteDiffeomorph (c : Fin 3 → ℝ) {a : Fin 3 → ℝ} (ha : ∀ j, a j ≠ 0) :
    Diffeomorph 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (ℂ × ℝ) (EuclideanSpace ℝ (Fin 3)) ∞ where
  toFun := flatSite c a
  invFun x := (⟨(x 0 - c 0) / a 0, (x 1 - c 1) / a 1⟩, (x 2 - c 2) / a 2)
  left_inv p := by
    have h0 := ha 0; have h1 := ha 1; have h2 := ha 2
    refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [flatSite] <;> field_simp
  right_inv x := by
    have h0 := ha 0; have h1 := ha 1; have h2 := ha 2
    ext j
    fin_cases j <;> simp [flatSite] <;> field_simp <;> ring
  contMDiff_toFun := by
    refine contMDiff_iff_contDiff.2 (contDiff_euclidean.2 fun j => ?_)
    have hre : ContDiff ℝ ∞ fun p : ℂ × ℝ => p.1.re := Complex.reCLM.contDiff.comp contDiff_fst
    have him : ContDiff ℝ ∞ fun p : ℂ × ℝ => p.1.im := Complex.imCLM.contDiff.comp contDiff_fst
    fin_cases j
    · exact contDiff_const.add (contDiff_const.mul hre)
    · exact contDiff_const.add (contDiff_const.mul him)
    · exact contDiff_const.add (contDiff_const.mul contDiff_snd)
  contMDiff_invFun := by
    have hc : ∀ j, ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) => (x j - c j) / a j := fun j =>
      ((contDiff_euclidean.1 contDiff_id j).sub contDiff_const).div_const _
    exact contMDiff_iff_contDiff.2
      ((Complex.equivRealProdCLM.symm.contDiff.comp ((hc 0).prodMk (hc 1))).prodMk (hc 2))

/-- The box of a flat site. -/
theorem mem_box_of_mem_flatSite (ha : ∀ j, 0 < a j) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ flatSite c a '' twistCylinder) :
    (c 0 - a 0 ≤ x 0 ∧ x 0 ≤ c 0 + a 0) ∧ (c 1 - a 1 ≤ x 1 ∧ x 1 ≤ c 1 + a 1) ∧
      c 2 ≤ x 2 ∧ x 2 ≤ c 2 + a 2 := by
  obtain ⟨p, ⟨hw, ht⟩, rfl⟩ := hx
  have h1 := abs_le.1 ((Complex.abs_re_le_norm p.1).trans (mem_closedBall_zero_iff.1 hw))
  have h2 := abs_le.1 ((Complex.abs_im_le_norm p.1).trans (mem_closedBall_zero_iff.1 hw))
  have h0' := ha 0; have h1' := ha 1; have h2' := ha 2
  simp only [flatSite, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith [ht.1, ht.2]

/-- A coordinate separates the box of the first flat site from that of the second, and the first one
is on the lower side. -/
def IsBelow (c a c' a' : Fin 3 → ℝ) : Prop :=
  c 0 + a 0 < c' 0 - a' 0 ∨ c 1 + a 1 < c' 1 - a' 1 ∨ c 2 + a 2 < c' 2

/-- Flat sites with separated boxes have disjoint cylinders. -/
theorem IsBelow.disjoint {c' a' : Fin 3 → ℝ} (ha : ∀ j, 0 < a j) (ha' : ∀ j, 0 < a' j)
    (h : IsBelow c a c' a') :
    Disjoint (flatSite c a '' twistCylinder) (flatSite c' a' '' twistCylinder) := by
  refine disjoint_left.2 fun x hx hx' => ?_
  obtain ⟨⟨-, h0⟩, ⟨-, h1⟩, -, h2⟩ := mem_box_of_mem_flatSite ha hx
  obtain ⟨⟨h0', -⟩, ⟨h1', -⟩, h2', -⟩ := mem_box_of_mem_flatSite ha' hx'
  rcases h with h | h | h <;> linarith

/-- **Flat sites with separated boxes.** -/
theorem isTwistSites_flatSite {ι : Type*} {c a : ι → Fin 3 → ℝ} (ha : ∀ i j, 0 < a i j)
    (h : ∀ i k, i ≠ k → IsBelow (c i) (a i) (c k) (a k) ∨ IsBelow (c k) (a k) (c i) (a i)) :
    IsTwistSites (𝓡 3) fun i => flatSite (c i) (a i) where
  isLocalDiffeomorph i := (flatSiteDiffeomorph (c i) fun j => (ha i j).ne').isLocalDiffeomorph
  injective i := (flatSiteDiffeomorph (c i) fun j => (ha i j).ne').injective
  disjoint i k hik := (h i k hik).elim (fun h => h.disjoint (ha i) (ha k)) fun h =>
    (h.disjoint (ha k) (ha i)).symm

end FurtherProofs.HaydenSundberg

end
