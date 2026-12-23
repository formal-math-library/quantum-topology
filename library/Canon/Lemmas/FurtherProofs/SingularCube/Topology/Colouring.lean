/-
Checkerboard colourings of the plane for a plane diagram.
-/
import Canon.Lemmas.Diagram.PlaneCrossings
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.CurveSide

/-!
# Checkerboard colourings of the plane

The points of the plane off a plane diagram are coloured by the parity of the number of turns of
all the curves of the diagram around them.  Two points have one colour if the segment between them
misses the diagram, and different colours if it crosses the diagram once.

## Main result

* `FurtherProofs.SingularCube.exists_colouring`: there is such a colouring.
-/

open Set Diagram

noncomputable section

namespace FurtherProofs.SingularCube

variable {n : ℕ}

/-- The plane as the complex line. -/
private def complexPlane : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm

/-- The parity of the number of turns of the curves of the diagram around a point, as a sign. -/
private def sideSign (D : PlaneDiagram n) (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ∏ i, curveRoot (fun t => complexPlane (D i t)) (complexPlane x) 0 (0 + 2 * Real.pi)

variable (D : PlaneDiagram n)

private theorem contDiff_complexPlane (i : Fin n) : ContDiff ℝ 1 fun t => complexPlane (D i t) :=
  complexPlane.contDiff.comp ((D.contDiff i).of_le (by simp))

private theorem periodic_complexPlane (i : Fin n) :
    Function.Periodic (fun t => complexPlane (D i t)) (2 * Real.pi) := fun t => by
  dsimp only
  rw [D.periodic i t]

private theorem mem_segment_complexPlane {x y w : EuclideanSpace ℝ (Fin 2)} :
    complexPlane w ∈ segment ℝ (complexPlane x) (complexPlane y) ↔ w ∈ segment ℝ x y := by
  have h := image_segment ℝ (complexPlane.toLinearEquiv : _ →ₗ[ℝ] ℂ).toAffineMap x y
  constructor
  · intro hw
    rw [show segment ℝ (complexPlane x) (complexPlane y) = complexPlane '' segment ℝ x y from
      h.symm] at hw
    obtain ⟨w', hw', e⟩ := hw
    exact complexPlane.injective e ▸ hw'
  · intro hw
    rw [show segment ℝ (complexPlane x) (complexPlane y) = complexPlane '' segment ℝ x y from
      h.symm]
    exact mem_image_of_mem _ hw

private theorem im_div_ne_zero {v w : EuclideanSpace ℝ (Fin 2)} (h : planeDet v w ≠ 0) :
    (complexPlane v / complexPlane w).im ≠ 0 := by
  have hw : complexPlane w ≠ 0 := fun h0 => h (by
    rw [complexPlane.map_eq_zero_iff.1 h0]
    simp [planeDet])
  rw [Complex.div_im, ← sub_div]
  refine div_ne_zero ?_ (Complex.normSq_pos.2 hw).ne'
  simp only [complexPlane, Complex.orthonormalBasisOneI_repr_symm_apply]
  rw [sub_ne_zero, ne_comm]
  simpa [planeDet, sub_eq_zero] using h

private theorem sideSign_eq {x : EuclideanSpace ℝ (Fin 2)} (hx : ∀ i t, D i t ≠ x) :
    sideSign D x = 1 ∨ sideSign D x = -1 := by
  rw [← sq_eq_one_iff, sideSign, ← Finset.prod_pow]
  refine Finset.prod_eq_one fun i _ => sq_eq_one_iff.2 ?_
  exact curveRoot_period (contDiff_complexPlane D i)
    (fun t h => hx i t (complexPlane.injective h)) (periodic_complexPlane D i) 0

/-- **Checkerboard colourings.**  The points of the plane can be coloured in such a way that two
points have one colour if the segment between them misses the diagram, and different colours if
the segment crosses the diagram at one point of its circles, transversally. -/
theorem exists_colouring : ∃ c : EuclideanSpace ℝ (Fin 2) → Bool,
    (∀ x y, (∀ i t, D i t ∉ segment ℝ x y) → c x = c y) ∧
      ∀ x y j s, (∀ i t, D i t ≠ x) → (∀ i t, D i t ≠ y) → D j s ∈ segment ℝ x y →
        (∀ i t, D i t ∈ segment ℝ x y → SameParam i j t s) →
        planeDet (deriv (D j) s) (y - x) ≠ 0 → c x ≠ c y := by
  classical
  refine ⟨fun x => decide (sideSign D x = 1), fun x y h => ?_, fun x y j s hx hy hs h hd => ?_⟩
  · have he : sideSign D x = sideSign D y := Finset.prod_congr rfl fun i _ =>
      curveRoot_eq_of_disjoint (contDiff_complexPlane D i) (periodic_complexPlane D i)
        (fun t ht => h i t (mem_segment_complexPlane.1 ht)) 0
    simp only [he]
  · have he : sideSign D x = -sideSign D y := by
      rw [sideSign, sideSign, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
        ← Finset.mul_prod_erase (a := j) _ _ (Finset.mem_univ j), ← neg_mul]
      congr 1
      · rw [curveRoot_period_eq (periodic_complexPlane D j) 0 s,
          curveRoot_period_eq (periodic_complexPlane D j) 0 s]
        refine curveRoot_eq_neg_of_cross (contDiff_complexPlane D j) (periodic_complexPlane D j)
          Real.two_pi_pos (fun t e => hx j t (complexPlane.injective e))
          (fun t e => hy j t (complexPlane.injective e)) (mem_segment_complexPlane.2 hs)
          (fun t ht hm => ?_) ?_
        · obtain ⟨-, k, hk⟩ := h j t (mem_segment_complexPlane.1 hm)
          have h1 : (0 : ℝ) < k * (2 * Real.pi) := by rw [← hk]; linarith [ht.1]
          have h2 : k * (2 * Real.pi) < 1 * (2 * Real.pi) := by rw [← hk]; linarith [ht.2]
          have h3 : (0 : ℤ) < k := by exact_mod_cast pos_of_mul_pos_left h1 Real.two_pi_pos.le
          have h4 : k < 1 := by exact_mod_cast lt_of_mul_lt_mul_right h2 Real.two_pi_pos.le
          omega
        · have hv : HasDerivAt (fun t => complexPlane (D j t)) (complexPlane (deriv (D j) s)) s :=
            complexPlane.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt s
              ((D.contDiff j).differentiable (by simp)).differentiableAt.hasDerivAt
          rw [← map_sub, hv.deriv]
          exact im_div_ne_zero hd
      · refine Finset.prod_congr rfl fun i hi => ?_
        exact curveRoot_eq_of_disjoint (contDiff_complexPlane D i) (periodic_complexPlane D i)
          (fun t ht => (Finset.ne_of_mem_erase hi) (h i t (mem_segment_complexPlane.1 ht)).1) 0
    intro hc
    have h1 := sideSign_eq D hy
    have h2 : sideSign D x = 1 ↔ sideSign D y = 1 := by simpa using hc
    rw [he] at h2
    rcases h1 with h1 | h1 <;> rw [h1] at h2 <;> norm_num at h2

end FurtherProofs.SingularCube
