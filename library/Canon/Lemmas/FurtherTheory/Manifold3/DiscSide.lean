/-
A disc on the boundary of a 3-manifold is no union of fibres and has no free involution.
-/
import Canon.Lemmas.Brouwer.FixedPoint
import Canon.Lemmas.FurtherTheory.Manifold3.DiscCircles
import Canon.Lemmas.FurtherTheory.Manifold3.TwistedBundle
import Canon.Lemmas.Manifold3.Pi1Injective
import Canon.Manifold3.SeifertFibred

/-!
# Discs as the ends of a piece

A closed disc is no disjoint union of circles, so it is no union of fibres of a Seifert fibration,
and every map of it into itself has a fixed point.  On the boundary of the solid torus, the square
of two half circles is such a disc.

## Main results

* `FurtherTheory.false_of_seifertFibration_disc`.
* `FurtherTheory.exists_fixedPoint_disc`.
* `FurtherTheory.nonempty_homeomorph_discSide`.
-/

open Set Topology Metric TopManifold Manifold3

namespace FurtherTheory

variable {D : Type*} [TopologicalSpace D]

/-- **A disc is no union of fibres** of a Seifert fibration. -/
theorem false_of_seifertFibration_disc {M : Type*} [TopologicalSpace M] {P W : Set M}
    (S : SeifertFibration ↥W) (hS : ∀ x y : ↥W, S.fibres.r x y → (x : M) ∈ P → (y : M) ∈ P)
    (e : ↥(W ∩ P) ≃ₜ closedBall (0 : ℂ) 1) : False :=
  let f : ↥{x : ↥W | (x : M) ∈ P} ≃ₜ ↥(W ∩ P) :=
    { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
      invFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  not_saturated_disc S.fibres S.isCircle (f.trans e)
    fun _ hx _ hy => hS _ _ (S.fibres.symm hy) hx

/-- A continuous map of a closed disc into itself has a fixed point. -/
theorem exists_fixedPoint_disc (e : D ≃ₜ closedBall (0 : ℂ) 1) {τ : D → D} (hτ : Continuous τ) :
    ∃ x, τ x = x := by
  classical
  let g : closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1 := fun z => e (τ (e.symm z))
  have hg : Continuous g := by fun_prop
  let G : ℂ → ℂ := fun z => if hz : z ∈ closedBall (0 : ℂ) 1 then (g ⟨z, hz⟩ : ℂ) else 0
  have hG : ∀ z (hz : z ∈ closedBall (0 : ℂ) 1), G z = g ⟨z, hz⟩ := fun z hz => dif_pos hz
  obtain ⟨z, hz, hfix⟩ := Brouwer.exists_fixedPoint_closedBall (E := ℂ) (f := G)
    (continuousOn_iff_continuous_domRestrict.2 (by
      convert continuous_subtype_val.comp hg using 1
      funext z
      exact hG z z.2))
    fun z hz => (hG z hz).symm ▸ (g ⟨z, hz⟩).2
  rw [hG z hz] at hfix
  exact ⟨e.symm ⟨z, hz⟩, by rw [e.eq_symm_apply]; exact Subtype.ext hfix⟩

/-! ### A disc on the boundary of the solid torus -/

/-- The point of the right half of the circle at height `y`. -/
noncomputable def rightPoint (y : ℝ) : Circle := Circle.exp (Real.arcsin y)

theorem re_rightPoint (y : ℝ) : (rightPoint y : ℂ).re = Real.sqrt (1 - y ^ 2) := by
  rw [rightPoint, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_arcsin]

theorem im_rightPoint {y : ℝ} (hy : |y| ≤ 1) : (rightPoint y : ℂ).im = y := by
  rw [rightPoint, Circle.coe_exp, Complex.exp_ofReal_mul_I_im,
    Real.sin_arcsin (abs_le.1 hy).1 (abs_le.1 hy).2]

theorem rightPoint_im {z : ℂ} (hz : ‖z‖ = 1) (h : 0 ≤ z.re) : (rightPoint z.im : ℂ) = z := by
  refine Complex.ext ?_ (im_rightPoint ((Complex.abs_im_le_norm z).trans_eq hz))
  rw [re_rightPoint, ← Real.sqrt_sq h]
  congr 1
  have := Complex.sq_norm z
  rw [hz, Complex.normSq_apply] at this
  linarith

theorem continuous_rightPoint : Continuous rightPoint := by
  unfold rightPoint
  fun_prop

/-- The square of two half circles on the boundary of the solid torus. -/
def discSide : Set (closedBall (0 : ℂ) 1 × Circle) :=
  {x | ‖(x.1 : ℂ)‖ = 1 ∧ 0 ≤ (x.1 : ℂ).re ∧ 0 ≤ (x.2 : ℂ).re}

theorem isClosed_discSide : IsClosed discSide := by
  have h1 : Continuous fun x : closedBall (0 : ℂ) 1 × Circle => ‖(x.1 : ℂ)‖ := by fun_prop
  have h2 : Continuous fun x : closedBall (0 : ℂ) 1 × Circle => (x.1 : ℂ).re := by fun_prop
  have h3 : Continuous fun x : closedBall (0 : ℂ) 1 × Circle => (x.2 : ℂ).re := by fun_prop
  exact (isClosed_eq h1 continuous_const).inter
    ((isClosed_le continuous_const h2).inter (isClosed_le continuous_const h3))

theorem mem_discSide (a b : ℝ) :
    (Circle.toClosedBall (rightPoint a), rightPoint b) ∈ discSide :=
  ⟨Circle.norm_coe _, (re_rightPoint a).symm ▸ Real.sqrt_nonneg _,
    (re_rightPoint b).symm ▸ Real.sqrt_nonneg _⟩

theorem eq_of_mem_discSide {x : closedBall (0 : ℂ) 1 × Circle} (hx : x ∈ discSide) :
    (Circle.toClosedBall (rightPoint (x.1 : ℂ).im), rightPoint (x.2 : ℂ).im) = x :=
  Prod.ext (Subtype.ext (rightPoint_im hx.1 hx.2.1))
    (Subtype.ext (rightPoint_im (Circle.norm_coe _) hx.2.2))

/-- The square is a closed disc. -/
theorem nonempty_homeomorph_discSide : Nonempty (↥discSide ≃ₜ closedBall (0 : ℂ) 1) := by
  obtain ⟨e, -, hle, -⟩ := exists_square_homeomorph_disc
  let f : closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1 × Circle := fun z =>
    (Circle.toClosedBall (rightPoint (e.symm z).re), rightPoint (e.symm z).im)
  have hf : Continuous f := by
    have := continuous_rightPoint
    fun_prop
  have hb : ∀ z : closedBall (0 : ℂ) 1, |(e.symm z).re| ≤ 1 ∧ |(e.symm z).im| ≤ 1 := fun z => by
    rw [← hle, e.apply_symm_apply]
    exact mem_closedBall_zero_iff.1 z.2
  have hinj : Function.Injective f := fun z w h => by
    have h1 : (rightPoint (e.symm z).re : ℂ) = rightPoint (e.symm w).re :=
      congrArg (fun x : closedBall (0 : ℂ) 1 × Circle => (x.1 : ℂ)) h
    have h2 : (rightPoint (e.symm z).im : ℂ) = rightPoint (e.symm w).im :=
      congrArg (fun x : closedBall (0 : ℂ) 1 × Circle => (x.2 : ℂ)) h
    refine Subtype.ext (e.symm.injective (Complex.ext ?_ ?_))
    · rw [← im_rightPoint (hb z).1, h1, im_rightPoint (hb w).1]
    · rw [← im_rightPoint (hb z).2, h2, im_rightPoint (hb w).2]
  have hr : range f = discSide := by
    refine Subset.antisymm (range_subset_iff.2 fun z => mem_discSide _ _) fun x hx => ?_
    have hw : ‖e ⟨(x.1 : ℂ).im, (x.2 : ℂ).im⟩‖ ≤ 1 := (hle _).2
      ⟨(Complex.abs_im_le_norm (x.1 : ℂ)).trans_eq hx.1,
        (Complex.abs_im_le_norm (x.2 : ℂ)).trans_eq (Circle.norm_coe x.2)⟩
    refine ⟨⟨_, mem_closedBall_zero_iff.2 hw⟩, ?_⟩
    simp only [f, e.symm_apply_apply]
    exact eq_of_mem_discSide hx
  exact ⟨((hf.isClosedEmbedding hinj).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr)).symm⟩

theorem isTopologicalManifold_discSide : IsTopologicalManifold 2 ↥discSide :=
  nonempty_homeomorph_discSide.elim fun e =>
    isTopologicalManifold_complexClosedBall.of_homeomorph e.symm

/-- The square is a retract of the solid torus. -/
theorem isPi1Injective_discSide : IsPi1Injective discSide := by
  refine isPi1Injective_of_retraction
    (fun x => (Circle.toClosedBall (rightPoint (x.1 : ℂ).im), rightPoint (x.2 : ℂ).im)) ?_
    (fun x => mem_discSide _ _) fun x hx => eq_of_mem_discSide hx
  have := continuous_rightPoint
  fun_prop

end FurtherTheory
