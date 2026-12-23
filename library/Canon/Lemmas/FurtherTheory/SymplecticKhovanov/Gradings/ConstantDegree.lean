import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Gradings.Phase
import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-!
# The degree of a family of pairs of graded planes

The sum of the angles between two transverse planes depends continuously on the planes.  So the
degree of two transverse graded Lagrangian planes does not change when the planes, their gradings
and the complex space that contains them move continuously.

## Main results

* `FurtherTheory.SymplecticKhovanov.continuous_sum_angles`
* `FurtherTheory.SymplecticKhovanov.maslovDegree_eq`
-/

open Set Module EmbeddedKahler Matrix
open scoped InnerProductSpace unitInterval

noncomputable section

namespace FurtherTheory.SymplecticKhovanov

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ}

/-- The coordinate of `w` with respect to the vector `e i` of an independent family, extended to all
vectors by orthogonal projection. -/
def coordinate (e : Fin d → E) (i : Fin d) : E →ₗ[ℂ] ℂ :=
  ∑ j, (gram ℂ e)⁻¹ i j • innerₛₗ ℂ (e j)

theorem coordinate_apply (e : Fin d → E) (i : Fin d) (w : E) :
    coordinate e i w = ∑ j, (gram ℂ e)⁻¹ i j * ⟪e j, w⟫_ℂ := by
  simp [coordinate]

theorem coordinate_self {e : Fin d → E} (he : LinearIndependent ℂ e) (i j : Fin d) :
    coordinate e i (e j) = if i = j then 1 else 0 := by
  have h1 : (gram ℂ e)⁻¹ * gram ℂ e = 1 :=
    nonsing_inv_mul _ (det_gram_ne_zero_iff_linearIndependent.2 he).isUnit
  rw [coordinate_apply, ← one_apply, ← h1, mul_apply]
  rfl

/-- The coordinates depend continuously on the family. -/
theorem continuous_coordinate {X : Type*} [TopologicalSpace X] {e : X → Fin d → E}
    (he : ∀ x, LinearIndependent ℂ (e x)) (hec : Continuous e) (i : Fin d) {w : X → E}
    (hw : Continuous w) : Continuous fun x => coordinate (e x) i (w x) := by
  have h0 : ∀ i, Continuous fun x => e x i := fun i => (continuous_apply i).comp hec
  have h1 : Continuous fun x => gram ℂ (e x) := continuous_matrix fun i j => (h0 i).inner (h0 j)
  have h2 : Continuous fun x => (gram ℂ (e x))⁻¹ := continuous_iff_continuousAt.2 fun x =>
    ContinuousAt.comp (g := Inv.inv) (continuousAt_matrix_inv _ (by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ (det_gram_ne_zero_iff_linearIndependent.2 (he x)))) h1.continuousAt
  simp only [coordinate_apply]
  exact continuous_finsetSum _ fun j _ => (h2.matrix_elem i j).mul ((h0 j).inner hw)

/-- The vector `(1 - t) y + t w`, for the imaginary part `y` of `w` with respect to the real span of
the independent vectors `e`. -/
def turned (e : Fin d → E) (t : ℝ) : E →ₗ[ℝ] E :=
  (1 - t) • (∑ i, LinearMap.smulRight (Complex.imLm ∘ₗ (coordinate e i).restrictScalars ℝ) (e i)) +
    t • LinearMap.id

theorem turned_apply (e : Fin d → E) (t : ℝ) (w : E) :
    turned e t w = (1 - t) • ∑ i, (coordinate e i w).im • e i + t • w := by
  simp [turned]

/-- Complex multiples of vectors of the real span are turned to such multiples. -/
theorem turned_smul {e : Fin d → E} (he : LinearIndependent ℂ e) {v : E}
    (hv : v ∈ Submodule.span ℝ (range e)) (t : ℝ) (c : ℂ) :
    turned e t (c • v) = (((1 - t) * c.im : ℝ) + t * c : ℂ) • v := by
  obtain ⟨r, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (R := ℝ)).1 hv
  have h1 : ∀ i, coordinate e i (∑ j, r j • e j) = r i := fun i => by
    simp [← Complex.coe_smul, coordinate_self he]
  have h2 : ∑ i, (coordinate e i (c • ∑ j, r j • e j)).im • e i = c.im • ∑ j, r j • e j := by
    conv_rhs => rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, h1, smul_eq_mul, Complex.im_mul_ofReal, mul_smul]
  rw [turned_apply, h2, add_smul, Complex.coe_smul, mul_smul, mul_smul, Complex.coe_smul]

/-- The complex determinant of the coordinates with respect to the vectors `e`. -/
def coordinateForm (e : Fin d → E) : E [⋀^Fin d]→ₗ[ℂ] ℂ :=
  Matrix.detRowAlternating.compLinearMap (LinearMap.pi fun i => coordinate e i)

theorem coordinateForm_apply (e v : Fin d → E) :
    coordinateForm e v = (Matrix.of fun j i => coordinate e i (v j)).det := rfl

theorem coordinateForm_self {e : Fin d → E} (he : LinearIndependent ℂ e) :
    coordinateForm e e = 1 := by
  rw [coordinateForm_apply, ← Matrix.det_one (n := Fin d)]
  congr 1
  ext i j
  rw [Matrix.of_apply, Matrix.one_apply, coordinate_self he]
  simp only [eq_comm]

/-- The planes on the way from the real span of `e` to that of its vectors turned by the angles
`π α_j` have squared phases whose continuous lift ends with the sum of the `α_j`. -/
theorem exists_continuous_angle {e : Fin d → E} (he : LinearIndependent ℂ e) {f : Fin d → E}
    {α : Fin d → ℝ} (hf : LinearIndependent ℂ f)
    (hs : Submodule.span ℝ (range f) = Submodule.span ℝ (range e)) (hα : ∀ j, α j ∈ Ioo (0 : ℝ) 1) :
    ∃ φ : C(I, ℝ), φ 0 = 0 ∧ φ 1 = ∑ j, α j ∧ ∀ t : I, HasSquaredPhase (coordinateForm e)
      ((Submodule.span ℝ (range fun j => (Circle.exp (Real.pi * α j) : ℂ) • f j)).map (turned e t))
      (Circle.exp (2 * Real.pi * φ t)) := by
  let z : Fin d → I → ℂ := fun j t => (((1 - t) * (Circle.exp (Real.pi * α j) : ℂ).im : ℝ) : ℂ) +
    (t : ℝ) * (Circle.exp (Real.pi * α j) : ℂ)
  have hpi := Real.pi_pos
  have hsin : ∀ j, 0 < (Circle.exp (Real.pi * α j) : ℂ).im := fun j => by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    exact Real.sin_pos_of_pos_of_lt_pi (mul_pos hpi (hα j).1)
      (mul_lt_of_lt_one_right hpi (hα j).2)
  have hz : ∀ j t, z j t ∈ Complex.slitPlane := fun j t => by
    rcases t.2.1.eq_or_lt with h | h
    · refine Or.inl ?_
      simp only [z, ← h]
      simpa using hsin j
    · refine Or.inr (ne_of_gt ?_)
      simpa [z] using mul_pos h (hsin j)
  have hz0 : ∀ j t, z j t ≠ 0 := fun j t => Complex.slitPlane_ne_zero (hz j t)
  have hzc : ∀ j, Continuous (z j) := fun j => by fun_prop
  refine ⟨⟨fun t => ∑ j, Complex.arg (z j t) / Real.pi, continuous_finsetSum _ fun j _ =>
    (continuous_iff_continuousAt.2 fun t => (Complex.continuousAt_arg (hz j t)).comp
      (hzc j).continuousAt).div_const _⟩, ?_, ?_, fun t => ?_⟩
  · show ∑ j, Complex.arg (z j 0) / Real.pi = 0
    refine Finset.sum_eq_zero fun j _ => ?_
    have h1 : z j 0 = ((Circle.exp (Real.pi * α j) : ℂ).im : ℂ) := by simp [z]
    rw [h1, Complex.arg_ofReal_of_nonneg (hsin j).le, zero_div]
  · show ∑ j, Complex.arg (z j 1) / Real.pi = ∑ j, α j
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : z j 1 = (Circle.exp (Real.pi * α j) : ℂ) := by simp [z]
    rw [h1, Circle.arg_exp (by nlinarith [(hα j).1]) (by nlinarith [(hα j).2]),
      mul_div_cancel_left₀ _ hpi.ne']
  · have h1 : (Submodule.span ℝ (range fun j => (Circle.exp (Real.pi * α j) : ℂ) • f j)).map
        (turned e t) = Submodule.span ℝ (range fun j => z j t • f j) := by
      rw [Submodule.map_span, ← range_comp]
      congr 2
      funext j
      exact turned_smul he (hs ▸ Submodule.subset_span (mem_range_self j)) t _
    have h2 : HasSquaredPhase (coordinateForm e) (Submodule.span ℝ (range e)) 1 := by
      obtain ⟨w, hw, hw'⟩ := exists_phase (η := coordinateForm e) (he.restrict_scalars' ℝ)
        (by rw [coordinateForm_self he]; exact one_ne_zero)
      have h3 : w = 1 := Circle.ext (by rw [hw', coordinateForm_self he]; simp)
      exact h3 ▸ hw
    obtain ⟨h3, h4⟩ := phase_eq_of_basis h2 (hf.restrict_scalars' ℝ) hs
    have h5 : coordinateForm e (fun j => z j t • f j) = (∏ j, z j t) * coordinateForm e f :=
      (coordinateForm e).map_smul_univ _ _
    obtain ⟨w, hw, hw'⟩ := exists_phase (η := coordinateForm e)
      ((linearIndependent_smul hf fun j => hz0 j t).restrict_scalars' ℝ)
      (by rw [h5]; exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => hz0 j t) h3)
    rw [h1]
    have h6 : w = Circle.exp (2 * Real.pi * ∑ j, Complex.arg (z j t) / Real.pi) := by
      refine Circle.ext ?_
      have h7 : ∏ j, z j t =
          (‖∏ j, z j t‖ : ℂ) * (Circle.exp (∑ j, Complex.arg (z j t)) : ℂ) := by
        rw [Circle.coe_exp, norm_prod, Complex.ofReal_prod, Complex.ofReal_sum, Finset.sum_mul,
          Complex.exp_sum, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun j _ => (Complex.norm_mul_exp_arg_mul_I _).symm
      have h8 : (‖∏ j, z j t‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2
        (Finset.prod_ne_zero_iff.2 fun j _ => hz0 j t))
      have h9 : 2 * Real.pi * ∑ j, Complex.arg (z j t) / Real.pi =
          (∑ j, Complex.arg (z j t)) + ∑ j, Complex.arg (z j t) := by
        rw [← Finset.sum_div]
        field_simp
        ring
      rw [hw', h5, norm_mul, Complex.ofReal_mul, mul_pow, mul_pow, mul_div_mul_comm, ← h4,
        Circle.coe_one, mul_one, ← div_pow, h9, Circle.exp_add, Circle.coe_mul, ← sq]
      congr 1
      rw [div_eq_iff h8, mul_comm]
      exact h7
    exact h6 ▸ hw

/-- **The sum of the angles** between two planes is continuous in the planes. -/
theorem continuous_sum_angles {X : Type*} [TopologicalSpace X] {v₀ v₁ : X → Fin d → E}
    (hv₀ : Continuous v₀) (hv₁ : Continuous v₁) {f : X → Fin d → E} {α : X → Fin d → ℝ}
    (hf : ∀ x, LinearIndependent ℂ (f x)) (hα : ∀ x j, α x j ∈ Ioo (0 : ℝ) 1)
    (h₀ : ∀ x, Submodule.span ℝ (range (v₀ x)) = Submodule.span ℝ (range (f x)))
    (h₁ : ∀ x, Submodule.span ℝ (range (v₁ x)) =
      Submodule.span ℝ (range fun j => (Circle.exp (Real.pi * α x j) : ℂ) • f x j)) :
    Continuous fun x => ∑ j, α x j := by
  have hi : ∀ x, LinearIndependent ℂ (v₀ x) := fun x => by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank,
      ← Submodule.span_span_of_tower ℝ ℂ (range (v₀ x)), h₀, Submodule.span_span_of_tower,
      finrank_span_eq_card (hf x)]
  choose φ hφ0 hφ1 hφ using fun x => exists_continuous_angle (hi x) (hf x) (h₀ x).symm (hα x)
  simp only [← h₁] at hφ
  -- the planes on the way have continuous frames
  let u : I × X → Fin d → E := fun p j => turned (v₀ p.2) p.1 (v₁ p.2 j)
  have hu : Continuous u := continuous_pi fun j => by
    simp only [u, turned_apply]
    have h2 : ∀ i, Continuous fun p : I × X => v₀ p.2 i := fun i =>
      (continuous_apply i).comp (hv₀.comp continuous_snd)
    have h3 : Continuous fun p : I × X => v₁ p.2 j :=
      (continuous_apply j).comp (hv₁.comp continuous_snd)
    have h4 : ∀ i, Continuous fun p : I × X => (coordinate (v₀ p.2) i (v₁ p.2 j)).im := fun i =>
      Complex.continuous_im.comp (continuous_coordinate (e := fun p : I × X => v₀ p.2)
        (fun p => hi p.2) (hv₀.comp continuous_snd) i h3)
    fun_prop
  have hus : ∀ p, Submodule.span ℝ (range (u p)) =
      (Submodule.span ℝ (range (v₁ p.2))).map (turned (v₀ p.2) p.1) := fun p => by
    rw [Submodule.map_span, ← range_comp]
    rfl
  have hui : ∀ p, LinearIndependent ℝ (u p) := fun p => by
    obtain ⟨b, -⟩ := hφ p.2 p.1
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, hus, finrank_eq_card_basis b]
  obtain ⟨F, hF⟩ := exists_continuousMap_phase (X := I × X)
    (Λ := fun p => Submodule.span ℝ (range (u p))) (η := fun p => coordinateForm (v₀ p.2))
    fun p => by
      refine ⟨u, ?_, Filter.Eventually.of_forall fun q =>
        ⟨(phase_eq_of_basis (hφ q.2 q.1) (hui q) (hus q)).1, hui q, rfl⟩⟩
      simp only [coordinateForm_apply]
      exact (Continuous.matrix_det (continuous_matrix fun i j =>
        continuous_coordinate (e := fun p : I × X => v₀ p.2) (fun p => hi p.2)
          (hv₀.comp continuous_snd) j ((continuous_apply i).comp hu))).continuousAt
  have hFφ : ∀ x t, F (t, x) = Circle.exp (2 * Real.pi * φ x t) := fun x t =>
    phase_unique (hF (t, x)) ((hus (t, x)) ▸ hφ x t)
  obtain ⟨Θ, ⟨hΘ, hΘ0⟩, -⟩ := exists_lift_homotopy F 0 fun x => by
    rw [hFφ, hφ0]
    rfl
  have hΘ1 : ∀ x, Θ (1, x) = ∑ j, α x j := fun x => by
    have h2 := Circle.isCoveringMap_exp.eq_of_comp_eq (A := I)
      (g₁ := fun t => 2 * Real.pi * Θ (t, x)) (g₂ := fun t => 2 * Real.pi * φ x t) (by fun_prop)
      (by fun_prop) (funext fun t => (hΘ (t, x)).trans (hFφ x t)) 0
      (by simp only [hΘ0, hφ0]; rfl)
    rw [← hφ1]
    exact mul_left_cancel₀ Real.two_pi_pos.ne' (congrFun h2 1)
  simp only [← hΘ1]
  fun_prop

/-- A number is constant in a continuous family of pairs of graded planes, if it is the degree in
bases that need not be orthonormal. -/
theorem eq_of_angles {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {Λ₀ Λ₁ : X → Submodule ℝ E} {a₀ a₁ : X → ℝ} {k : X → ℤ}
    (h : ∀ x, ∃ (d : ℕ) (e : Fin d → E) (α : Fin d → ℝ), LinearIndependent ℂ e ∧
      (∀ j, α j ∈ Ioo (0 : ℝ) 1) ∧ Λ₀ x = Submodule.span ℝ (range e) ∧
      Λ₁ x = Submodule.span ℝ (range fun j => (Circle.exp (Real.pi * α j) : ℂ) • e j) ∧
      (k x : ℝ) = a₁ x - a₀ x + d - ∑ j, α j)
    (ha₀ : Continuous a₀) (ha₁ : Continuous a₁) {v₀ v₁ : X → Fin d → E} (hv₀ : Continuous v₀)
    (hv₁ : Continuous v₁) (hi₀ : ∀ x, LinearIndependent ℝ (v₀ x))
    (hs₀ : ∀ x, Submodule.span ℝ (range (v₀ x)) = Λ₀ x)
    (hs₁ : ∀ x, Submodule.span ℝ (range (v₁ x)) = Λ₁ x) (x x' : X) : k x = k x' := by
  have h' : ∀ x, ∃ (f : Fin d → E) (α : Fin d → ℝ), LinearIndependent ℂ f ∧
      (∀ j, α j ∈ Ioo (0 : ℝ) 1) ∧ Λ₀ x = Submodule.span ℝ (range f) ∧
      Λ₁ x = Submodule.span ℝ (range fun j => (Circle.exp (Real.pi * α j) : ℂ) • f j) ∧
      (k x : ℝ) = a₁ x - a₀ x + d - ∑ j, α j := fun x => by
    obtain ⟨d', f, α, hf, hα, h0, h1, hk⟩ := h x
    obtain rfl : d' = d := by
      have h2 := finrank_span_eq_card (hf.restrict_scalars' ℝ)
      have h3 := finrank_span_eq_card (hi₀ x)
      rw [hs₀, h0, h2] at h3
      simpa using h3
    exact ⟨f, α, hf, hα, h0, h1, hk⟩
  choose f α hf hα h0 h1 hk using h'
  have hkc : Continuous fun x => (k x : ℝ) := by
    simp only [hk]
    exact ((ha₁.sub ha₀).add continuous_const).sub (continuous_sum_angles hv₀ hv₁ hf hα
      (fun x => (hs₀ x).trans (h0 x)) fun x => (hs₁ x).trans (h1 x))
  exact PreconnectedSpace.constant inferInstance
    (Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff.2 hkc)

/-- **The degree is constant** in a continuous family of pairs of graded Lagrangian planes. -/
theorem maslovDegree_eq {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] {Y : X → Set E}
    {y : X → E} {Λ₀ Λ₁ : X → Submodule ℝ E} {a₀ a₁ : X → ℝ} {k : X → ℤ}
    (h : ∀ x, HasMaslovDegree (Y x) (y x) (Λ₀ x) (a₀ x) (Λ₁ x) (a₁ x) (k x))
    (ha₀ : Continuous a₀) (ha₁ : Continuous a₁) {v₀ v₁ : X → Fin d → E} (hv₀ : Continuous v₀)
    (hv₁ : Continuous v₁) (hi₀ : ∀ x, LinearIndependent ℝ (v₀ x))
    (hs₀ : ∀ x, Submodule.span ℝ (range (v₀ x)) = Λ₀ x)
    (hs₁ : ∀ x, Submodule.span ℝ (range (v₁ x)) = Λ₁ x) (x x' : X) : k x = k x' :=
  eq_of_angles (fun x => by
    obtain ⟨d, e, α, he, -, h⟩ := h x
    exact ⟨d, e, α, he.linearIndependent, h⟩) ha₀ ha₁ hv₀ hv₁ hi₀ hs₀ hs₁ x x'

end FurtherTheory.SymplecticKhovanov
