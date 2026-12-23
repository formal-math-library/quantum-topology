/-
The turns of a field against a quartic section along the arcs of two systems of circles.
-/
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.TriangleFieldWinding

/-!
# The turns of a field

Along a family of circles the ratio of the fourth power of a field to a quartic section has a
logarithm, fixed at base angles by the logarithm of the same ratio for the velocity and four times
that of the quotient of field and velocity, which is continuous while the field points to one side.
At a tuple on two families the two logarithms differ by whole turns.  Four times the winding of the
field along a Whitney triangle is the signed winding about the zeros plus these turns at the first
two vertices, less those at the third.

## Main definitions

* `FloerTheory.AbsoluteGrading.fieldLog`: the logarithm along one family.
* `FloerTheory.AbsoluteGrading.fieldTurns`: the turns between two families.

## Main results

* `FloerTheory.AbsoluteGrading.fieldTurns_mul`: they are the difference of the logarithms.
* `FloerTheory.AbsoluteGrading.fieldLog_add_turns`: whole turns of the angles.
* `FloerTheory.AbsoluteGrading.four_mul_winding_eq_turns`: the winding along a triangle.
-/

noncomputable section

open Set Metric FloerAnalysis FloerAnalysis.IND FloerAnalysis.TransverseField
  FloerAnalysis.Increment HeegaardFloer HeegaardFloer.ModelDisk HeegaardFloer.CurveFamily
  SymmetricProductSpace
open scoped Manifold ContDiff Topology Real

namespace FloerTheory.AbsoluteGrading

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}

/-- The ratio of the fourth power of the field to the section along a closed curve. -/
def fieldRatio (V σ : S → ℂ) (e : Circle → S) (t : ℝ) : ℂ :=
  V (e (Circle.exp t)) ^ 4 / σ (e (Circle.exp t))

/-- A logarithm of the product of the ratios at the angles `θ`: its increments from the base
angles, started from the logarithms of the ratio for the velocity and of the quotient of field and
velocity. -/
def fieldLog (V σ : S → ℂ) (g : Fin d → Circle → S) (base θ : Fin d → ℝ) : ℂ :=
  ∑ k, (increment (fieldRatio V σ (g k)) (base k) (θ k) +
    (Complex.log (velocity (g k) (Circle.exp (base k)) ^ 4 / σ (g k (Circle.exp (base k)))) +
      4 * Complex.log (V (g k (Circle.exp (base k))) / velocity (g k) (Circle.exp (base k)))))

/-- The whole turns by which the logarithm of the second family exceeds that of the first. -/
def fieldTurns (V σ : S → ℂ) (g g' : Fin d → Circle → S) (base base' θ θ' : Fin d → ℝ) : ℤ :=
  round ((fieldLog V σ g' base' θ' - fieldLog V σ g base θ) / (2 * π * Complex.I)).re

variable [RiemannSurface S] {V σ : S → ℂ} {g g' : Fin d → Circle → S} {base base' θ θ' : Fin d → ℝ}

/-- The ratio along a circle without zeros is continuous. -/
theorem continuous_fieldRatio (hV : IsContinuousField V)
    (hσ : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ContinuousOn (quarticComponent σ φ) φ.source)
    {e : Circle → S} (he : Continuous e) (hσ0 : ∀ t, σ (e t) ≠ 0) :
    Continuous (fieldRatio V σ e) :=
  (continuousOn_fieldRatio (C := range e) hV hσ fun _ ⟨t, ht⟩ => ht ▸ hσ0 t).comp_continuous
    (he.comp Circle.exp.continuous) fun _ => mem_range_self _

/-- The logarithm is one of the product of the ratios. -/
theorem exp_fieldLog (hg : IsCurveFamily g) (hV : IsContinuousField V)
    (hσ : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ContinuousOn (quarticComponent σ φ) φ.source)
    (hV0 : ∀ k t, V (g k t) ≠ 0) (hσ0 : ∀ k t, σ (g k t) ≠ 0) :
    Complex.exp (fieldLog V σ g base θ) =
      ∏ k, V (g k (Circle.exp (θ k))) ^ 4 / σ (g k (Circle.exp (θ k))) := by
  rw [fieldLog, Complex.exp_sum]
  refine Finset.prod_congr rfl fun k _ => ?_
  have hn : ∀ t, fieldRatio V σ (g k) t ≠ 0 := fun t =>
    div_ne_zero (pow_ne_zero _ (hV0 _ _)) (hσ0 _ _)
  have hv := hg.velocity_ne_zero k (Circle.exp (base k))
  rw [Complex.exp_add, exp_increment (continuous_fieldRatio hV hσ (hg.continuous k) (hσ0 k)
      ).continuousOn fun t _ => hn t, Complex.exp_add, show (4 : ℂ) = ((4 : ℕ) : ℂ) by norm_num, Complex.exp_nat_mul,
    Complex.exp_log (div_ne_zero (pow_ne_zero _ hv) (hσ0 _ _)),
    Complex.exp_log (div_ne_zero (hV0 _ _) hv)]
  have h1 := hσ0 k (Circle.exp (base k))
  have h2 := hσ0 k (Circle.exp (θ k))
  have h3 := hV0 k (Circle.exp (base k))
  simp only [fieldRatio]
  field_simp

/-- **The turns are the difference of the logarithms** at two sets of angles of one tuple. -/
theorem fieldTurns_mul (hg : IsCurveFamily g) (hg' : IsCurveFamily g') (hV : IsContinuousField V)
    (hσ : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ContinuousOn (quarticComponent σ φ) φ.source)
    (hV0 : ∀ k t, V (g k t) ≠ 0) (hσ0 : ∀ k t, σ (g k t) ≠ 0)
    (hV0' : ∀ k t, V (g' k t) ≠ 0) (hσ0' : ∀ k t, σ (g' k t) ≠ 0)
    (hm : mk (fun k => g k (Circle.exp (θ k))) = mk fun k => g' k (Circle.exp (θ' k))) :
    (fieldTurns V σ g g' base base' θ θ' : ℂ) * (2 * π * Complex.I) =
      fieldLog V σ g' base' θ' - fieldLog V σ g base θ := by
  obtain ⟨σ', hσ'⟩ := (mk_eq_mk_iff _ _).1 hm
  have hprod : ∏ k, V (g' k (Circle.exp (θ' k))) ^ 4 / σ (g' k (Circle.exp (θ' k))) =
      ∏ k, V (g k (Circle.exp (θ k))) ^ 4 / σ (g k (Circle.exp (θ k))) := by
    simp only [fun k => congrFun hσ' k, Function.comp_apply]
    exact Equiv.prod_comp σ' fun k => V (g k (Circle.exp (θ k))) ^ 4 / σ (g k (Circle.exp (θ k)))
  obtain ⟨m, hm'⟩ := Complex.exp_eq_one_iff.1
    (show Complex.exp (fieldLog V σ g' base' θ' - fieldLog V σ g base θ) = 1 by
      rw [Complex.exp_sub, exp_fieldLog hg' hV hσ hV0' hσ0', hprod, exp_fieldLog hg hV hσ hV0 hσ0,
        div_self (Finset.prod_ne_zero_iff.2 fun k _ =>
          div_ne_zero (pow_ne_zero _ (hV0 _ _)) (hσ0 _ _))])
  rw [fieldTurns, hm', mul_div_cancel_right₀ _ Complex.two_pi_I_ne_zero, Complex.intCast_re,
    round_intCast]

/-- Two values of one logarithm differ by the increments between the angles. -/
theorem fieldLog_sub (hg : IsCurveFamily g) (hV : IsContinuousField V)
    (hσ : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ContinuousOn (quarticComponent σ φ) φ.source)
    (hV0 : ∀ k t, V (g k t) ≠ 0) (hσ0 : ∀ k t, σ (g k t) ≠ 0) :
    fieldLog V σ g base θ' - fieldLog V σ g base θ =
      ∑ k, increment (fieldRatio V σ (g k)) (θ k) (θ' k) := by
  rw [fieldLog, fieldLog, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  set M := |base k| + |θ k| + |θ' k|
  have h := increment_add (p := -M) (q := M) (a := base k) (b := θ k) (c := θ' k)
    (continuous_fieldRatio hV hσ (hg.continuous k) (hσ0 k)).continuousOn
    (fun t _ => div_ne_zero (pow_ne_zero _ (hV0 k _)) (hσ0 k _))
    (abs_le.1 (by linarith [abs_nonneg (θ k), abs_nonneg (θ' k)]))
    (abs_le.1 (by linarith [abs_nonneg (base k), abs_nonneg (θ' k)]))
    (abs_le.1 (by linarith [abs_nonneg (base k), abs_nonneg (θ k)]))
  linear_combination -h

/-- **Whole turns of the angles** add multiples of the increments round the circles. -/
theorem fieldLog_add_turns (hg : IsCurveFamily g) (hV : IsContinuousField V)
    (hσ : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ContinuousOn (quarticComponent σ φ) φ.source)
    (hV0 : ∀ k t, V (g k t) ≠ 0) (hσ0 : ∀ k t, σ (g k t) ≠ 0) (m : Fin d → ℤ) :
    fieldLog V σ g base (fun k => θ k + m k * (2 * π)) = fieldLog V σ g base θ +
      ∑ k, (m k : ℂ) * increment (fieldRatio V σ (g k)) (base k) (base k + 2 * π) := by
  rw [fieldLog, fieldLog, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [increment_add_turns (continuous_fieldRatio hV hσ (hg.continuous k) (hσ0 k))
    (fun t => div_ne_zero (pow_ne_zero _ (hV0 k _)) (hσ0 k _))
    (fun t => by simp only [fieldRatio, Circle.exp_add, Circle.exp_two_pi, mul_one])]
  ring

variable [Nonempty S] {a b c : Fin d → Circle → S} {x y v : SymmetricProductSpace S d}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}

/-- **Four times the winding of the field along a triangle** is the signed winding about the zeros
plus the turns at the first two vertices, less those at the third. -/
theorem four_mul_winding_eq_turns (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) (hV : IsContinuousField V) (hVa : ∀ k t, V (a k t) ≠ 0)
    (hVb : ∀ k t, V (b k t) ≠ 0) (hVc : ∀ k t, V (c k t) ≠ 0)
    (hσ : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ContinuousOn (quarticComponent σ φ) φ.source)
    {Z : Finset S} {sgn : S → ℤ} (hzero : ∀ p, σ p = 0 ↔ p ∈ Z)
    (hsgn : ∀ q ∈ Z, (sgn q = 1 ∨ sgn q = -1) ∧ ∃ L : ℂ →L[ℝ] ℂ,
      HasFDerivAt (fun z => quarticComponent σ (chartAt ℂ q) ((chartAt ℂ q).symm z)) L
        (chartAt ℂ q q) ∧ 0 < sgn q * L.det)
    (hCZ : ∀ q ∈ Z, q ∉ (⋃ k, range (a k)) ∪ ((⋃ k, range (b k)) ∪ ⋃ k, range (c k)))
    (hu : IsWhitneyTriangle (torus fun k => range (a k)) (torus fun k => range (b k))
      (torus fun k => range (c k)) x y v u) {va vc vb : Fin d → ℝ → ℝ}
    (hva : IsBoundaryLift a u (-(π / 2)) (π / 2) va) (hvc : IsBoundaryLift c u (π / 2) π vc)
    (hvb : IsBoundaryLift b u π (3 * π / 2) vb) {n : S → ℤ}
    (hn : ∀ q ∈ Z, HasWindingAt q u (n q)) {FH : ℂ → ℂ} {sH : Chart S → ℂ → ℂ}
    (hH : ∀ φ, ∀ e ∈ closedBall (0 : ℂ) 1, e ∈ pointsIn (diskExtension u) φ →
      ContinuousWithinAt (sH φ) (closedBall 0 1) e ∧ sH φ e ≠ 0)
    (hHg : ∀ φ ψ, ∀ e ∈ closedBall (0 : ℂ) 1, e ∈ pointsIn (diskExtension u) φ →
      e ∈ pointsIn (diskExtension u) ψ → sH φ e = sH ψ e *
        pointsProd (fun p => chartSlope φ.1 ψ.1 p p) (diskExtension u e))
    (hFH : ∀ φ, ∀ e ∈ closedBall (0 : ℂ) 1, e ∈ pointsIn (diskExtension u) φ →
      FH e = sH φ e * fieldProd V φ.1 (diskExtension u e))
    {nH : ℤ} (hnH : HasWinding FH nH) (βa βb βc : Fin d → ℝ) :
    4 * nH = ∑ q ∈ Z, sgn q * n q +
      fieldTurns V σ a b βa βb (fun k => va k (-(π / 2))) (fun k => vb k (3 * π / 2)) +
      fieldTurns V σ b c βb βc (fun k => vb k π) (fun k => vc k π) -
      fieldTurns V σ a c βa βc (fun k => va k (π / 2)) (fun k => vc k (π / 2)) := by
  have hπ := Real.pi_pos
  obtain ⟨hfx, hfy, hfv⟩ := diskExtension_vertices hu
  have hσ0 : ∀ {e : Fin d → Circle → S}, (∀ k, range (e k) ⊆
      (⋃ k, range (a k)) ∪ ((⋃ k, range (b k)) ∪ ⋃ k, range (c k))) → ∀ k t, σ (e k t) ≠ 0 :=
    fun {e} hsub k t h => hCZ _ ((hzero _).1 h) (hsub k (mem_range_self t))
  have sa := hσ0 (e := a) fun k =>
    (subset_iUnion (fun k => range (a k)) k).trans subset_union_left
  have sb := hσ0 (e := b) fun k =>
    (subset_iUnion (fun k => range (b k)) k).trans (subset_union_left.trans subset_union_right)
  have sc := hσ0 (e := c) fun k =>
    (subset_iUnion (fun k => range (c k)) k).trans (subset_union_right.trans subset_union_right)
  have h := four_mul_winding_field_triangle ha hb hc hV hVa hVb hVc hσ hzero hsgn hCZ hu hva hvc
    hvb hn hH hHg hFH hnH
  have ex := fieldTurns_mul (base := βa) (base' := βb) (θ := fun k => va k (-(π / 2)))
    (θ' := fun k => vb k (3 * π / 2)) ha hb hV hσ hVa sa hVb sb (by
      rw [hva.2 _ (left_mem_Icc.2 (by linarith)), hvb.2 _ (right_mem_Icc.2 (by linarith)),
        exp_neg_pi_div_two_mul_I, exp_three_pi_div_two_mul_I])
  have ey := fieldTurns_mul (base := βb) (base' := βc) (θ := fun k => vb k π)
    (θ' := fun k => vc k π) hb hc hV hσ hVb sb hVc sc (by
      rw [hvb.2 _ (left_mem_Icc.2 (by linarith)), hvc.2 _ (right_mem_Icc.2 (by linarith))])
  have ev := fieldTurns_mul (base := βa) (base' := βc) (θ := fun k => va k (π / 2))
    (θ' := fun k => vc k (π / 2)) ha hc hV hσ hVa sa hVc sc (by
      rw [hva.2 _ (right_mem_Icc.2 (by linarith)), hvc.2 _ (left_mem_Icc.2 (by linarith))])
  have ea := fieldLog_sub (base := βa) (θ := fun k => va k (-(π / 2)))
    (θ' := fun k => va k (π / 2)) ha hV hσ hVa sa
  have ec := fieldLog_sub (base := βc) (θ := fun k => vc k (π / 2))
    (θ' := fun k => vc k π) hc hV hσ hVc sc
  have eb := fieldLog_sub (base := βb) (θ := fun k => vb k π)
    (θ' := fun k => vb k (3 * π / 2)) hb hV hσ hVb sb
  have hr : ∀ e : Circle → S,
      fieldRatio V σ e = fun t => V (e (Circle.exp t)) ^ 4 / σ (e (Circle.exp t)) := fun _ => rfl
  simp only [hr] at ea eb ec
  refine Int.cast_injective (α := ℂ) (mul_right_cancel₀ Complex.two_pi_I_ne_zero ?_)
  push_cast at h ⊢
  linear_combination h - ea - eb - ec - ex - ey + ev

end FloerTheory.AbsoluteGrading
