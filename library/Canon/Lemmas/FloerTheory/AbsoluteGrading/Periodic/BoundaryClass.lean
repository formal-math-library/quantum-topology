/-
The boundary of a disc of tuples has class zero.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Index.Tether
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.CycleClass
import Canon.Lemmas.FloerAnalysis.CLS.Basic
import Canon.Lemmas.FloerAnalysis.CLS.DiskModification

/-!
# The class of a boundary

The product of the values of a map to the circle over the points of a tuple is a map of the
symmetric product.  Along a disc of tuples it has a logarithm, so the arcs run by lifts of the
boundary have total turns zero: their class vanishes.  For a triangle between tethered systems the
differences of the positions at the first two vertices add up to that at the third in the classes,
and for a disk they are equal.

## Main results

* `FloerTheory.AbsoluteGrading.sum_turns_boundary`: the turns along one edge.
* `FloerTheory.AbsoluteGrading.chainClass_positions_eq_zero`: the positions of a triangle.
* `FloerTheory.AbsoluteGrading.chainClass_positions_disk_eq_zero`: the positions of a disk.
-/

noncomputable section

open Set Metric Bruschlinsky FloerAnalysis FloerAnalysis.Increment HeegaardFloer
  SymmetricProductSpace
open scoped Manifold ContDiff Topology Real

namespace FloerTheory.AbsoluteGrading

variable {S : Type} [TopologicalSpace S] {d : ℕ}

/-- The turns over a chain, weighted by its coefficients. -/
def turnsSum (u : C(S, Circle)) : Chain S →ₗ[ℚ] ℂ :=
  Finsupp.linearCombination ℚ fun γ => turns u γ

/-- Over a cycle it is the value of its class. -/
theorem turnsSum_eq_chainClass {P : Chain S} (hP : IsCycle P) (u : C(S, Circle)) :
    turnsSum u P = (chainClass P (cls u) : ℂ) * (2 * π * Complex.I) := by
  rw [chainClass_mul_eq hP, turnsSum, Finsupp.linearCombination_apply, Finsupp.sum]
  exact Finset.sum_congr rfl fun γ _ => by rw [Rat.smul_def]

/-- A cycle without turns has class zero. -/
theorem chainClass_eq_zero {P : Chain S} (hP : IsCycle P) (h : ∀ u, turnsSum u P = 0) :
    chainClass P = 0 := LinearMap.ext fun x => by
  obtain ⟨u, rfl⟩ := cls_surjective x
  exact Rat.cast_injective (α := ℂ) (mul_right_cancel₀ Complex.two_pi_I_ne_zero
    ((turnsSum_eq_chainClass hP u).symm.trans (by rw [h, LinearMap.zero_apply, Rat.cast_zero,
      zero_mul])))

/-- The turns along arcs of one curve add. -/
theorem turns_arc_add (u : C(S, Circle)) {e : Circle → S} (he : Continuous e) (p q r : ℝ) :
    turns u (arc e p q) + turns u (arc e q r) = turns u (arc e p r) := by
  obtain ⟨F, hF⟩ := Circle.exists_lift (u.comp ⟨e, he⟩)
  have h : ∀ a b : ℝ, turns u (arc e a b) = (F b - F a : ℝ) * Complex.I := fun a b => by
    rw [turns_eq_of_lift (u := u) (γ := arc e a b) (F := fun t => F (a + t * (b - a)))
      (F.continuous.comp (by fun_prop : Continuous fun t : ℝ => a + t * (b - a))).continuousOn
      fun t _ => (hF _).symm]
    simp
  rw [h, h, h]
  push_cast
  ring

/-- The turns of the arcs of a family. -/
theorem turnsSum_arcs (u : C(S, Circle)) (g : Fin d → Circle → S) (p q : Fin d → ℝ) :
    turnsSum u (arcs g p q) = ∑ k, turns u (arc (g k) (p k) (q k)) := by
  simp [turnsSum, arcs, map_sum]

/-- The positions of two tuples differ by the turns of the arcs between them. -/
theorem turnsSum_position_sub (u : C(S, Circle)) {g : Fin d → Circle → S}
    (hg : ∀ k, Continuous (g k)) (τ : Tether S d) (θ θ' : Fin d → ℝ) :
    turnsSum u (position τ g θ') - turnsSum u (position τ g θ) = turnsSum u (arcs g θ θ') := by
  simp only [position, map_add, turnsSum_arcs, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by
    rw [← turns_arc_add u (hg k) (τ.base k) (θ k) (θ' k), add_sub_cancel_left]

/-- A logarithm of the products of a map over the tuples of a disc. -/
theorem exists_log_disc (u : C(S, Circle)) (w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)) :
    ∃ L : ℂ → ℂ, ContinuousOn L (closedBall 0 1) ∧ ∀ z ∈ closedBall (0 : ℂ) 1,
      Complex.exp (L z) = IND.pointsProd (fun p => (u p : ℂ)) (diskExtension w z) := by
  have hP : ContinuousOn (IND.pointsProd (d := d) fun p => (u p : ℂ)) univ := by
    refine (IND.continuousOn_pointsProd isOpen_univ
      (continuous_subtype_val.comp u.continuous).continuousOn).mono fun A _ => ?_
    exact fun _ _ => mem_univ _
  refine Complex.exists_continuousOn_log_of_starConvex
    ((convex_closedBall (0 : ℂ) 1).starConvex (mem_closedBall_self zero_le_one))
    (mem_closedBall_self zero_le_one) (hP.comp (CLS.continuousOn_extension w) fun _ _ => mem_univ _)
    fun z _ => ?_
  obtain ⟨p, hp⟩ := mk_surjective (diskExtension w z)
  rw [← hp, IND.pointsProd_mk]
  exact Finset.prod_ne_zero_iff.2 fun k _ => Circle.coe_ne_zero _

/-- **The turns along one edge** are the change of the logarithm of the product. -/
theorem sum_turns_boundary (u : C(S, Circle)) {g : Fin d → Circle → S} (hg : ∀ k, Continuous (g k))
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    {v : Fin d → ℝ → ℝ} (hv : IsBoundaryLift g w t₀ t₁ v) {L : ℂ → ℂ}
    (hL : ContinuousOn L (closedBall 0 1)) (he : ∀ z ∈ closedBall (0 : ℂ) 1,
      Complex.exp (L z) = IND.pointsProd (fun p => (u p : ℂ)) (diskExtension w z)) :
    turnsSum u (arcs g (fun k => v k t₀) fun k => v k t₁) =
      L (Complex.exp (t₁ * Complex.I)) - L (Complex.exp (t₀ * Complex.I)) := by
  choose F hF using fun k => Circle.exists_lift (u.comp ⟨g k, hg k⟩)
  have harc : ∀ k, turns u (arc (g k) (v k t₀) (v k t₁)) =
      (F k (v k t₁) - F k (v k t₀) : ℝ) * Complex.I := fun k => by
    rw [turns_eq_of_lift (u := u) (γ := arc (g k) (v k t₀) (v k t₁))
      (F := fun t => F k (v k t₀ + t * (v k t₁ - v k t₀)))
      ((F k).continuous.comp (by fun_prop :
        Continuous fun t : ℝ => v k t₀ + t * (v k t₁ - v k t₀))).continuousOn
      fun t _ => (hF k _).symm]
    simp
  set G : ℝ → ℂ := fun t => IND.pointsProd (fun p => (u p : ℂ))
    (diskExtension w (Complex.exp (t * Complex.I)))
  have hI : uIcc t₀ t₁ = Icc t₀ t₁ := uIcc_of_le ht
  have hS : ∀ t : ℝ, Complex.exp (t * Complex.I) ∈ closedBall (0 : ℂ) 1 := fun t => by
    simp [Complex.norm_exp_ofReal_mul_I]
  have e1 : increment G t₀ t₁ = ∑ k, (F k (v k t₁) - F k (v k t₀) : ℝ) * Complex.I := by
    rw [increment_eq (L := fun t => ∑ k, (F k (v k t) : ℝ) * Complex.I) ?_ fun t ht' => ?_,
      ← Finset.sum_sub_distrib]
    · exact Finset.sum_congr rfl fun k _ => by push_cast; ring
    · rw [hI]
      exact continuousOn_finsetSum _ fun k _ => (Complex.continuous_ofReal.comp_continuousOn
        ((F k).continuous.comp_continuousOn (hv.1 k))).mul continuousOn_const
    · rw [hI] at ht'
      simp only [G, ← hv.2 t ht', IND.pointsProd_mk, Complex.exp_sum]
      exact Finset.prod_congr rfl fun k _ => by
        rw [← Circle.coe_exp, hF]
        rfl
  have e2 : increment G t₀ t₁ =
      L (Complex.exp (t₁ * Complex.I)) - L (Complex.exp (t₀ * Complex.I)) :=
    increment_eq (L := fun t : ℝ => L (Complex.exp (t * Complex.I)))
      (hL.comp_continuous (by fun_prop) hS).continuousOn fun t _ => he _ (hS t)
  rw [turnsSum_arcs, ← e2, e1]
  exact Finset.sum_congr rfl fun k _ => harc k

/-- **The positions of a triangle.** -/
theorem chainClass_positions_eq_zero {a b c : Fin d → Circle → S} (ha : ∀ k, Continuous (a k))
    (hb : ∀ k, Continuous (b k)) (hc : ∀ k, Continuous (c k))
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} {va vc vb : Fin d → ℝ → ℝ}
    (hva : IsBoundaryLift a w (-(π / 2)) (π / 2) va) (hvc : IsBoundaryLift c w (π / 2) π vc)
    (hvb : IsBoundaryLift b w π (3 * π / 2) vb) {τa τb τc : Tether S d}
    {ax av cv cy bY bx : Fin d → ℝ} (hax : ax = fun k => va k (-(π / 2)))
    (hav : av = fun k => va k (π / 2)) (hcv : cv = fun k => vc k (π / 2))
    (hcy : cy = fun k => vc k π) (hbY : bY = fun k => vb k π)
    (hbx : bx = fun k => vb k (3 * π / 2))
    (hcyc : IsCycle ((position τa a ax - position τb b bx) + (position τb b bY - position τc c cy) -
      (position τa a av - position τc c cv))) :
    chainClass ((position τa a ax - position τb b bx) + (position τb b bY - position τc c cy) -
      (position τa a av - position τc c cv)) = 0 := by
  refine chainClass_eq_zero hcyc fun u => ?_
  obtain ⟨L, hL, he⟩ := exists_log_disc u w
  have hπ := Real.pi_pos
  have ea := sum_turns_boundary u ha (neg_le_self (div_nonneg hπ.le zero_le_two)) hva hL he
  have ec := sum_turns_boundary u hc (half_le_self hπ.le) hvc hL he
  have eb := sum_turns_boundary u hb (by linarith) hvb hL he
  rw [← hax, ← hav] at ea
  rw [← hcv, ← hcy] at ec
  rw [← hbY, ← hbx] at eb
  have ex : Complex.exp ((3 * π / 2 : ℝ) * Complex.I) =
      Complex.exp ((-(π / 2) : ℝ) * Complex.I) := by
    rw [show ((3 * π / 2 : ℝ) : ℂ) * Complex.I =
      ((-(π / 2) : ℝ) : ℂ) * Complex.I + 2 * π * Complex.I by push_cast; ring,
      Complex.exp_periodic]
  rw [ex] at eb
  simp only [map_add, map_sub]
  have h₁ := turnsSum_position_sub u ha τa ax av
  have h₂ := turnsSum_position_sub u hc τc cv cy
  have h₃ := turnsSum_position_sub u hb τb bY bx
  linear_combination -ea - ec - eb - h₁ - h₂ - h₃

/-- **The positions of a disk**, read as a triangle with a constant edge. -/
theorem chainClass_positions_disk_eq_zero {a b : Fin d → Circle → S} (ha : ∀ k, Continuous (a k))
    (hb : ∀ k, Continuous (b k)) {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    {va vc vb : Fin d → ℝ → ℝ} (hva : IsBoundaryLift a w (-(π / 2)) (π / 2) va)
    (hvc : IsBoundaryLift b w (π / 2) π vc) (hvb : IsBoundaryLift b w π (3 * π / 2) vb)
    {τa τb : Tether S d} {ax av bY bx : Fin d → ℝ} (hax : ax = fun k => va k (-(π / 2)))
    (hav : av = fun k => va k (π / 2)) (hv : bY = fun k => vc k (π / 2))
    (hv' : bY = fun k => vc k π) (hbY : bY = fun k => vb k π)
    (hbx : bx = fun k => vb k (3 * π / 2))
    (hcyc : IsCycle ((position τa a ax - position τb b bx) - (position τa a av - position τb b bY))) :
    chainClass ((position τa a ax - position τb b bx) -
      (position τa a av - position τb b bY)) = 0 := by
  have e : (position τa a ax - position τb b bx) + (position τb b bY - position τb b bY) -
      (position τa a av - position τb b bY) =
      (position τa a ax - position τb b bx) - (position τa a av - position τb b bY) := by abel
  have h := chainClass_positions_eq_zero ha hb hb hva hvc hvb (τa := τa) (τb := τb) (τc := τb)
    hax hav hv hv' hbY hbx (by rwa [e])
  rwa [e] at h

end FloerTheory.AbsoluteGrading
