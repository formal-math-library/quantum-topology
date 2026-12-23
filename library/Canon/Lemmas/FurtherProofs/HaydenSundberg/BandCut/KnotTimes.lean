/-
The smooth fused knot in the time of its polygon.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.RunsAlong
import Canon.Lemmas.Knot.PolygonSegment
import Canon.Lemmas.FurtherProofs.HaydenSundberg.RingedKnot

/-!
# The fused knot edge by edge

The smooth fused knot runs through its polygon in such a way that each edge takes one unit of time.
More than two thousandths of a unit from the whole times it is on the edge, and near a whole time it
is near the vertex and advances in every direction in which both edges there do.

## Main definitions

* `FurtherProofs.HaydenSundberg.knotAt`: the knot in this time.

## Main results

* `FurtherProofs.HaydenSundberg.knotAt_edge`, `FurtherProofs.HaydenSundberg.deriv_knotAt_edge`:
  on the edges.
* `FurtherProofs.HaydenSundberg.inner_deriv_knotAt_pos`: near the vertices.
-/

noncomputable section

open Set Knot Knot.PolygonChain Diagram
open FarFloer.HaydenSundberg (cyclicPoint)
open scoped Manifold InnerProductSpace

namespace FurtherProofs.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The vertices of the fused knot, numbered by all whole numbers. -/
abbrev fusedPoint (k : ℤ) : E3 := cyclicPoint 1 fusedPolygon k

/-- The smooth fused knot in the time of its polygon: each edge takes one unit. -/
def knotAt (τ : ℝ) : E3 := ringedKnot 0 (polygonAngle 67 τ)

theorem periodic_fusedPoint : Function.Periodic fusedPoint ((67 : ℕ) + 1) := fun k => by
  simp only [fusedPoint, cyclicPoint]
  rw [show (fusedPolygon.length : ℤ) = ((67 : ℕ) : ℤ) + 1 from rfl, Int.add_emod_right]

theorem fusedVertex_eq : (fun k => point 1 (fusedVertex k)) =
    fun r : Fin (67 + 1) => fusedPoint ((r : ℕ) : ℤ) := by
  funext r
  have h : ((r : ℕ) : ℤ) % ((fusedPolygon.length : ℕ) : ℤ) = r :=
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.2 r.isLt)
  rw [fusedPoint, cyclicPoint, h, Int.toNat_natCast, List.getD_eq_getElem _ _ r.isLt]
  rfl

/-- The knot has one period in `68` units. -/
theorem periodic_knotAt : Function.Periodic knotAt 68 := fun τ => by
  have h := polygonAngle_add_int_mul 67 τ 1
  rw [knotAt, knotAt, show τ + 68 = τ + ((1 : ℤ) : ℝ) * (((67 : ℕ) : ℝ) + 1) by norm_num, h,
    Int.cast_one, one_mul, ringedKnot.periodic]

/-- Two times give the same point only if they differ by whole periods. -/
theorem exists_sub_eq_of_knotAt_eq {σ τ : ℝ} (h : knotAt σ = knotAt τ) :
    ∃ z : ℤ, σ - τ = z * 68 := by
  obtain ⟨-, z, hz⟩ := ringedKnot.injective h
  refine ⟨z, ?_⟩
  rw [polygonAngle_sub] at hz
  have hπ := Real.two_pi_pos.ne'
  norm_num at hz
  field_simp at hz
  linarith

/-- Every point of the knot has a time in a given period. -/
theorem exists_knotAt_eq {x : E3} (hx : x ∈ ringedKnot.carrier) (a : ℝ) :
    ∃ τ ∈ Ico a (a + 68), knotAt τ = x := by
  obtain ⟨i, θ, rfl⟩ := mem_iUnion.1 hx
  obtain ⟨τ, hτ, h⟩ := periodic_knotAt.exists_mem_Ico (by norm_num) (θ * (67 + 1) / (2 * Real.pi)) a
  refine ⟨τ, hτ, h.symm.trans ?_⟩
  have := polygonAngle_mul_div 67 θ
  push_cast at this
  rw [knotAt, this, Subsingleton.elim i 0]

theorem differentiable_knotAt : Differentiable ℝ knotAt := by
  have h : Differentiable ℝ (ringedKnot 0) := (ringedKnot.contDiff 0).differentiable (by simp)
  have h' : Differentiable ℝ (polygonAngle 67) := by
    unfold polygonAngle
    fun_prop
  exact h.comp h'

/-- The velocity in the parameter of the knot and in the time of the polygon. -/
theorem deriv_knotAt (τ : ℝ) : deriv knotAt τ =
    (2 * Real.pi / 68) • deriv (ringedKnot 0) (polygonAngle 67 τ) := by
  have h : HasDerivAt (polygonAngle 67) (2 * Real.pi / 68) τ := by
    rw [show polygonAngle 67 = fun t => 2 * Real.pi / 68 * t by
      funext t
      unfold polygonAngle
      push_cast
      ring]
    simpa using (hasDerivAt_id τ).const_mul (2 * Real.pi / 68)
  exact ((((ringedKnot.contDiff 0).differentiable (by simp)) _).hasDerivAt.scomp τ h).deriv

/-- **The knot is on the edges** away from the vertices. -/
theorem knotAt_edge (k : ℤ) {σ : ℝ} (hσ : σ ∈ Icc (1 / 1000 : ℝ) (999 / 1000)) :
    knotAt (k + σ) = AffineMap.lineMap (fusedPoint k) (fusedPoint (k + 1)) σ := by
  obtain ⟨φ, hφ, h⟩ := exists_mollify_ringedKnot
  have hfr : Int.fract ((k : ℝ) + σ) = σ := by
    rw [Int.fract_intCast_add, Int.fract_eq_self]
    exact ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  rw [knotAt, h, mollify_polygonLoop_eq φ _ (r := 1 / 1000) (by norm_num at hφ ⊢; exact hφ)
    (by rw [hfr]; exact ⟨hσ.1, by linarith [hσ.2]⟩), polygonLoop_polygonAngle, fusedVertex_eq,
    polygonRun_of_periodic_of_mem periodic_fusedPoint k
      ⟨by linarith [hσ.1], by linarith [hσ.2]⟩, add_sub_cancel_left]

/-- The velocity on the edges. -/
theorem deriv_knotAt_edge (k : ℤ) {σ : ℝ} (hσ : σ ∈ Ioo (1 / 1000 : ℝ) (999 / 1000)) :
    deriv knotAt (k + σ) = fusedPoint (k + 1) - fusedPoint k := by
  have h : knotAt =ᶠ[nhds (k + σ)]
      fun τ => AffineMap.lineMap (fusedPoint k) (fusedPoint (k + 1)) (τ - k) := by
    filter_upwards [Ioo_mem_nhds (show (k : ℝ) + 1 / 1000 < k + σ by linarith [hσ.1])
      (show (k : ℝ) + σ < k + 999 / 1000 by linarith [hσ.2])] with τ hτ
    have := knotAt_edge k (σ := τ - k) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    rwa [add_sub_cancel] at this
  rw [h.deriv_eq]
  have h' : HasDerivAt (fun τ : ℝ => τ - k) 1 (k + σ) := (hasDerivAt_id _).sub_const _
  have := (AffineMap.hasDerivAt_lineMap (a := fusedPoint k) (b := fusedPoint (k + 1))
    (x := (k : ℝ) + σ - k)).scomp ((k : ℝ) + σ) h'
  rw [one_smul] at this
  exact this.deriv

/-- **Near a vertex the knot advances as both edges do.** -/
theorem inner_deriv_knotAt_pos (k : ℤ) {τ : ℝ} (hτ : |τ - k| ≤ 1 / 2) {w : E3}
    (h₁ : 0 < ⟪fusedPoint k - fusedPoint (k - 1), w⟫_ℝ)
    (h₂ : 0 < ⟪fusedPoint (k + 1) - fusedPoint k, w⟫_ℝ) : 0 < ⟪deriv knotAt τ, w⟫_ℝ := by
  obtain ⟨φ, hφ, h⟩ := exists_mollify_ringedKnot
  obtain ⟨μ, hμ, hmono⟩ := exists_monoRate_polygonLoop_pair periodic_fusedPoint (k - 1) (w := w)
    (by rwa [sub_add_cancel]) (by
      rwa [show k - 1 + 2 = k + 1 by ring, show k - 1 + 1 = k by ring])
  rw [← fusedVertex_eq] at hmono
  have hπ := Real.two_pi_pos
  have hφ' : φ.rOut < 2 * Real.pi / 68 / 2 := by
    rw [div_le_iff₀ hπ] at hφ
    linarith
  have hd := dirNear_mollify φ (continuous_polygonLoop fun k => point 1 (fusedVertex k)) hφ'
    (polygonAngle 67 τ) w μ hμ (hmono.mono ?_ ?_)
  · rw [deriv_knotAt, funext h, real_inner_smul_left]
    exact mul_pos (by positivity) hd
  all_goals
    obtain ⟨h1, h2⟩ := abs_le.1 hτ
    unfold polygonAngle
    push_cast
  · have : 2 * Real.pi * ((k : ℝ) - 1) ≤ 2 * Real.pi * (τ - 1 / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hπ.le
    linarith
  · have : 2 * Real.pi * (τ + 1 / 2) ≤ 2 * Real.pi * ((k : ℝ) - 1 + 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hπ.le
    linarith

theorem norm_fusedPoint_sub_le (i : Fin (67 + 1)) :
    ‖point 1 (fusedVertex (i + 1)) - point 1 (fusedVertex i)‖ ≤ 112 := by
  have h : ∀ i, ((fusedVertex (i + 1)).1 - (fusedVertex i).1) ^ 2 +
      ((fusedVertex (i + 1)).2.1 - (fusedVertex i).2.1) ^ 2 +
        ((fusedVertex (i + 1)).2.2 - (fusedVertex i).2.2) ^ 2 ≤ 112 ^ 2 := by
    decide +kernel
  have h' := h i
  rify at h'
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by norm_num), Fin.sum_univ_three]
  simpa only [PiLp.sub_apply, Real.norm_eq_abs, point_zero, point_one, point_two, one_mul,
    sq_abs] using h'

/-- Over an edge and a little beyond its ends the knot is near the edge. -/
theorem exists_norm_knotAt_sub_le (k : ℤ) {σ : ℝ} (hσ : σ ∈ Icc (-(1 / 500) : ℝ) (1 + 1 / 500)) :
    ∃ σ' ∈ Icc (0 : ℝ) 1, |σ - σ'| ≤ 1 / 500 ∧
      ‖knotAt (k + σ) - AffineMap.lineMap (fusedPoint k) (fusedPoint (k + 1)) σ'‖ ≤ 3 / 8 := by
  obtain ⟨φ, hφ, h⟩ := exists_mollify_ringedKnot
  obtain ⟨σ', hσ', hs⟩ : ∃ σ' ∈ Icc (0 : ℝ) 1, |σ - σ'| ≤ 1 / 500 := by
    refine ⟨max 0 (min σ 1), ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩, ?_⟩
    rw [abs_le]
    rcases le_total σ 0 with h0 | h0
    · rw [max_eq_left ((min_le_left _ _).trans h0)]
      constructor <;> linarith [hσ.1]
    · rcases le_total σ 1 with h1 | h1
      · rw [min_eq_left h1, max_eq_right h0]
        norm_num
      · rw [min_eq_right h1, max_eq_right zero_le_one]
        constructor <;> linarith [hσ.2]
  refine ⟨σ', hσ', hs, ?_⟩
  have h1 := norm_mollify_polygonLoop_sub_le φ (fun k => point 1 (fusedVertex k)) (Λ := 112)
    (r := 1 / 1000) norm_fusedPoint_sub_le (by norm_num) (by norm_num)
    (by norm_num at hφ ⊢; exact hφ) (polygonAngle 67 (k + σ))
  have h2 := norm_polygonRun_sub_le_abs (fun k => point 1 (fusedVertex k)) norm_fusedPoint_sub_le
    (s := k + σ') (t := k + σ) (by rw [add_sub_add_left_eq_sub]; linarith)
  rw [← h, polygonLoop_polygonAngle] at h1
  have h3 : polygonRun (fun k => point 1 (fusedVertex k)) (k + σ') =
      AffineMap.lineMap (fusedPoint k) (fusedPoint (k + 1)) σ' := by
    rw [fusedVertex_eq, polygonRun_of_periodic_of_mem periodic_fusedPoint k
      ⟨by linarith [hσ'.1], by linarith [hσ'.2]⟩, add_sub_cancel_left]
  rw [h3, add_sub_add_left_eq_sub] at h2
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h1 h2).trans (by linarith))

end FurtherProofs.HaydenSundberg

end
