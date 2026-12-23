/-
The twisted bundle of quaternion algebras over the flat torus.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.FixedSections
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.Torus
import Mathlib.MeasureTheory.Function.Floor

/-!
# The twisted bundle over the torus

Over the flat torus there is a bundle of quaternion algebras with a flat connection, whose parallel
sections over the plane change signs along the periods: `i` along the second one, `j` along the
first one.

## Main definitions

* `FurtherProofs.InstantonKnot.halfTurn`: the automorphisms of the quaternions which change signs.
* `FurtherProofs.InstantonKnot.oddTorus`: the bundle.

## Main results

* `FurtherProofs.InstantonKnot.isTwistedAlong_oddTorus`: its parallel sections over the plane.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

open FlatTorus

private theorem neg_one_zpow_mul_self (n : ℤ) : (-1 : ℝ) ^ n * (-1) ^ n = 1 := by
  rw [← mul_zpow, neg_one_mul, neg_neg, one_zpow]

/-- The automorphism of the quaternions which changes the sign of `i` if `m 1` is odd, and that of
`j` if `m 0` is odd. -/
def halfTurn (m : Fin 2 → ℤ) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] where
  toFun p := ofPair ⟨p.re, (-1) ^ m 1 * p.imI⟩
    ⟨(-1) ^ m 0 * p.imJ, (-1) ^ m 0 * (-1) ^ m 1 * p.imK⟩
  invFun p := ofPair ⟨p.re, (-1) ^ m 1 * p.imI⟩
    ⟨(-1) ^ m 0 * p.imJ, (-1) ^ m 0 * (-1) ^ m 1 * p.imK⟩
  map_add' p q := by ext <;> simp <;> ring
  map_smul' r p := by ext <;> simp <;> ring
  left_inv p := by
    have h0 := neg_one_zpow_mul_self (m 0)
    have h1 := neg_one_zpow_mul_self (m 1)
    ext <;> simp
    · linear_combination p.imI * h1
    · linear_combination p.imJ * h0
    · linear_combination p.imK * h1 + p.imK * (-1) ^ m 1 * (-1) ^ m 1 * h0
  right_inv p := by
    have h0 := neg_one_zpow_mul_self (m 0)
    have h1 := neg_one_zpow_mul_self (m 1)
    ext <;> simp
    · linear_combination p.imI * h1
    · linear_combination p.imJ * h0
    · linear_combination p.imK * h1 + p.imK * (-1) ^ m 1 * (-1) ^ m 1 * h0
  norm_map' p := by
    have h0 := neg_one_zpow_mul_self (m 0)
    have h1 := neg_one_zpow_mul_self (m 1)
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [sq, sq, ← Quaternion.normSq_eq_norm_mul_self, ← Quaternion.normSq_eq_norm_mul_self,
      Quaternion.normSq_def', Quaternion.normSq_def']
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.coe_mk, re_ofPair, imI_ofPair,
      imJ_ofPair, imK_ofPair]
    linear_combination p.imI ^ 2 * h1 + p.imJ ^ 2 * h0 + p.imK ^ 2 * h1 +
      p.imK ^ 2 * (-1) ^ m 1 * (-1) ^ m 1 * h0

theorem halfTurn_apply (m : Fin 2 → ℤ) (p : ℍ[ℝ]) :
    halfTurn m p = ofPair ⟨p.re, (-1) ^ m 1 * p.imI⟩
      ⟨(-1) ^ m 0 * p.imJ, (-1) ^ m 0 * (-1) ^ m 1 * p.imK⟩ := rfl

theorem halfTurn_mul (m : Fin 2 → ℤ) (p q : ℍ[ℝ]) :
    halfTurn m (p * q) = halfTurn m p * halfTurn m q := by
  have h0 := neg_one_zpow_mul_self (m 0)
  have h1 := neg_one_zpow_mul_self (m 1)
  ext <;> simp [halfTurn_apply]
  · linear_combination p.imI * q.imI * h1 + p.imJ * q.imJ * h0 + p.imK * q.imK * h1 +
      p.imK * q.imK * (-1) ^ m 1 * (-1) ^ m 1 * h0
  · linear_combination (p.imK * q.imJ - p.imJ * q.imK) * (-1) ^ m 1 * h0
  · linear_combination (p.imI * q.imK - p.imK * q.imI) * (-1) ^ m 0 * h1
  · ring

theorem halfTurn_sub (m n : Fin 2 → ℤ) (p : ℍ[ℝ]) :
    halfTurn m ((halfTurn n).symm p) = halfTurn (m - n) p := by
  have h (i : Fin 2) : (-1 : ℝ) ^ (m i - n i) = (-1) ^ m i * (-1) ^ n i := by
    rw [zpow_sub₀ (by simp), div_eq_iff (zpow_ne_zero _ (by simp)), mul_assoc,
      neg_one_zpow_mul_self, mul_one]
  rw [halfTurn_apply (m - n), Pi.sub_apply, Pi.sub_apply, h, h]
  show halfTurn m (ofPair _ _) = _
  ext <;> simp [halfTurn_apply] <;> ring

/-- The integral parts of the coordinates. -/
private def whole (k : Fin 3) (q : FlatTorus 2) (i : Fin 2) : ℤ := ⌊torusCoord k i q⌋

/-- The integral parts of the coordinates of two gauges differ by constants near a point. -/
private theorem eventually_whole_sub {k l : Fin 3} {q : FlatTorus 2}
    (hk : q ∈ squareTorus.source k) (hl : q ∈ squareTorus.source l) :
    ∀ᶠ q' in 𝓝 q, whole k q' - whole l q' = whole k q - whole l q := by
  obtain ⟨x, rfl⟩ := proj_surjective q
  have h (i : Fin 2) : ∀ᶠ y in 𝓝 x, whole k (proj y) i - whole l (proj y) i =
      whole k (proj x) i - whole l (proj x) i := by
    obtain ⟨m, hm⟩ := eventually_torusCoord_proj hk i
    obtain ⟨n, hn⟩ := eventually_torusCoord_proj hl i
    have h1 {y : EuclideanSpace ℝ (Fin 2)} (h1 : torusCoord k i (proj y) = y i + m)
        (h2 : torusCoord l i (proj y) = y i + n) :
        whole k (proj y) i - whole l (proj y) i = m - n := by
      rw [whole, whole, h1, h2, Int.floor_add_intCast, Int.floor_add_intCast]
      ring
    filter_upwards [hm, hn] with y h2 h3
    rw [h1 h2 h3, h1 hm.self_of_nhds hn.self_of_nhds]
  rw [← isOpenQuotientMap_proj.map_nhds_eq]
  exact (eventually_all.2 h).mono fun y hy => funext hy

/-- **The twisted bundle** over the torus. -/
def oddTorus : QuaternionBundle squareTorus where
  turn k q := halfTurn (whole k q)
  measurable_turn k p := by
    rw [← BorelSpace.measurable_eq (α := FlatTorus 2)]
    borelize ℍ[ℝ]
    have h : Measurable (whole k) := measurable_pi_lambda _ fun i => Int.measurable_floor.comp
      (measurable_subtype_coe.comp ((AddCircle.measurableEquivIco (1 : ℝ) _).measurable.comp
        (measurable_pi_apply i)))
    exact (Measurable.of_discrete (f := fun m => halfTurn m p)).comp h
  contMDiffOn_turn k l p q hq := by
    refine (contMDiffAt_const (c := halfTurn (whole k q - whole l q) p)).congr_of_eventuallyEq ?_
      |>.contMDiffWithinAt
    filter_upwards [eventually_whole_sub hq.1 hq.2] with q' h
    rw [halfTurn_sub, h]
  form _ _ _ := 0
  contMDiffOn_form k i p := by simpa using contMDiffOn_const
  inner_form k i q p p' := by simp
  turn_form k l i q p hk hl := by
    have h : (fun q' => halfTurn (whole k q') ((halfTurn (whole l q')).symm p)) =ᶠ[𝓝 q]
        fun _ => halfTurn (whole k q - whole l q) p := by
      filter_upwards [eventually_whole_sub hk hl] with q' h
      rw [halfTurn_sub, h]
    simp only [LinearMap.zero_apply, map_zero, add_zero]
    rw [frameDeriv, h.mfderiv_eq]
    exact (frameDeriv_fun_const squareTorus.frame i _ q).symm
  turn_mul k q := halfTurn_mul _
  form_mul k i q p p' := by simp

/-- Constant quaternions over the plane are parallel sections of the twisted bundle, up to signs. -/
private theorem isParallelAlong_halfTurn (c : ℍ[ℝ]) : oddTorus.IsParallelAlong proj
    fun y : EuclideanSpace ℝ (Fin 2) => (halfTurn fun i => ⌊y i⌋) c := fun x => by
  set k := squareTorus.index (proj x)
  have hk : proj x ∈ squareTorus.source k := squareTorus.mem_source_index _
  choose m hm using eventually_torusCoord_proj hk
  refine ⟨fun q => (oddTorus.turn k q).symm (halfTurn m c), ?_, ?_⟩
  · filter_upwards [(squareTorus.isOpen_source k).mem_nhds hk] with q hq
    have h1 : oddTorus.read k (fun q => (oddTorus.turn k q).symm (halfTurn m c)) =
        fun _ => halfTurn m c := funext fun q => (oddTorus.turn k q).apply_symm_apply _
    have h2 : oddTorus.IsSmoothAt (fun q => (oddTorus.turn k q).symm (halfTurn m c)) q :=
      (MetricBundle.isSmoothAt_iff hq).2 (h1 ▸ contMDiffAt_const)
    refine ⟨h2, PiLp.ext fun i => (oddTorus.turn k q).injective ?_⟩
    refine (MetricBundle.turn_deriv hq h2.isDiffAt i).trans ?_
    rw [h1, frameDeriv_fun_const, zero_add]
    simp [oddTorus]
  · filter_upwards [eventually_all.2 hm] with y hy
    refine ((oddTorus.turn k (proj y)).symm_apply_eq.2 ?_).symm
    have h : whole k (proj y) - (fun i => ⌊y i⌋) = m := funext fun i => by
      show ⌊torusCoord k i (proj y)⌋ - ⌊y i⌋ = m i
      rw [hy i, Int.floor_add_intCast, add_sub_cancel_left]
    exact (congrArg (fun n => halfTurn n c) h.symm).trans (halfTurn_sub _ _ c).symm

/-- The constant quaternion `c` over the plane as a section of the twisted bundle. -/
def oddSection (c : ℍ[ℝ]) (y : EuclideanSpace ℝ (Fin 2)) : ℍ[ℝ] := halfTurn (fun i => ⌊y i⌋) c

/-- **The parallel sections** of the twisted bundle over the plane. -/
theorem isTwistedAlong_oddTorus : oddTorus.IsTwistedAlong proj
    (· + EuclideanSpace.single 0 (1 : ℝ)) (· + EuclideanSpace.single 1 (1 : ℝ))
      (oddSection (ofPair Complex.I 0)) (oddSection (ofPair 0 1)) where
  isParallelAlong_left := isParallelAlong_halfTurn _
  isParallelAlong_right := isParallelAlong_halfTurn _
  left_mul_left y := by
    rw [oddSection, ← halfTurn_mul]
    ext <;> simp [halfTurn_apply]
  right_mul_right y := by
    rw [oddSection, ← halfTurn_mul]
    ext <;> simp [halfTurn_apply]
  right_mul_left y := by
    rw [oddSection, oddSection, ← halfTurn_mul, ← halfTurn_mul, ← map_neg]
    congr 1
    ext <;> simp
  left_apply y := by
    simp [oddSection, halfTurn_apply]
  right_apply y := by
    ext <;> simp [oddSection, halfTurn_apply, zpow_add_one₀]
  left_apply' y := by
    ext <;> simp [oddSection, halfTurn_apply, zpow_add_one₀]
  right_apply' y := by
    simp [oddSection, halfTurn_apply]

end FurtherProofs.InstantonKnot
