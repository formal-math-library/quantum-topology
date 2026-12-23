/-
Charts of the tube of a 1-handle, one for every chart of the directions at its feet.
-/
import Canon.Lemmas.FurtherNotions.KirbyFullness.Box
import Canon.Lemmas.FurtherNotions.KirbySteps.CableChart

/-!
# Radial charts of the tube of a 1-handle

The tube of a 1-handle in the front boundary is the union of its rays, which run straight from one
foot to the other.  A chart of the directions of the rays by the plane gives a chart of the part of
the tube that consists of rays in these directions.

## Main definitions

* `FurtherNotions.KirbyFullness.IsDirections N P D`: the map `N` parametrises the directions in the cone
  `D`, and `P` is the inverse chart.
* `FurtherNotions.KirbyFullness.HasWideFeet R m`: the balls of radius `2 ^ m` in the feet are disjoint
  and embedded.
* `FurtherNotions.KirbyFullness.tubeChart`: the chart of the tube.
* `FurtherNotions.KirbyFullness.tube R φ S`: the points of the tube with coordinates in `S`.

## Main results

* `FurtherNotions.KirbyFullness.isBox_tubeChart`: it is a box.
-/

open Set Function Filter Topology Skein FurtherNotions.RelativeHandlebody
open FurtherNotions.RelativeHandlebody.Region
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.KirbyFullness

open Manifold

/-- The map `N` parametrises by the plane the directions in the cone `D` of space, and `P` is the
inverse chart, constant on rays. -/
structure IsDirections (N : E2 → Space) (P : Space → E2) (D : Set Space) : Prop where
  contDiff : ContDiff ℝ ∞ N
  norm_eq : ∀ x, ‖N x‖ = 1
  smul_mem : ∀ x (r : ℝ), 0 < r → r • N x ∈ D
  apply_smul : ∀ x (r : ℝ), 0 < r → P (r • N x) = x
  contDiffAt : ∀ v ∈ D, ContDiffAt ℝ ∞ P v
  norm_smul_apply : ∀ v ∈ D, ‖v‖ • N (P v) = v

/-- The balls of radius `2 ^ m` in the feet of the region are disjoint and embedded. -/
structure HasWideFeet (R : Region) (m : ℝ) : Prop where
  one_le : 1 ≤ m
  injective : ∀ φ ∈ R.feet, ∀ ψ ∈ R.feet, ∀ b c v w, ‖v‖ < 2 ^ m → ‖w‖ < 2 ^ m →
    φ b v = ψ c w → φ = ψ ∧ b = c ∧ v = w
  bijective_fderiv : ∀ φ ∈ R.feet, ∀ b v, ‖v‖ < 2 ^ m → Bijective (fderiv ℝ (φ b) v)

/-- The point of a foot at the distance `2 ^ u` from the centre, in the direction `N x`. -/
def radial (φ : AttachingMap) (N : E2 → Space) (b : Bool) (q : (ℝ × ℝ) × ℝ) : Space :=
  φ b ((2 : ℝ) ^ q.2 • N !₂[q.1.1, q.1.2])

/-- The chart of the tube of the handle `φ` that belongs to the chart `N` of directions. -/
def tubeChart {R : Region} (x₀ : R.Front) (φ : AttachingMap) (N : E2 → Space) (z : ℝ × E2) :
    R.Front :=
  R.cableChart x₀ (radial φ N) ((z.2 0, z.2 1), z.1)

variable {R : Region} {φ : AttachingMap} {m : ℝ} {N : E2 → Space} {P : Space → E2} {D : Set Space}

/-- The powers of `2` with real exponents are positive. -/
theorem two_rpow_pos (u : ℝ) : 0 < (2 : ℝ) ^ u :=
  Real.rpow_pos_of_pos two_pos u

/-- The power `2 ^ u` lies between `1 / 2` and `2` exactly when `u` lies between `-1` and `1`. -/
theorem two_rpow_mem_Ioo_iff {u : ℝ} : (2 : ℝ) ^ u ∈ Ioo (1 / 2 : ℝ) 2 ↔ u ∈ Ioo (-1 : ℝ) 1 := by
  have h1 : (1 / 2 : ℝ) = 2 ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, one_div]
  rw [mem_Ioo, h1, Real.rpow_lt_rpow_left_iff one_lt_two]
  refine and_congr_right fun _ => ?_
  conv_lhs => rw [← Real.rpow_one 2, ← Real.rpow_mul two_pos.le, one_mul]
  exact Real.rpow_lt_rpow_left_iff one_lt_two

namespace IsDirections

variable (h : IsDirections N P D)
include h

/-- The point of a ray with the coordinate `u` has the norm `2 ^ u`. -/
theorem norm_smul_rpow (x : E2) (u : ℝ) : ‖(2 : ℝ) ^ u • N x‖ = 2 ^ u := by
  rw [norm_smul, h.norm_eq, mul_one, Real.norm_of_nonneg (by positivity)]

/-- Polar coordinates in a cone of directions are smooth. -/
theorem contDiff_ray :
    ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ => (2 : ℝ) ^ q.2 • N !₂[q.1.1, q.1.2] := by
  have h1 : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ => (2 : ℝ) ^ q.2 :=
    contDiff_const.rpow contDiff_snd fun _ => two_ne_zero
  have h2 : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ => (!₂[q.1.1, q.1.2] : E2) :=
    contDiff_euclidean.2 fun i => by fin_cases i <;> simp <;> fun_prop
  exact h1.smul (h.contDiff.comp h2)

/-- Polar coordinates in a cone of directions are a local diffeomorphism. -/
theorem bijective_fderiv_ray (q : (ℝ × ℝ) × ℝ) :
    Bijective (fderiv ℝ (fun q : (ℝ × ℝ) × ℝ => (2 : ℝ) ^ q.2 • N !₂[q.1.1, q.1.2]) q) := by
  set g := fun q : (ℝ × ℝ) × ℝ => (2 : ℝ) ^ q.2 • N !₂[q.1.1, q.1.2]
  let k : Space → (ℝ × ℝ) × ℝ := fun v => ((P v 0, P v 1), Real.logb 2 ‖v‖)
  have hkg : k ∘ g = id := funext fun q => by
    have h1 : P (g q) = !₂[q.1.1, q.1.2] :=
      h.apply_smul !₂[q.1.1, q.1.2] _ (two_rpow_pos q.2)
    have h2 : ‖g q‖ = 2 ^ q.2 := h.norm_smul_rpow _ _
    simp only [comp_apply, k, h1, h2, Real.logb_rpow two_pos (by norm_num : (2 : ℝ) ≠ 1), id]
    rfl
  have hne : g q ≠ 0 := fun h0 => by
    have h2 : ‖g q‖ = 2 ^ q.2 := h.norm_smul_rpow _ _
    rw [h0, norm_zero] at h2
    exact (by positivity : (0 : ℝ) < 2 ^ q.2).ne h2
  have hP : DifferentiableAt ℝ P (g q) :=
    (h.contDiffAt _ (h.smul_mem !₂[q.1.1, q.1.2] _
      (two_rpow_pos q.2))).differentiableAt (by simp)
  have hk : DifferentiableAt ℝ k (g q) := by
    refine (DifferentiableAt.prodMk ?_ ?_).prodMk ?_
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt.comp _ hP
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt.comp _ hP
    · have h1 := ((contDiffAt_norm ℝ hne (n := 1)).differentiableAt one_ne_zero).log
        (norm_ne_zero_iff.2 hne)
      exact h1.mul_const (Real.log 2)⁻¹
  have hinj : Injective (fderiv ℝ g q) := by
    have h1 := fderiv_comp q hk (h.contDiff_ray.differentiable (by simp) q)
    rw [hkg, fderiv_id] at h1
    exact LeftInverse.injective (g := fderiv ℝ k (g q)) fun v => (DFunLike.congr_fun h1 v).symm
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 hinj⟩

end IsDirections

/-- Smaller balls in the feet are disjoint and embedded as well. -/
theorem HasWideFeet.mono (h : HasWideFeet R m) {m' : ℝ} (h1 : 1 ≤ m') (hm : m' ≤ m) :
    HasWideFeet R m' := by
  have h2 : (2 : ℝ) ^ m' ≤ 2 ^ m := Real.rpow_le_rpow_of_exponent_le one_le_two hm
  exact ⟨h1, fun φ hφ ψ hψ b c v w hv hw => h.injective φ hφ ψ hψ b c v w (hv.trans_le h2)
    (hw.trans_le h2), fun φ hφ b v hv => h.bijective_fderiv φ hφ b v (hv.trans_le h2)⟩

/-- The rays in the directions of a chart form a cable that runs through the handle. -/
theorem isCable_radial (hR : HasWideFeet R m) (hφ : φ ∈ R.feet) (hN : IsDirections N P D)
    (hD : ∀ b, ∀ v ∈ D, ‖v‖ < 2 ^ m → φ b v ∈ R.carrier) :
    R.IsCable univ 1 m (radial φ N) := by
  have hlt : ∀ {q : (ℝ × ℝ) × ℝ}, q ∈ (univ : Set (ℝ × ℝ)) ×ˢ Ioo (-1) m →
      ‖(2 : ℝ) ^ q.2 • N !₂[q.1.1, q.1.2]‖ < 2 ^ m := fun hq => by
    rw [hN.norm_smul_rpow]
    exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two hq.2.2
  have h2m : (2 : ℝ) ≤ 2 ^ m := by
    simpa using Real.rpow_le_rpow_of_exponent_le one_le_two hR.one_le
  have hhalf : (1 / 2 : ℝ) = 2 ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, one_div]
  have hmem : ∀ (x : E2) (u : ℝ), (2 : ℝ) ^ u • N x ∈ D := fun x u =>
    hN.smul_mem x _ (two_rpow_pos u)
  have hray : ∀ {q q' : (ℝ × ℝ) × ℝ}, (2 : ℝ) ^ q.2 • N !₂[q.1.1, q.1.2] =
      (2 : ℝ) ^ q'.2 • N !₂[q'.1.1, q'.1.2] → q = q' := fun {q q'} e => by
    have h1 : 2 ^ q.2 = (2 : ℝ) ^ q'.2 := by
      rw [← hN.norm_smul_rpow !₂[q.1.1, q.1.2], e, hN.norm_smul_rpow]
    have h2 : (!₂[q.1.1, q.1.2] : E2) = !₂[q'.1.1, q'.1.2] := by
      rw [← hN.apply_smul !₂[q.1.1, q.1.2] _ (two_rpow_pos q.2), e,
        hN.apply_smul _ _ (two_rpow_pos _)]
    refine Prod.ext (Prod.ext ?_ ?_) (by
      rw [← Real.logb_rpow two_pos (by norm_num : (2 : ℝ) ≠ 1) (x := q.2), h1,
        Real.logb_rpow two_pos (by norm_num)])
    · exact congrArg (fun x : E2 => x 0) h2
    · exact congrArg (fun x : E2 => x 1) h2
  have hinv : ∀ q : (ℝ × ℝ) × ℝ, invert ((2 : ℝ) ^ q.2 • N !₂[q.1.1, q.1.2]) =
      (2 : ℝ) ^ (-q.2) • N !₂[q.1.1, q.1.2] := fun q => by
    have h1 : dist ((2 : ℝ) ^ q.2 • N !₂[q.1.1, q.1.2]) 0 = 2 ^ q.2 := by
      rw [dist_zero_right, hN.norm_smul_rpow]
    rw [invert, EuclideanGeometry.inversion, h1, vsub_eq_sub, sub_zero, vadd_eq_add, add_zero,
      smul_smul, Real.rpow_neg two_pos.le]
    congr 1
    have := two_rpow_pos q.2
    field_simp
  refine ⟨isOpen_univ, one_pos, hR.one_le, fun b => ?_, fun b q hq => ?_, fun b q hq => ?_,
    fun b c q hq q' hq' e => ?_, fun b q hq p => ?_⟩
  · exact ((R.isFeet.contDiff φ hφ b).comp hN.contDiff_ray).contDiffOn
  · have h1 : fderiv ℝ (radial φ N b) q = (fderiv ℝ (φ b) _).comp _ :=
      fderiv_comp q ((R.isFeet.contDiff φ hφ b).differentiable (by simp) _)
        (hN.contDiff_ray.differentiable (by simp) q)
    rw [h1]
    exact (hR.bijective_fderiv φ hφ b _ (hlt hq)).comp (hN.bijective_fderiv_ray q)
  · refine ⟨hD b _ (hmem _ _) (hlt hq), ?_⟩
    simp only [mem_iUnion, not_exists]
    rintro ψ hψ c ⟨w, hw, e⟩
    have hw' : ‖w‖ ≤ 1 / 2 := mem_closedBall_zero_iff.1 hw
    obtain ⟨-, -, rfl⟩ := hR.injective ψ hψ φ hφ c b w _ (by linarith) (hlt hq) e
    rw [hN.norm_smul_rpow] at hw'
    exact hw'.not_gt (hhalf.trans_lt (Real.rpow_lt_rpow_of_exponent_lt one_lt_two hq.2.1))
  · obtain ⟨-, h1, h2⟩ := hR.injective φ hφ φ hφ b c _ _ (hlt hq) (hlt hq') e
    exact ⟨h1, hray h2⟩
  · have hsh : ∀ u : ℝ, ∀ x, (2 : ℝ) ^ u • N x ∈ shell ↔ -1 < u ∧ u < 1 := fun u x => by
      rw [shell, mem_ofPred_eq, hN.norm_smul_rpow]
      exact two_rpow_mem_Ioo_iff
    constructor
    · rintro (e | ⟨ψ, hψ, c, v, hv, e, rfl⟩)
      · exact Or.inl e.symm
      · obtain ⟨rfl, rfl, rfl⟩ := hR.injective φ hφ ψ hψ b c _ _ (hlt hq) (hv.2.trans_le h2m) e
        exact Or.inr ⟨((hsh _ _).1 hv).2, by rw [hinv]; rfl⟩
    · rintro (rfl | ⟨h1, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨φ, hφ, b, _, (hsh _ _).2 ⟨hq.2.1, h1⟩, rfl, by rw [hinv]; rfl⟩

/-- **The chart of the tube.**  The tube of a handle, over the rays in the directions of a chart, is
a box. -/
theorem isBox_tubeChart (hR : HasWideFeet R m) (hφ : φ ∈ R.feet) (hN : IsDirections N P D)
    (hD : ∀ b, ∀ v ∈ D, ‖v‖ < 2 ^ m → φ b v ∈ R.carrier) (x₀ : R.Front) :
    IsBox (𝓡 3) (Ioo (-m) m) univ (tubeChart x₀ φ N) := by
  have hc := isCable_radial hR hφ hN hD
  let e₀ : (ℝ × E2) ≃ₗ[ℝ] (ℝ × ℝ) × ℝ :=
    { toFun := fun z => ((z.2 0, z.2 1), z.1)
      invFun := fun q => (q.2, !₂[q.1.1, q.1.2])
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun z => Prod.ext rfl (by ext i; fin_cases i <;> rfl)
      right_inv := fun _ => rfl }
  let e : (ℝ × E2) ≃L[ℝ] (ℝ × ℝ) × ℝ := e₀.toContinuousLinearEquiv
  have he : ∀ z, e z = ((z.2 0, z.2 1), z.1) := fun _ => rfl
  have hmem : ∀ z ∈ Ioo (-m) m ×ˢ (univ : Set E2), e z ∈ (univ : Set (ℝ × ℝ)) ×ˢ Ioo (-m) m :=
    fun z hz => by
      rw [he]
      exact ⟨mem_univ _, hz.1⟩
  have hχ : tubeChart x₀ φ N = R.cableChart x₀ (radial φ N) ∘ e := funext fun z => by
    rw [comp_apply, he]
    rfl
  refine ⟨isOpen_Ioo, isOpen_univ, isPreconnected_univ, fun z hz => ?_, ?_⟩
  · rw [hχ]
    exact IsLocalDiffeomorphAt.comp (𝓡 3) _ (e.toDiffeomorph.isLocalDiffeomorph z)
      (hc.isLocalDiffeomorphAt_cableChart x₀ (hmem z hz))
  · rw [hχ]
    exact (hc.injOn_cableChart x₀).comp e.injective.injOn hmem

/-- The points of a foot outside the ball of radius `1 / 2`. -/
theorem half_lt_norm (hφ : φ ∈ R.feet) {b : Bool} {v : Space} (h : φ b v ∈ R.outside) :
    1 / 2 < ‖v‖ := by
  by_contra hle
  exact h.2 (mem_biUnion hφ (mem_iUnion.2 ⟨b, v, mem_closedBall_zero_iff.2 (not_lt.1 hle), rfl⟩))

/-- The points of the tube in the directions of a chart, in the coordinates of the chart. -/
theorem toFront_eq_tubeChart (hR : HasWideFeet R m) (hφ : φ ∈ R.feet) (hN : IsDirections N P D)
    (hD : ∀ b, ∀ v ∈ D, ‖v‖ < 2 ^ m → φ b v ∈ R.carrier) (x₀ : R.Front) (b : Bool) {v : Space}
    (hv : v ∈ D) (hvm : ‖v‖ < 2 ^ m) (h : φ b v ∈ R.outside) :
    ∃ u, |u| < m ∧ (∀ β, 1 ≤ β → ‖v‖ ≤ 2 ^ β → |u| ≤ β) ∧
      R.toFront ⟨φ b v, h⟩ = tubeChart x₀ φ N (u, P v) := by
  have hv2 := half_lt_norm hφ h
  have hv0 : 0 < ‖v‖ := by linarith
  have h2 : (2 : ℝ) ^ Real.logb 2 ‖v‖ = ‖v‖ := Real.rpow_logb two_pos (by norm_num) hv0
  let q : (ℝ × ℝ) × ℝ := ((P v 0, P v 1), Real.logb 2 ‖v‖)
  have hq : q ∈ (univ : Set (ℝ × ℝ)) ×ˢ Ioo (-1) m := by
    refine ⟨mem_univ _, ?_, ?_⟩
    · rw [← Real.rpow_lt_rpow_left_iff one_lt_two, h2, Real.rpow_neg_one, ← one_div]
      exact hv2
    · rw [← Real.rpow_lt_rpow_left_iff one_lt_two, h2]
      exact hvm
  have hq' : radial φ N b q = φ b v := by
    have e : (!₂[P v 0, P v 1] : E2) = P v := by
      ext i
      fin_cases i <;> rfl
    rw [radial, h2, e, hN.norm_smul_apply v hv]
  have hc := isCable_radial hR hφ hN hD
  have key := hc.cableChart_cableTurn x₀ b hq
  rw [hq', point_of_mem h] at key
  have hlt : |Real.logb 2 ‖v‖| < m := abs_lt.2 ⟨by linarith [hq.2.1, hR.one_le], hq.2.2⟩
  have hle : ∀ β, 1 ≤ β → ‖v‖ ≤ 2 ^ β → |Real.logb 2 ‖v‖| ≤ β := fun β h1 h3 =>
    abs_le.2 ⟨by linarith [hq.2.1], by
      rwa [← Real.rpow_le_rpow_left_iff one_lt_two, h2]⟩
  cases b
  · exact ⟨_, hlt, hle, key.symm⟩
  · exact ⟨_, by rwa [← abs_neg] at hlt, fun β => by simpa using hle β, key.symm⟩

/-- The points of the chart near the foot `φ false`. -/
theorem exists_tubeChart_eq_false (hR : HasWideFeet R m) (hφ : φ ∈ R.feet)
    (hN : IsDirections N P D) (hD : ∀ b, ∀ v ∈ D, ‖v‖ < 2 ^ m → φ b v ∈ R.carrier) (x₀ : R.Front)
    {u : ℝ} (hu : -1 < u) (hum : u < m) (x : E2) :
    ∃ h : φ false ((2 : ℝ) ^ u • N x) ∈ R.outside,
      tubeChart x₀ φ N (u, x) = R.toFront ⟨φ false ((2 : ℝ) ^ u • N x), h⟩ := by
  have hc := isCable_radial hR hφ hN hD
  have hx : (!₂[x 0, x 1] : E2) = x := by
    ext i
    fin_cases i <;> rfl
  have hq : ((x 0, x 1), u) ∈ (univ : Set (ℝ × ℝ)) ×ˢ Ioo (-1) m := ⟨mem_univ _, hu, hum⟩
  have h := hc.mem_outside false _ hq
  have h' := hc.cableChart_cableTurn x₀ false hq
  rw [point_of_mem h] at h'
  simp only [radial, hx] at h h'
  exact ⟨h, h'⟩

/-- Every point of the chart is a point of the tube. -/
theorem exists_tubeChart_eq (hR : HasWideFeet R m) (hφ : φ ∈ R.feet) (hN : IsDirections N P D)
    (hD : ∀ b, ∀ v ∈ D, ‖v‖ < 2 ^ m → φ b v ∈ R.carrier) (x₀ : R.Front) {u : ℝ} (hu : |u| < m)
    (x : E2) : ∃ b, ∃ h : φ b ((2 : ℝ) ^ |u| • N x) ∈ R.outside,
      tubeChart x₀ φ N (u, x) = R.toFront ⟨φ b ((2 : ℝ) ^ |u| • N x), h⟩ := by
  have hc := isCable_radial hR hφ hN hD
  have hx : (!₂[x 0, x 1] : E2) = x := by
    ext i
    fin_cases i <;> rfl
  have hmem : ∀ b, radial φ N b ((x 0, x 1), |u|) ∈ R.outside := fun b =>
    hc.mem_outside b _ ⟨mem_univ _, by linarith [abs_nonneg u], hu⟩
  simp only [radial, hx] at hmem
  rcases le_or_gt 0 u with h0 | h0
  · refine ⟨false, hmem false, ?_⟩
    rw [← point_of_mem (x₀ := x₀)]
    simp only [tubeChart, cableChart, radial, h0, if_true, hx, abs_of_nonneg h0]
  · refine ⟨true, hmem true, ?_⟩
    rw [← point_of_mem (x₀ := x₀)]
    simp only [tubeChart, cableChart, radial, h0.not_ge, if_false, hx, abs_of_neg h0]

/-- The points of the tube of the handle `φ` with coordinates in the set `S` at one of the feet. -/
def tube (R : Region) (φ : AttachingMap) (S : Set Space) : Set R.Front :=
  {y | ∃ e, ∃ v ∈ S, ∃ h : φ e v ∈ R.outside, R.toFront ⟨φ e v, h⟩ = y}

/-- The points of a tube with coordinates in a closed ball of radius at least `2` form a closed
set. -/
theorem isClosed_tube (hR : HasWideFeet R m) (hφ : φ ∈ R.feet) {r : ℝ} (hr : 2 ≤ r)
    (hrm : r < 2 ^ m) : IsClosed (tube R φ (Metric.closedBall 0 r)) := by
  rw [← isOpenQuotientMap_toFront.isQuotientMap.isClosed_preimage]
  have e : R.toFront ⁻¹' tube R φ (Metric.closedBall 0 r) =
      Subtype.val ⁻¹' ⋃ b, φ b '' Metric.closedBall 0 r := by
    ext p
    simp only [mem_preimage, mem_iUnion]
    constructor
    · rintro ⟨b, v, hv, h, e⟩
      have hv' : ‖v‖ ≤ r := mem_closedBall_zero_iff.1 hv
      obtain e | ⟨ψ, hψ, c, w, hw, e, e'⟩ := toFront_eq_toFront_iff.1 e
      · exact ⟨b, v, hv, e⟩
      · obtain ⟨rfl, rfl, rfl⟩ := hR.injective φ hφ ψ hψ b c v w (hv'.trans_lt hrm)
          (hw.2.trans_le (hr.trans hrm.le)) e
        exact ⟨!b, invert v, mem_closedBall_zero_iff.2 ((invert_mem_shell hw).2.le.trans hr),
          e'.symm⟩
    · rintro ⟨b, v, hv, e⟩
      exact ⟨b, v, hv, e ▸ p.2, congrArg R.toFront (Subtype.ext e)⟩
  rw [e]
  exact (isClosed_iUnion_of_finite fun b => ((isCompact_closedBall 0 r).image
    (R.isFeet.contDiff φ hφ b).continuous).isClosed).preimage continuous_subtype_val

/-- The two pictures of a point of the tube have the same direction. -/
theorem exists_smul_eq_of_toFront_eq (hR : HasWideFeet R m) (hφ : φ ∈ R.feet) {e e' : Bool}
    {v v' : Space} (hv : ‖v‖ < 2 ^ m) (hv' : ‖v'‖ < 2 ^ m) (h : φ e v ∈ R.outside)
    (h' : φ e' v' ∈ R.outside) (he : R.toFront ⟨φ e v, h⟩ = R.toFront ⟨φ e' v', h'⟩) :
    ∃ c : ℝ, 0 < c ∧ v' = c • v := by
  have h2m : (2 : ℝ) ≤ 2 ^ m := by
    simpa using Real.rpow_le_rpow_of_exponent_le one_le_two hR.one_le
  obtain he | ⟨χ, hχ, c, w, hw, he, he'⟩ := toFront_eq_toFront_iff.1 he
  · exact ⟨1, one_pos, by rw [one_smul, (hR.injective φ hφ φ hφ _ _ _ _ hv hv' he).2.2]⟩
  · obtain ⟨rfl, -, rfl⟩ := hR.injective φ hφ χ hχ _ _ _ _ hv (hw.2.trans_le h2m) he
    obtain ⟨-, -, rfl⟩ := hR.injective φ hφ φ hφ _ _ _ _ hv' ((invert_mem_shell hw).2.trans_le h2m)
      he'
    have h0 : 0 < dist v 0 := dist_pos.2 (ne_zero_of_mem_shell hw)
    exact ⟨(1 / dist v 0) ^ 2, by positivity, by simp [invert, EuclideanGeometry.inversion]⟩

/-- The tubes of different handles are disjoint. -/
theorem eq_of_mem_tube (hR : HasWideFeet R m) (hφ : φ ∈ R.feet) {ψ : AttachingMap}
    (hψ : ψ ∈ R.feet) {y : R.Front} (h : y ∈ tube R φ (Metric.ball 0 (2 ^ m)))
    (h' : y ∈ tube R ψ (Metric.ball 0 (2 ^ m))) : φ = ψ := by
  have h2m : (2 : ℝ) ≤ 2 ^ m := by
    simpa using Real.rpow_le_rpow_of_exponent_le one_le_two hR.one_le
  obtain ⟨e, v, hv, h, rfl⟩ := h
  obtain ⟨e', v', hv', h', he⟩ := h'
  have hv := mem_ball_zero_iff.1 hv
  have hv' := mem_ball_zero_iff.1 hv'
  obtain he | ⟨χ, hχ, c, w, hw, he, he'⟩ := toFront_eq_toFront_iff.1 he
  · exact (hR.injective ψ hψ φ hφ _ _ _ _ hv' hv he).1.symm
  · rw [(hR.injective ψ hψ χ hχ _ _ _ _ hv' (hw.2.trans_le h2m) he).1]
    exact (hR.injective φ hφ χ hχ _ _ _ _ hv ((invert_mem_shell hw).2.trans_le h2m) he').1

end FurtherNotions.KirbyFullness

end
