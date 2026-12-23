/-
Flat models of connections on the torus ends of a framed four-manifold.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.EndDecay
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.EndGauge
import Mathlib.Algebra.Order.Chebyshev

/-!
# Flat models on the ends

A gauge on the torus ends of a framed four-manifold which is twisted up to signs gives a flat
connection there.  It is continued to a connection on the manifold, a flat model.

## Main definitions

* `FurtherProofs.PropertyP.flatForm v`: the flat connection `v d(v⁻¹)`.
* `FurtherProofs.PropertyP.IsFlatModel Φ he q σ v B`: the connection `B` is a flat model.

## Main results

* `FurtherProofs.PropertyP.curv_flatForm`: the connection `v d(v⁻¹)` is flat.
* `FurtherProofs.PropertyP.IsTorusTime.exists_isFlatModel`: the models exist.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Gauge.CurvatureEstimates Gauge.RadialGauge FurtherProofs.PropertyP.Local

noncomputable section

namespace FurtherProofs.PropertyP

/-- The flat connection `v d(v⁻¹)` on four-space. -/
def flatForm (v : Space 4 → ℍ[ℝ]) (i : Fin 4) (y : Space 4) : ℍ[ℝ] :=
  v y * fderiv ℝ (fun z => (v z)⁻¹) y (basisVec i)

section FlatForm

variable {v : Space 4 → ℍ[ℝ]} {S : Set (Space 4)} {y : Space 4}

/-- The inverse of a smooth unit function is smooth. -/
theorem contDiffOn_inv_of_norm_eq_one (hv : ContDiffOn ℝ ∞ v S) (hv1 : ∀ y ∈ S, ‖v y‖ = 1) :
    ContDiffOn ℝ ∞ (fun y => (v y)⁻¹) S :=
  (contDiffOn_star hv).congr fun y hy => (star_eq_inv_of_norm (hv1 y hy)).symm

/-- The flat form of a smooth unit function is smooth. -/
theorem contDiffOn_flatForm (hS : IsOpen S) (hv : ContDiffOn ℝ ∞ v S) (hv1 : ∀ y ∈ S, ‖v y‖ = 1)
    (i : Fin 4) : ContDiffOn ℝ ∞ (flatForm v i) S :=
  hv.mul (((contDiffOn_inv_of_norm_eq_one hv hv1).fderiv_of_isOpen hS (m := ∞) le_rfl).clm_apply
    contDiffOn_const)

/-- It is imaginary. -/
theorem re_flatForm (hS : IsOpen S) (hv : ContDiffOn ℝ ∞ v S) (hv1 : ∀ y ∈ S, ‖v y‖ = 1)
    (i : Fin 4) (hy : y ∈ S) : (flatForm v i y).re = 0 := by
  have h := re_transformed (u := fun z => (v z)⁻¹) hS (contDiffOn_inv_of_norm_eq_one hv hv1)
    (fun y hy => by simp [hv1 y hy]) (A := 0) hy rfl (basisVec i)
  rw [transformed, star_eq_inv_of_norm (by simp [hv1 y hy])] at h
  simpa [flatForm] using h

/-- The curvature of a one-form in its components. -/
theorem curv_eq_formCurvature {B : Space 4 → Space 4 →L[ℝ] ℍ[ℝ]} (hB : DifferentiableAt ℝ B y)
    (i j : Fin 4) : curv quaternionBracket (fun i z => B z (basisVec i)) i j y =
      formCurvature B y (basisVec i) (basisVec j) := by
  have h1 : ∀ k l, pd k (fun z => B z (basisVec l)) y = fderiv ℝ B y (basisVec k) (basisVec l) :=
    fun k l => by
      have h2 : HasFDerivAt (fun z => B z (basisVec l)) _ y :=
        hB.hasFDerivAt.clm_apply (hasFDerivAt_const (basisVec l) y)
      rw [pd, h2.fderiv]
      simp
  rw [curv, h1, h1, quaternionBracket_apply, formCurvature, Ring.lie_def]

/-- It is flat. -/
theorem curv_flatForm (hS : IsOpen S) (hv : ContDiffOn ℝ ∞ v S) (hv1 : ∀ y ∈ S, ‖v y‖ = 1)
    (i j : Fin 4) (hy : y ∈ S) : curv quaternionBracket (flatForm v) i j y = 0 := by
  have hu := (contDiffOn_inv_of_norm_eq_one hv hv1).contDiffAt (hS.mem_nhds hy)
  have hu0 : (v y)⁻¹ ≠ 0 := norm_ne_zero_iff.1 (by simp [hv1 y hy])
  have h0 : ContDiffAt ℝ 1 (0 : Space 4 → Space 4 →L[ℝ] ℍ[ℝ]) y := contDiffAt_const
  have h1 : flatForm v = fun i z => gaugeForm (fun z => (v z)⁻¹) 0 z (basisVec i) := by
    funext i z
    simp [gaugeForm_apply, flatForm]
  rw [h1, curv_eq_formCurvature ((contDiffAt_gaugeForm (n := 1) (hu.of_le (by norm_cast)) hu0
    h0).differentiableAt one_ne_zero), formCurvature_gaugeForm (hu.of_le (by norm_cast)) hu0 h0]
  simp [formCurvature, Ring.lie_def]

end FlatForm

namespace TorusEnd

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M]
  {q : G → ℍ[ℝ]} {Φ : TorusEnd e G} {J : Set ℝ} {σ : Fin 3 ⊕ G → ℤˣ} {u v : Space 4 → ℍ[ℝ]}

/-- A gauge with another time is a gauge. -/
theorem IsSignedGauge.comp_time (hu : Φ.IsSignedGauge q σ J u) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {J' : Set ℝ} (hJ' : MapsTo φ J' J) :
    Φ.IsSignedGauge q σ J' fun y => u (y + (φ (y 0) - y 0) • basisVec 0) := by
  have hmem : ∀ y ∈ slab J', y + (φ (y 0) - y 0) • basisVec 0 ∈ slab J := fun y hy => by
    show (y + (φ (y 0) - y 0) • basisVec 0 : Space 4) 0 ∈ J
    simpa using hJ' hy
  have hadd : ∀ y s : Space 4, s 0 = 0 → y + s + (φ ((y + s) 0) - (y + s) 0) • basisVec 0 =
      y + (φ (y 0) - y 0) • basisVec 0 + s := fun y s hs => by
    rw [PiLp.add_apply, hs, add_zero, add_right_comm]
  refine ⟨?_, fun y hy => hu.norm_eq_one _ (hmem y hy), fun i y hy => ?_, fun g y hy => ?_⟩
  · have h0 : ContDiff ℝ ∞ fun y : Space 4 => y 0 :=
      (EuclideanSpace.proj 0 : Space 4 →L[ℝ] ℝ).contDiff
    have h1 : ContDiff ℝ ∞ fun y : Space 4 => y + (φ (y 0) - y 0) • basisVec (n := 4) 0 :=
      contDiff_id.add (((hφ.comp h0).sub h0).smul contDiff_const)
    exact hu.contDiffOn.comp h1.contDiffOn hmem
  · rw [hadd _ _ (torusPoint_apply_zero _)]
    exact hu.add_single i _ (hmem y hy)
  · rw [hadd _ _ (torusPoint_apply_zero _)]
    exact hu.add_step g _ (hmem y hy)

/-- The flat form of a gauge is periodic and twisted. -/
theorem IsSignedGauge.isTwistedOn_flatForm (hv : Φ.IsSignedGauge q σ J v) (hJ : IsOpen J)
    (hq : ∀ g, q g ≠ 0) (i : Fin 4) : Φ.IsTwistedOn q J (flatForm v i) := by
  have hS := isOpen_slab hJ
  have key : ∀ (s : Space 4) (p : ℍ[ℝ]) (ε : ℤˣ), p ≠ 0 → s 0 = 0 →
      (∀ y ∈ slab J, v (y + s) = ε • (p * v y * p⁻¹)) →
      ∀ y ∈ slab J, flatForm v i (y + s) = p * flatForm v i y * p⁻¹ := fun s p ε hp hs h y hy => by
    have hd : DifferentiableAt ℝ (fun z => (v z)⁻¹) y := differentiableAt_of_contDiffOn hS
      (contDiffOn_inv_of_norm_eq_one hv.contDiffOn hv.norm_eq_one) hy
    have hv0 : v y ≠ 0 := norm_ne_zero_iff.1 (by simp [hv.norm_eq_one y hy])
    have h1 : (fun z => (v (z + s))⁻¹) =ᶠ[𝓝 y] fun z => ε • (p * (v z)⁻¹ * p⁻¹) := by
      filter_upwards [hS.mem_nhds hy] with z hz
      rw [h z hz]
      rcases Int.units_eq_one_or ε with h | h <;> simp [h, mul_assoc]
    have h2 : fderiv ℝ (fun z => (v z)⁻¹) (y + s) = fderiv ℝ (fun z => (v (z + s))⁻¹) y :=
      (fderiv_comp_add_right s).symm
    have h3 : HasFDerivAt (fun z => ε • (p * (v z)⁻¹ * p⁻¹)) _ y :=
      ((ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] p p⁻¹).hasFDerivAt.comp y hd.hasFDerivAt).const_smul
        ε
    rw [flatForm, h2, h1.fderiv_eq, h3.fderiv, h y hy, flatForm]
    rcases Int.units_eq_one_or ε with h | h <;> simp [h, mul_assoc, hp]
  refine ⟨isSlicePeriodic_of_single fun j y hy => ?_, fun g y hy => ?_⟩
  · simpa using key _ 1 _ one_ne_zero (torusPoint_apply_zero _)
      (fun y hy => by simpa using hv.add_single j y hy) y hy
  · exact key _ (q g) _ (hq g) (torusPoint_apply_zero _) (hv.add_step g) y hy

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] {he : IsLocalFrameOn I E ∞ e univ}
  {A : Fin 4 → M → ℍ[ℝ]} {y : Space 4}

/-- A form in the frame of the manifold and in the coordinates of the end. -/
theorem apply_coord_eq_sum (Φ : TorusEnd e G) (hy : 0 < y 0) (j : Fin 4) : A j (Φ.coord y) =
    ∑ i, Φ.turn (torusCoord Φ.length y).2 i j • Φ.form he A i y := by
  set T := Φ.turn (torusCoord Φ.length y).2
  have h5 : T.transpose * T = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 4) ℝ).1
    (Matrix.mem_specialOrthogonalGroup_iff.1 (Φ.turn_mem _)).1
  have h6 : ∀ l, ∑ i, T i j * T i l = if j = l then 1 else 0 := fun l => by
    rw [← Matrix.one_apply, ← h5, Matrix.mul_apply]
    rfl
  simp only [Φ.form_apply hy, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  rw [Finset.sum_congr rfl fun l _ => congrArg (· • A l (Φ.coord y)) (h6 l)]
  simp

/-- Bounds in the coordinates of the end are bounds on the manifold. -/
theorem norm_apply_coord_le (Φ : TorusEnd e G) (hy : 0 < y 0) {c : ℝ}
    (h : ∀ i, ‖Φ.form he A i y‖ ≤ c) (j : Fin 4) : ‖A j (Φ.coord y)‖ ≤ 2 * c := by
  set T := Φ.turn (torusCoord Φ.length y).2
  have hc : 0 ≤ c := (norm_nonneg _).trans (h 0)
  have h5 : T.transpose * T = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 4) ℝ).1
    (Matrix.mem_specialOrthogonalGroup_iff.1 (Φ.turn_mem _)).1
  have h6 : ∑ i, |T i j| ^ 2 = 1 := by
    have h7 := congrFun (congrFun h5 j) j
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h7
    rw [← h7]
    exact Finset.sum_congr rfl fun i _ => by rw [sq_abs, sq, Matrix.transpose_apply]
  have h7 : ∑ i, |T i j| ≤ 2 := by
    have h8 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => |T i j|)
    rw [h6] at h8
    refine (pow_le_pow_iff_left₀ (by positivity) two_pos.le two_ne_zero).1 (h8.trans ?_)
    norm_num
  rw [Φ.apply_coord_eq_sum (he := he) (A := A) hy]
  refine (norm_sum_le_of_le _ fun i _ => (norm_smul_le _ _).trans
    (mul_le_mul_of_nonneg_left (h i) (norm_nonneg _))).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right h7 hc

end TorusEnd

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M]
  {q : G → ℍ[ℝ]} {κ : Type*} {τ : M → ℝ} {Φ : κ → TorusEnd e G}

/-- The connection `B` is flat on the ends and does not depend on the time there: on the end `k` it
is `v k d(v k)⁻¹`. -/
structure IsFlatModel (Φ : κ → TorusEnd e G) (he : IsLocalFrameOn I E ∞ e univ) (q : G → ℍ[ℝ])
    (σ : κ → Fin 3 ⊕ G → ℤˣ) (v : κ → Space 4 → ℍ[ℝ]) (B : Fin 4 → M → ℍ[ℝ]) : Prop where
  isConnection : IsConnection I q B
  isSignedGauge (k : κ) : (Φ k).IsSignedGauge q (σ k) univ (v k)
  add_time (k : κ) (y : Space 4) (t : ℝ) : v k (y + t • basisVec 0) = v k y
  form_eq (k : κ) (y : Space 4) (i : Fin 4) : 1 ≤ y 0 → (Φ k).form he B i y = flatForm (v k) i y

/-- **Flat models exist** for all gauges of the ends. -/
theorem IsTorusTime.exists_isFlatModel [Finite κ] (h : IsTorusTime τ Φ) (ht : IsTwist e q)
    (he : IsLocalFrameOn I E ∞ e univ) {σ : κ → Fin 3 ⊕ G → ℤˣ} {v : κ → Space 4 → ℍ[ℝ]}
    (hv : ∀ k, (Φ k).IsSignedGauge q (σ k) univ (v k))
    (hvt : ∀ (k : κ) (y : Space 4) (t : ℝ), v k (y + t • basisVec 0) = v k y) :
    ∃ B, IsFlatModel Φ he q σ v B := by
  have hS : IsOpen (slab univ) := isOpen_slab isOpen_univ
  have hq0 : ∀ g, q g ≠ 0 := fun g => norm_ne_zero_iff.1 (by simp [ht.norm_eq_one g])
  set χ : Space 4 → ℝ := fun y => Real.smoothTransition (2 * y 0 - 1) with hχ
  have hχs : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul (EuclideanSpace.proj 0 : Space 4 →L[ℝ] ℝ).contDiff).sub contDiff_const)
  have hχa : ∀ (y s : Space 4), s 0 = 0 → χ (y + s) = χ y := fun y s hs => by
    simp [hχ, hs]
  obtain ⟨B, h1, h2, h3, h4⟩ := h.exists_form ht he (J := fun _ => Ioi 0)
    (fun _ => ⟨isOpen_Ioi, subset_rfl⟩) (b := fun k i y => χ y • flatForm (v k) i y)
    (fun k i => hχs.contDiffOn.smul ((contDiffOn_flatForm hS (hv k).contDiffOn (hv k).norm_eq_one
      i).mono fun _ _ => mem_univ _))
    (fun k i => by
      have h5 := (hv k).isTwistedOn_flatForm isOpen_univ hq0 i
      refine ⟨fun y _ n => ?_, fun g y _ => ?_⟩
      · show χ _ • _ = _
        rw [hχa _ _ (torusPoint_apply_zero _), h5.isSlicePeriodic y (mem_univ _) n]
      · show χ _ • _ = _
        rw [hχa _ _ (torusPoint_apply_zero _), h5.add_step g y (mem_univ _)]
        simp)
    (fun k i y _ => by
      simp [re_flatForm hS (hv k).contDiffOn (hv k).norm_eq_one i (mem_univ (y 0))]) (B₀ := 0)
    (fun i g x => by simp) fun i x => rfl
  refine ⟨B, fun i => ⟨fun x => ?_, h2 i, h1 i⟩, hv, hvt, fun k y i hy => ?_⟩
  · rcases lt_or_ge (τ x) (1 / 2) with hx | hx
    · have h5 : ∀ᶠ z in 𝓝 x, B i z = 0 := by
        filter_upwards [h.contMDiff.continuous.continuousAt.eventually_lt_const hx] with z hz
        by_cases hz0 : ∀ k, z ∉ (Φ k).coord '' slab (Ioi 0)
        · exact h4 z hz0 i
        · push Not at hz0
          obtain ⟨k, y, hy, rfl⟩ := hz0
          rw [(Φ k).apply_coord_eq_sum (he := he) (A := B) hy]
          refine Finset.sum_eq_zero fun j _ => ?_
          have h6 : χ y = 0 := by
            have h7 : τ ((Φ k).coord y) = y 0 := h.apply_coord k hy
            rw [h7] at hz
            exact Real.smoothTransition.zero_of_nonpos (by linarith)
          rw [(h3 k y hy j).1, h6, zero_smul, smul_zero]
      exact contMDiffAt_const.congr_of_eventuallyEq h5
    · obtain ⟨k, y, hy, rfl⟩ := h.exists_coord_eq (x := x) (by linarith)
      exact (h3 k y (by show 0 < y 0; rw [hy]; linarith) i).2
  · have h5 : χ y = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    rw [(h3 k y (by show 0 < y 0; linarith) i).1, h5, one_smul]

end FurtherProofs.PropertyP
