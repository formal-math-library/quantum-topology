/-
Symmetries of the integrals of diagrams on a moving line.
-/
import Canon.Lemmas.Jacobi.Invariance.FaceAnomalous

/-!
# The anomaly in even degrees

A mirror through the line keeps the legs of a diagram on the line and reflects its trivalent
vertices.  It reverses every factor of the product of the direction forms, the coordinates of every
trivalent vertex and one of the two turns of the line.  So the number of a diagram with `2 n`
vertices is `(-1) ^ (n + 1)` times itself, and it vanishes for even `n`.  Rotations show that all
lines contribute alike.

## Main results

* `FurtherTheory.KnotAnomaly.anomalyIntegral_eq_zero_of_even`
* `FurtherTheory.KnotAnomaly.bottTaubesAnomalyTerm_eq_zero_of_even`
* `FurtherTheory.KnotAnomaly.anomalyIntegral_eq_fibre`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set

noncomputable section

namespace FurtherTheory.KnotAnomaly

open Jacobi Jacobi.Invariance
open Jacobi.Convergence renaming Space → Vec
open Jacobi.Convergence (edgeVelocity pairForm_apply tripleDet)

variable {t m : ℕ} {D : Diagram (Fin t) (Fin (m + 2))}
  {T : Finset (HalfEdge (Fin t) (Fin (m + 2)))}

/-- An isometry carries the product of the direction forms along, up to its determinant for every
edge and for every trivalent vertex. -/
theorem det_pow_mul_lineValue_map (hT : D.IsEdgeDirection T) (R : Vec ≃ₗᵢ[ℝ] Vec) (n : Vec)
    (σ : Fin (m + 2) → ℝ) (z : Fin t → Vec) (a b : Vec) :
    LinearMap.det R.toLinearMap ^ t *
        lineValue D T (R n) σ (fun i => R (z i)) (R a) (R b) =
      LinearMap.det R.toLinearMap ^ T.card * lineValue D T n σ z a b := by
  set f : Convergence.Config t (m + 2) →ₗ[ℝ] Convergence.Config t (m + 2) :=
    (LinearMap.id).prodMap (LinearMap.pi fun i => R.toLinearMap.comp (LinearMap.proj i)) with hf
  have hdet : LinearMap.det f = LinearMap.det R.toLinearMap ^ t := by
    rw [hf, LinearMap.det_prodMap, LinearMap.det_id, one_mul, LinearMap.det_pi]
    simp
  have hp : linePlace (R n) σ (fun i => R (z i)) = R ∘ linePlace n σ z := by
    funext v; rcases v with v | u <;> simp [linePlace]
  have hflow : ∀ c v, lineFlow (R n) σ (R a) (R b) (f c) v = R (lineFlow n σ a b c v) := fun c v => by
    rcases v with v | k
    · simp [lineFlow, f]
    · by_cases hk : k = 0 ∨ k = Fin.last (m + 1) <;> simp [lineFlow, f, hk]
  have hS : ∀ X A B : Vec, Manifold.solidAngleForm (R X) ![R A, R B] =
      LinearMap.det R.toLinearMap * Manifold.solidAngleForm X ![A, B] := fun X A B => by
    rw [Convergence.solidAngleForm_eq, Convergence.solidAngleForm_eq, R.norm_map, ← mul_div_assoc]
    congr 1
    exact tripleDet_map R.toLinearMap X A B
  have key := Convergence.pairForm_comp (Convergence.pair_involutive D)
    (Convergence.mem_iff_pair_notMem hT) (lineDiff D (R n) σ fun i => R (z i))
    (fun h => (edgeVelocity D h).comp (lineFlow (R n) σ (R a) (R b))) Convergence.configBasis f
  rw [hdet] at key
  rw [lineValue_eq hT, lineValue_eq hT]
  simp only [lineForm, AlternatingMap.smul_apply, pairForm_apply, LinearMap.comp_apply,
    lineFlow_configBasis, smul_eq_mul] at key ⊢
  rw [mul_left_comm, ← key, mul_left_comm (LinearMap.det R.toLinearMap ^ T.card)]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [mul_left_comm (LinearMap.det R.toLinearMap ^ T.card), ← Finset.prod_const,
    ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun h _ => ?_
  rw [show lineDiff D (R n) σ (fun i => R (z i)) h = R (lineDiff D n σ z h) by
    simp [lineDiff, hp], ← hS]
  simp [edgeVelocity, hflow, lineFlow_configBasis]

/-- The mirror through the first and the third axis. -/
def mirror : Vec ≃ₗᵢ[ℝ] Vec :=
  LinearIsometryEquiv.piLpCongrRight 2 fun i : Fin 3 =>
    if i = 1 then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ

theorem mirror_apply (x : Vec) : mirror x = !₂[x 0, -x 1, x 2] := by
  ext i
  fin_cases i <;> simp [mirror]

theorem det_mirror : LinearMap.det mirror.toLinearMap = -1 := by
  have h := tripleDet_map mirror.toLinearMap (EuclideanSpace.single 0 1)
    (EuclideanSpace.single 1 1) (EuclideanSpace.single 2 1)
  simpa [mirror_apply, tripleDet] using h.symm

/-- The numbers of edges and of vertices of a diagram. -/
theorem two_mul_card_edgeDirection {s : ℕ} {D : Diagram (Fin t) (Fin s)}
    {T : Finset (HalfEdge (Fin t) (Fin s))} (hT : D.IsEdgeDirection T) :
    2 * T.card = 3 * t + s := by
  have h : Tᶜ.card = T.card := by
    refine Finset.card_nbij' D.pair D.pair (fun h hh => ?_) (fun h hh => ?_) (fun h _ => ?_)
      fun h _ => ?_
    · have := (hT h).not.1 (by simpa using hh)
      simpa using this
    · simpa using (hT h).1 (by simpa using hh)
    · exact D.pair_pair h
    · exact D.pair_pair h
  have h' := Finset.card_add_card_compl T
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h'
  omega

/-- The mirror on the places of the trivalent vertices. -/
def mirrorVertices (t m : ℕ) : (Fin m → ℝ) × (Fin t → Vec) ≃ᵐ (Fin m → ℝ) × (Fin t → Vec) :=
  (MeasurableEquiv.refl _).prodCongr
    (MeasurableEquiv.piCongrRight fun _ => mirror.toHomeomorph.toMeasurableEquiv)

theorem measurePreserving_mirrorVertices : MeasurePreserving (mirrorVertices t m) :=
  (MeasurePreserving.id volume).prod (volume_preserving_pi fun _ => mirror.measurePreserving)

/-- The form on the first axis at the mirror image of a configuration. -/
theorem axisIntegrand_mirrorVertices (D : Diagram (Fin t) (Fin (m + 2))) {n : ℕ}
    (hn : t + (m + 2) = 2 * n) (p : (Fin m → ℝ) × (Fin t → Vec)) :
    axisIntegrand D (mirrorVertices t m p) = (-1) ^ (n + 1) * axisIntegrand D p := by
  have haxis : mirror axis = axis := by
    ext i; fin_cases i <;> simp [mirror_apply, axis]
  have hinj : Function.Injective (linePlace axis (Diagram.lineParameter p.1)
      fun i => mirror (p.2 i)) ↔
      Function.Injective (linePlace axis (Diagram.lineParameter p.1) p.2) := by
    have e : (linePlace axis (Diagram.lineParameter p.1) fun i => mirror (p.2 i)) =
        mirror ∘ linePlace axis (Diagram.lineParameter p.1) p.2 := by
      funext v; rcases v with v | u <;> simp [linePlace, haxis]
    rw [e]
    exact mirror.injective.of_comp_iff _
  have hval : standardLineValue D D.edgeTails (Diagram.lineParameter p.1)
      (fun i => mirror (p.2 i)) =
        (-1) ^ (n + 1) * standardLineValue D D.edgeTails (Diagram.lineParameter p.1) p.2 := by
    have hT := isEdgeDirection_edgeTails D
    have hcard : D.edgeTails.card = t + n := by
      have := two_mul_card_edgeDirection hT
      omega
    have h0 := lineValue_linear_left hT axis (Diagram.lineParameter p.1)
      (fun i => mirror (p.2 i)) (-1) 0 0 (EuclideanSpace.single 2 1)
    have h1 := lineValue_linear_left hT axis (Diagram.lineParameter p.1)
      (fun i => mirror (p.2 i)) (-1) (EuclideanSpace.single 1 1) 0 (EuclideanSpace.single 2 1)
    rw [smul_zero, add_zero] at h0
    have h2 := det_pow_mul_lineValue_map hT mirror axis (Diagram.lineParameter p.1) p.2
      (EuclideanSpace.single 1 1) (EuclideanSpace.single 2 1)
    have e1 : mirror (EuclideanSpace.single 1 1) = (-1 : ℝ) • EuclideanSpace.single 1 1 + 0 := by
      ext i; fin_cases i <;> simp [mirror_apply]
    have e2 : mirror (EuclideanSpace.single 2 1) = EuclideanSpace.single 2 1 := by
      ext i; fin_cases i <;> simp [mirror_apply]
    rw [haxis, e1, e2, h1, det_mirror, hcard, pow_add, mul_assoc] at h2
    have h3 := mul_left_cancel₀ (pow_ne_zero t (by norm_num : (-1 : ℝ) ≠ 0)) h2
    show lineValue D D.edgeTails axis _ _ _ _ = _ * lineValue D D.edgeTails axis _ _ _ _
    rw [pow_succ]
    linarith
  have hp : mirrorVertices t m p = (p.1, fun i => mirror (p.2 i)) := rfl
  rw [hp, axisIntegrand]
  by_cases h : StrictMono (Diagram.lineParameter p.1) ∧
      Function.Injective (linePlace axis (Diagram.lineParameter p.1) p.2)
  · rw [indicator_of_mem (by exact ⟨h.1, hinj.2 h.2⟩), indicator_of_mem (by exact h), hval]
  · rw [indicator_of_notMem fun h' => h ⟨h'.1, hinj.1 h'.2⟩, indicator_of_notMem (by exact h),
      mul_zero]

/-- The number of a diagram with `2 n` vertices on the line is `(-1) ^ (n + 1)` times itself, so
for even `n` it is zero. -/
theorem anomalyIntegral_eq_zero_of_even (D : Diagram (Fin t) (Fin (m + 2))) {n : ℕ}
    (hn : t + (m + 2) = 2 * n) (he : Even n) : D.anomalyIntegral = 0 := by
  have h := measurePreserving_mirrorVertices.integral_comp' (axisIntegrand D)
  simp only [axisIntegrand_mirrorVertices D hn, pow_succ, he.neg_one_pow, one_mul,
    neg_mul, integral_neg] at h
  rw [anomalyIntegral_eq]
  have : ∫ p, axisIntegrand D p = 0 := by linarith
  rw [this, mul_zero]

/-- The terms of even degree of the anomaly vanish. -/
theorem bottTaubesAnomalyTerm_eq_zero_of_even (k : Type*) [Field k] [CharZero k] [Algebra ℝ k]
    {n : ℕ} (he : Even n) : bottTaubesAnomalyTerm k n = 0 := by
  refine Finset.sum_eq_zero fun m hm => ?_
  rw [Finset.mem_range] at hm
  rw [anomalyPart, finsum_mem_eq_zero_of_forall_eq_zero fun D _ => by
    rw [anomalyIntegral_eq_zero_of_even D (n := n) (by omega) he, map_zero, zero_smul], smul_zero]

/-- Every line contributes alike: the number of a diagram is the area of the sphere times the
integral over the configurations on one line, for one unit of area there. -/
theorem anomalyIntegral_eq_fibre (D : Diagram (Fin t) (Fin (m + 2))) {q : ℝ × ℝ}
    (hq : q ∈ Ioo 0 Real.pi ×ˢ Ioo 0 (2 * Real.pi)) :
    D.anomalyIntegral = 4 * Real.pi *
      ((Real.sin q.1)⁻¹ * ∫ p in {p | (q, p) ∈ D.anomalyDomain}, D.anomalyDensity (q, p)) := by
  have hs : Real.sin q.1 ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hq.1.1 hq.1.2).ne'
  obtain ⟨R, hRn, hR⟩ := exists_directionFrame q
  have h := integral_comp_scale one_pos one_pos R hR (axisIntegrand D)
  have hm : MeasurableSet {p : (Fin m → ℝ) × (Fin t → Vec) | (q, p) ∈ D.anomalyDomain} :=
    (measurableSet_anomalyDomain D).preimage measurable_prodMk_left
  rw [anomalyIntegral_eq, ← h.1, ← integral_indicator hm, ← integral_const_mul (Real.sin q.1)⁻¹]
  refine congrArg _ (integral_congr_ae (Filter.Eventually.of_forall fun p => ?_))
  have e := indicator_anomalyDomain D (q, p) R hRn hR
  rw [indicator_of_mem hq] at e
  show _ = (Real.sin q.1)⁻¹ * D.anomalyDomain.indicator D.anomalyDensity (q, p)
  rw [e, inv_mul_cancel_left₀ hs]

end FurtherTheory.KnotAnomaly
