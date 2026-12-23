/-
Periodic matrices of positive determinant up to homotopy.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.NeckFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.RotationLift
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.UnitHomotopy

/-!
# Matrices over a torus

A smooth matrix of positive determinant over the product of a torus and a vector space is homotopic
to a standard one, the rotation of a plane by an angle which is linear on the torus.

## Main definitions

* `FurtherProofs.PropertyP.planeTurn θ`: the rotation of the plane of the last two coordinates.

## Main results

* `FurtherProofs.PropertyP.exists_planeTurn_path`
-/

open scoped ContDiff Quaternion Matrix
open Set Metric InnerProductSpace Manifold.ClosedBall

noncomputable section

namespace FurtherProofs.PropertyP

/-- The rotation of the plane of the last two coordinates by the angle `θ`. -/
def planeTurn (θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, Real.cos θ, -Real.sin θ; 0, 0, Real.sin θ, Real.cos θ]

theorem planeTurn_zero : planeTurn 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [planeTurn]

theorem planeTurn_mul (θ θ' : ℝ) : planeTurn θ * planeTurn θ' = planeTurn (θ + θ') := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [planeTurn, Matrix.mul_apply, Fin.sum_univ_four, Real.cos_add, Real.sin_add] <;> ring

/-- The unit quaternion of half the angle. -/
@[simps]
def halfTurn (θ : ℝ) : ℍ[ℝ] := ⟨Real.cos (θ / 2), Real.sin (θ / 2), 0, 0⟩

theorem pairTurn_halfTurn (θ : ℝ) : pairTurn (halfTurn θ) (halfTurn θ) = planeTurn θ := by
  have h1 : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
    rw [← Real.cos_two_mul']
    ring_nf
  have h2 : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    rw [← Real.sin_two_mul]
    ring_nf
  have h3 := Real.sin_sq_add_cos_sq (θ / 2)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pairTurn, leftMatrix, rightMatrix, planeTurn, Matrix.mul_apply, Fin.sum_univ_four, h1,
      h2] <;> linarith

theorem norm_halfTurn (θ : ℝ) : ‖halfTurn θ‖ = 1 := by
  have h : Quaternion.normSq (halfTurn θ) = 1 := by
    rw [Quaternion.normSq_def', halfTurn]
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  rw [Quaternion.normSq_eq_norm_mul_self] at h
  nlinarith [norm_nonneg (halfTurn θ)]

theorem contDiff_halfTurn : ContDiff ℝ ∞ halfTurn := by
  have h (θ) : halfTurn θ = Real.cos (θ / 2) • 1 + Real.sin (θ / 2) • halfTurn Real.pi := by
    ext <;> simp
  rw [funext h]
  fun_prop

/-- A full turn changes the sign of the quaternion. -/
theorem halfTurn_add (θ : ℝ) : halfTurn (θ + 2 * Real.pi) = -halfTurn θ := by
  have h : (θ + 2 * Real.pi) / 2 = θ / 2 + Real.pi := by ring
  rw [halfTurn, h, Real.cos_add_pi, Real.sin_add_pi]
  ext <;> simp

theorem pairTurn_neg (u v : ℍ[ℝ]) : pairTurn (-u) (-v) = pairTurn u v := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pairTurn, leftMatrix, rightMatrix, Matrix.mul_apply, Fin.sum_univ_four]

section Matrices

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

/-- The Gram–Schmidt process for the rows of matrices of positive determinant. -/
theorem exists_rotation {M : V → Matrix (Fin n) (Fin n) ℝ}
    (hM : ∀ i j, ContDiff ℝ ∞ fun x => M x i j) (hdet : ∀ x, 0 < (M x).det) :
    ∃ Q : V → Matrix (Fin n) (Fin n) ℝ,
      (∀ i j, ContDiff ℝ ∞ fun x => Q x i j) ∧
      (∀ x, Q x ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) ∧
      (∀ x, ∀ s ∈ Icc (0 : ℝ) 1, 0 < ((1 - s) • Q x + s • M x).det) ∧
      ∀ x y, M x = M y → Q x = Q y := by
  let w : V → Fin n → EuclideanSpace ℝ (Fin n) := fun x i => WithLp.toLp 2 (M x i)
  have hw (x) : w x ∈ PositiveFrames n := mem_positiveFrames_iff.2 (hdet x)
  have hw1 : ContDiff ℝ ∞ w := contDiff_pi.2 fun i =>
    (EuclideanSpace.equiv (Fin n) ℝ).symm.contDiff.comp (contDiff_pi.2 fun j => hM i j)
  have h1 (x) (s) (hs : s ∈ Icc (0 : ℝ) 1) :
      0 < ((1 - s) • (Matrix.of fun i j => gramSchmidtNormed ℝ (w x) i j) + s • M x).det := by
    have h2 := PositiveFrames.lineMap_gramSchmidtNormed_mem (hw x) (s := 1 - s)
      (by linarith [hs.2]) (by linarith [hs.1])
    refine lt_of_lt_of_eq (mem_positiveFrames_iff.1 h2) (congrArg Matrix.det ?_)
    ext i j
    simp [w, add_comm]
  refine ⟨fun x => Matrix.of fun i j => gramSchmidtNormed ℝ (w x) i j, fun i j => ?_, fun x => ?_,
    h1, fun x y h => ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun x => ?_
    have h2 := (contDiffAt_gramSchmidtNormed
      (PositiveFrames.linearIndependent_and_span_eq_top (hw x)).1 i).comp x hw1.contDiffAt
    exact (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp x h2
  · exact gramSchmidtNormed_mem (hw x)
  · simp only [w, h]

end Matrices

section Torus

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- The angle on the torus with the degrees `ε`. -/
def torusAngle (ε : Fin 2 → ZMod 2) (s : Fin 2 → ℝ) : ℝ := 2 * Real.pi * ∑ i, (ε i).val * s i

theorem torusAngle_add (ε : Fin 2 → ZMod 2) (s : Fin 2 → ℝ) (i : Fin 2) :
    torusAngle ε (s + Pi.single i 1) = torusAngle ε s + if ε i = 0 then 0 else 2 * Real.pi := by
  have h : ((ε i).val : ℝ) = if ε i = 0 then 0 else 1 := by
    rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) (ε i) with h | h <;> simp [h, ZMod.val_one]
  simp only [torusAngle, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp), Pi.single_eq_same, mul_one, h]
  split_ifs <;> simp

omit [NormedSpace ℝ B] in
/-- A function with the unit vectors as periods has all integral vectors as periods. -/
theorem periodic_int {X : Type*} {f : (Fin 2 → ℝ) × B → X}
    (hf : ∀ i, Function.Periodic f (Pi.single i 1, 0)) (n : Fin 2 → ℤ) :
    Function.Periodic f (fun i => (n i : ℝ), 0) := by
  have h : ((fun i => (n i : ℝ), 0) : (Fin 2 → ℝ) × B) =
      n 0 • (Pi.single 0 1, 0) + n 1 • (Pi.single 1 1, 0) := by
    refine Prod.ext (funext fun i => ?_) (by simp)
    fin_cases i <;> simp
  rw [h]
  exact ((hf 0).zsmul _).add_period ((hf 1).zsmul _)

/-- **Matrices over a torus.**  A smooth matrix of positive determinant which is periodic in two
variables is homotopic to a rotation of a plane by an angle which is linear in these variables. -/
theorem exists_planeTurn_path {M : (Fin 2 → ℝ) × B → Matrix (Fin 4) (Fin 4) ℝ}
    (hM : ∀ i j, ContDiff ℝ ∞ fun x => M x i j) (hdet : ∀ x, 0 < (M x).det)
    (hper : ∀ i, Function.Periodic M (Pi.single i 1, 0)) :
    ∃ (ε : Fin 2 → ZMod 2) (γ : ℝ × (Fin 2 → ℝ) × B → Matrix (Fin 4) (Fin 4) ℝ),
      (∀ i j, ContDiff ℝ ∞ fun p => γ p i j) ∧ (∀ p, 0 < (γ p).det) ∧
      (∀ x, γ (0, x) = planeTurn (torusAngle ε x.1)) ∧ (∀ x, γ (1, x) = M x) ∧
      ∀ t i, Function.Periodic (fun x => γ (t, x)) (Pi.single i 1, 0) := by
  obtain ⟨Q, hQ, hQ1, hQM, hQper⟩ := exists_rotation hM hdet
  obtain ⟨u, v, hu, hv, hu1, huv⟩ := exists_pairTurn_eq hQ hQ1
  -- the signs
  have h1 (i) : ∃ m : ZMod 2, ∀ x,
      u (x + (Pi.single i 1, 0)) = (if m = 0 then (1 : ℝ) else -1) • u x ∧
      (v (x + (Pi.single i 1, 0)) : ℍ[ℝ]) = (if m = 0 then (1 : ℝ) else -1) • (v x : ℍ[ℝ]) := by
    have hv' : Continuous v := continuous_induced_rng.2 hv.continuous
    rcases forall_eq_or_forall_eq_neg_of_pairTurn_eq hu1 (fun x => hu1 (x + (Pi.single i 1, 0))) hv'
      (hv'.comp (continuous_add_const (Pi.single i 1, 0))) (fun x => by
        simp only [Function.comp_apply, huv]
        exact hQper _ _ (hper i x)) with h | h
    · refine ⟨0, fun x => ?_⟩
      simpa using ⟨(h x).1, congrArg Subtype.val (h x).2⟩
    · refine ⟨1, fun x => ?_⟩
      simpa using ⟨(h x).1, congrArg Subtype.val (h x).2⟩
  choose ε hε using h1
  let p : (Fin 2 → ℝ) × B → ℍ[ℝ] := fun x => halfTurn (torusAngle ε x.1)
  have hp1 (x) : ‖p x‖ = 1 := norm_halfTurn _
  have hp : ContDiff ℝ ∞ p := contDiff_halfTurn.comp (by unfold torusAngle; fun_prop)
  have hpε (i x) : p (x + (Pi.single i 1, 0)) = (if ε i = 0 then (1 : ℝ) else -1) • p x := by
    simp only [p, Prod.fst_add, torusAngle_add]
    split_ifs <;> simp [halfTurn_add]
  -- the periodic parts
  have h2 {w : (Fin 2 → ℝ) × B → ℍ[ℝ]} (hw : ContDiff ℝ ∞ w) (hw1 : ∀ x, ‖w x‖ = 1)
      (hwε : ∀ i x, w (x + (Pi.single i 1, 0)) = (if ε i = 0 then (1 : ℝ) else -1) • w x) :
      ∃ H : ℝ × (Fin 2 → ℝ) × B → ℍ[ℝ], ContDiff ℝ ∞ H ∧ (∀ p, ‖H p‖ = 1) ∧
        (∀ x, H (0, x) = 1) ∧ (∀ x, H (1, x) * p x = w x) ∧
        ∀ t i x, H (t, x + (Pi.single i 1, 0)) = H (t, x) := by
    have hper {x} (i) : w (x + (Pi.single i 1, 0)) * star (p (x + (Pi.single i 1, 0))) =
        w x * star (p x) := by
      rw [hwε, hpε]
      split_ifs <;> simp
    obtain ⟨H, h3, h4, h5, h6, h7⟩ := exists_unit_homotopy (A := Fin 2 → ℝ) (B := B) (by simp)
      (hw.mul (LinearTransport.contDiff_quaternion_star.comp hp)) fun x => by
        simp only [Function.comp_apply]
        rw [norm_mul, norm_star, hw1, hp1, one_mul]
    refine ⟨H, h3, h4, h5, fun x => ?_, fun t i x => ?_⟩
    · rw [h6, Function.comp_apply, mul_assoc, star_mul_self_of_norm_eq_one (hp1 x), mul_one]
    · have h8 := h7 (x.1 + Pi.single i 1) x.1 (fun b => by
        simpa using hper (x := (x.1, b)) i) t x.2
      simpa [Prod.add_def] using h8
  obtain ⟨H, hH, hH1, hH2, hH3, hH4⟩ := h2 hu hu1 fun i x => (hε i x).1
  obtain ⟨K, hK, hK1, hK2, hK3, hK4⟩ := h2 hv (fun x => norm_eq_of_mem_sphere _)
    fun i x => (hε i x).2
  obtain ⟨α, β, hα, hβ', hα0, hα1, hβ0, hβ1, hβ, h⟩ := exists_steps
  refine ⟨ε, fun q => (1 - β q.1) • pairTurn (H (α q.1, q.2) * p q.2) (K (α q.1, q.2) * p q.2) +
    β q.1 • M q.2, fun i j => ?_, fun q => ?_, fun x => ?_, fun x => ?_, fun t i x => ?_⟩
  · have h3 : ContDiff ℝ ∞ fun q : ℝ × (Fin 2 → ℝ) × B =>
        (H (α q.1, q.2) * p q.2, K (α q.1, q.2) * p q.2) := by fun_prop
    have h4 := (contDiff_pairTurn i j).comp h3
    exact ((contDiff_const.sub (hβ'.comp contDiff_fst)).mul h4).add
      ((hβ'.comp contDiff_fst).mul ((hM i j).comp contDiff_snd))
  · rcases h q.1 with hq | hq
    · simp [hq, det_pairTurn, hH1, hK1, hp1]
    · simp only [hq, hH3, hK3, huv]
      exact hQM _ _ (hβ _)
  · simp [hα0, hβ0, hH2, hK2, p, pairTurn_halfTurn]
  · simp [hβ1]
  · simp only [hH4, hK4, hpε, hper i x]
    split_ifs
    · simp only [one_smul]
    · simp only [neg_smul, one_smul, mul_neg, pairTurn_neg]

end Torus

end FurtherProofs.PropertyP
