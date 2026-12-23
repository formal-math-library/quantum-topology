/-
The curvature of the spin-c structure on a cylinder over a framed three-manifold.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Engine.LineCurvature
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Engine.OfficialCylinder
import Canon.Lemmas.SeibergWitten.Compactness.BaseRemainder
import Canon.MonopoleFloer.Configuration

/-!
# The curvature of the spinors of a vector field

On a framed three-manifold the connection on the spinors of a vector field without zeros has the
curvature of the connection on the determinant line, up to the curvature of the metric.  So this is
also the curvature of the determinant line of the spin-c structure on the cylinder.

## Main results

* `FurtherProofs.MonopoleKnot.extDeriv_sliceCover`: exterior derivatives on the slice.
* `FurtherProofs.MonopoleKnot.exists_curvatureMap_sliceSpinors`: the curvature on the slice.
* `FurtherProofs.MonopoleKnot.lineCurvature_cylinderSpinors_zero`,
  `FurtherProofs.MonopoleKnot.lineCurvature_cylinderSpinors_succ`: the curvature on the cylinder.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot
open MonopoleFloer (starCurvature)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (h0 : ∀ x, u x ≠ 0) {x : Y}

section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle (sliceCover he hu h0).toMetricFrame V} {a : Y → PiLp 2 fun _ : Fin 3 => V}

private theorem forms_read_sliceCover (b : Bool) (y : Y) (j : Fin 3) :
    F.forms.read b a y j = F.read b (fun y => a y j) y := by
  refine (F.forms_turn_apply b y (a y) j).trans ((Finset.sum_congr rfl fun m _ =>
    congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ => A j m • F.turn b y (a y m))
      (sliceCover_turn he hu h0 b y)).trans ?_)
  simp [Matrix.one_apply]
  rfl

/-- **The exterior derivative of a one-form** with values in a bundle over the slice. -/
theorem extDeriv_sliceCover (ha : F.forms.IsDiffAt a x) (i j : Fin 3) :
    F.extDeriv a i j x = F.deriv i (fun y => a y j) x - F.deriv j (fun y => a y i) x -
      ∑ m, structureFunction he i j m x • a x m := by
  obtain ⟨(b : Bool), hb⟩ := (sliceCover he hu h0).exists_mem_source x
  have h1 (j : Fin 3) : F.IsDiffAt (fun y => a y j) x := by
    refine (MetricBundle.isDiffAt_iff hb).2 ?_
    have h := (PiLp.proj 2 (fun _ : Fin 3 => V) j : _ →L[ℝ] V).mdifferentiableAt.comp x
      ((MetricBundle.isDiffAt_iff hb).1 ha)
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y =>
      (forms_read_sliceCover he hu h0 b y j).symm)
  have h2 (i j : Fin 3) : frameDeriv ((sliceCover he hu h0).toMetricFrame.gauge b) i
      (fun y => F.forms.read b a y j) x = frameDeriv e i (F.read b fun y => a y j) x :=
    congrArg₂ (fun e f => frameDeriv e i f x) (sliceCover_gauge he hu h0 b)
      (funext fun y => forms_read_sliceCover he hu h0 b y j)
  have h3 (i j : Fin 3) : ∑ p, (sliceCover he hu h0).toMetricFrame.turn b x i p •
      F.form b p x (F.forms.read b a x j) = F.form b i x (F.read b (fun y => a y j) x) := by
    refine (congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ => ∑ p, A i p •
      F.form b p x (F.forms.read b a x j)) (sliceCover_turn he hu h0 b x)).trans ?_
    rw [forms_read_sliceCover]
    simp [Matrix.one_apply]
  have h := MetricBundle.sum_turn_extDeriv hb ha i j
  refine (F.turn b x).injective ((Eq.trans ?_ h).trans ?_)
  · refine Eq.trans ?_ (congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ => ∑ p, ∑ q, (A i p * A j q) •
      F.turn b x (F.extDeriv a p q x)) (sliceCover_turn he hu h0 b x)).symm
    simp [Matrix.one_apply]
  · have h4 : ∑ m, (sliceCover he hu h0).toMetricFrame.bracket b i j m x • F.forms.read b a x m =
        F.turn b x (∑ m, structureFunction he i j m x • a x m) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_smul]
      exact congrArg₂ (· • ·) (sliceCover_bracket he hu h0 hb i j m)
        (forms_read_sliceCover he hu h0 b x m)
    rw [h2, h2, h3, h3, h4, map_sub, map_sub]
    refine Eq.trans ?_ (congrArg (· - _) (congrArg₂ (· - ·) (MetricBundle.turn_deriv hb (h1 j) i)
      (MetricBundle.turn_deriv hb (h1 i) j))).symm
    have h5 (v w z p q : V) : v - w - z + (p - q) = v + p - (w + q) - z := by abel
    exact h5 _ _ _ _ _

end

variable (x) in
/-- The curvature of the spinors of the slice. -/
theorem exists_curvatureMap_sliceSpinors (k : Fin 3) : ∃ q : ℍ[ℝ], ∀ p,
    (sliceSpinors he hu h0).toMetricBundle.curvatureMap (k + 1) (k + 2) x p =
      q * p + (starCurvature he u 0 x k / 2) • phase Complex.I p := by
  set F := (sliceSpinors he hu h0).toMetricBundle
  set S : Fin 3 → Y → ℍ[ℝ] := SeibergWitten.spinCoeff he with hS
  set B : Fin 3 → Y → ℍ[ℝ] := SeibergWitten.baseConnection he u with hB
  have hn := SeibergWitten.contMDiff_direction he u hu h0
  have hn1 (x : Y) : SeibergWitten.direction he u x 0 ^ 2 + SeibergWitten.direction he u x 1 ^ 2 +
      SeibergWitten.direction he u x 2 ^ 2 = 1 := by
    rw [← SeibergWitten.sum_direction_sq he u (h0 x), Fin.sum_univ_three]
  obtain ⟨r, hr, h⟩ := exists_toSpinor_eq he hu h0 x
  refine ⟨SeibergWitten.leftCurvature (fun i j m => structureFunction he i j m x) (S · x)
    (fun i j => frameDeriv e i (S j) x) k, fun p => ?_⟩
  obtain ⟨p₀, hp⟩ : ∃ p₀ : ℍ[ℝ], p₀ * r = p :=
    ⟨p * star (r : ℍ[ℝ]), by rw [mul_assoc, Unitary.star_mul_self_of_mem r.2, mul_one]⟩
  set Ψ : Fin 3 → Y → ℍ[ℝ] := fun j y => (1 / 2 : ℝ) • (S j y * p₀) + p₀ * B j y with hΨ
  set s := toSpinor he hu h0 fun _ => p₀
  have hs : F.IsSmooth s := (isSmooth_toSpinor he hu h0).2 contMDiff_const
  have hS1 (j : Fin 3) : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (S j) x :=
    (SeibergWitten.contMDiff_spinCoeff j).mdifferentiableAt (by simp)
  have hB1 (j : Fin 3) : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (B j) x :=
    (SeibergWitten.contMDiff_baseConnection hn j).mdifferentiableAt (by simp)
  have h1 (j : Fin 3) : F.deriv j s = toSpinor he hu h0 (Ψ j) := by
    funext y
    refine (deriv_toSpinor he hu h0 mdifferentiableAt_const j).trans
      (congrArg (fun Φ => toSpinor he hu h0 Φ y) (funext fun y => ?_))
    rw [SeibergWitten.spinorDeriv_eq_covariantJet, SeibergWitten.covariantJet, frameDeriv_fun_const]
    simp [hΨ, hS, hB]
  have h2 (i j : Fin 3) : F.deriv i (F.deriv j s) x = ((1 / 2 : ℝ) • (frameDeriv e i (S j) x * p₀) +
      p₀ * frameDeriv e i (B j) x + (1 / 2 : ℝ) • (S i x * Ψ j x) + Ψ j x * B i x) * r := by
    have h2 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (Ψ j) x :=
      (((hS1 j).mul mdifferentiableAt_const).const_smul (1 / 2 : ℝ)).add
        (mdifferentiableAt_const.mul (hB1 j))
    have h3 : frameDeriv e i (Ψ j) x =
        (1 / 2 : ℝ) • (frameDeriv e i (S j) x * p₀) + p₀ * frameDeriv e i (B j) x :=
      (frameDeriv_fun_add e i (f := fun y => (1 / 2 : ℝ) • (S j y * p₀)) (g := fun y => p₀ * B j y)
        (((hS1 j).mul mdifferentiableAt_const).const_smul (1 / 2 : ℝ))
        (mdifferentiableAt_const.mul (hB1 j))).trans (congrArg₂ (· + ·)
          (frameDeriv_clm_apply e i ((1 / 2 : ℝ) • (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip p₀)
            (hS1 j)) (frameDeriv_clm_apply e i (ContinuousLinearMap.mul ℝ ℍ[ℝ] p₀) (hB1 j)))
    rw [h1]
    refine (deriv_toSpinor he hu h0 h2 i).trans ((h _).trans (congrArg (· * (r : ℍ[ℝ])) ?_))
    rw [SeibergWitten.spinorDeriv_eq_covariantJet, SeibergWitten.covariantJet, h3]
    simp [hS, hB]
  have h3 := MetricBundle.extDeriv_gradient (hs.isSmoothAt x) (k + 1) (k + 2)
  rw [extDeriv_sliceCover he hu h0 ((MetricBundle.isSmooth_gradient hs).isDiffAt x)] at h3
  have h4 := SeibergWitten.baseRemainder_eq_zero hn hn1 k x
  have h5 : s x = p := (h _).trans hp
  have h6 (m : Fin 3) : F.gradient s x m = Ψ m x * r := (congrFun (h1 m) x).trans (h _)
  have h7 : phase Complex.I p = -(p₀ * SeibergWitten.imQ (SeibergWitten.direction he u x) * r) := by
    rw [← hp, phase_apply, mul_assoc p₀, hr, mul_neg, ← mul_assoc]
  have h8 : starCurvature he u 0 x k = SeibergWitten.curvature he u x 0 0 (k + 1) (k + 2) := by
    simp only [starCurvature, Pi.zero_apply, frameDeriv_fun_const]
    rfl
  rw [← h5, ← h3, h5, h7, h8, ← hp]
  refine (congrArg₂ (· - ·) (congrArg₂ (· - ·) (h2 (k + 1) (k + 2)) (h2 (k + 2) (k + 1)))
    (Finset.sum_congr rfl fun m _ => congrArg (_ • ·) (h6 m))).trans ?_
  have h9 := congrArg (p₀ * · * (r : ℍ[ℝ])) h4
  simp only [SeibergWitten.baseRemainder, SeibergWitten.rightCurvature, Fin.sum_univ_three,
    mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_zero,
    zero_mul] at h9
  simp only [hΨ, SeibergWitten.leftCurvature, Fin.sum_univ_three, mul_add, add_mul,
    sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc]
  linear_combination (norm := module) h9

variable {p : ℝ × Y}

/-- The curvature of the determinant line in the direction of the line. -/
theorem lineCurvature_cylinderSpinors_zero (k : Fin 3) :
    (cylinderSpinors he hu h0).lineCurvature 0 k.succ p = 0 := by
  have h : (cylinderSpinors he hu h0).plus.curvatureMap 0 k.succ p = 0 :=
    (sliceSpinors he hu h0).toMetricBundle.curvatureMap_cylinder_zero k
  rw [SpincBundle.lineCurvature, h]
  simp

/-- **The curvature of the determinant line.** -/
theorem lineCurvature_cylinderSpinors_succ (k : Fin 3) :
    (cylinderSpinors he hu h0).lineCurvature (k + 1).succ (k + 2).succ p =
      starCurvature he u 0 p.2 k / 2 := by
  obtain ⟨q, hq⟩ := exists_curvatureMap_sliceSpinors he hu h0 p.2 k
  have h : (cylinderSpinors he hu h0).plus.curvatureMap (k + 1).succ (k + 2).succ p = _ :=
    (sliceSpinors he hu h0).toMetricBundle.curvatureMap_cylinder_succ (k + 1) (k + 2)
  exact SpincBundle.lineCurvature_eq fun p => by rw [h, hq]

end FurtherProofs.MonopoleKnot
