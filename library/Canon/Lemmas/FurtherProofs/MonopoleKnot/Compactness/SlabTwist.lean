/-
The terms of order zero of the covariant derivatives of pairs on a cylinder.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.PathLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Local.SobolevProduct
import Canon.Lemmas.SeibergWitten.Cylinder.Stretch.SpinorMaximum

/-!
# Covariant derivatives on a cylinder

The covariant derivative of a pair of a one-form and a spinor on the cylinder `ℝ × Y`, for a
connection with the components `A`, is the derivative along the frame and a term of order zero,
which acts on the spinor.

## Main definitions

* `FurtherProofs.MonopoleKnot.slabTwist he u A y v k`: the term of order zero.

## Main results

* `FurtherProofs.MonopoleKnot.inner_slabTwist`: it preserves the scalar product.
* `FurtherProofs.MonopoleKnot.exists_norm_slabTwist_le`: its size.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory SeibergWitten
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- The norm does not grow without the time component. -/
theorem norm_fieldToPair_pairToField_le (v : PairSpace) : ‖fieldToPair (pairToField v)‖ ≤ ‖v‖ := by
  have h : fieldToPair (pairToField v) =
    WithLp.toLp 2 (WithLp.toLp 2 (Fin.cons 0 fun i => v.fst i.succ), v.snd) := rfl
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  simp [h, WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ (n := 3),
    sq_nonneg]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}

/-- The components of the derivatives of a pair. -/
theorem frameDeriv_pairSpace {G : ℝ × Y → PairSpace}
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, PairSpace) ∞ G) (k : Fin 4) (p : ℝ × Y) :
    (∀ i, (frameDeriv (cylinderFrame e) k G p).fst i =
      frameDeriv (cylinderFrame e) k (fun q => (G q).fst i) p) ∧
    (frameDeriv (cylinderFrame e) k G p).snd =
      frameDeriv (cylinderFrame e) k (fun q => (G q).snd) p :=
  ⟨fun i => (frameDeriv_clm_apply (cylinderFrame e) k
    ((PiLp.proj 2 (fun _ : Fin 4 => ℝ) i).comp (WithLp.fstL 2 ℝ (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ]))
      (hG.mdifferentiableAt (by simp))).symm,
    (frameDeriv_clm_apply (cylinderFrame e) k
      (WithLp.sndL 2 ℝ (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ]) (hG.mdifferentiableAt (by simp))).symm⟩

variable [IsManifold (𝓡 3) ∞ Y] (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x)

/-- The covariant derivative of a pair along the `k`-th direction of the cylinder, for the
connection with the components `A`, less the derivative. -/
def slabTwist (A : PiLp 2 fun _ : Fin 4 => ℝ) (y : Y) (v : PairSpace) (k : Fin 4) : PairSpace :=
  WithLp.toLp 2 (0,
    (1 / 2 : ℝ) • ((Fin.cons 0 fun i => spinCoeff he i y : Fin 4 → ℍ[ℝ]) k * v.snd) +
      v.snd * ((Fin.cons 0 fun i => baseConnection he u i y : Fin 4 → ℍ[ℝ]) k -
        (A k / 2) • imQ (direction he u y)))

variable {he u} (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
include hdir

/-- The covariant derivative preserves the scalar product. -/
theorem inner_slabTwist
    (hn : ∀ x, direction he u x 0 ^ 2 + direction he u x 1 ^ 2 + direction he u x 2 ^ 2 = 1)
    (A : PiLp 2 fun _ : Fin 4 => ℝ) (y : Y) (v : PairSpace) (k : Fin 4) :
    ⟪v, slabTwist he u A y v k⟫ = 0 := by
  have h1 : ((Fin.cons 0 fun i => spinCoeff he i y : Fin 4 → ℍ[ℝ]) k).re = 0 :=
    Fin.cases rfl (fun i => rfl) k
  have h2 : ((Fin.cons 0 fun i => baseConnection he u i y : Fin 4 → ℍ[ℝ]) k -
      (A k / 2) • imQ (direction he u y)).re = 0 := by
    refine Fin.cases ?_ (fun i => ?_) k
    · simp [imQ_re]
    · simp [imQ_re, ((direction_relations hdir hn y).2 i).2]
  have h3 := inner_covariantJet (S := fun _ => _) (P := fun _ => _) (fun _ => h1) (fun _ => h2)
    v.snd 0 0
  simpa [covariantJet, slabTwist, WithLp.prod_inner_apply] using h3

/-- The coefficients are continuous. -/
theorem continuous_slabCoeff (k : Fin 4) :
    Continuous (fun y => (Fin.cons 0 fun i => spinCoeff he i y : Fin 4 → ℍ[ℝ]) k) ∧
      Continuous (fun y => (Fin.cons 0 fun i => baseConnection he u i y : Fin 4 → ℍ[ℝ]) k) ∧
      Continuous fun y => imQ (direction he u y) :=
  ⟨Fin.cases continuous_const (fun i => (contMDiff_spinCoeff i).continuous) k,
    Fin.cases continuous_const (fun i => (contMDiff_baseConnection hdir i).continuous) k,
    imQCLM.continuous.comp hdir.continuous⟩

/-- The term of order zero is continuous. -/
theorem continuous_slabTwist {A : ℝ × Y → PiLp 2 fun _ : Fin 4 => ℝ} {V : ℝ × Y → PairSpace}
    (hA : Continuous A) (hV : Continuous V) (k : Fin 4) :
    Continuous fun p => slabTwist he u (A p) p.2 (V p) k := by
  obtain ⟨h1, h2, h3⟩ := continuous_slabCoeff (he := he) hdir k
  have h4 : Continuous fun p => (V p).snd :=
    (WithLp.sndL 2 ℝ (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ]).continuous.comp hV
  have h5 : Continuous fun p => A p k :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℝ) k).continuous.comp hA
  have h6 := (((h1.comp continuous_snd).mul h4).const_smul (1 / 2 : ℝ)).add
    (h4.mul ((h2.comp continuous_snd).sub ((h5.div_const 2).smul (h3.comp continuous_snd))))
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ (PiLp 2 fun _ : Fin 4 => ℝ)
    ℍ[ℝ]).symm.continuous.comp (continuous_const.prodMk h6)

variable [CompactSpace Y]

/-- The size of the term of order zero. -/
theorem exists_norm_slabTwist_le :
    ∃ C : ℝ≥0, ∀ A y v k, ‖slabTwist he u A y v k‖ ≤ C * (1 + ‖A‖) * ‖v‖ := by
  have h (k : Fin 4) := continuous_slabCoeff (he := he) hdir k
  choose a ha using fun k => isCompact_univ.exists_bound_of_continuousOn (h k).1.continuousOn
  choose b hb using fun k => isCompact_univ.exists_bound_of_continuousOn (h k).2.1.continuousOn
  obtain ⟨c, hc⟩ := isCompact_univ.exists_bound_of_continuousOn (h 0).2.2.continuousOn
  set T : ℝ := ∑ k, (|a k| + |b k|) + |c|
  have hT0 : 0 ≤ T := by positivity
  refine ⟨T.toNNReal, fun A y v k => ?_⟩
  have h1 : |a k| + |b k| + |c| ≤ T := add_le_add_left (Finset.single_le_sum
    (f := fun k => |a k| + |b k|) (fun k _ => by positivity) (Finset.mem_univ k)) _
  have h2 := (ha k y (mem_univ y)).trans (le_abs_self _)
  have h3 := (hb k y (mem_univ y)).trans (le_abs_self _)
  have h4 := (hc y (mem_univ y)).trans (le_abs_self _)
  have h5 : ‖A k‖ ≤ ‖A‖ := PiLp.norm_apply_le A k
  have h6 : ‖v.snd‖ ≤ ‖v‖ := WithLp.norm_snd_le _ v
  rw [Real.coe_toNNReal _ hT0, slabTwist, WithLp.norm_toLp_snd]
  have h7 := norm_sub_le ((Fin.cons 0 fun i => baseConnection he u i y : Fin 4 → ℍ[ℝ]) k)
    ((A k / 2) • imQ (direction he u y))
  rw [norm_smul, norm_div, Real.norm_ofNat] at h7
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_mul, norm_mul, Real.norm_of_nonneg one_half_pos.le]
  have h8 : ‖A k‖ / 2 * ‖imQ (direction he u y)‖ ≤ ‖A‖ * |c| := by
    gcongr
    linarith [norm_nonneg (A k)]
  calc _ ≤ 1 / 2 * (|a k| * ‖v‖) + ‖v‖ * (|b k| + ‖A‖ * |c|) := by gcongr; linarith
    _ = (1 / 2 * |a k| + |b k| + ‖A‖ * |c|) * ‖v‖ := by ring
    _ ≤ _ := by
      gcongr
      nlinarith [norm_nonneg A, abs_nonneg (a k), abs_nonneg (b k), abs_nonneg c,
        mul_le_mul_of_nonneg_right h1 (norm_nonneg A),
        mul_nonneg (abs_nonneg (a k)) (norm_nonneg A),
        mul_nonneg (abs_nonneg (b k)) (norm_nonneg A)]

/-- The terms of order zero in square mean. -/
theorem exists_eLpNorm_slabTwist_le [MeasurableSpace Y] [BorelSpace Y] (ν : Measure (ℝ × Y)) :
    ∃ C : ℝ≥0, ∀ (F V : ℝ × Y → PairSpace) (k : Fin 4), Continuous F → Continuous V →
      eLpNorm (fun p => slabTwist he u (F p).fst p.2 (V p) k) 2 ν ≤
        C * (eLpNorm (fun p => 1 + ‖F p‖) 4 ν * eLpNorm V 4 ν) := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
  obtain ⟨C, hC⟩ := exists_norm_slabTwist_le (he := he) hdir
  refine ⟨C, fun F V k hF hV => ?_⟩
  have h := SobolevEmbedding.eLpNorm_bilin_coeff_le (ν := ν) (B := fun _ => .lsmul ℝ ℝ)
    (fun _ => ContinuousLinearMap.opNorm_lsmul_le) (f := fun p => 1 + ‖F p‖) (g := V)
    (continuous_const.add hF.norm).aestronglyMeasurable hV.aestronglyMeasurable
  rw [Real.toNNReal_one, ENNReal.coe_one, one_mul] at h
  refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (c := C) (ae_of_all _ fun p => ?_) 2).trans
    (mul_le_mul_right h _)
  rw [← NNReal.coe_le_coe]
  refine (hC _ _ _ k).trans ?_
  have h1 : ‖(F p).fst‖ ≤ ‖F p‖ := WithLp.norm_fst_le _ _
  simp only [NNReal.coe_mul, coe_nnnorm, ContinuousLinearMap.lsmul_apply, norm_smul, mul_assoc]
  rw [Real.norm_of_nonneg (by positivity)]
  gcongr

end FurtherProofs.MonopoleKnot
