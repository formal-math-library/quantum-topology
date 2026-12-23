import Canon.Lemmas.FurtherProofs.SeidelSmith.Cluster.Truncation
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.CoreRegionExists
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.Linked

/-!
# One potential for both sphere bundles over three close points

The sphere bundles over the two segments between the three points are exact for one potential.

## Main results

* `SeidelSmith.eventually_isExactFor_clusterSphere`
-/

open EmbeddedKahler Filter FurtherTheory.SymplecticKhovanov Function Matrix Metric Polynomial
open FurtherProofs.SeidelSmith Set SymplecticKhovanov Topology
open scoped ContDiff Matrix.Norms.Frobenius

noncomputable section

namespace SeidelSmith

section Sign

variable {P m : Matrix (Fin 2) (Fin 2) ℂ} {ε η : ℝ}

/-- The map that is `1` on the image of `P` and `ε` on its kernel. -/
def blockSign (ε : ℝ) (P : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  P + ε • (1 - P)

variable (hε : ε = 1 ∨ ε = -1) (hP : P * P = P)
include hε hP

theorem blockSign_mul_self : blockSign ε P * blockSign ε P = 1 := by
  have h1 := mul_one_sub_self hP
  have h2 := one_sub_mul_self hP
  have h3 := one_sub_mul_one_sub hP
  have h4 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  rw [blockSign, add_mul, mul_add, mul_add, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul, h1, h2, h3, hP, smul_smul, h4]
  simp

/-- The norm of a matrix for the metric does not change. -/
theorem trace_blockSign_mul : (blockSign ε P * m * blockAdjoint P (blockSign ε P * m)).trace =
    (m * blockAdjoint P m).trace := by
  have h1 : blockAdjoint P (blockSign ε P) = blockSign ε P := by
    obtain ⟨h1, h2⟩ := blockAdjoint_projection hP
    have h3 : blockAdjoint P (blockSign ε P) = blockAdjoint P P + ε • blockAdjoint P (1 - P) := by
      rw [← blockAdjoint_smul]
      simp only [blockSign, blockAdjoint_eq, Matrix.conjTranspose_add, Matrix.mul_add, add_mul]
    rw [h3, h1, h2, blockSign]
  rw [blockAdjoint_mul, h1, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    Matrix.mul_assoc (blockAdjoint P m), blockSign_mul_self hε hP, Matrix.mul_one,
    Matrix.trace_mul_comm]

/-- The matrices of the spheres with a sign are self-adjoint. -/
theorem clusterMatrix_eq (v : EuclideanSpace ℝ (Fin 3)) :
    clusterMatrix ε η P v = blockSign ε P * blockMatrix P (splitPauli P v)
      (-(η / 2 * (1 + ε * splitEntry P v))) ((-(η / 2 * (1 + ε * splitEntry P v))) ^ 2 - η ^ 2)
      (-(ε * (η / 2 * √(η + η / 2 * (1 + ε * splitEntry P v)))))
      (-(ε * (η / 2 * √(η + η / 2 * (1 + ε * splitEntry P v))))) := by
  have h1 := mul_one_sub_self hP
  have h2 := one_sub_mul_self hP
  have h3 := one_sub_mul_one_sub hP
  have h4 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have h5 : ∀ (N : Matrix (Fin 2) (Fin 2) ℂ) (a e β : ℝ), blockSign ε P * blockMatrix P N a e β β =
      blockMatrix P N (ε * a) e β (ε * β) := fun N a e β => by
    simp only [blockSign, blockMatrix, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul,
      ← Matrix.mul_assoc, h1, h2, h3, hP]
    simp only [Matrix.zero_mul, smul_zero, add_zero, zero_add, smul_smul]
    module
  have h6 : ε * -(η / 2 * (1 + ε * splitEntry P v)) = -(η / 2 * (ε + splitEntry P v)) := by
    linear_combination -(η / 2 * splitEntry P v) * h4
  have h7 : (-(η / 2 * (1 + ε * splitEntry P v))) ^ 2 = (-(η / 2 * (ε + splitEntry P v))) ^ 2 := by
    rw [← h6]
    linear_combination -(-(η / 2 * (1 + ε * splitEntry P v))) ^ 2 * h4
  have h8 : η - ε * -(η / 2 * (ε + splitEntry P v)) = η + η / 2 * (1 + ε * splitEntry P v) := by
    linear_combination η / 2 * h4
  have h9 : ∀ R, ε * -(ε * R) = -R := fun R => by linear_combination -R * h4
  rw [h5, h6, h7, h9, clusterMatrix, h8]

end Sign

variable {n : ℕ} {i : Fin n} {ε η : ℝ}

/-- A holomorphic map is smooth, also with a further parameter. -/
theorem contDiff_comp_snd {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] {f : V → W} (hf : ContDiff ℂ ω f) :
    ContDiff ℝ ∞ fun x : ℝ × V => f x.2 :=
  ((hf.of_le le_top).restrict_scalars ℝ).comp contDiff_snd

/-- The metrics in which the kernels of the projections are orthogonal to their images. -/
theorem isMetricFamily_core (i : Fin n) :
    IsMetricFamily fun x : ℝ × (Slice n × Matrix (Fin 2) (Fin 2) ℂ) =>
      splitMetric 1 (coreProjection i x.2.1) := by
  have h := isMetricFamily_entryMetric (V := Slice n) (κ := fun _ => 1) contDiff_const
    (fun _ => one_pos) (contDiff_comp_snd (contDiff_coreProjection i))
  exact h

/-- The spheres with a sign, continued to all points. -/
theorem exists_isSpherePath_cluster (hi : Injective (withPoint i 0)) (hε : ε = 1 ∨ ε = -1)
    (hη : 0 < η) : ∃ m : ℝ × (Slice n × EuclideanSpace ℝ (Fin 3)) → Matrix (Fin 2) (Fin 2) ℂ,
      IsSpherePath (fun _ => fibre n (withPoint i 0))
        (fun x => splitMetric 1 (coreProjection i x.2.1)) m ∧
      ∀ s, ∀ z ∈ fibre n (withPoint i 0) ×ˢ sphere 0 1,
        clusterMatrix ε η (coreProjection i z.1) z.2 =
          blockSign ε (coreProjection i z.1) * m (s, z) := by
  have h4 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  let A : ℝ × ℝ → ℝ := fun x => -(η / 2 * (1 + ε * x.2))
  have hA : ContDiff ℝ ∞ A := by fun_prop
  let B : ℝ × ℝ → ℝ := fun x => -(ε * (η / 2 * √(truncation η (η + η / 2 * (1 + ε * x.2)))))
  have hB : ContDiff ℝ ∞ B := (contDiff_const.mul (contDiff_const.mul
    (((contDiff_truncation η).comp (by fun_prop)).sqrt fun x => (truncation_pos hη _).ne'))).neg
  have h := isSpherePath_entrySphere (V := Slice n) (F := fun _ => fibre n (withPoint i 0))
    (κ := fun _ => 1) (E := fun x => A x ^ 2 - η ^ 2) contDiff_const (fun _ => one_pos)
    (contDiff_comp_snd (contDiff_coreProjection i)) hA ((hA.pow 2).sub contDiff_const) hB
    (fun s _ Q hQ => coreProjection_spec hi hQ)
    (fun s _ => ⟨fun x => ε * (-(2 * x / η) - 1), by fun_prop, fun α => ?_⟩) fun s _ α _ => ?_
  · refine ⟨_, h, fun s z hz => ?_⟩
    obtain ⟨h1, h2⟩ := coreProjection_spec hi hz.1
    have h3 := abs_le.1 (splitEntry_spec h1 h2 (mem_sphere_zero_iff_norm.1 hz.2)).2
    have h5 : η ≤ η + η / 2 * (1 + ε * splitEntry (coreProjection i z.1) z.2) := by
      rcases hε with rfl | rfl <;> nlinarith
    rw [clusterMatrix_eq hε (mul_self_of_trace_eq_one h1 h2), entrySphere]
    simp only [A, B, one_mul, truncation_of_le hη h5]
  · simp only [A]
    field_simp
    linear_combination α * h4
  · exact neg_ne_zero.2 (mul_ne_zero (left_ne_zero_of_mul_eq_one h4) (mul_ne_zero (by positivity)
      (Real.sqrt_ne_zero'.2 (truncation_pos hη _))))

/-- The matrices of the spheres give points of the fibre. -/
theorem coreChart_clusterMatrix_mem (hi : Injective (withPoint i 0)) (hε : ε = 1 ∨ ε = -1)
    (hη : 0 < η) {z : Slice n × EuclideanSpace ℝ (Fin 3)}
    (hz : z ∈ fibre n (withPoint i 0) ×ˢ sphere 0 1) :
    coreChart i (z.1, clusterMatrix ε η (coreProjection i z.1) z.2) ∈
      fibre (n + 1) (insertPair (withPoint i (-η : ℂ)) 0 (η : ℂ)) := by
  have h4 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  obtain ⟨h1, h2⟩ := coreProjection_spec hi hz.1
  have hv := mem_sphere_zero_iff_norm.1 hz.2
  obtain ⟨h5, h6, -⟩ := splitPauli_spec (coreProjection i z.1) hv
  obtain ⟨h7, h8⟩ := splitEntry_spec h1 h2 hv
  have h3 := abs_le.1 h8
  rw [coreChart_mem_fibre_iff hi hz.1, clusterMatrix]
  rw [(trace_mul_blockMatrix h1 h2).1, (trace_mul_blockMatrix h1 h2).2, det_blockMatrix h1 h2 h5 h6,
    h7]
  generalize splitEntry (coreProjection i z.1) z.2 = σ at h3 ⊢
  have h9 : 0 ≤ η - ε * -(η / 2 * (ε + σ)) := by rcases hε with rfl | rfl <;> nlinarith
  have h10 := Real.sq_sqrt h9
  generalize √(η - ε * -(η / 2 * (ε + σ))) = r at h10 ⊢
  refine ⟨by push_cast; ring, ?_⟩
  norm_cast
  have h11 : -(ε * (η / 2 * r)) * -(η / 2 * r) = ε * (η / 2) ^ 2 * r ^ 2 := by ring
  rw [h11, h10]
  rcases hε with rfl | rfl <;> ring

/-- Functions on a product that agree over a subset have the same derivatives along it. -/
theorem fderiv_eq_of_eq_over {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] {F : Set V} {f g : V × W → ℝ} {z v : V × W}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (h : ∀ z, z.1 ∈ F → f z = g z)
    (hz : z.1 ∈ F) (hv : v.1 ∈ tangent F z.1) : fderiv ℝ f z v = fderiv ℝ g z v := by
  have h1 : ∀ {f : V × W → ℝ}, DifferentiableAt ℝ f z →
      HasFDerivAt (fun Q => f (Q, z.2)) ((fderiv ℝ f z).comp (.inl ℝ V W)) z.1 ∧
        HasFDerivAt (fun m => f (z.1, m)) ((fderiv ℝ f z).comp (.inr ℝ V W)) z.2 := fun hf =>
    ⟨hf.hasFDerivAt.comp z.1 (hasFDerivAt_prodMk_left z.1 z.2),
      hf.hasFDerivAt.comp z.2 (hasFDerivAt_prodMk_right z.1 z.2)⟩
  have h2 := fderiv_apply_eq_of_eqOn (h1 hf).1.differentiableAt (h1 hg).1.differentiableAt
    (fun Q hQ => h (Q, z.2) hQ) hz hv
  rw [(h1 hf).1.fderiv, (h1 hg).1.fderiv] at h2
  have h3 := (h1 hf).2.unique ((h1 hg).2.congr_of_eventuallyEq (.of_forall fun m => h (z.1, m) hz))
  have h4 : v = ContinuousLinearMap.inl ℝ V W v.1 + ContinuousLinearMap.inr ℝ V W v.2 := by simp
  rw [h4, map_add, map_add]
  exact congrArg₂ (· + ·) h2 (DFunLike.congr_fun h3 v.2)

section Potential

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {F : Set V}
  {P : V → Matrix (Fin 2) (Fin 2) ℂ} (hP : ContDiff ℂ ω P)
include hP

/-- The sign is holomorphic. -/
theorem contDiff_blockSign_mul (ε : ℝ) : ContDiff ℂ ω fun z : V × Matrix (Fin 2) (Fin 2) ℂ =>
    (z.1, blockSign ε (P z.1) * z.2) := by
  have h1 : ContDiff ℂ ω fun z : V × Matrix (Fin 2) (Fin 2) ℂ => P z.1 := hP.comp contDiff_fst
  have h2 : ContDiff ℂ ω fun z : V × Matrix (Fin 2) (Fin 2) ℂ => 1 - P z.1 := contDiff_const.sub h1
  have h3 : ContDiff ℂ ω fun z : V × Matrix (Fin 2) (Fin 2) ℂ => ε • (1 - P z.1) := h2.const_smul ε
  have h4 : ContDiff ℂ ω fun z : V × Matrix (Fin 2) (Fin 2) ℂ => blockSign ε (P z.1) := h1.add h3
  exact contDiff_fst.prodMk (h4.mul contDiff_snd)

/-- The sign is a change of coordinates where `P` gives projections. -/
theorem injective_fderiv_blockSign (hε : ε = 1 ∨ ε = -1) {z : V × Matrix (Fin 2) (Fin 2) ℂ}
    (hz : P z.1 * P z.1 = P z.1) :
    Injective (fderiv ℂ (fun z => (z.1, blockSign ε (P z.1) * z.2)) z) := by
  have h1 := ((contDiff_blockSign_mul hP ε).differentiable (by simp) z).hasFDerivAt
  refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
  have h2 : w.1 = 0 := by
    have h2 := (hasFDerivAt_fst.comp z h1).unique hasFDerivAt_fst
    exact (DFunLike.congr_fun h2 w).symm.trans (congrArg Prod.fst hw)
  have h3 := HasFDerivAt.comp (f := fun m => (z.1, m)) z.2 h1 (hasFDerivAt_prodMk_right z.1 z.2)
  have h4 : blockSign ε (P z.1) * w.2 = 0 := by
    have h4 := (LinearMap.mulLeft ℂ (blockSign ε (P z.1))).toContinuousLinearMap.hasFDerivAt
      (x := z.2)
    have h5 := DFunLike.congr_fun (h4.unique h3.snd) w.2
    have h6 : ((0 : V), w.2) = w := Prod.ext h2.symm rfl
    refine h5.trans ?_
    change (fderiv ℂ (fun z => (z.1, blockSign ε (P z.1) * z.2)) z (0, w.2)).2 = 0
    rw [h6, hw]
    rfl
  refine Prod.ext h2 ?_
  rw [← Matrix.one_mul w.2, ← blockSign_mul_self hε hz, Matrix.mul_assoc, h4, Matrix.mul_zero]
  rfl

/-- The potentials of the metrics do not change with the sign over the points where `P` gives
projections. -/
theorem potentialForm_blockSign (hF : ∀ Q ∈ F, P Q * P Q = P Q) (hε : ε = 1 ∨ ε = -1)
    {z w : V × Matrix (Fin 2) (Fin 2) ℂ} (hz : z.1 ∈ F) (hw : Complex.I • w.1 ∈ tangent F z.1) :
    potentialForm (matrixPotential fun z => splitMetric 1 (P z.1)) (z.1, blockSign ε (P z.1) * z.2)
        (fderiv ℂ (fun z => (z.1, blockSign ε (P z.1) * z.2)) z w) =
      potentialForm (matrixPotential fun z => splitMetric 1 (P z.1)) z w := by
  have h5 : ContDiff ℝ ∞ fun z : V × Matrix (Fin 2) (Fin 2) ℂ => P z.1 :=
    ((hP.of_le le_top).restrict_scalars ℝ).comp contDiff_fst
  have h6 : ContDiff ℝ ∞ fun z : V × Matrix (Fin 2) (Fin 2) ℂ => ((1 : ℝ), P z.1) :=
    contDiff_const.prodMk h5
  have h7 : ContDiff ℝ ∞ fun z : V × Matrix (Fin 2) (Fin 2) ℂ => splitMetric 1 (P z.1) := by
    have h := contDiff_splitMetric.comp h6
    exact h
  have h1 : Differentiable ℝ (matrixPotential fun z => splitMetric 1 (P z.1)) := fun z =>
    differentiableAt_matrixPotential (h7.differentiable (by simp) z) (posDef_splitMetric one_pos _)
  have h2 := (((contDiff_blockSign_mul hP ε).differentiable (by simp) z).hasFDerivAt.restrictScalars
    ℝ)
  have h3 := (h1 _).hasFDerivAt.comp z h2
  have h4 := fderiv_eq_of_eq_over h3.differentiableAt (h1 z) (F := F) (fun z hz => ?_) hz
    (v := Complex.I • w) hw
  · rw [h3.fderiv] at h4
    rw [potentialForm, potentialForm, ← h4, ← map_smul]
    rfl
  · rw [Function.comp_apply, matrixPotential, matrixPotential, ← blockAdjoint_eq, ← blockAdjoint_eq,
      trace_blockSign_mul hε (hF _ hz)]

end Potential

/-- **One sphere bundle** is exact for a potential that is near the double locus a multiple of that
of the metrics. -/
theorem isExactFor_clusterSphere (hi : Injective (withPoint i 0)) (hε : ε = 1 ∨ ε = -1)
    (hη : 0 < η) {A : Set (Slice n)}
    (hA : IsExactPath (2 * n) (fun _ => fibre n (withPoint i 0)) A fun _ => id) {R δ : ℝ}
    (hδ : ∀ z ∈ A ×ˢ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (z.1, clusterMatrix ε η (coreProjection i z.1) z.2) ∈ coreTube (fun _ => withPoint i 0) R δ 0)
    (hT : IsChartOn (Icc 0 1) (coreTube (fun _ => withPoint i 0) R δ)
      fun x : ℝ × (Slice n × Matrix (Fin 2) (Fin 2) ℂ) => coreChart i x.2)
    {Φ : Slice (n + 1) → ℝ} (hΦ : ∃ N : ℝ, ∀ z ∈ coreTube (fun _ => withPoint i 0) R δ 0,
      coreChart i z ∈ fibre (n + 1) (insertPair (withPoint i (-η : ℂ)) 0 (η : ℂ)) → ∀ w,
        potentialForm Φ (coreChart i z) (fderiv ℂ (coreChart i) z w) =
          N * potentialForm (matrixPotential fun z => splitMetric 1 (coreProjection i z.1)) z w) :
    HigherBord.IsSubmanifold (2 * (n + 1)) (clusterSphere i ε η A) ∧
      clusterSphere i ε η A ⊆ fibre (n + 1) (insertPair (withPoint i (-η : ℂ)) 0 (η : ℂ)) ∧
      IsExactFor Φ (clusterSphere i ε η A) := by
  have hn : 1 ≤ n := by have := i.2; omega
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hAF : A ⊆ fibre n (withPoint i 0) := hA.mapsTo 0 h01
  obtain ⟨m, hm, hmc⟩ := exists_isSpherePath_cluster hi hε hη
  have hP : ∀ Q ∈ fibre n (withPoint i 0), coreProjection i Q * coreProjection i Q =
      coreProjection i Q := fun Q hQ =>
    mul_self_of_trace_eq_one (coreProjection_spec hi hQ).1 (coreProjection_spec hi hQ).2
  let σ : Slice n × Matrix (Fin 2) (Fin 2) ℂ → Slice n × Matrix (Fin 2) (Fin 2) ℂ := fun z =>
    (z.1, blockSign ε (coreProjection i z.1) * z.2)
  have hσ : ContDiff ℂ ω σ := contDiff_blockSign_mul (V := Slice n)
    (contDiff_coreProjection i) ε
  have hσm : ∀ s, ∀ z ∈ fibre n (withPoint i 0) ×ˢ sphere 0 1,
      σ (z.1, m (s, z)) = (z.1, clusterMatrix ε η (coreProjection i z.1) z.2) := fun s z hz =>
    Prod.ext rfl (hmc s z hz).symm
  have hΨ : ContDiff ℂ ω fun z => coreChart i (σ z) := (contDiff_coreChart i).comp hσ
  have hd : ∀ z w, fderiv ℂ (fun z => coreChart i (σ z)) z w =
      fderiv ℂ (coreChart i) (σ z) (fderiv ℂ σ z w) := fun z w =>
    DFunLike.congr_fun (fderiv_fun_comp z ((contDiff_coreChart i).differentiable (by simp) _)
      (hσ.differentiable (by simp) z)) w
  let Y := fibre (n + 1) (insertPair (withPoint i (-η : ℂ)) 0 (η : ℂ))
  let Ψ : ℝ × (Slice n × Matrix (Fin 2) (Fin 2) ℂ) → Slice (n + 1) := fun x => coreChart i (σ x.2)
  let T : Set (Slice n × Matrix (Fin 2) (Fin 2) ℂ) :=
    {z | z.1 ∈ fibre n (withPoint i 0) ∧ σ z ∈ coreTube (fun _ => withPoint i 0) R δ 0}
  have h1 : IsChartOn (Icc (0 : ℝ) 1) (fun _ => T) Ψ := by
    refine ⟨fun s hs z hz z' hz' h => ?_, fun s hs z hz => ?_⟩
    · have h1 : σ z = σ z' := hT.injOn 0 h01 hz.2 hz'.2 h
      obtain ⟨h2, h3⟩ : z.1 = z'.1 ∧ blockSign ε (coreProjection i z.1) * z.2 =
          blockSign ε (coreProjection i z'.1) * z'.2 := Prod.ext_iff.1 h1
      refine Prod.ext h2 ?_
      rw [← Matrix.one_mul z.2, ← blockSign_mul_self hε (hP _ hz.1), Matrix.mul_assoc, h3, ← h2,
        ← Matrix.mul_assoc, blockSign_mul_self hε (hP _ hz.1), Matrix.one_mul]
    · exact fun w w' h => injective_fderiv_blockSign (V := Slice n) (contDiff_coreProjection i) hε
        (hP _ hz.1) (hT.injective_fderiv 0 h01 _ hz.2 ((hd z w).symm.trans (h.trans (hd z w'))))
  have h2 : ∃ N : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ T, Ψ (s, z) ∈ Y → ∀ w,
      w.1 ∈ tangent (fibre n (withPoint i 0)) z.1 →
        potentialForm Φ (Ψ (s, z)) (fderiv ℂ (fun z => Ψ (s, z)) z w) = N *
          potentialForm (matrixPotential fun z => splitMetric 1 (coreProjection i z.1)) z w := by
    obtain ⟨N, hN⟩ := hΦ
    refine ⟨N, fun s hs z hz hz' w hw => ?_⟩
    have h1 := (mem_tangent_fibre_iff hn hi hz.1).2
    have h2 := potentialForm_blockSign (V := Slice n) (contDiff_coreProjection i) hP hε hz.1
      (w := w) ((h1 _).2 ((map_smul _ _ _).trans (by rw [(h1 _).1 hw, smul_zero])))
    have h3 := hN (σ z) hz.2 hz' (fderiv ℂ σ z w)
    rw [← hd] at h3
    exact h3.trans (congrArg (N * ·) h2)
  have h3 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ A ×ˢ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (id z.1, m (s, (id z.1, z.2))) ∈ T ∧ Ψ (s, (id z.1, m (s, (id z.1, z.2)))) ∈ Y := by
    intro s hs z hz
    have hz' : z ∈ fibre n (withPoint i 0) ×ˢ sphere 0 1 := ⟨hAF hz.1, hz.2⟩
    have h3 := hσm s z hz'
    refine ⟨⟨hAF hz.1, ?_⟩, ?_⟩
    · change σ (z.1, m (s, z)) ∈ _
      rw [h3]
      exact hδ z hz
    · change coreChart i (σ (z.1, m (s, z))) ∈ _
      rw [h3]
      exact coreChart_clusterMatrix_mem hi hε hη hz'
  have h4 := exists_isPotentialPath_sphere_of_tangent (Ψ := Ψ) (T := fun _ => T) (Φ := fun _ => Φ)
    (F := fun _ => Y) hA (isMetricFamily_core i) hm
    ⟨contDiff_comp_snd hΨ, fun _ => hΨ.differentiable (by simp)⟩ h1 h2 h3
  obtain ⟨e, he, -⟩ := h4
  have h5 : (fun z => Ψ (0, (z.1, m (0, z)))) '' A ×ˢ sphere 0 1 = clusterSphere i ε η A := by
    rw [clusterSphere_eq_image hi hε hη hAF]
    exact image_congr fun z hz => congrArg (coreChart i) (hσm 0 z ⟨hAF hz.1, hz.2⟩)
  rw [h5] at he
  refine ⟨he.isSubmanifold, fun y hy => ?_, ?_⟩
  · have h6 := he.mapsTo 0 h01 hy
    rwa [he.zero y hy] at h6
  · obtain ⟨k, hk, h6⟩ := he.exact
    refine ⟨k 0, hk.comp (contDiff_prodMk_right 0), fun y hy v hv => ?_⟩
    have h7 := fderiv_apply_eq_of_eqOn (differentiable_of_uncurry he.contDiff 0 y)
      differentiableAt_id he.zero hy hv
    have h8 := h6 0 h01 y hy v hv
    rwa [h7, fderiv_id, he.zero y hy] at h8

/-- **The sphere bundles over both segments** are exact for a common potential on the fibre when the
three points are close. -/
theorem eventually_isExactFor_clusterSphere {A B : Set (Slice n)} (hi : Injective (withPoint i 0))
    (hA : IsExactPath (2 * n) (fun _ => fibre n (withPoint i 0)) A fun _ => id)
    (hB : IsExactPath (2 * n) (fun _ => fibre n (withPoint i 0)) B fun _ => id) :
    ∀ᶠ η : ℝ in 𝓝[>] 0,
      (HigherBord.IsSubmanifold (2 * (n + 1)) (clusterSphere i 1 η A) ∧
        clusterSphere i 1 η A ⊆ fibre (n + 1) (insertPair (withPoint i (-η : ℂ)) 0 (η : ℂ))) ∧
      (HigherBord.IsSubmanifold (2 * (n + 1)) (clusterSphere i (-1) η B) ∧
        clusterSphere i (-1) η B ⊆ fibre (n + 1) (insertPair (withPoint i (-η : ℂ)) 0 (η : ℂ))) ∧
      ∃ Ψ : Slice (n + 1) → ℝ, IsPotentialFamily (fibreEquation (n + 1))
        (fun _ : ℝ => insertPair (withPoint i (-η : ℂ)) 0 (η : ℂ)) univ 1 (fun _ => Ψ) ∧
        IsExactFor Ψ (clusterSphere i 1 η A) ∧ IsExactFor Ψ (clusterSphere i (-1) η B) := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hAB : IsCompact (A ∪ B) := hA.isCompact.union hB.isCompact
  obtain ⟨R, hR⟩ := hAB.isBounded.exists_norm_le
  obtain ⟨δ, hδ, hT, H⟩ := (isCoreChart_coreChart hi).exists_isPotentialFamily
    (c' := fun p => insertPair (withPoint i (-(p.2 : ℂ))) 0 (p.2 : ℂ)) (by have := i.2; omega)
    contDiff_const ((continuous_closePoints i).comp continuous_snd)
    (fun _ _ => prod_closePoints_zero i) (isMetricFamily_core i) R
  have hW : IsOpen {z : Slice n × Matrix (Fin 2) (Fin 2) ℂ | ‖z.2‖ < δ} :=
    isOpen_lt continuous_snd.norm continuous_const
  have hAW : ∀ Q ∈ A ∪ B, (Q, 0) ∈ {z : Slice n × Matrix (Fin 2) (Fin 2) ℂ | ‖z.2‖ < δ} :=
    fun Q _ => norm_zero.trans_lt hδ
  filter_upwards [H, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (eventually_clusterMatrix_mem i 1 hAB hW hAW),
    nhdsWithin_le_nhds (eventually_clusterMatrix_mem i (-1) hAB hW hAW)]
    with η ⟨Φ, hΦ, N, _, hN⟩ hη h1 h2
  obtain ⟨h3, h4, h5⟩ := isExactFor_clusterSphere hi (.inl rfl) hη hA (fun z hz =>
    ⟨hA.mapsTo 0 h01 hz.1, hR _ (.inl hz.1), h1 z ⟨.inl hz.1, hz.2⟩⟩) hT ⟨N, hN 0 h01⟩
  obtain ⟨h6, h7, h8⟩ := isExactFor_clusterSphere hi (.inr rfl) hη hB (fun z hz =>
    ⟨hB.mapsTo 0 h01 hz.1, hR _ (.inr hz.1), h2 z ⟨.inr hz.1, hz.2⟩⟩) hT ⟨N, hN 0 h01⟩
  obtain ⟨R', hR'⟩ := hΦ.flat
  exact ⟨⟨h3, h4⟩, ⟨h6, h7⟩, Φ 0, ⟨hΦ.contDiff.comp (contDiff_const.prodMk contDiff_snd),
    fun _ _ => hΦ.levi_pos 0 h01, one_pos, R', fun _ _ => hR' 0 h01⟩, h5, h8⟩

end SeidelSmith
