/-
The formal adjoint of the covariant derivative on bifolds of any dimension.
-/
import Canon.Lemmas.GaugeAnalysis.WebElliptic.Covariance
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.EuclideanFrame

/-!
# The adjoint of the covariant derivative is a section

The formal adjoint `d_B^*` takes one-forms of a bundle over an oriented bifold of any dimension to
sections: the rows of the adjugate of a Jacobian have no divergence.

## Main results

* `FurtherProofs.Orbifold.Official.sum_pderiv_adjugate_jacobian`: the identity of Piola.
* `FurtherProofs.Orbifold.Official.isZeroForm_covAdjoint`: the adjoint takes values in sections.
-/

open scoped Manifold ContDiff Matrix Topology
open Filter Set InstantonWeb GaugeAnalysis

noncomputable section

namespace FurtherProofs.Orbifold.Official

variable {n : ℕ}

/-- The adjugate of a differentiable field of matrices is differentiable. -/
theorem differentiableAt_adjugate {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : F → Matrix (Fin n) (Fin n) ℝ} {x : F} (hf : ∀ a b, DifferentiableAt ℝ (fun y => f y a b) x)
    (a b : Fin n) : DifferentiableAt ℝ (fun y => (f y).adjugate a b) x := by
  have h (i j : Fin n) :
      DifferentiableAt ℝ (fun y => (f y).updateRow b (Pi.single a 1) i j) x := by
    simp only [Matrix.updateRow_apply]
    split
    exacts [differentiableAt_const _, hf i j]
  simp only [Matrix.adjugate_apply, Matrix.det_apply]
  fun_prop

/-- **The identity of Piola**: the columns of the adjugate of a Jacobian have no divergence. -/
theorem sum_pderiv_adjugate_jacobian {ψ : Coord n → Coord n} {x : Coord n}
    (h : ContDiffAt ℝ ∞ ψ x) (h0 : IsUnit (jacobian ψ x).det) (a : Fin n) :
    ∑ μ, pderiv μ (fun y => (jacobian ψ y).adjugate μ a) x = 0 := by
  have hJ (i j : Fin n) : DifferentiableAt ℝ (fun y => jacobian ψ y i j) x :=
    (contDiffAt_jacobian h i j).differentiableAt (by simp)
  have hadj := differentiableAt_adjugate hJ
  have key : Matrix.vecMul (fun a => ∑ μ, pderiv μ (fun y => (jacobian ψ y).adjugate μ a) x)
      (jacobian ψ x) = 0 := by
    funext b
    have h1 (μ : Fin n) : ∑ a, (pderiv μ (fun y => (jacobian ψ y).adjugate μ a) x *
        jacobian ψ x a b + (jacobian ψ x).adjugate μ a * pderiv μ (fun y => jacobian ψ y a b) x) =
          pderiv μ (fun y => (jacobian ψ y).det * (1 : Matrix (Fin n) (Fin n) ℝ) μ b) x := by
      have h2 : (fun y => (jacobian ψ y).det * (1 : Matrix (Fin n) (Fin n) ℝ) μ b) =
          fun y => ∑ a, (jacobian ψ y).adjugate μ a • jacobian ψ y a b := funext fun y =>
        (congrFun (congrFun (Matrix.adjugate_mul (jacobian ψ y)) μ) b).symm
      rw [h2, pderiv_sum fun a => (hadj μ a).fun_smul (hJ a b)]
      exact Finset.sum_congr rfl fun a _ => (pderiv_smul (hadj μ a) (hJ a b)).symm
    have h3 : DifferentiableAt ℝ (fun y => (jacobian ψ y).det) x := by
      simp only [Matrix.det_apply]
      fun_prop
    have h4 (μ : Fin n) : pderiv μ (fun y => (jacobian ψ y).det * (1 : Matrix _ _ ℝ) μ b) x =
        (1 : Matrix (Fin n) (Fin n) ℝ) μ b * pderiv μ (fun y => (jacobian ψ y).det) x := by
      simp [pderiv, fderiv_mul_const h3]
    have h5 : ∑ μ, ∑ a, (jacobian ψ x).adjugate μ a * pderiv μ (fun y => jacobian ψ y a b) x =
        pderiv b (fun y => (jacobian ψ y).det) x := by
      simp_rw [pderiv_jacobian_comm h _ b]
      refine ((InstantonKnot.Official.fderiv_det hJ h0 _).trans ?_).symm
      have h6 : (jacobian ψ x).adjugate = (jacobian ψ x).det • (jacobian ψ x)⁻¹ := by
        rw [Matrix.inv_def, smul_smul, Ring.mul_inverse_cancel _ h0, one_smul]
      simp only [h6, Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.mul_sum, Matrix.smul_apply,
        smul_eq_mul, mul_assoc, Matrix.of_apply, pderiv]
    have h6 := Finset.sum_congr rfl fun μ (_ : μ ∈ Finset.univ) => (h1 μ).trans (h4 μ)
    simp only [Finset.sum_add_distrib, h5, Matrix.one_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, add_eq_right] at h6
    simp only [Matrix.vecMul, dotProduct, Finset.sum_mul, Pi.zero_apply]
    rw [Finset.sum_comm, h6]
  simpa [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ h0] using
    congrFun (congrArg (Matrix.vecMul · (jacobian ψ x)⁻¹) key) a

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {K : Set M}
  {A : BifoldAtlas n I M K} {P : BifoldBundle A} {B : FrameOneForm A} {g : BifoldMetric A}

/-- The raised components of a 1-form transform by the adjugate of the Jacobian. -/
theorem raised_law (g : BifoldMetric A) (hA : A.IsOriented) {b : FrameOneForm A}
    (hb : P.IsOneForm b) {i j : A.Index} {U : Set (Coord n)} {ψ : Coord n → Coord n}
    (hl : A.IsLift i j U ψ) {r : Coord n} (hr : r ∈ U) (hf : IsFree (A.axes i) r) (μ : Fin n) :
    (∑ α, (jacobian ψ r).adjugate μ α • raised g b j α (ψ r)) * P.transition i j r (ψ r) =
      P.transition i j r (ψ r) * raised g b i μ r := by
  set J := jacobian ψ r
  set h := P.transition i j r (ψ r)
  have hJ : 0 < J.det := hA i j U ψ hl r hr
  have hg := (g.gram_lift i j U ψ hl r hr).symm
  have hmat : ∀ β, J.det * ∑ ν, (g.gram i r)⁻¹ μ ν * J β ν =
      ∑ α, J.adjugate μ α * (g.gram j (ψ r))⁻¹ α β := fun β => by
    rw [← Matrix.mul_apply, ← inv_pullback_mul J _ hJ.ne', hg]
    simp [J, Matrix.mul_apply, Matrix.smul_apply, Matrix.transpose_apply]
  have hlaw : ∀ ν, (∑ β, J β ν • b j (ψ r) β) * h = h * b i r ν :=
    fun ν => hb.2.2.2 i j U ψ hl r hr hf ν
  simp only [raised, mul_smul_end3, Finset.mul_sum, ← hlaw]
  simp only [← smul_mul_end3, ← Finset.sum_mul]
  congr 1
  simp only [Finset.smul_sum, smul_smul]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [← Finset.sum_smul, ← Finset.sum_smul]
  congr 1
  rw [hg, sqrt_det_pullback J _ hJ, mul_comm J.det, ← hg]
  simp only [mul_assoc, ← Finset.mul_sum, hmat]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  ring

/-- The raised components of a 1-form are smooth. -/
theorem contDiffOn_raised {b : FrameOneForm A} (hb : P.IsOneForm b) (i : A.Index) (μ : Fin n) :
    ContDiffOn ℝ ∞ (raised g b i μ) (A.domain i) :=
  (contDiffOn_sqrt_det g i).smul
    (ContDiffOn.sum fun ν _ => (contDiffOn_inv_gram g i μ ν).smul (hb.1 i ν))

/-- The formal adjoint of the covariant derivative of a 1-form on an oriented atlas is a
section. -/
theorem isZeroForm_covAdjoint (g : BifoldMetric A) (hA : A.IsOriented) (hB : P.IsConnection B)
    {b : FrameOneForm A} (hb : P.IsOneForm b) :
    P.IsZeroForm fun i => (A.domain i).indicator (covAdjoint g B b i) := by
  classical
  have hval : ∀ i x, x ∈ A.domain i → (A.domain i).indicator (covAdjoint g B b i) x =
      -((Real.sqrt (g.gram i x).det)⁻¹ • ∑ μ, covAt (B i) μ (raised g b i μ) x) :=
    fun i x hx => by rw [indicator_of_mem hx]; rfl
  have hskew : ∀ i μ y, star (raised g b i μ y) = -raised g b i μ y := fun i μ y => by
    simp [raised, star_sum_end3, hb.2.2.1]
  refine ⟨fun i => ?_, fun i x hx => indicator_of_notMem hx _, fun i x => ?_,
    fun i j U ψ hl r hr hf => ?_⟩
  · exact (((contDiffOn_sqrt_det g i).inv fun x hx => (sqrt_det_pos g hx).ne').smul
      (ContDiffOn.sum fun μ _ => contDiffOn_covAt (A.isOpen_domain i) (hB.1 i μ)
        (contDiffOn_raised hb i μ))).neg.congr fun x hx => hval i x hx
  · by_cases hx : x ∈ A.domain i
    · simp [hval i x hx, star_neg_end3, star_sum_end3, star_covAt (hB.2.2.1 i) (hskew i _)]
    · simp [indicator_of_notMem hx, star_zero_end3]
  · obtain ⟨h, hh, he⟩ := exists_frameChange P hl hr hf
    have hψ := hl.2.2.2.1.contDiffAt (hl.1.mem_nhds hr)
    have hsum : h r * ∑ μ, covAt (B i) μ (raised g b i μ) r =
        ((jacobian ψ r).det • ∑ α, covAt (B j) α (raised g b j α) (ψ r)) * h r := by
      have hadj := differentiableAt_adjugate fun a c =>
        (contDiffAt_jacobian hψ a c).differentiableAt (by simp)
      rw [Finset.mul_sum, Finset.sum_congr rfl fun μ _ => covAt_pullback (μ := μ)
        (c := fun α y => (jacobian ψ y).adjugate μ α) (φ := fun α => raised g b j α)
        (hψ.differentiableAt (by simp)) (hh.differentiableAt (by simp))
        ((((contDiffOn_raised hb i μ).contDiffAt
          ((A.isOpen_domain i).mem_nhds (hl.2.1 hr))).differentiableAt (by simp)))
        (hadj μ)
        (fun α => ((contDiffOn_raised hb j α).contDiffAt
          ((A.isOpen_domain j).mem_nhds (hl.2.2.1 hr))).differentiableAt (by simp))
        (connection_law hB hl he μ) (he.mono fun y hy => by
          simp only [hy.2.2]
          exact raised_law g hA hb hl hy.1 hy.2.1 μ), ← Finset.sum_mul]
      congr 1
      simp only [Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm, Finset.sum_eq_zero fun α _ => ?_, zero_add, Finset.sum_comm]
      · refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.sum_comm]
        simp only [← Finset.sum_smul, mul_comm ((jacobian ψ r).adjugate _ α), ← Matrix.mul_apply,
          Matrix.mul_adjugate, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
          mul_zero, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      · rw [← Finset.sum_smul,
          sum_pderiv_adjugate_jacobian hψ (hA i j U ψ hl r hr).ne'.isUnit, zero_smul]
    have hJ : 0 < (jacobian ψ r).det := hA i j U ψ hl r hr
    simp only [hval i r (hl.2.1 hr), hval j (ψ r) (hl.2.2.1 hr), ← he.self_of_nhds.2.2]
    rw [mul_neg_end3, neg_mul_end3, mul_smul_end3, hsum,
      (g.gram_lift i j U ψ hl r hr).symm, sqrt_det_pullback _ _ hJ]
    simp only [smul_mul_end3, smul_smul]
    congr 3
    field_simp

end FurtherProofs.Orbifold.Official
