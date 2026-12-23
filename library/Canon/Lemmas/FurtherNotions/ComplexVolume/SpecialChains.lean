/-
Smooth chains of matrices of determinant one as chains of SL(n, ℂ).
-/
import Canon.Gauge.CheegerChernSimons.RelativeClass
import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.AffinePeriod
import Canon.Lemmas.Gauge.CheegerChernSimons.ChainCocycleBoundary
import Canon.Lemmas.Geometry.Manifold.InteriorSmoothing

/-!
# Smooth chains of `SL(n, ℂ)`

A smooth singular chain of complex matrices whose simplices have values of determinant one comes
from a singular chain of `SL(n, ℂ)`. The integral of the invariant three-form over it is the value
of the Cheeger–Chern–Simons cocycle up to a left invariant function of the boundary that vanishes
on simplices in left cosets of the unitriangular group.

## Main definitions and results

* `Gauge.matrixOf n`: an element of `SL(n, ℂ)` as a matrix.
* `Gauge.MatrixChain.exists_push_eq`: the chain of `SL(n, ℂ)`.
* `Gauge.exists_chainCocycle_eq_integral`: the integral and the cocycle.
-/

open Finsupp SingularSubdivision Matrix MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.L2Operator Real

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

variable {n k : ℕ}

variable (n) in
/-- An element of `SL(n, ℂ)` as a matrix. -/
def matrixOf : C(SpecialLinearGroup (Fin n) ℂ, Matrix (Fin n) (Fin n) ℂ) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- Different chains of `SL(n, ℂ)` are different chains of matrices. -/
theorem push_matrixOf_injective : Function.Injective (push (matrixOf n) k) :=
  push_injective Subtype.val_injective

namespace MatrixChain

/-- A smooth chain of matrices of determinant one comes from a singular chain of `SL(n, ℂ)`. -/
theorem exists_push_eq {d : MatrixChain n k} (hd : ∀ σ ∈ d.support, ∀ t, (σ.1 t).det = 1) :
    ∃ z, push (matrixOf n) k z = Manifold.toSChain k d := by
  classical
  refine ⟨∑ σ ∈ d.support.attach, single ⟨fun t => ⟨σ.1.1 t, hd σ.1 σ.2 t⟩,
    Continuous.subtype_mk σ.1.continuous _⟩ (d σ.1), ?_⟩
  conv_rhs => rw [← d.sum_single, Finsupp.sum, map_sum, ← Finset.sum_attach d.support]
  rw [map_sum]
  refine Finset.sum_congr rfl fun σ _ => (push_single _ _ _).trans ?_
  exact (mapDomain_single (f := fun σ : Manifold.SmoothSimplex 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ)
    (Matrix (Fin n) (Fin n) ℂ) k => (⟨σ.1, σ.continuous⟩ : C(Splx k, _)))).symm

/-- The simplices of the chain of `SL(n, ℂ)` are simplices of the smooth chain. -/
theorem exists_mem_support {d : MatrixChain n k} {z : SChain (SpecialLinearGroup (Fin n) ℂ) k}
    (h : push (matrixOf n) k z = Manifold.toSChain k d)
    {τ : C(Splx k, SpecialLinearGroup (Fin n) ℂ)} (hτ : τ ∈ z.support) :
    ∃ σ ∈ d.support, ∀ t, σ.1 t = τ t := by
  classical
  have hinj : Function.Injective fun σ : C(Splx k, SpecialLinearGroup (Fin n) ℂ) =>
      (matrixOf n).comp σ := fun a b hab =>
    ContinuousMap.ext fun t => Subtype.ext (DFunLike.congr_fun hab t)
  have hmem : (matrixOf n).comp τ ∈ (Manifold.toSChain k d).support := by
    rw [← h]
    exact (Finsupp.mapDomain_support_of_injective hinj z).symm ▸ Finset.mem_image_of_mem _ hτ
  obtain ⟨σ, hσ, e⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hmem)
  exact ⟨σ, hσ, fun t => DFunLike.congr_fun e t⟩

/-- The simplices of the smooth chain are simplices of the chain of `SL(n, ℂ)`. -/
theorem exists_eq_of_mem_support {d : MatrixChain n k}
    {z : SChain (SpecialLinearGroup (Fin n) ℂ) k}
    (h : push (matrixOf n) k z = Manifold.toSChain k d)
    {σ : Manifold.SmoothSimplex 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) (Matrix (Fin n) (Fin n) ℂ) k}
    (hσ : σ ∈ d.support) : ∃ τ ∈ z.support, ∀ t, σ.1 t = τ t := by
  classical
  have hmem := Manifold.mem_support_toSChain hσ
  rw [← h] at hmem
  obtain ⟨τ, hτ, e⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hmem)
  exact ⟨τ, hτ, fun t => (DFunLike.congr_fun e t).symm⟩

/-- A smooth chain of matrices that comes from `SL(n, ℂ)` comes from the open set `detSlit n`. -/
theorem exists_pushChain_eq {d : MatrixChain n k} {z : SChain (SpecialLinearGroup (Fin n) ℂ) k}
    (h : push (matrixOf n) k z = Manifold.toSChain k d) :
    ∃ c : Manifold.SmoothSimplex 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) (detSlit n) k →₀ ℤ,
      Manifold.pushChain (J := 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ)) contMDiff_subtype_val k c = d ∧
        Manifold.toSChain k c = push (slInclusion n) k z := by
  obtain ⟨c, rfl⟩ := Manifold.exists_pushChain_opens_eq (O := detSlit n) (c := d) fun σ hσ t => by
    obtain ⟨τ, -, e⟩ := exists_eq_of_mem_support h hσ
    rw [e]
    exact coe_mem_detSlit n (τ t)
  refine ⟨c, rfl, push_injective (φ := Manifold.opensIncl (detSlit n)) Subtype.val_injective ?_⟩
  rw [← Manifold.toSChain_pushChain_opens, ← h, push_push]
  rfl

/-- The integral over a smooth simplex of matrices of determinant one is a cubic period. -/
theorem integral_single
    {σ : Manifold.SmoothSimplex 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) (Matrix (Fin n) (Fin n) ℂ) 3}
    {τ : Manifold.SmoothSimplex 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) (detSlit n) 3}
    (hτ : ∀ t, (τ.1 t).1 = σ.1 t) (hσ : ∀ t, (σ.1 t).det = 1) :
    MatrixChain.integral (single σ 1) = -(1 / 6) * cubicPeriod (unitDet n) (single τ 1) := by
  obtain ⟨f, hf, hfτ⟩ := τ.exists_eq_map_inclusion
  have hg : ContMDiff 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) ∞
      fun v => f (Manifold.barycentric v) := hf.comp (Manifold.contDiff_barycentric 3).contMDiff
  have hgτ : ∀ u : stdSimplex ℝ (Fin 4), f (Manifold.barycentric (Fin.tail u.1)) = τ.1 u :=
    fun u => by
      rw [Manifold.barycentric_tail u.2.2, hfτ]
      rfl
  rw [← Manifold.SmoothSimplex.standard_map_eq τ hg hgτ, ← Manifold.pushChain_single,
    ← cubicPeriod_comap, cubicPeriod_standard, MatrixChain.integral,
    Finsupp.sum_single_index (by simp), Int.cast_one, one_mul, ← integral_const_mul]
  refine setIntegral_congr_fun (AffineSimplex.isClosed 3).measurableSet fun x hx => ?_
  set G : GaugeTransformation 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ) (specialLinearMker n) :=
    (unitDet n).comap hg
  have hG : ∀ y ∈ Manifold.affineSimplex 3,
      σ.affine 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) y = G.toFun y := fun y hy => by
    have h1 : (f (Manifold.barycentric y)).1 =
        σ.1 (Manifold.affineSimplex.toStdSimplex ⟨y, hy⟩) := by
      rw [← hτ, ← hgτ]
      exact congrArg (fun v => (f (Manifold.barycentric v)).1)
        (Fin.tail_cons (α := fun _ : Fin 4 => ℝ) (1 - ∑ j, y j) y).symm
    rw [Manifold.SmoothSimplex.affine_of_mem _ hy, ← h1]
    exact (unitDet_apply_of_det_eq_one n (by rw [h1, hσ])).symm
  have hGd : DifferentiableAt ℝ G.toFun x :=
    ((contMDiff_iff_contDiff.1 G.smooth').differentiable (by simp)).differentiableAt
  have hd : fderivWithin ℝ (σ.affine 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ)) (Manifold.affineSimplex 3) x =
      fderiv ℝ G.toFun x := by
    rw [fderivWithin_congr hG (hG x hx)]
    exact hGd.fderivWithin (AffineSimplex.uniqueMDiffWithinAt hx).uniqueDiffWithinAt
  have hdet : (G.toFun x).det = 1 := by
    rw [← hG x hx, Manifold.SmoothSimplex.affine_of_mem _ hx, hσ]
  simp only [sigmaForm, periodDensity, cubicTrace, hd, hG x hx]
  rw [Matrix.inv_def, hdet, Ring.inverse_one, one_smul, Ring.lie_def]
  ring

/-- The integral over a smooth chain of matrices of determinant one is a cubic period. -/
theorem integral_pushChain
    {c : Manifold.SmoothSimplex 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) (detSlit n) 3 →₀ ℤ}
    (hc : ∀ τ ∈ c.support, ∀ t, (τ.1 t).1.det = 1) :
    MatrixChain.integral (Manifold.pushChain (J := 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ))
      contMDiff_subtype_val 3 c) = -(1 / 6) * cubicPeriod (unitDet n) c := by
  have e : ∀ τ ∈ c.support, MatrixChain.integral (single (τ.map
      (J := 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ)) contMDiff_subtype_val) 1) =
        -(1 / 6) * cubicPeriod (unitDet n) (single τ 1) := fun τ hτ =>
    integral_single (fun _ => rfl) (hc τ hτ)
  rw [MatrixChain.integral, Manifold.pushChain, lmapDomain_apply,
    sum_mapDomain_index (fun _ => by simp) fun _ _ _ => by push_cast; ring]
  conv_rhs => rw [← c.sum_single, Finsupp.sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ hτ => ?_
  have h := e τ hτ
  rw [MatrixChain.integral, sum_single_index (by simp), Int.cast_one, one_mul] at h
  beta_reduce
  rw [h, ← smul_single_one τ (c τ), map_zsmul, zsmul_eq_mul]
  ring

end MatrixChain

variable (n) in
/-- **The integral and the cocycle.** On the singular chain of `SL(n, ℂ)` given by a smooth chain of
matrices the cocycle is the integral plus a left invariant function of the boundary, zero on
simplices in cosets of `N`. -/
theorem exists_chainCocycle_eq_integral :
    ∃ D : SChain (SpecialLinearGroup (Fin n) ℂ) 2 →+
        ℂ ⧸ AddSubgroup.zmultiples (4 * π ^ 2 : ℂ),
      (∀ (a : SpecialLinearGroup (Fin n) ℂ) z,
        D (push ⟨fun b => a * b, continuous_const_mul a⟩ 2 z) = D z) ∧
      (∀ (τ : C(Splx 2, SpecialLinearGroup (Fin n) ℂ)) (a : SpecialLinearGroup (Fin n) ℂ),
        (∀ t, a⁻¹ * τ t ∈ Ptolemy.unipotentSubgroup n) → D (single τ 1) = 0) ∧
      ∀ (z : SChain (SpecialLinearGroup (Fin n) ℂ) 3) (d : MatrixChain n 3),
        push (matrixOf n) 3 z = Manifold.toSChain 3 d →
          chainCocycle n z = (d.integral : ℂ ⧸ AddSubgroup.zmultiples (4 * π ^ 2 : ℂ)) +
            D (sbdry _ 2 z) := by
  obtain ⟨D, h1, h2, h3⟩ := exists_chainCocycleBoundary n
  refine ⟨D, h1, h2, fun z d hzd => ?_⟩
  obtain ⟨c, rfl, hcz⟩ := MatrixChain.exists_pushChain_eq hzd
  rw [h3 z c hcz, MatrixChain.integral_pushChain fun τ hτ t => ?_]
  classical
  have h := Manifold.mem_support_toSChain hτ
  rw [hcz] at h
  obtain ⟨υ, -, e⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support h)
  rw [← show (υ t).1 = (τ.1 t).1 from congrArg Subtype.val (DFunLike.congr_fun e t)]
  exact (υ t).2

end Gauge

end
