/-
Parallel transport of complex lines over a cylinder.
-/
import Canon.Lemmas.Analysis.LinearEquationLine
import Canon.Lemmas.Analysis.ParametricManifoldIntegral
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Line
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.LineMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.LinearSolution
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Transport of complex lines

A smooth field of complex lines over `ℝ × Y` is isomorphic to its restriction to `{0} × Y`.

## Main result

* `FurtherProofs.InstantonKnot.IsLineField.exists_transport`: parallel transport.
-/

open scoped Manifold ContDiff Matrix ComplexConjugate
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

section Algebra

variable {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- Solutions of linear equations are determined by their value at zero. -/
private theorem eq_zero_of_hasDerivAt {B u : ℝ → 𝔸} (hB : Continuous B)
    (hu : ∀ t, HasDerivAt u (B t * u t) t) (h0 : u 0 = 0) (t : ℝ) : u t = 0 := by
  have h := LinearTransport.eqOn_of_hasDerivWithinAt (γ := fun σ => t • B (t * σ))
    (u := fun σ => u (t * σ)) (v := fun _ => 0) (by fun_prop) (fun σ _ => ?_)
    (fun σ _ => by simpa using hasDerivWithinAt_const σ (Icc 0 1) (0 : 𝔸)) (by simpa using h0)
    (right_mem_Icc.2 zero_le_one)
  · simpa using h
  · have h1 : HasDerivAt (fun σ : ℝ => t * σ) t σ := by simpa using (hasDerivAt_id σ).const_mul t
    simpa [Function.comp_def] using ((hu (t * σ)).scomp σ h1).hasDerivWithinAt (s := Icc 0 1)

variable [StarRing 𝔸] [CStarRing 𝔸] [StarModule ℝ 𝔸] [NormOneClass 𝔸] [CompleteSpace 𝔸]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [J.Boundaryless] {Y : Type*}
  [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold J ∞ Y] {P : ℝ × Y → 𝔸}

/-- **Parallel transport** along a smooth family of projections. -/
private theorem exists_transport_of_isStarProjection
    (hP : ContMDiff (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, 𝔸) ∞ P) (h : ∀ p, IsStarProjection (P p)) :
    ∃ W : ℝ × Y → 𝔸, ContMDiff (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, 𝔸) ∞ W ∧
      (∀ t y, P (t, y) * W (t, y) = W (t, y)) ∧ (∀ t y, W (t, y) * P (0, y) = W (t, y)) ∧
        (∀ t y, star (W (t, y)) * W (t, y) = P (0, y)) ∧
          ∀ ℓ, (∀ t y, P (t + ℓ, y) = P (t, y)) → ∀ t y, W (t + ℓ, y) = W (t, y) * W (ℓ, y) := by
  let D : ℝ × Y → 𝔸 := fun p => deriv (fun s => P (s, p.2)) p.1
  have hPy (y : Y) : ContDiff ℝ ∞ fun t => P (t, y) :=
    (hP.comp (contMDiff_id.prodMk contMDiff_const)).contDiff
  have hd (t : ℝ) (y : Y) : HasDerivAt (fun s => P (s, y)) (D (t, y)) t :=
    ((hPy y).differentiable (by simp) t).hasDerivAt
  have hDc : ContMDiff (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, 𝔸) ∞ D := by
    have h1 := ParametricManifoldIntegral.contMDiffOn_fderiv isOpen_univ hP.contMDiffOn
    rw [univ_prod_univ, contMDiffOn_univ] at h1
    exact h1.clm_apply contMDiff_const
  have hDy (y : Y) : Continuous fun t => D (t, y) := hDc.continuous.comp (by fun_prop)
  have hPP (p : ℝ × Y) : P p * P p = P p := (h p).isIdempotentElem
  have hPs (p : ℝ × Y) : star (P p) = P p := (h p).isSelfAdjoint
  -- derivatives of projections
  have hDP (t : ℝ) (y : Y) : D (t, y) * P (t, y) + P (t, y) * D (t, y) = D (t, y) :=
    ((hd t y).mul (hd t y)).unique ((hd t y).congr_of_eventuallyEq (.of_forall fun s => hPP _))
  have hPDP (t : ℝ) (y : Y) : P (t, y) * D (t, y) * P (t, y) = 0 := by
    have h1 := congrArg (P (t, y) * ·) (hDP t y)
    simp only [mul_add, ← mul_assoc, hPP] at h1
    simpa using h1
  have hDs (t : ℝ) (y : Y) : star (D (t, y)) = D (t, y) :=
    (hd t y).star.unique ((hd t y).congr_of_eventuallyEq (.of_forall fun s => hPs _))
  choose G hG0 hG using fun y => LinearEquationLine.exists_solution (hDy y)
  have hGc : ContMDiff (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, 𝔸) ∞ fun p : ℝ × Y => G p.2 p.1 := by
    have h1 := contMDiffOn_linearSolution isOpen_univ (u := fun p : ℝ × Y => G p.2 p.1)
      hDc.contMDiffOn (fun y _ => hG0 y) fun t y _ => hG y t
    rwa [univ_prod_univ, contMDiffOn_univ] at h1
  let W : ℝ × Y → 𝔸 := fun p => G p.2 p.1 * P (0, p.2)
  have hW (t : ℝ) (y : Y) : HasDerivAt (fun s => W (s, y)) (D (t, y) * W (t, y)) t :=
    ((hG y t).mul_const (P (0, y))).congr_deriv (mul_assoc _ _ _)
  have hW0 (y : Y) : W (0, y) = P (0, y) := by
    show G y 0 * P (0, y) = _
    rw [hG0, one_mul]
  have hPW (t : ℝ) (y : Y) : P (t, y) * W (t, y) = W (t, y) := by
    refine sub_eq_zero.1 (eq_zero_of_hasDerivAt (u := fun t => P (t, y) * W (t, y) - W (t, y))
      (B := fun t => -(P (t, y) * D (t, y))) ?_ (fun t => ?_) ?_ t)
    · exact ((hPy y).continuous.mul (hDy y)).neg
    · refine (((hd t y).mul (hW t y)).sub (hW t y)).congr_deriv ?_
      have h1 := congrArg (· * W (t, y)) (hPDP t y)
      simp only [zero_mul, mul_assoc] at h1
      simp only [mul_sub, neg_mul, mul_assoc, h1]
      abel
    · rw [hW0, hPP, sub_self]
  refine ⟨W, ?_, hPW, fun t y => ?_, fun t y => ?_, fun ℓ hℓ t y => ?_⟩
  · exact (contDiff_mul (𝕜 := ℝ) (𝔸 := 𝔸)).contMDiff.comp
      (hGc.prodMk_space (hP.comp (contMDiff_const.prodMk contMDiff_snd)))
  · show G y t * P (0, y) * P (0, y) = G y t * P (0, y)
    rw [mul_assoc, hPP]
  · have h1 (t : ℝ) : HasDerivAt (fun t => star (W (t, y)) * W (t, y)) 0 t := by
      refine ((hW t y).star.mul (hW t y)).congr_deriv ?_
      have h2 : star (W (t, y)) * D (t, y) * W (t, y) = 0 := by
        have h3 := congrArg (star (W (t, y)) * · * W (t, y)) (hPDP t y)
        have h4 := congrArg star (hPW t y)
        rw [star_mul, hPs] at h4
        simp only [mul_assoc, hPW, mul_zero, zero_mul] at h3
        rw [← mul_assoc, h4, ← mul_assoc] at h3
        exact h3
      rw [star_mul, hDs, h2, zero_add]
      exact (mul_assoc _ _ _).symm.trans h2
    have h2 := is_const_of_deriv_eq_zero (fun t => (h1 t).differentiableAt) (fun t => (h1 t).deriv)
      t 0
    rw [h2, hW0, hPs, hPP]
  · refine sub_eq_zero.1 (eq_zero_of_hasDerivAt
      (u := fun t => W (t + ℓ, y) - W (t, y) * W (ℓ, y)) (hDy y) (fun t => ?_) ?_ t)
    · have h1 : D (t + ℓ, y) = D (t, y) := by
        have h2 := ((hd (t + ℓ) y).comp_add_const t ℓ)
        exact h2.unique ((hd t y).congr_of_eventuallyEq (.of_forall fun s => hℓ s y))
      refine (((hW (t + ℓ) y).comp_add_const t ℓ).sub ((hW t y).mul_const _)).congr_deriv ?_
      rw [h1, mul_sub, mul_assoc]
    · rw [zero_add, hW0, ← zero_add ℓ, ← hℓ 0 y, hPW, sub_self]

end Algebra

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [J.Boundaryless] {Y : Type*}
  [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold J ∞ Y]
  {P : ℝ × Y → Matrix (Fin m) (Fin m) ℂ}

/-- **Parallel transport of lines.** -/
theorem IsLineField.exists_transport (h : IsLineField (𝓘(ℝ, ℝ).prod J) P) :
    ∃ W : ℝ × Y → Matrix (Fin m) (Fin m) ℂ,
      (∀ a b, ContMDiff (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℂ) ∞ fun p => W p a b) ∧
        (∀ t y, MapsLine (W (t, y)) (P (0, y)) (P (t, y))) ∧
          ∀ ℓ, (∀ t y, P (t + ℓ, y) = P (t, y)) → ∀ t y, W (t + ℓ, y) = W (t, y) * W (ℓ, y) := by
  rcases isEmpty_or_nonempty Y with hY | ⟨⟨y₀⟩⟩
  · exact ⟨0, fun a b p => hY.elim p.2, fun t y => hY.elim y, fun ℓ _ t y => hY.elim y⟩
  obtain ⟨s₀, hs₀⟩ := h.exists_projectsOnto (0, y₀)
  obtain ⟨a₀, -⟩ := hs₀.exists_ne_zero
  have : Nonempty (Fin m) := ⟨a₀⟩
  let Φ := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin m)
  have hP : ContMDiff (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m))
      ∞ fun p => Φ (P p) := by
    have h1 (a b : Fin m) : ContMDiff (𝓘(ℝ, ℝ).prod J)
        𝓘(ℝ, EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m)) ∞
          fun p => P p a b • Φ (Matrix.single a b 1) :=
      ((ContinuousLinearMap.toSpanSingleton ℂ
        (Φ (Matrix.single a b 1))).restrictScalars ℝ).contMDiff.comp (h.contMDiff a b)
    refine (contMDiff_finsetSum (t := Finset.univ) fun a _ =>
      contMDiff_finsetSum (t := Finset.univ) fun b _ => h1 a b).congr fun p => ?_
    conv_lhs => rw [Matrix.matrix_eq_sum_single (P p)]
    simp only [map_sum, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
  have hs (p : ℝ × Y) : IsStarProjection (Φ (P p)) := by
    obtain ⟨s, hs⟩ := h.exists_projectsOnto p
    refine ⟨?_, ?_⟩
    · refine (map_mul Φ _ _).symm.trans (congrArg Φ ?_)
      ext a b
      rw [Matrix.mul_apply, ← mul_one (P p a b), ← hs.sum_eq, Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by
        rw [hs.apply_eq, hs.apply_eq, hs.apply_eq]
        ring
    · refine (map_star Φ _).symm.trans (congrArg Φ ?_)
      ext a b
      simp [Matrix.star_apply, hs.apply_eq, mul_comm]
  obtain ⟨W, hW, h1, h2, h3, h4⟩ := exists_transport_of_isStarProjection hP hs
  have hWΦ (p : ℝ × Y) : Φ (Φ.symm (W p)) = W p := Φ.apply_symm_apply (W p)
  refine ⟨fun p => Φ.symm (W p), fun a b => ?_, fun t y => ?_, fun ℓ hℓ t y =>
    (congrArg Φ.symm (h4 ℓ (fun t y => congrArg Φ (hℓ t y)) t y)).trans (map_mul Φ.symm _ _)⟩
  · have h5 := ((((EuclideanSpace.proj a).comp (ContinuousLinearMap.apply ℂ _
      (EuclideanSpace.single b (1 : ℂ)))).restrictScalars ℝ).contMDiff (n := ∞)).comp hW
    refine h5.congr fun p => ?_
    refine Eq.trans ?_ (congrArg (fun A : EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m) =>
      (A (EuclideanSpace.single b 1)).ofLp a) (hWΦ p))
    beta_reduce
    rw [Matrix.ofLp_toEuclideanCLM]
    simp
  · obtain ⟨s, hs⟩ := h.exists_projectsOnto (t, y)
    obtain ⟨s', hs'⟩ := h.exists_projectsOnto (0, y)
    have h5 : Φ.symm (Φ (P (t, y)) * W (t, y) * Φ (P (0, y))) = Φ.symm (W (t, y)) := by rw [h1, h2]
    have h6 := congrArg Φ.symm (h3 t y)
    rw [map_mul, map_mul, Φ.symm_apply_apply, Φ.symm_apply_apply] at h5
    rw [map_mul, map_star, Φ.symm_apply_apply] at h6
    show MapsLine (Φ.symm (W (t, y))) _ _
    generalize Φ.symm (W (t, y)) = A at h5 h6 ⊢
    have h7 : ∑ a, ∑ b, ‖A a b‖ ^ 2 = 1 := by
      have h7 := hs'.sum_eq
      simp only [← hs'.apply_eq, ← h6, Matrix.mul_apply, Matrix.star_apply] at h7
      rw [Finset.sum_comm] at h7
      have h9 : ((∑ a, ∑ b, ‖A a b‖ ^ 2 : ℝ) : ℂ) = 1 := by
        refine Eq.trans ?_ h7
        push_cast
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
          rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
          push_cast
          rfl
      exact_mod_cast h9
    have h8 := hs'.mapsLine_compression hs (A := A) (fun h8 => ?_)
    · rwa [compression, h5, h7, Real.sqrt_one, inv_one, one_smul] at h8
    · rw [← h5, h8] at h7
      simp at h7

end FurtherProofs.InstantonKnot
