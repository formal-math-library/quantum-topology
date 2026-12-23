import Canon.Lemmas.Links2.Proofs.Surface.SimpleClosedCurve
import Canon.Lemmas.Links2.Proofs.Surface.TransverseCurves
import Canon.Lemmas.Manifold.CircleExp
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Setting
import Canon.Published2.Heegaard.DualCurves

/-!
# Dual systems of curves

The standard setting of the proofs has two systems of curves on a surface and calls them dual when
curves with the same number cross once and the others are disjoint.  Its curves are parametrised by
the line with period one; officially, geometrically dual systems consist of curves parametrised by
the circle.  The two notions agree.

## Main results

* `Published2.Links.Surface.transverse_onCircle_iff`: transversality does not depend on the kind of
  parameter.
* `Published2.Links.Surface.isDual_iff`: the two notions of dual systems agree.
-/

open Function Set
open scoped ContDiff Manifold Real

namespace Published2.Links.Surface

section Transverse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- The differential of a curve with period one is that of the curve on the circle after a linear
isomorphism. -/
theorem exists_mfderiv_eq (γ : Canon.SimpleClosedCurve I F) (t : ℝ) :
    ∃ D : ℝ ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 1), ∀ v : ℝ,
      (mfderiv 𝓘(ℝ, ℝ) I γ.toFun t v : E) =
        (mfderiv (𝓡 1) I (onCircle γ) (Circle.exp (2 * π * t)) (D v) : E) := by
  have hψ := Manifold.isLocalDiffeomorph_circleExp_mul (n := ∞) (c := 2 * π) (by positivity) t
  refine ⟨(hψ.mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv, fun v => ?_⟩
  have h : onCircle γ ∘ (fun t => Circle.exp (2 * π * t)) = γ.toFun := funext (onCircle_exp γ)
  have hc := mfderiv_comp t ((contMDiff_onCircle γ).mdifferentiableAt (by simp))
    (hψ.mdifferentiableAt (by simp))
  rw [h] at hc
  exact DFunLike.congr_fun hc v

/-- Two curves are transverse as curves on the circle exactly when they are transverse as curves on
the line. -/
theorem transverse_onCircle_iff (γ δ : Canon.SimpleClosedCurve I F) :
    Manifold.Transverse (𝓡 1) (𝓡 1) I (onCircle γ) (onCircle δ) ↔
      Manifold.Transverse 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) I γ.toFun δ.toFun := by
  have hs : Surjective fun t : ℝ => Circle.exp (2 * π * t) :=
    Circle.exp_surjective.comp (mul_left_surjective₀ (by positivity))
  simp only [Manifold.Transverse, hs.forall, onCircle_exp]
  refine forall₂_congr fun s t => imp_congr_right fun _ => ?_
  obtain ⟨D, hD⟩ := exists_mfderiv_eq γ s
  obtain ⟨D', hD'⟩ := exists_mfderiv_eq δ t
  have h : (Manifold.sumDeriv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) I γ.toFun δ.toFun s t : ℝ × ℝ → E) =
      Manifold.sumDeriv (𝓡 1) (𝓡 1) I (onCircle γ) (onCircle δ) (Circle.exp (2 * π * s))
        (Circle.exp (2 * π * t)) ∘ D.prodCongr D' := by
    funext v
    exact congrArg₂ (fun a b : E => a + b) (hD v.1) (hD' v.2)
  refine Iff.trans ?_ (iff_of_eq (congrArg Surjective h)).symm
  exact ((D.prodCongr D').toEquiv.surjective_comp _).symm

end Transverse

/-- A curve with period one on a surface is a smooth embedding of the circle. -/
theorem isSmoothEmbedding_onCircle {F : Type*} [TopologicalSpace F] [T2Space F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F]
    (γ : Canon.SimpleClosedCurve (𝓡 2) F) :
    Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (onCircle γ) := by
  have : IsManifold (𝓡 1) ∞ Circle := .of_le (n := ω) le_top
  refine Manifold.isSmoothEmbedding_of_injective_mfderiv (by simp) (contMDiff_onCircle γ)
    (injective_onCircle γ) fun z => ?_
  obtain ⟨t, rfl⟩ : ∃ t : ℝ, Circle.exp (2 * π * t) = z :=
    Circle.exp_surjective.comp (mul_left_surjective₀ (by positivity)) z
  obtain ⟨D, hD⟩ := exists_mfderiv_eq γ t
  have h (f : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)) (h1 : f 1 ≠ 0) {v : ℝ} (hv : f v = 0) : v = 0 := by
    rw [← mul_one v, ← smul_eq_mul, map_smul] at hv
    exact (smul_eq_zero.1 hv).resolve_right h1
  refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
  obtain ⟨v, rfl⟩ := D.surjective w
  exact D.map_eq_zero_iff.2 (h (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ.toFun t) (γ.immersion t) ((hD v).trans hw))

/-- The two systems of a standard setting are dual in the sense of the proofs exactly when they are
geometrically dual in the official sense, as systems of curves on the circle. -/
theorem isDual_iff {g : ℕ} (T : Canon.StandardSetting g) :
    T.IsDual ↔ Heegaard.IsGeometricallyDual (𝓡 2) (fun i => onCircle (T.lowVertex.curve i))
      fun i => onCircle (T.highVertex.curve i) := by
  simp only [Canon.StandardSetting.IsDual, meetsOnce_iff, ← transverse_onCircle_iff,
    singleton_iff_unique_mem, ← range_onCircle]
  exact ⟨fun h => ⟨fun i => isSmoothEmbedding_onCircle _, fun i => isSmoothEmbedding_onCircle _,
    h.2, fun i => (h.1 i).2, fun i => (h.1 i).1⟩,
    fun h => ⟨fun i => ⟨h.transverse i, h.existsUnique_mem i⟩, h.disjoint⟩⟩

end Published2.Links.Surface
