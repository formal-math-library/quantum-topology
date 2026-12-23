/-
The equation that presents a map near a holomorphic curve as a graph.
-/
import Canon.Lemmas.FloerApplications.Taubes.Regularity.Graphs.CriticalPoints
import Canon.Lemmas.FloerApplications.Taubes.Regularity.Graphs.CriticalValues
import Canon.Lemmas.FloerApplications.Taubes.Regularity.Graphs.GraphBounds
import Canon.Lemmas.FloerApplications.Taubes.Regularity.Graphs.Solutions
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The equation of a map near a curve

A map near a holomorphic curve, translated by a small number, satisfies the equation of a graph over
a small motion of the curve: the coefficients of the motion are of the order of the distances.

## Main results

* `FarFloer.Taubes.HasGraphBounds.exists_isGraphEquation`: the equation.
-/

universe u

open Complex EmbeddedContact Filter HeegaardFloer Manifold Manifold3 Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace FarFloer.Taubes

variable {N n k : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {ι : M → EuclideanSpace ℝ (Fin N)} {E : TangentBundle (𝓡 3) M → M}
  {G : (ℝ × EuclideanSpace ℝ (Fin N)) × ℝ × EuclideanSpace ℝ (Fin N) →
    ℝ × EuclideanSpace ℝ (Fin N)}
  {P : M → ℝ × EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin N)}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : {J : EndomorphismField (𝓡 3) M // IsCompatibleStructure α J}}
  {o : Manifold.Orientation (𝓡 3) M} {v : Parametrisation M} {e : v.Domain → ℝ × Space}
  {j : v.Domain → EuclideanSpace ℝ (Fin n)} {Z : Finset v.Domain} {B : Set v.Domain}
  {K ρ δ : ℝ} {X : v.Domain → ℂ} {τ : Fin k → v.Domain → ℝ × Space}

/-- **The equation of a map near the curve**, translated by a small number. -/
theorem HasGraphBounds.exists_isGraphEquation [CompactSpace M] [T2Space M]
    (h : HasGraphBounds ι E G P α J.1 v e j Z B K ρ δ) (hE : IsLocalAddition E)
    (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
    (hι : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ ι) (hι1 : Function.Injective ι)
    (hι2 : ∀ x, Function.Injective (ambientDeriv ι x)) (hv : v.IsCurve α J.1)
    (hτ : IsCriticalFamily α J.1 v e X τ) : ∃ C t : ℝ, 1 ≤ C ∧ 0 < t ∧
      ∀ (w : v.Domain → ℝ × M) (s c : ℝ), 0 ≤ s → s + |c| < t →
        IsNear ι v w (s • heightWeight v δ) →
        ∃ (κ : EuclideanSpace ℝ (Fin k)) (U : v.Domain → ℂ), ‖κ‖ ≤ C * (s + |c|) ∧
          IsGraphEquation ι G α J.1 v e δ (C * (s + |c|)) c (ambientDifference ι v w)
            (fun z => ∑ i, κ i • ambientVector ι (v.map z).2 (τ i z)) U := by
  obtain ⟨C₁, t, hC₁, ht, h1⟩ := hτ.exists_apply_eq h.isLineAddition hE hι2
    (finite_diff_immersedPart hα hn hv)
  choose K' hK' h2 using hτ.exists_isTameAt hα hι hι1 hι2 hv h.nonneg
  have hK : 0 ≤ ∑ i, K' i := Finset.sum_nonneg fun i _ => hK' i
  refine ⟨1 + C₁ + C₁ * ∑ i, K' i, t, le_add_of_le_of_nonneg (le_add_of_nonneg_right hC₁)
      (mul_nonneg hC₁ hK), ht,
    fun w s c hs hsc hw => ?_⟩
  have hs' : 0 ≤ s + |c| := by positivity
  obtain ⟨h3, h4⟩ := hw.isTameAt hι h.contMDiffOn h.isOpen
  have h5 := ambientCurve_add_ambientDifference (ι := ι) w c
  obtain ⟨κ, U, h6, h7⟩ := h1 (fun x => ((w x).1 + c, (w x).2)) (s + |c|) hs' hsc fun x hx => by
    have h8 : ((w x).1 + c, ι (w x).2) - ambientCurve ι v x =
        ambientDifference ι v w x + (c, 0) := by
      rw [← h5]
      abel
    have h9 : s * heightWeight v δ x ≤ s :=
      mul_le_of_le_one_right hs (heightWeight_le_one h.nonneg x)
    have h10 : ‖((c, 0) : ℝ × EuclideanSpace ℝ (Fin N))‖ = |c| := by simp [Prod.norm_mk]
    exact (congrArg norm h8).trans_le ((norm_add_le _ _).trans (add_le_add
      ((h4 x hx.1).norm_le.trans h9) h10.le))
  refine ⟨κ, U, h6.trans (by gcongr; linarith [mul_nonneg hC₁ hK]), ?_, h3, ?_, fun z hz =>
    (h4 z hz).mono ?_, fun z hz => ?_, fun z => ⟨(_, _), h5 z⟩, fun z => ⟨∑ i, κ i • τ i z, ?_⟩,
      fun x hx => (h7 x hx).1.trans ?_, fun x hx => (h5 x).trans (h7 x hx).2⟩
  · refine (le_add_of_nonneg_left hs).trans (le_mul_of_one_le_left hs' ?_)
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right hC₁) (mul_nonneg hC₁ hK)
  · refine (IsSmoothAlong.contMDiffOn_ambientVector hι (IsSmoothAlong.sum Finset.univ h.isOpen
      (contMDiff_snd.comp_contMDiffOn h.contMDiffOn) fun i _ => IsSmoothAlong.smul
        (a := fun _ => κ i) h.isOpen contMDiffOn_const (hτ.isSmoothAlong i))).congr fun z _ => ?_
    rw [map_sum]
    simp only [map_smul]
  · refine mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right (abs_nonneg c)).trans
      (le_mul_of_one_le_left hs' ?_)) (Real.exp_pos _).le
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right hC₁) (mul_nonneg hC₁ hK)
  · refine ((IsTameAt.sum Finset.univ fun i _ => (h2 i z hz).const_smul (κ i)).congr
      (.of_forall fun y => by simp [Finset.sum_apply])).mono ?_
    have h8 : ∑ i, |κ i| * (K' i * heightWeight v δ z) ≤
        ∑ i, C₁ * (s + |c|) * (K' i * heightWeight v δ z) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ((PiLp.norm_apply_le κ i).trans h6)
        (mul_nonneg (hK' i) (Real.exp_pos _).le)
    refine h8.trans ?_
    rw [← Finset.mul_sum, ← Finset.sum_mul]
    have h9 : 0 ≤ (1 + C₁) * (s + |c|) * heightWeight v δ z :=
      mul_nonneg (by positivity) (Real.exp_pos _).le
    linarith
  · rw [map_sum]
    simp only [map_smul]
  · gcongr
    linarith [mul_nonneg hC₁ hK]

end FarFloer.Taubes
