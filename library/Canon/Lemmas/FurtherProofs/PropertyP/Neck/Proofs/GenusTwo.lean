/-
The coordinates of a closed surface of genus two which are adapted to a map to the circle.
-/
import Canon.Bridge.Proofs.Surface.ClosedModel
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.CircleMap
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.SewnTori
import Canon.Lemmas.StableMappingClass.Moduli.HolomorphicGenus.RealSurface
import Canon.Lemmas.Surface.SmoothClassification
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.Proofs.BandMap
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.Proofs.CircleMaps
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.Proofs.ClassLattice

/-!
# Closed surfaces of genus two

A closed oriented surface of genus two is a double torus, and the two tori may be chosen so that a
given map to the circle, which is onto on the fundamental group, winds in one direction of the lower
torus only.

## Main results

* `FurtherProofs.PropertyP.exists_isDoubleTorus`
-/

open scoped ContDiff Manifold unitInterval
open Set Function Bruschlinsky

noncomputable section

namespace FurtherProofs.PropertyP

/-- A map to the circle with angles on the two tori is onto on the fundamental group. -/
theorem IsTorusAngle.surjective_loopDegree {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {R : Type*} [TopologicalSpace R]
    [ChartedSpace H R] [PathConnectedSpace R] {up low : ℂ → R} {c : C(R, Circle)} {α β : ℂ → ℝ}
    (h : IsTorusAngle up low c α β) (hlow : IsHoledTorus J low) (x : R) :
    Surjective (loopDegree x c) := by
  have hz : ∀ t : ℝ, (⟨1 / 2, t⟩ : ℂ) ∈ holedPlane := fun t m n =>
    Or.inl (lt_abs_sub_intCast (by norm_num) m)
  have hk : Continuous fun t : I => (⟨1 / 2, t⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_subtype_val)
  have h1 : (⟨1 / 2, 1⟩ : ℂ) = ⟨1 / 2, 0⟩ + ⟨(0 : ℤ), (1 : ℤ)⟩ := by simp [Complex.ext_iff]
  let l : Path (low ⟨1 / 2, 0⟩) (low ⟨1 / 2, 0⟩) :=
    ⟨⟨fun t => low ⟨1 / 2, t⟩, continuous_iff_continuousAt.2 fun t =>
      ContinuousAt.comp (f := fun t : I => (⟨1 / 2, t⟩ : ℂ))
        (hlow.isLocalDiffeomorphAt _ (hz t)).contMDiffAt.continuousAt hk.continuousAt⟩, rfl,
      (congrArg low h1).trans (hlow.add_eq (hz 0) 0 1)⟩
  have h2 : ContinuousOn β holedPlane := h.continuousOn_low
  refine FurtherProofs.PropertyP.surjective_loopDegree c (l := l) ?_ x
  rw [Circle.displacement_eq c l ⟨fun t => 2 * Real.pi * β ⟨1 / 2, t⟩,
    continuous_const.mul (h2.comp_continuous hk fun t => hz t)⟩ fun t =>
      (h.apply_low _ (hz t)).symm]
  show (2 * Real.pi * β ⟨1 / 2, 1⟩ - 2 * Real.pi * β ⟨1 / 2, 0⟩) / _ = 1
  rw [h1, h.low_add _ 0 1 (hz 0), div_eq_one_iff_eq (by positivity)]
  push_cast
  ring

variable {R : Type} [TopologicalSpace R] [T2Space R] [CompactSpace R]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) R] [IsManifold (𝓡 2) ∞ R]

/-- **Coordinates of a closed surface of genus two** adapted to a map to the circle. -/
theorem exists_isDoubleTorus (o : Manifold.Orientation (𝓡 2) R) (hR : Surface.IsOfType R 2 0 0)
    {x : R} {c : C(R, Circle)} (hc : Surjective (loopDegree x c)) :
    ∃ (up low : ℂ → R) (α β : ℂ → ℝ), IsDoubleTorus (𝓡 2) up low ∧ IsTorusAngle up low c α β := by
  obtain ⟨oS⟩ := StableMappingClass.Moduli.exists_orientation_real SewnTori
  obtain ⟨Y, _, _, _, oY, Ψ, -⟩ := oS.exists_overEuclidean Complex.finrank_real_complex
  obtain ⟨e, -⟩ := Surface.exists_diffeomorph_of_isOfType oY o
    (isOfType_sewnTori.of_homeomorph Ψ.toHomeomorph) hR
  have h := isDoubleTorus_sewnTori.comp_diffeomorph (Ψ.trans e)
  obtain ⟨c₀, α, β, hc₀⟩ := h.exists_circleMap
  have := hR.pathConnectedSpace
  obtain ⟨Θ, hΘ⟩ := exists_diffeomorph_cls_eq o hR
    (hc₀.surjective_loopDegree h.isHoledTorus_low x) hc
  obtain ⟨u, hu⟩ := cls_eq_cls_iff.1 hΘ
  have h1 : IsTorusAngle (Θ.symm ∘ Ψ.trans e ∘ upperTorus) (Θ.symm ∘ Ψ.trans e ∘ lowerTorus)
      (c₀ ∘ Θ) α β :=
    ⟨hc₀.1, hc₀.2, by simpa using hc₀.3, by simpa using hc₀.4, hc₀.5, hc₀.6, hc₀.7⟩
  refine ⟨_, _, _, _, h.comp_diffeomorph Θ.symm, h1.mul_exp (h.comp_diffeomorph Θ.symm)
    (u := fun x => -(u x / (2 * Real.pi))) (by fun_prop) fun x => ?_⟩
  have h2 : c₀ (Θ x) / c x = Circle.exp (u x) := hu x
  rw [mul_neg, mul_div_cancel₀ _ (by positivity), Circle.exp_neg, ← h2, inv_div, comp_apply,
    mul_div_cancel]

end FurtherProofs.PropertyP
