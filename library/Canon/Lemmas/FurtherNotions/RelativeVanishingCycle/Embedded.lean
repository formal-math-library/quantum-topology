import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler.Transport
import Canon.Lemmas.FurtherNotions.RelativeVanishingCycle.Levels
import Canon.Lemmas.FurtherNotions.RelativeVanishingCycle.Presentation
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The fibres of a holomorphic function as a family

Let `f` be a holomorphic function on a complex manifold that is embedded in a Hermitian vector space.
Over the path `(1 - s) t` into zero the fibres of `f` have equations that are independent at their
regular points and dependent at the critical points in the last fibre.  So for a compact set `K` of
critical points of value zero, the points of a fibre that parallel transport carries into `K` are the
relative vanishing cycle of `K`.

## Main results

* `FurtherNotions.VanishingCycle.exists_isEquationAt`
* `FurtherNotions.VanishingCycle.isRelativeVanishingCycle_iff`
-/

open Function Set Filter Topology EmbeddedKahler Manifold
open scoped ContDiff InnerProductSpace Manifold

namespace FurtherNotions.VanishingCycle

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {V H M : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [TopologicalSpace H]
  {I : ModelWithCorners ℂ V H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  {j : M → E} {f : M → ℂ} (hj : IsSmoothEmbedding I 𝓘(ℂ, E) ω j) (hf : ContMDiff I 𝓘(ℂ) ω f)
include hj hf

/-- The fibres over the path `(1 - s) t` have equations that are independent at the regular points
near a given one, and dependent at that one if it is critical. -/
theorem exists_isEquationAt (m : M) (t : ℂ) : ∃ (k : ℕ) (g : ℝ × E → Fin k → ℂ),
    (∀ s S, IsEquationAt (fun s => j '' (f ⁻¹' {(1 - s) • t})) S s (j m) g) ∧
    (∀ᶠ y in 𝓝 (j m), ∀ m', j m' = y → mvfderiv I f m' ≠ 0 → ∀ s : ℝ,
      Surjective (fderiv ℂ (fun x => g (s, x)) y)) ∧
    (mvfderiv I f m = 0 → ∀ s : ℝ, ¬ Surjective (fderiv ℂ (fun x => g (s, x)) (j m))) := by
  obtain ⟨N, G, h, hmN, -, hc⟩ := exists_isPresentation hj hf (univ_mem (f := 𝓝 m))
  have hfd : FiniteDimensional ℂ (hj.isImmersion.isImmersionAt m).complement :=
    FiniteDimensional.of_injective
      ((hj.isImmersion.isImmersionAt m).equiv.toLinearMap ∘ₗ LinearMap.inr ℂ V _)
      ((hj.isImmersion.isImmersionAt m).equiv.injective.comp fun x y hxy => congrArg Prod.snd hxy)
  let W := ℂ × (hj.isImmersion.isImmersionAt m).complement
  let e : W ≃L[ℂ] (Fin (Module.finrank ℂ W) → ℂ) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  have hG : ∀ y ∈ N, HasFDerivAt G (fderiv ℂ G y) y := fun y hy => (h.hasStrictFDerivAt hy).hasFDerivAt
  -- the derivatives of the equations are those of the presentation
  have he : ∀ y ∈ N, ∀ s : ℝ, Surjective (fderiv ℂ (fun x => e (G x - (((1 - s) • t, 0) : W))) y) ↔
      Surjective (fderiv ℂ G y) := fun y hy s => by
    have h1 : HasFDerivAt (fun x => e (G x - (((1 - s) • t, 0) : W))) _ y :=
      e.hasFDerivAt.comp y ((hG y hy).sub_const _)
    rw [h1.fderiv]
    exact EquivLike.comp_surjective _ e
  refine ⟨_, fun p => e (G p.2 - ((1 - p.1) • t, 0)), fun s S => ?_, ?_, fun hm s hs => ?_⟩
  · have hN : ∀ᶠ p : ℝ × E in 𝓝 (s, j m), p.2 ∈ N := continuousAt_snd (h.isOpen.mem_nhds hmN)
    refine hN.mono fun p hp => ⟨?_, ?_, fun _ => ?_⟩
    · have h1 : ContDiffAt ℝ ∞ (fun p : ℝ × E => G p.2) p :=
        (((h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hp)).restrict_scalars ℝ).of_le le_top).comp p
          contDiffAt_snd
      exact (e.contDiff.restrict_scalars ℝ).contDiffAt.comp p (h1.sub (by fun_prop))
    · exact e.differentiableAt.comp p.2
        ((hG p.2 hp).differentiableAt.sub_const (((1 - p.1) • t, 0) : W))
    · rw [h.mem_image_iff hp, map_eq_zero_iff e e.injective, sub_eq_zero]
  · filter_upwards [h.isOpen.mem_nhds hmN] with y hy m' hm' hf' s
    subst hm'
    refine (he _ hy s).2 fun x => ?_
    -- the function has a direction of growth
    obtain ⟨ξ, hξ⟩ : ∃ ξ, mvfderiv I f m' ξ ≠ 0 := by
      by_contra! h1
      exact hf' (ContinuousLinearMap.ext h1)
    obtain ⟨v, hv⟩ := h.surjective (j m') hy x.2
    refine ⟨v + ((x.1 - (fderiv ℂ G (j m') v).1) / mvfderiv I f m' ξ) • mvfderiv I j m' ξ, ?_⟩
    rw [map_add, map_smul, h.fderiv_mvfderiv hy ((hj.contMDiff m').mdifferentiableAt (by simp))
      ((hf m').mdifferentiableAt (by simp))]
    refine Prod.ext ?_ (by simp [hv])
    simp [div_mul_cancel₀ _ hξ]
  · obtain ⟨v, hv⟩ := (he _ hmN s).1 hs (1, 0)
    exact zero_ne_one ((hc hm v).symm.trans (congrArg Prod.fst hv))

/-- **Relative vanishing cycles of a holomorphic function.**  Let zero be the only critical value of
`f`, and `K` a compact set of critical points.  The relative vanishing cycle of `K` in the fibre over
`(1 - s₀) t` is the set of the points that parallel transport along `(1 - s) t` carries into `K`. -/
theorem isRelativeVanishingCycle_iff (hcrit : ∀ m, mvfderiv I f m = 0 → f m = 0) {K : Set M}
    (hKc : IsCompact K) (hK : ∀ k ∈ K, f k = 0 ∧ mvfderiv I f k = 0) {t : ℂ} (ht : t ≠ 0) {s₀ : ℝ}
    (hs₀ : s₀ < 1) (L : Set E) :
    IsRelativeVanishingCycle (fun s => j '' (f ⁻¹' {(1 - s) • t})) (j '' K) s₀ L ↔
      L = vanishingSet (fun s => j '' (f ⁻¹' {(1 - s) • t})) (j '' K) s₀ := by
  have hreg : ∀ {s : ℝ} {m : M}, s < 1 → f m = (1 - s) • t → mvfderiv I f m ≠ 0 := fun hs hm h0 =>
    smul_ne_zero (sub_pos.2 hs).ne' ht (hm ▸ hcrit _ h0)
  refine ⟨fun h => h.eq_vanishingSet, fun h => ⟨hs₀, ?_, hKc.image hj.isEmbedding.continuous, ?_, h⟩⟩
  -- the fibres before the last one have no critical points
  · rintro s hs _ ⟨m, hm, rfl⟩
    obtain ⟨k, g, hg, hr, -⟩ := exists_isEquationAt hj hf m t
    exact ⟨k, g, hg s _, hr.self_of_nhds m rfl (hreg hs.2 hm) s⟩
  · rintro _ ⟨m, hm, rfl⟩
    obtain ⟨k, g, hg, hr, hc⟩ := exists_isEquationAt hj hf m t
    refine ⟨⟨m, by simp [(hK m hm).1], rfl⟩, k, g, hg 1 _, hc (hK m hm).2 1, ?_⟩
    filter_upwards [continuousAt_snd.eventually hr] with p hp _ hp1 ⟨m', hm', hmp⟩
    exact hp m' hmp (hreg hp1 hm') p.1

end FurtherNotions.VanishingCycle
