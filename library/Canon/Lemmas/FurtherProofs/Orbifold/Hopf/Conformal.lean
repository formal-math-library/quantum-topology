/-
Hopf maps which agree up to factors without zeros.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.RootChange
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Basic

/-!
# Hopf maps which agree up to factors

The orbifold of two complex functions is also that of two other functions which agree with them near
each point, up to factors without zeros and conjugation.

## Main result

* `FurtherProofs.Orbifold.IsHopfSpace.of_isConformalAt`
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Manifold

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A factor carries the square roots of one function to those of the other. -/
private theorem exists_factor {f g : M → ℂ} {x : M} (h : IsConformalAt I g f x) :
    ∃ (b : M → ℂ) (A : ℂ ≃L[ℝ] ℂ), ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ b y ∧ b y ≠ 0 ∧
      ∀ c, c ^ 2 = f y → (b y * A c) ^ 2 = g y := by
  obtain ⟨a, ha, h0, h⟩ := h
  obtain ⟨b, hb, hb0, hba⟩ := exists_sqrt ha h0
  have h1 := hb.self_of_nhds.continuousAt.eventually_ne hb0
  obtain h | h := h
  · refine ⟨b, .refl ℝ ℂ, ?_⟩
    filter_upwards [hb, h1, hba, h] with y h2 h3 h4 h5
    exact ⟨h2, h3, fun c hc => by rw [mul_pow, h4, h5, ← hc]; rfl⟩
  · refine ⟨b, Complex.conjCLE, ?_⟩
    filter_upwards [hb, h1, hba, h] with y h2 h3 h4 h5
    exact ⟨h2, h3, fun c hc => by rw [mul_pow, h4, h5, ← hc, map_pow]; rfl⟩

variable [FiniteDimensional ℝ E] [OrbifoldSpace I M] {ψ ψ' : M → ℂ × ℂ}

/-- **The orbifold of a Hopf map** is that of other functions which agree with it up to factors. -/
theorem IsHopfSpace.of_isConformalAt (h : IsHopfSpace I ψ)
    (h1 : ∀ x, IsConformalAt I (fun y => (ψ' y).1) (fun y => (ψ y).1) x)
    (h2 : ∀ x, IsConformalAt I (fun y => (ψ' y).2) (fun y => (ψ y).2) x) : IsHopfSpace I ψ' where
  contMDiff_proj := h.contMDiff_proj
  mem_regular_iff {y} := by
    have h3 {f g : M → ℂ} {x : M} (h : IsConformalAt I f g x) : f x ≠ 0 ↔ g x ≠ 0 := by
      obtain ⟨a, -, h0, h | h⟩ := h <;> simp [h.self_of_nhds, h0]
    rw [h.mem_regular_iff, h3 (h1 (proj y)), h3 (h2 (proj y))]
  exists_isRoot y := by
    obtain ⟨W, r, hy, hr, hi⟩ := h.exists_isRoot y
    obtain ⟨b, A, hb⟩ := exists_factor (h1 (proj y))
    obtain ⟨c, B, hc⟩ := exists_factor (h2 (proj y))
    obtain ⟨O, hO, hOo, hyO⟩ := eventually_nhds_iff.1 (hb.and hc)
    have hg {z : Cover I M} (hz : z ∈ W ∩ proj ⁻¹' O) : ContMDiffAt I 𝓘(ℝ, ℂ × ℂ) ∞
        (fun z => (b (proj z) * A (r z).1, c (proj z) * B (r z).2)) z := by
      have h3 := hr.contMDiffOn.contMDiffAt (hr.isOpen.mem_nhds hz.1)
      have h4 (L : ℂ × ℂ →L[ℝ] ℂ) := L.contMDiff.contMDiffAt.comp z h3
      have hp := h.contMDiff_proj.contMDiffAt (x := z)
      exact (contMDiffAt_complex_mul ((hO _ hz.2).1.1.comp z hp)
        (h4 (A.toContinuousLinearMap.comp (.fst ℝ ℂ ℂ)))).prodMk_space
          (contMDiffAt_complex_mul ((hO _ hz.2).2.1.comp z hp)
            (h4 (B.toContinuousLinearMap.comp (.snd ℝ ℂ ℂ))))
    refine ⟨W ∩ proj ⁻¹' O, fun z => (b (proj z) * A (r z).1, c (proj z) * B (r z).2), ⟨hy, hyO⟩,
      ⟨hr.isOpen.inter (hOo.preimage continuous_proj), fun z hz => (hg hz).contMDiffWithinAt,
        fun {z} hz => ?_⟩, fun z hz => ?_⟩
    · have h3 := hr.sq_eq hz.1
      exact Prod.ext ((hO _ hz.2).1.2.2 _ (congrArg Prod.fst h3))
        ((hO _ hz.2).2.2.2 _ (congrArg Prod.snd h3))
    · let Φ (p : M × ℂ × ℂ) : M × ℂ × ℂ :=
        (p.1, A.symm ((b p.1)⁻¹ * p.2.1), B.symm ((c p.1)⁻¹ * p.2.2))
      have hΦ {p : M × ℂ × ℂ} (hp : p.1 ∈ O) :
          ContMDiffAt (I.prod 𝓘(ℝ, ℂ × ℂ)) (I.prod 𝓘(ℝ, ℂ × ℂ)) ∞ Φ p := by
        have h3 (L : ℂ × ℂ →L[ℝ] ℂ) : ContMDiffAt (I.prod 𝓘(ℝ, ℂ × ℂ)) 𝓘(ℝ, ℂ) ∞
            (fun p : M × ℂ × ℂ => L p.2) p := L.contMDiff.contMDiffAt.comp p contMDiffAt_snd
        exact contMDiffAt_fst.prodMk ((A.symm.contDiff.contMDiff.contMDiffAt.comp p
          (contMDiffAt_complex_mul (contMDiffAt_complex_inv ((hO _ hp).1.1.comp p contMDiffAt_fst)
            (hO _ hp).1.2.1) (h3 (.fst ℝ ℂ ℂ)))).prodMk_space
          (B.symm.contDiff.contMDiff.contMDiffAt.comp p
          (contMDiffAt_complex_mul (contMDiffAt_complex_inv ((hO _ hp).2.1.comp p contMDiffAt_fst)
            (hO _ hp).2.2.1) (h3 (.snd ℝ ℂ ℂ)))))
      have h3 : (fun z => (proj z, r z)) =ᶠ[𝓝 z]
          Φ ∘ fun z => (proj z, b (proj z) * A (r z).1, c (proj z) * B (r z).2) := by
        filter_upwards [continuous_proj.continuousAt.eventually (hOo.mem_nhds hz.2)] with w hw
        simp [Φ, (hO _ hw).1.2.1, (hO _ hw).2.2.1]
      have h4 := hi z hz.1
      rw [h3.mfderiv_eq, mfderiv_comp z
        ((hΦ (show proj z ∈ O from hz.2)).mdifferentiableAt (by simp))
        ((h.contMDiff_proj.contMDiffAt.prodMk (hg hz)).mdifferentiableAt (by simp))] at h4
      exact .of_comp (f := mfderiv (I.prod 𝓘(ℝ, ℂ × ℂ)) (I.prod 𝓘(ℝ, ℂ × ℂ)) Φ _) h4

end FurtherProofs.Orbifold
