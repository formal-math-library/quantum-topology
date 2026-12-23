/-
Good data on the cobordisms of isotopic foams.
-/
import Canon.Lemmas.FurtherProofs.ConicalBifolds.FoamTetrahedra
import Canon.Lemmas.FurtherProofs.FoamMaps.Carried
import Canon.Lemmas.FurtherProofs.FoamMaps.FoamCobordism
import Canon.Lemmas.FurtherProofs.FoamMaps.Isotopy

/-!
# Data on isotopic foams

A diffeomorphism carries good data on the cobordism of a foam to good data on that of an isotopic
foam, for any balls at infinity.  The maps of chains are equal.

## Main results

* `FurtherProofs.FoamMaps.exists_diffeomorph_isotopic`: the diffeomorphism.
* `FurtherProofs.FoamMaps.exists_isotopic`: the data.
-/

open scoped Manifold ContDiff
open Set InstantonWeb FoamBifolds GaugeAnalysis.FoamIsotopy

noncomputable section

namespace FurtherProofs.FoamMaps

variable {K₀ K₁ : Web} {F F' : Foam K₀ K₁} {ρ : ℝ → ℝ}

/-- **Isotopic foams with any balls** are carried to each other by a diffeomorphism, which moves
given points of the first foam as the isotopy does. -/
theorem exists_diffeomorph_isotopic {r₀ r₁ : ℝ} {ρ' : ℝ → ℝ} {h h' : ℝ × SpaceTime → SpaceTime}
    (H : IsSlabFamily h h') (hh0 : ∀ q ∈ Foam.slab, h (0, q) = q)
    (hFF' : (fun q => h (1, q)) '' F.carrier = F'.carrier) {Z : Set SpaceTime} (hZ : Z.Finite)
    (hZF : ∀ q ∈ Z, q ∈ F.carrier ∧ q.1 ∈ Ioo 0 1 ∧ (h (1, q)).1 ∈ Ioo 0 1)
    (h₀ : IsBallRadius K₀ r₀) (h₁ : IsBallRadius K₁ r₁) (hρ : IsBallPath F r₀ r₁ ρ)
    (hρ' : IsBallPath F' r₀ r₁ ρ') :
    ∃ Θ : CylinderSpace ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 3), 𝓘(ℝ, ℝ).prod (𝓡 3)⟯ CylinderSpace,
      (∀ p : CylinderSpace, p.1 ∉ Icc 0 1 → Θ p = p) ∧
        Θ ⁻¹' foamSharpSet F' ρ' = foamSharpSet F ρ ∧ Θ ⁻¹' markedTube ρ' = markedTube ρ ∧
          Θ ⁻¹' hopfBand ρ' = hopfBand ρ ∧
            ∀ q ∈ Z, Θ (q.1, toSphere q.2) = ((h (1, q)).1, toSphere (h (1, q)).2) := by
  obtain ⟨σ, hσ, hσ', Θ, h1, h2, h3, h4, h5⟩ := exists_diffeomorph_foam H hh0 hFF' hZ hZF h₀ h₁
  obtain ⟨Θ₁, i1, i2, i3, i4, i5⟩ := exists_diffeomorph_balls hρ hσ
  obtain ⟨Θ₂, j1, j2, j3, j4, j5⟩ := exists_diffeomorph_balls hσ' hρ'
  refine ⟨(Θ₁.trans Θ).trans Θ₂, fun p hp => ?_, ?_, ?_, ?_, fun q hq => ?_⟩
  · rw [Diffeomorph.coe_trans, Function.comp_apply, Diffeomorph.coe_trans, Function.comp_apply,
      i1 p hp, h1 p hp, j1 p hp]
  · rw [Diffeomorph.coe_trans, preimage_comp, j2, Diffeomorph.coe_trans, preimage_comp, h2, i2]
  · rw [Diffeomorph.coe_trans, preimage_comp, j3, Diffeomorph.coe_trans, preimage_comp, h3, i3]
  · rw [Diffeomorph.coe_trans, preimage_comp, j4, Diffeomorph.coe_trans, preimage_comp, h4, i4]
  · rw [Diffeomorph.coe_trans, Function.comp_apply, Diffeomorph.coe_trans, Function.comp_apply,
      i5 q (hZF q hq).1, h5 q hq, j5 _ (hFF' ▸ mem_image_of_mem _ (hZF q hq).1)]

/-- **Isotopic foams** have the same data: those of one foam give some of the other one, with the
same map of chains. -/
theorem exists_isotopic {a : SharpData K₀} {b : SharpData K₁} (h : F.IsIsotopic F')
    (hρ : IsBallPath F a.radius b.radius ρ) {ρ' : ℝ → ℝ} (hρ' : IsBallPath F' a.radius b.radius ρ')
    {Y : FoamCobordism F' a b ρ'} (hY : Y.IsGood) :
    ∃ X : FoamCobordism F a b ρ, X.IsGood ∧ X.chainMap = Y.chainMap := by
  obtain ⟨f, g, hf, hg, hfg, hf0, hFF'⟩ := h
  obtain ⟨Θ, h1, h2, h3, h4, -⟩ := exists_diffeomorph_isotopic (isSlabFamily_of_isotopy hf hg hfg)
    hf0 hFF' finite_empty (fun _ hq => hq.elim) a.ball.2 b.ball.2 hρ hρ'
  have key {R R' : Set CylinderSpace} (h : Θ ⁻¹' R' = R) (p) : Θ.symm p ∈ R ↔ p ∈ R' := by
    rw [← h, mem_preimage, Θ.apply_symm_apply]
  obtain ⟨X, i1, i2, i3, i4⟩ := exists_carried Y (Θ := Θ.symm.toHomeomorph)
    (fun p hp => Θ.injective ((Θ.apply_symm_apply p).trans (h1 p hp).symm))
    (fun p _ => Θ.symm.isLocalDiffeomorph p) (key h2) (key h3) (key h4)
  exact ⟨X, ⟨i1 hY.convex, hY.isFoamMetric.of_isIsometryAt hρ' hρ (key h2) i2,
    i3 1 hY.isGoodUpTo⟩, i4⟩

end FurtherProofs.FoamMaps
