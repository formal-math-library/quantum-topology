/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumRep.AnalyticSections.InverseImage
import Canon.Lemmas.FurtherProofs.TwistedModuli.TensorImmersion

/-!
# The line bundle on the moduli space of twisted representations

The tensor product with a representation maps the moduli space of flat `SU(n)`-connections with
central holonomy to another moduli space.  If both are varieties and this is a morphism, it takes a
line bundle whose analytic line bundle is the prequantum line bundle to one whose analytic line
bundle is a power of the prequantum line bundle.

## Main results

* `TwistedModuli.exists_isAnalyticLine_tensor`
-/

open CategoryTheory AlgebraicGeometry StatementNotions FlatConnection QuantumRep.SUn
open QuantumRep.SUn.QuantumModuli FurtherTheory FurtherTheory.Faithful
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace TwistedModuli

variable {g n p r : ℕ} {d : ZMod n} {d₁ : ZMod p} {Q : QuantumModuli g n d}
  {Q₁ : QuantumModuli g p d₁} {h : SurfaceGroupExtension g →* SL(2, ℝ)} {hh : IsTeichmullerPoint h}
  {z : Subgroup.center (Matrix.specialUnitaryGroup (Fin r) ℂ)}
  {e : Fin n × Fin r ≃ Fin p} {X S : Over (Spec (CommRingCat.of ℂ))}

/-- **The inverse image of the line bundle under the tensor product with `σ`**, a representation of
rank `r`. -/
theorem exists_isAnalyticLine_tensor
    (he : kroneckerHom e (specialUnitaryCentre n d, z) = specialUnitaryCentre p d₁)
    (σ : centralHolonomyVariety g (Matrix.specialUnitaryGroup (Fin r) ℂ) z)
    (hσ : ∀ ρ : IrreducibleRep g n d, IsIrreducible (combine he σ ρ.1).1) {b : ℕ+}
    (hb : r * ampleMultiple p d₁ = b * ampleMultiple n d) (μ : X ⟶ S)
    (Φ : analyticPoints X ≃ₜ SpecialUnitaryModuli g n d)
    (hΦ : letI := Q.charted; IsComplexStructure (𝓡 (moduliDim g n))
      (fun m : irreducibleModuli g n d => Φ.symm m.1) (Q.J h hh))
    (Φ₁ : analyticPoints S ≃ₜ SpecialUnitaryModuli g p d₁)
    (hμ : ∀ x, Φ₁ (AnalyticPoints.map μ x) = combineModuli he σ (Φ x)) {L : S.left.Modules}
    (hL : L.IsInvertible) {l : ℕ+} {v : ∀ {W : S.left.Opens}, Γ(L, W) → Q₁.Total → ℂ}
    (hv : Q₁.IsAnalyticLine h hh (fun y => Φ₁.symm (Q₁.proj y)) L l v) :
    ∃ w : ∀ {W : X.left.Opens}, Γ((Scheme.Modules.pullback μ.left).obj L, W) → Q.Total → ℂ,
      Q.IsAnalyticLine h hh (fun y => Φ.symm (Q.proj y)) ((Scheme.Modules.pullback μ.left).obj L)
        (b * l) w := by
  let _ := Q.charted
  let _ := Q₁.charted
  have := Q.isManifold
  have := Q₁.isManifold
  have hg : 0 < g := two_pos.trans_le Q.two_le_genus
  refine exists_isAnalyticLine_pullback μ hL Φ hΦ hv (f := combine he σ) (fun γ hγ x i j => ?_)
    (continuous_combineModuli (continuous_kroneckerHom e) he σ) (combineModuli_mk he σ)
    (fun ρ => ?_) (ψ := tensorIrreducible he σ hσ) (fun ρ => rfl)
    (contMDiff_tensorIrreducible he σ hσ Q.smooth_iff Q₁.smooth_iff hg) (fun m v w => ?_)
    fun m v => ?_
  · exact (hγ x _ _).mul (contDiff_const (c := (σ.1 (some x)).1 _ _))
  · rw [Homeomorph.eq_symm_apply, hμ, Φ.apply_symm_apply]
  · have h1 := apply_mfderiv_tensorIrreducible he σ hσ (C := 1)
      (Ω := (moduliForm Q.two_le_genus n d).1) (Ω' := (moduliForm Q₁.two_le_genus p d₁).1)
      (fun γ γ' hγ hγ' h0 => ((moduliForm Q.two_le_genus n d).2.2 γ γ' hγ hγ' h0).trans
        (one_mul _).symm)
      (fun γ γ' hγ hγ' h0 => ((moduliForm Q₁.two_le_genus p d₁).2.2 γ γ' hγ hγ' h0).trans
        (one_mul _).symm) Q.smooth_iff Q₁.smooth_iff hg m v w
    have h2 : (r * ampleMultiple p d₁ : ℝ) = b * ampleMultiple n d := mod_cast hb
    refine (Q₁.symplecticForm_apply _ _ _).trans ((congrArg _ h1).trans (Eq.trans ?_
      (congrArg _ (Q.symplecticForm_apply m v w)).symm))
    linear_combination 2 * (moduliForm Q.two_le_genus n d).1 m v w * h2
  · exact mfderiv_tensorIrreducible_rotation he σ hσ hh
      ((contMDiff_tensorIrreducible he σ hσ Q.smooth_iff Q₁.smooth_iff hg).mdifferentiable
        (by simp) m) (fun γ hγ => (IsModuliAtlas.contMDiffAt_toModuli Q.smooth_iff hg
          (isSmoothRepCurve_iff.1 hγ 0)).mdifferentiableAt (by simp))
      (Q.complexStructureData h hh m).2 (Q₁.complexStructureData h hh _).2 v

end TwistedModuli
