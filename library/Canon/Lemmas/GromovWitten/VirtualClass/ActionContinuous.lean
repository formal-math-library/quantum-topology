/-
Möbius transformations act continuously on the space of stable maps.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.ChangeFibres

/-!
# The action on the space of stable maps is continuous

A stable map near `f`, moved by a Möbius transformation near `A`, is near `A • f`.  For its fibres
over three points `q i` are the fibres of the map itself over the points `A⁻¹ • q i`, and those move
continuously with the map and with the points.

## Main results

* `GromovWitten.FixedMaps.StableMap.continuousSMul_gl`: Möbius transformations act continuously, in
  both variables.
* `GromovWitten.FixedMaps.StableMap.continuousSMul`: so does the multiplicative group.
-/

open Function Set OnePoint Topology

noncomputable section

namespace GromovWitten.FixedMaps

/-- The Möbius transformation `z ↦ t z` depends continuously on `t`. -/
theorem continuous_dilation : Continuous dilation :=
  (Continuous.units_map _ continuous_id.matrix_diagonal).comp
    (ContinuousMulEquiv.piUnits.symm.continuous.comp
      (continuous_mulSingle (A := fun _ : Fin 2 => ℂˣ) 0))

namespace StableMap

variable {g n d : ℕ}

/-- **Möbius transformations act continuously** on the space of stable maps, in both variables. -/
theorem continuousSMul_gl (hd : 0 < d) : ContinuousSMul (GL (Fin 2) ℂ) (Moduli g n d) where
  continuous_smul := by
    refine continuous_generateFrom_iff.2 ?_
    rintro _ ⟨q, O', hq, hO', rfl⟩
    rw [isOpen_iff_mem_nhds]
    rintro ⟨A, x⟩ ⟨f, C, hf, hC, hCO⟩
    obtain ⟨f, rfl⟩ : ∃ f₀, f = A • f₀ := ⟨A⁻¹ • f, (smul_inv_smul A f).symm⟩
    obtain rfl : f.toModuli = x := smul_left_cancel A hf
    have hA : Injective (A⁻¹ • q) := (MulAction.injective A⁻¹).comp hq
    replace hC : IsFibreCurve f (A⁻¹ • q) C := by
      rwa [← isFibreCurve_gl_smul_iff A, smul_inv_smul]
    obtain ⟨O, hO, hCO, hev⟩ := followsFibres hd f hA hA hC hC O' hO' hCO
    have hc : Continuous fun B : GL (Fin 2) ℂ => B⁻¹ • q :=
      continuous_pi fun i => (continuous_gl_smul_left (q i)).comp continuous_inv
    have hO₁ : {y : Moduli g n d | ∃ f₁ C₁, toModuli f₁ = y ∧ IsFibreCurve f₁ (A⁻¹ • q) C₁ ∧
        StableNodalCurve.Moduli.mk C₁ ∈ O} ∈ 𝓝 f.toModuli :=
      IsOpen.mem_nhds (TopologicalSpace.isOpen_generateFrom_of_mem ⟨_, O, hA, hO, rfl⟩)
        ⟨f, C, rfl, hC, hCO⟩
    filter_upwards [prod_mem_nhds (hc.continuousAt hev) hO₁]
    rintro ⟨B, _⟩ ⟨hB, f₁, C₁, rfl, h₁, hC₁⟩
    obtain ⟨C₂, h₂, hC₂⟩ := hB f₁ C₁ h₁ hC₁
    exact ⟨B • f₁, C₂, rfl, by rwa [← isFibreCurve_gl_smul_iff B, smul_inv_smul] at h₂, hC₂⟩

/-- **The multiplicative group acts continuously** on the space of stable maps, in both
variables. -/
theorem continuousSMul (hd : 0 < d) : ContinuousSMul (Unit → ℂˣ) (Moduli g n d) where
  continuous_smul :=
    have := continuousSMul_gl (g := g) (n := n) hd
    ((continuous_dilation.comp (continuous_apply ())).comp continuous_fst).smul continuous_snd

end StableMap

end GromovWitten.FixedMaps
