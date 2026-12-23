/-
The multiplicative group acts continuously on the bundle of the spaces `H¹(C, f^* O(-1))`.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.ActionContinuous
import Canon.Lemmas.GromovWitten.VirtualClass.ChangeVectors
import Canon.Lemmas.GromovWitten.VirtualClass.ObstructionSpace

/-!
# The action on the bundle of the spaces `H¹(C, f^* O(-1))` is continuous

A vector near `v`, moved by `s` near `t`, is near `t v`.  For it is read over the points `q i` as
the vector itself is read over the points `s⁻¹ q i`, up to factors that depend on `s` only.

## Main results

* `GromovWitten.CurveBundle.Total.continuous_scale`: families of vectors are multiplied by numbers.
* `GromovWitten.FixedMaps.StableMap.SmallObstruction.continuousSMul`: the action is continuous, in
  both variables.
-/

open Filter Function Set Topology RiemannSurface StableMappingClass.Moduli

noncomputable section

namespace GromovWitten

namespace CurveBundle

variable {g n : ℕ} {ι : Type} {w : ι → ℕ} {V : CurveBundle g n w} {C : StableNodalCurve g n}
  {D : ℕ → StableNodalCurve g n} {h : ∀ k, C.carrier → (D k).carrier}

/-- Multiples of converging vectors converge. -/
theorem TendsToVector.smul {x : ∀ k, V.fibre (D k)} {x₀ : V.fibre C} (hx : V.TendsToVector h x x₀)
    {c : ℕ → ℂ} {c₀ : ℂ} (hc : Tendsto c atTop (𝓝 c₀)) :
    V.TendsToVector h (fun k => c k • x k) (c₀ • x₀) := by
  intro E F hN a ha p h' H φ hφ e he γ hγ hl
  simpa only [map_smul, comp_apply] using
    (hc.comp hφ.tendsto_atTop).smul (hx E F hN a ha p h' H φ hφ e he γ hγ hl)

variable {κ : Type} [Finite κ] {ι : κ → Type} {w : ∀ k, ι k → ℕ} {V : ∀ k, CurveBundle g n (w k)}

/-- The members of a family of vectors are multiplied by numbers. -/
def Total.scale (c : κ → ℂ) : (CurveBundle.pi V).Total → (CurveBundle.pi V).Total :=
  map (fun _ v j => c j • v j) fun _ _ _ _ v => funext fun j =>
    (((V j).map _ _).map_smul (c j) (v j)).symm

/-- This is continuous in the numbers and the vectors. -/
theorem Total.continuous_scale [∀ k, Fintype (ι k)] :
    Continuous fun x : (κ → ℂ) × (CurveBundle.pi V).Total => scale x.1 x.2 := by
  have := Fintype.ofFinite (Σ k, ι k)
  refine continuous_iff_seqContinuous.2 fun X X₀ hX => ?_
  obtain ⟨C, D, h, x, x₀, H, hx, hk, hx₀⟩ := exists_tendsToVector hX.snd_nhds
  have h1 := ((tendsToVector_pi_iff H).2 fun j =>
    ((tendsToVector_pi_iff H).1 hx j).smul (tendsto_pi_nhds.1 hX.fst_nhds j)).tendsto_mk H
  refine (h1.congr' (hk.mono fun k hk => ?_)).trans_eq ?_
  · rw [comp_apply, ← hk]
    rfl
  · rw [← hx₀]
    rfl

end CurveBundle

namespace FixedMaps.StableMap

variable {ι : Type} [Finite ι] {g n d : ℕ}

namespace ObstructionBundle

/-- **The action is continuous** in the group and the vectors. -/
theorem continuous_dilate (hd : 0 < d) (w : ι → ℤ) :
    Continuous fun x : ℂˣ × ObstructionBundle ι g n d => dilate w x.1 x.2 := by
  refine continuous_generateFrom_iff.2 ?_
  rintro _ ⟨q, z₀, O', hq, hO', rfl⟩
  rw [isOpen_iff_mem_nhds]
  rintro ⟨t, x⟩ ⟨f', v', C, μ', hx, hμ', hO⟩
  let c (t : ℂˣ) (i : ι) : ℂ := ((t ^ (w i + 1) : ℂˣ) : ℂ)
  have hc : Continuous c := continuous_pi fun i => Units.continuous_val.comp (continuous_zpow _)
  have h1 := hμ'.dilate w t⁻¹
  have hx' : mk (fun i => dilateVector (w i) t⁻¹ (v' i)) = x := by
    rw [← dilate_mk, hx, ← dilate_mul, inv_mul_cancel, dilate_one]
  have hq₁ : Injective (dilation t⁻¹ • q) := (MulAction.injective (dilation t⁻¹)).comp hq
  set μ : ι → Module.Dual ℂ (poleForms C.node (C.mark '' zeroMarks n d)) :=
    fun i => ((t⁻¹ ^ (w i + 1) : ℂˣ) : ℂ) • μ' i
  have hμ : CurveBundle.Total.scale (c t) (CurveBundle.Total.mk (V := fibreBundle ι g n d) μ) ∈
      O' := by
    refine (congrArg (· ∈ O') (congrArg CurveBundle.Total.mk
      (funext fun i => (smul_smul _ _ _).trans ?_))).mpr hO
    rw [← Units.val_mul, ← mul_zpow, mul_inv_cancel, one_zpow, Units.val_one]
    exact one_smul ℂ (μ' i)
  -- near the numbers for `t` and near the linear forms the products are in `O'`
  obtain ⟨N, O₁, hN, hO₁, hcN, hμO₁, hNO⟩ := isOpen_prod_iff.1
    (hO'.preimage CurveBundle.Total.continuous_scale) (c t)
      (CurveBundle.Total.mk (V := fibreBundle ι g n d) μ) hμ
  -- near the vectors `x`, read over points near `t⁻¹ • q`, the linear forms are in `O₁`
  obtain ⟨O, hO, hμO, hev⟩ := followsVectors hd hq₁ hq₁ _ h1 h1 O₁ hO₁ hμO₁
  have hs : ContinuousAt (fun s : ℂˣ => dilation s⁻¹ • q) t :=
    (continuous_pi fun i => (OnePoint.continuous_gl_smul_left (q i)).comp
      (continuous_dilation.comp continuous_inv)).continuousAt
  have hx₁ : {y : ObstructionBundle ι g n d | ∃ (f : StableMap g n d) (v : ι → f.Obstruction)
      (C : StableNodalCurve g (n + 3 * d))
      (μ : ι → Module.Dual ℂ (poleForms C.node (C.mark '' zeroMarks n d))), mk v = y ∧
        IsFibreVector v (dilation t⁻¹ • q) (t⁻¹ * z₀) μ ∧
          CurveBundle.Total.mk (V := fibreBundle ι g n d) μ ∈ O} ∈ 𝓝 x :=
    IsOpen.mem_nhds (TopologicalSpace.isOpen_generateFrom_of_mem ⟨_, _, O, hq₁, hO, rfl⟩)
      ⟨_, _, C, μ, hx', h1, hμO⟩
  filter_upwards [prod_mem_nhds ((hs.eventually hev).and (hc.continuousAt.eventually
    (hN.mem_nhds hcN))) hx₁]
  rintro ⟨s, _⟩ ⟨⟨hs, hsN⟩, f₁, v₁, C₁, μ₁, rfl, hμ₁, hO₁⟩
  obtain ⟨z, C₂, μ₂, hμ₂, hO₂⟩ := hs f₁ v₁ C₁ μ₁ hμ₁ hO₁
  have h2 := hμ₂.dilate w s
  rw [map_inv, smul_inv_smul] at h2
  have h3 : (s : ℂ) * z = z₀ := OnePoint.coe_injective (h2.1.symm.trans (hμ'.1))
  exact ⟨_, _, C₂, _, rfl, h3 ▸ h2, hNO (mk_mem_prod hsN hO₂)⟩

end ObstructionBundle

/-- **The multiplicative group acts continuously** on the total space of the bundle with the fibres
`H¹(C, f^* O(-1)) ^ ι`, in both variables. -/
theorem SmallObstruction.continuousSMul (hd : 0 < d) {w : ι → ℤ} :
    ContinuousSMul (Unit → ℂˣ) (SmallObstruction w g n d) where
  continuous_smul := by
    have h : Continuous fun x : (Unit → ℂˣ) × SmallObstruction w g n d =>
        (x.1 (), (ofBundle w).symm x.2) :=
      ((continuous_apply ()).comp continuous_fst).prodMk
        ((ofBundle w).symm.continuous.comp continuous_snd)
    refine ((ofBundle w).continuous.comp
      ((ObstructionBundle.continuous_dilate hd w).comp h)).congr fun x => ?_
    exact (ofBundle_dilate x.1 _).trans (congrArg (x.1 • ·) ((ofBundle w).apply_symm_apply x.2))

end FixedMaps.StableMap

end GromovWitten
