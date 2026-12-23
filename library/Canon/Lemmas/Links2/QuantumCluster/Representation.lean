import Canon.Lemmas.Analysis.UnitaryGroup.WeylInjective
import Canon.Lemmas.Analysis.WeylSystem.StoneVonNeumann
import Canon.Lemmas.Links2.QuantumCluster.Lattice
import Canon.Published2.QuantumCluster.Representation

/-!
# Representations of Heisenberg algebras as Weyl systems

An irreducible representation of the Heisenberg algebra of a form `ω` with the parameter `ħ` is an
irreducible Weyl system of the form `2πħ ω`.  So it is determined by its central character up to
unitary equivalence, for `ħ ≠ 0`, and exists for each of them.

## Main results

* `Published2.QuantumCluster.IsHeisenbergRepresentation.weylSystem`: the Weyl system.
* `Published2.QuantumCluster.isHeisenbergRepresentation_iff`: the converse.
* `Published2.QuantumCluster.IsHeisenbergRepresentation.exists_equiv`: uniqueness.
* `Published2.QuantumCluster.exists_isHeisenbergRepresentation`: existence.
-/

noncomputable section

open MeasureTheory

namespace Published2.QuantumCluster

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {H H' : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
  [CompleteSpace H'] {ω : LinearMap.BilinForm ℝ V} {ħ : ℝ} {lam : LinearMap.ker ω →ₗ[ℝ] ℝ}
  {W : V → H →L[ℂ] H} {W' : V → H' →L[ℂ] H'}

/-- The form of a representation is alternating unless `ħ = 0`. -/
theorem IsHeisenbergRepresentation.mul_self (hW : IsHeisenbergRepresentation ω ħ lam W) (v : V) :
    ħ * ω v v = 0 := by
  have := hW.nontrivial
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  have h : ∀ t : ℝ, Complex.exp ((-(Real.pi * ħ * (t * ω v v)) : ℝ) * Complex.I) = 1 := fun t => by
    have h1 := DFunLike.congr_fun (hW.map_mul ((1 : ℝ) • v) (t • v)) x
    have h2 := DFunLike.congr_fun ((hW.unitaryGroup v).map_add 1 t) x
    rw [← h2] at h1
    have hne : W ((1 + t) • v) x ≠ 0 := norm_ne_zero_iff.1 <| by
      rw [(hW.unitaryGroup v).norm_map]
      exact norm_ne_zero_iff.2 hx
    rw [← add_smul, smul_apply, map_smul, one_smul, smul_eq_mul] at h1
    exact smul_left_injective ℂ hne (h1.symm.trans (one_smul ℂ _).symm)
  by_contra hc
  have h1 := h (ħ * ω v v)⁻¹
  rw [show Real.pi * ħ * ((ħ * ω v v)⁻¹ * ω v v) = Real.pi by
    rw [mul_assoc, mul_left_comm ħ, inv_mul_cancel₀ hc, mul_one]] at h1
  have h2 := congrArg Complex.re h1
  simp at h2
  norm_num at h2

/-- A representation of a Heisenberg algebra is a Weyl system. -/
theorem IsHeisenbergRepresentation.weylSystem (hW : IsHeisenbergRepresentation ω ħ lam W) :
    WeylSystem ((2 * Real.pi * ħ) • ω) W where
  alt v := by
    rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, mul_assoc, hW.mul_self v, mul_zero]
  map_zero := by simpa using (hW.unitaryGroup 0).map_zero
  map_mul u v := by
    rw [hW.map_mul]
    congr 4
    simp only [LinearMap.smul_apply, smul_eq_mul]
    ring
  norm_map v x := by simpa using (hW.unitaryGroup v).norm_map 1 x
  continuous v := (hW.unitaryGroup v).continuous

/-- The representations of a Heisenberg algebra are the irreducible Weyl systems on non-zero spaces
with the central character. -/
theorem isHeisenbergRepresentation_iff : IsHeisenbergRepresentation ω ħ lam W ↔
    Nontrivial H ∧ WeylSystem ((2 * Real.pi * ħ) • ω) W ∧ WeylSystem.Irreducible W ∧
      ∀ z : LinearMap.ker ω, W z = Complex.exp ((lam z : ℝ) * Complex.I) • 1 := by
  refine ⟨fun hW => ⟨hW.nontrivial, hW.weylSystem, hW.irreducible, hW.map_radical⟩,
    fun ⟨hn, hW, hirr, hz⟩ => ⟨hn, hW.group, fun u v => ?_, hz, hirr⟩⟩
  rw [hW.map_mul]
  congr 4
  simp only [LinearMap.smul_apply, smul_eq_mul]
  ring

omit [CompleteSpace H'] in
/-- Two unitaries between equivalent representations that intertwine them differ by a phase. -/
theorem IsHeisenbergRepresentation.exists_eq_smul (hW : IsHeisenbergRepresentation ω ħ lam W)
    {T₁ T₂ : H ≃ₗᵢ[ℂ] H'} (h₁ : ∀ v x, T₁ (W v x) = W' v (T₁ x))
    (h₂ : ∀ v x, T₂ (W v x) = W' v (T₂ x)) : ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ x, T₂ x = z • T₁ x :=
  have := hW.nontrivial
  WeylSystem.exists_eq_smul_of_intertwiners hW.weylSystem hW.irreducible T₁ T₂ h₁ h₂

/-- A unitary that turns the operators `W' v` into the `W (φ v)`, for an isomorphism `φ` of the
forms, makes them a representation. -/
theorem IsHeisenbergRepresentation.of_intertwines {V' : Type*} [AddCommGroup V'] [Module ℝ V']
    {ω' : LinearMap.BilinForm ℝ V'} {lam' : LinearMap.ker ω' →ₗ[ℝ] ℝ} {W' : V' → H' →L[ℂ] H'}
    (hW : IsHeisenbergRepresentation ω ħ lam W) (φ : V' ≃ₗ[ℝ] V)
    (hφ : ∀ u v, ω (φ u) (φ v) = ω' u v)
    (hlam : ∀ (z : LinearMap.ker ω') (hz : φ z ∈ LinearMap.ker ω), lam ⟨φ z, hz⟩ = lam' z)
    (T : H' ≃ₗᵢ[ℂ] H) (hT : ∀ v x, T (W' v x) = W (φ v) (T x)) :
    IsHeisenbergRepresentation ω' ħ lam' W' := by
  have hw := hW.weylSystem
  have := hW.nontrivial
  refine isHeisenbergRepresentation_iff.2 ⟨T.toLinearEquiv.toEquiv.nontrivial,
    ⟨fun v => ?_, ?_, fun u v => ?_, fun v x => ?_, fun v x => ?_⟩, fun K hK hinv => ?_,
    fun z => ?_⟩
  · have h := hw.alt (φ v)
    simpa [hφ] using h
  · ext x
    refine T.injective ?_
    rw [hT, map_zero, hw.map_zero]
    rfl
  · ext x
    refine T.injective ?_
    have h := DFunLike.congr_fun (hw.map_mul (φ u) (φ v)) (T x)
    simp only [mul_apply_eq_comp, smul_apply, LinearMap.smul_apply, hφ, map_smul, hT, map_add]
      at h ⊢
    exact h
  · rw [← T.norm_map, hT, hw.norm_map, T.norm_map]
  · have h := T.symm.continuous.comp (hw.continuous (φ v) (T x))
    refine h.congr fun t => ?_
    rw [Function.comp_apply, ← map_smul, ← hT, T.symm_apply_apply]
  · have hK' : IsClosed ((K.comap T.symm.toLinearEquiv.toLinearMap : Submodule ℂ H) : Set H) :=
      hK.preimage T.symm.continuous
    have h := hW.irreducible _ hK' fun v x hx => by
      have h1 := hinv (φ.symm v) _ hx
      change T.symm (W v x) ∈ K
      have h2 := hT (φ.symm v) (T.symm x)
      rw [φ.apply_symm_apply, T.apply_symm_apply] at h2
      rw [← h2, T.symm_apply_apply]
      exact h1
    have hc : ∀ x, T x ∈ K.comap T.symm.toLinearEquiv.toLinearMap ↔ x ∈ K := fun x => by
      change T.symm (T x) ∈ K ↔ _
      rw [T.symm_apply_apply]
    rcases h with h | h
    · exact Or.inl <| (Submodule.eq_bot_iff _).2 fun x hx => T.injective <|
        ((Submodule.eq_bot_iff _).1 h _ ((hc x).2 hx)).trans (map_zero T).symm
    · exact Or.inr <| Submodule.eq_top_iff'.2 fun x => (hc x).1 (h ▸ Submodule.mem_top)
  · have hz : φ z ∈ LinearMap.ker ω := LinearMap.ext fun v => by
      have h := hφ z (φ.symm v)
      rw [φ.apply_symm_apply, LinearMap.mem_ker.1 z.2] at h
      exact h
    ext x
    refine T.injective ?_
    rw [hT, hW.map_radical ⟨φ z, hz⟩, hlam z hz]
    simp

variable [FiniteDimensional ℝ V]

/-- Two representations with the same central character are unitarily equivalent. -/
theorem IsHeisenbergRepresentation.exists_equiv (hħ : ħ ≠ 0)
    (hW : IsHeisenbergRepresentation ω ħ lam W) (hW' : IsHeisenbergRepresentation ω ħ lam W') :
    ∃ T : H ≃ₗᵢ[ℂ] H', ∀ v x, T (W v x) = W' v (T x) := by
  have := hW.nontrivial
  have := hW'.nontrivial
  refine WeylSystem.exists_intertwiner hW.weylSystem hW'.weylSystem hW.irreducible hW'.irreducible
    fun r hr => ?_
  have hr' : r ∈ LinearMap.ker ω := LinearMap.ext fun w => by
    have h := hr w
    rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul] at h
    exact (mul_eq_zero.1 h).resolve_left (by positivity)
  exact ⟨_, hW.map_radical ⟨r, hr'⟩, hW'.map_radical ⟨r, hr'⟩⟩

/-- A representation exists for every alternating form and every central character. -/
theorem exists_isHeisenbergRepresentation (halt : ∀ v, ω v v = 0) (ħ : ℝ)
    (lam : LinearMap.ker ω →ₗ[ℝ] ℝ) :
    ∃ (m : ℕ) (W : V → Lp ℂ 2 (volume : Measure (Fin m → ℝ)) →L[ℂ]
      Lp ℂ 2 (volume : Measure (Fin m → ℝ))), IsHeisenbergRepresentation ω ħ lam W := by
  obtain ⟨θ, hθ⟩ := lam.exists_extend
  obtain ⟨m, W, -, hW, hirr, hz⟩ := WeylSystem.exists_irreducible
    (ω := (2 * Real.pi * ħ) • ω) (fun v => by simp [halt]) θ
  refine ⟨m, W, isHeisenbergRepresentation_iff.2 ⟨?_, hW, hirr, fun z => ?_⟩⟩
  · exact Schrodinger.nontrivial_L2_pi (Fin m)
  · rw [hz z fun w => by simp [LinearMap.mem_ker.1 z.2], ← hθ]
    rfl

end Published2.QuantumCluster
