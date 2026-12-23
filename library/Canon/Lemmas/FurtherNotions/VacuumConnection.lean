/-
The two forms of the connection of Tsuchiya, Ueno and Yamada have the same horizontal curves.
-/
import Canon.Lemmas.FurtherNotions.Ghost.Horizontal
import Canon.Lemmas.FurtherNotions.VacuumTransport

/-!
# The connection for moving groups and for moving curves

`FarTopology.ConformalBlocks.IsHorizontal` is the connection of Tsuchiya, Ueno and Yamada along a
path of pointed curves on one surface, `QuantumRep.SUn.IsWZWHorizontal` its projective form along a
path of Fuchsian groups.  Near every time the quotients by the groups are a smooth path of pointed
curves, and the horizontal curves of the second form are the multiples of those of the first.

## Main definitions

* `FurtherNotions.IsQuotientPath`: the pointed curves of a path of groups.

## Main results

* `FurtherNotions.isWZWHorizontal_iff_isHorizontal`: the two forms agree.
-/

noncomputable section

open BordismB CFT FarTopology.ConformalBlocks FlatConnection Filter LaszloRoute QuantumRep.SUn Set
open scoped ContDiff MatrixGroups Topology

namespace FurtherNotions

variable {g N : ℕ} {hN : 2 ≤ N} {K : ℕ} {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)}
  {M : MarkedSurface} {C : ℝ → PointedCurve M 1} {t₀ : ℝ}

/-- Near the time `t₀` the curve `C t` is the quotient of the half-plane by the group of `c t`, with
the image of `i` as its point and the coordinate `z - i` there; all of them are complex structures
on one surface, which depend smoothly on the time. -/
def IsQuotientPath (c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)) (t₀ : ℝ)
    (C : ℝ → PointedCurve M 1) : Prop :=
  (∃ U w v P V σ, IsCurveFamily U c t₀ w v P V σ C) ∧ PointedCurve.IsSmoothFamily C

/-- A covariantly constant path of vacua of the quotients is horizontal for the moving group. -/
theorem IsQuotientPath.isHorizontalAt [IsEmpty M.points] {l : M.points → Weight N K}
    (hC : IsQuotientPath c t₀ C) (hcen : c t₀ (SurfaceGroupExtension.centre g) = 1)
    (hlift : ∃ (v : ℂ → ℂ) (ℓ : LaurentSeries ℂ), IsVectorFieldLift c t₀ v ∧
      ℓ.IsExpansionAtZero fun s => v (Complex.I + s))
    {Ψ : ℝ → Module.Dual ℂ (StateSpace hN l 1)} (hΨ : IsHorizontal hN C l Ψ)
    (hv : Ψ t₀ ∈ FarTopology.ConformalBlocks.vacua hN (C t₀) l) (h0 : Ψ t₀ ≠ 0) :
    IsHorizontalAt hN K c (fun t => Ψ t ∘ₗ (stateEquiv hN l).symm.toLinearMap) t₀ := by
  obtain ⟨⟨U, w, v, P, V, σ, hF⟩, hs⟩ := hC
  have ht := hF.isHalfPlaneFamily.mem
  have he : ∀ t, (Ψ t ∘ₗ (stateEquiv hN l).symm.toLinearMap) ∘ₗ (stateEquiv hN l).toLinearMap =
      Ψ t := fun t => LinearMap.ext fun u => congrArg (Ψ t) ((stateEquiv hN l).symm_apply_apply u)
  refine ⟨⟨?_, fun h => h0 ?_⟩, hlift, fun f ℓ hf hℓ => ?_⟩
  · rw [(hF.isUniformisedBy t₀ ht).mem_vacuaFibre_iff hN l (hF.isSmoothUniformisation_at ht) hcen,
      he]
    exact hv
  · rw [← he]
    exact (congrArg (· ∘ₗ (stateEquiv hN l).toLinearMap) h).trans (LinearMap.zero_comp _)
  · obtain ⟨J, _, τ, hJ₀, hJ⟩ := hs.hasTransportCharts t₀
    obtain ⟨X, hX⟩ := hF.exists_isMotion (γ := id) ht contDiff_id hcen hf hℓ
    refine ⟨centralCharge N K / 12 * (τ t₀ default * ℓ).coeff (-1), fun u => ?_⟩
    refine ((isHorizontal_iff (PointedCurve.isSmoothFamily_iff_isSmoothPath.1 hs)
      M.isIntegralLagrangian).1 hΨ t₀ X _ _ hX (hJ.isNormalised _ hJ₀)
        ((stateEquiv hN l).symm u)).congr_deriv ?_
    have h1 := stateEquiv_connectionOperator hN l (fun _ => ℓ) (τ t₀) ((stateEquiv hN l).symm u)
    rw [LinearEquiv.apply_symm_apply] at h1
    rw [← LinearEquiv.symm_apply_apply (stateEquiv hN l) (connectionOperator _ _ _ _ _), h1,
      map_add, map_smul, map_add, map_smul]
    rfl

/-- **The two forms of the connection agree.**  A curve of vacua of a moving Fuchsian group is
horizontal exactly when near every time it is a multiple of a covariantly constant path of vacua of
the quotients, as pointed curves on one surface. -/
theorem isWZWHorizontal_iff_isHorizontal (hg : 2 ≤ g) (hc : IsSmoothMarkingCurve c)
    {Φ : ℝ → Module.Dual ℂ (vacuumModule hN K)} :
    IsWZWHorizontal hN K c Φ ↔ ∀ t₀, ∃ (M : MarkedSurface) (_ : IsEmpty M.points)
      (l : M.points → Weight N K) (C : ℝ → PointedCurve M 1)
      (Ψ : ℝ → Module.Dual ℂ (StateSpace hN l 1)) (b : ℝ → ℂ),
      IsQuotientPath c t₀ C ∧ IsHorizontal hN C l Ψ ∧
      Ψ t₀ ∈ FarTopology.ConformalBlocks.vacua hN (C t₀) l ∧ Ψ t₀ ≠ 0 ∧
      DifferentiableAt ℝ b t₀ ∧ b t₀ ≠ 0 ∧
      ∀ᶠ t in 𝓝 t₀, Φ t = b t • (Ψ t ∘ₗ (stateEquiv hN l).symm.toLinearMap) := by
  have hcs : ∀ t : ℝ, ∀ x i j, ContDiffAt ℝ ∞ (fun s => (markedGenerator (c s) x).1 i j) t :=
    fun t x i j => (hc.2 x i j).contDiffAt
  constructor
  · intro hΦ t₀
    obtain ⟨U, w, hw, hU⟩ := exists_isHalfPlaneFamily hg (t₀ := t₀) (.of_forall hc.1)
      (.of_forall hcs)
    obtain ⟨S, P, hP⟩ := exists_smoothUniformisation_range hg (hU t₀ hw.mem)
    obtain ⟨L, hL⟩ := CurveGlueing.exists_isCupLagrangian S
    let M : MarkedSurface := ⟨S, ∅, fun p => (Finset.notMem_empty _ p.2).elim, L, hL⟩
    have hM : IsEmpty M.points := ⟨fun p => Finset.notMem_empty _ p.2⟩
    obtain ⟨U', v, V, σ, C, -, hC, hCs⟩ := hw.exists_isCurveFamily (M := M) hP
    let l : M.points → Weight N K := fun _ => zeroWeight hN
    have : FiniteDimensional ℂ (FarTopology.ConformalBlocks.vacua hN (C t₀) l) :=
      finiteDimensional_vacua hN (C t₀) l
    have : FiniteDimensional ℂ (flatSections hN l) :=
      Module.Finite.of_injective _ (bijective_vacuumValue hN l (C t₀)).1
    let B := Module.finBasis ℂ (flatSections hN l)
    have hF : ∀ᶠ t in 𝓝 t₀, IsFrameAt hN K c (fun i t => formValue hN l (C t) (B i)) t := by
      filter_upwards [hC.isHalfPlaneFamily.isOpen.mem_nhds hC.isHalfPlaneFamily.mem] with t ht
      obtain ⟨f, ℓ, hf, hℓ⟩ := (hΦ.2 t).1
      obtain ⟨a, ha⟩ := hC.exists_hasDerivAt_formValue hN l hCs (γ := id) contDiff_id ht
        (hc.1 t).1 hf hℓ
      refine ⟨B.linearIndependent.map' _ (LinearMap.ker_eq_bot.2 (injective_formValue hN l (C t))),
        ?_, f, ℓ, a, hf, hℓ, fun i => ha (B i)⟩
      rw [← (hC.isUniformisedBy t ht).range_formValue hN l (hC.isSmoothUniformisation_at ht)
        (hc.1 t).1, LinearMap.range_eq_map, ← B.span_eq, Submodule.map_span, ← range_comp]
      rfl
    obtain ⟨y, hy⟩ := exists_constant_coordinates hF (.of_forall (isWZWHorizontal_iff.1 hΦ))
    let Θ : flatSections hN l := ∑ i, y i • B i
    have hΘ : ∀ t, ∑ i, y i • formValue hN l (C t) (B i) = formValue hN l (C t) Θ := fun t => by
      simp only [Θ, map_sum, map_smul]
    simp only [hΘ] at hy
    obtain ⟨r, hr, hr'⟩ := hy.self_of_nhds
    have hne : formValue hN l (C t₀) Θ ≠ 0 := fun h => (hΦ.1 t₀).2 (by rw [hr', h, smul_zero])
    obtain ⟨u, hu⟩ := DFunLike.ne_iff.1 hne
    have hd : DifferentiableAt ℝ (fun t => formValue hN l (C t) Θ u) t₀ := by
      obtain ⟨f, ℓ, hf, hℓ⟩ := (hΦ.2 t₀).1
      obtain ⟨a, ha⟩ := hC.exists_hasDerivAt_formValue hN l hCs (γ := id) contDiff_id
        hC.isHalfPlaneFamily.mem (hc.1 t₀).1 hf hℓ
      exact (ha Θ u).differentiableAt
    refine ⟨M, hM, l, C, fun t => Θ.1 1 (C t), fun t => Φ t u / formValue hN l (C t) Θ u,
      ⟨⟨U', w, v, P, V, σ, hC⟩, hCs⟩, Θ.2.2.2 1 C (hCs.isSmoothPath_comp contDiff_id), Θ.2.1 1 _,
      fun h => hne (LinearMap.ext fun x => ?_), ?_, ?_, ?_⟩
    · exact DFunLike.congr_fun h ((stateEquiv hN l).symm x)
    · exact ((isWZWHorizontal_iff.1 hΦ t₀).differentiableAt u).fun_div hd hu
    · simpa only [hr', LinearMap.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ hu] using hr
    · filter_upwards [hy, hd.continuousAt.eventually_ne hu] with t ⟨r, _, h⟩ ht
      have h1 : Φ t u / formValue hN l (C t) Θ u = r := by
        rw [h, LinearMap.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ ht]
      rw [h1, h]
      rfl
  · intro h
    refine isWZWHorizontal_iff.2 fun t₀ => ?_
    obtain ⟨M, _, l, C, Ψ, b, hC, hΨ, hv, h0, hb, hb0, hΦ⟩ := h t₀
    obtain ⟨U, d, F, ht₀, hF⟩ := exists_isVacuumFrame hg hN K (t₀ := t₀) (.of_forall hc.1)
      (.of_forall hcs)
    exact ((hC.isHorizontalAt (hc.1 t₀).1 (hF.exists_isVectorFieldLift ht₀) hΨ hv h0).smul hb
      hb0).congr hΦ

end FurtherNotions

end
