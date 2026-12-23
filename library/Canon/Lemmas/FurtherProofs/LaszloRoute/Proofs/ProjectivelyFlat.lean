/-
Connections that move the sections of horizontal vacua by numbers are projectively flat.
-/
import Canon.Lemmas.FurtherTheory.Faithful.FlatSections.Proofs.Verlinde
import Canon.Lemmas.FurtherProofs.LaszloRoute.HorizontalSections
import Canon.Lemmas.FurtherProofs.LaszloRoute.ParallelFrames

/-!
# Projective flatness

The vacua have frames all members of which their connection moves by one number.  So a connection in
the Verlinde bundle that moves the sections of horizontal vacua by numbers is projectively flat.

## Main result

* `LaszloRoute.isProjectivelyFlat_of_movesVacua`
-/

noncomputable section

open Filter Topology Set
open scoped Manifold ContDiff MatrixGroups
open FurtherTheory.Faithful FlatConnection QuantumRep.SUn FurtherProofs.LaszloSection

namespace LaszloRoute

variable {g N : ℕ} {Q : QuantumModuli g N 0} {hN : 2 ≤ N} {k : ℕ+}
  {u : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
    (IrrTotal Q → ℂ) →ₗ[ℂ] (IrrTotal Q → ℂ)}

/-- **Connections that move the sections of horizontal vacua by numbers are projectively flat.** -/
theorem isProjectivelyFlat_of_movesVacua (hu : Q.IsConnectionForm k u)
    (hV : MovesVacua Q hN k u) : IsProjectivelyFlat Q k u := by
  intro Γ hΓ S hS hSV σ τ
  obtain ⟨U, κ, hz₀, hκ⟩ := exists_comparisonFamily Q hN (fun z : ℝ × ℝ => (hΓ.1 z.1).1 z.2)
    hΓ.2.2 (σ, τ)
  obtain ⟨U', d, F, hz₀', hF⟩ := exists_isVacuumFrame Q.two_le_genus hN k
    (c := fun z : ℝ × ℝ => Γ z.1 z.2) (t₀ := (σ, τ)) (.of_forall fun z => (hΓ.1 z.1).1 z.2)
      (.of_forall fun z x i j => (hΓ.2.2 x i j).contDiffAt)
  obtain ⟨s, hs⟩ := hκ.exists_frame hΓ.2.2 hF
  have hU := hκ.isOpen.inter hF.isOpen
  obtain ⟨e, he, hes⟩ := exists_family_of_local hΓ (hU.mem_nhds ⟨hz₀, hz₀'⟩) fun z hz i =>
    ⟨((hs z hz).1 i).1, ((hs z hz).1 i).2.1⟩
  have hem : ∀ i, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 (moduliDim g N + 1))) 𝓘(ℝ, ℂ) ∞
      fun q : (ℝ × ℝ) × IrrTotal Q => e i q.1 q.2 := fun i q => (he i q.1).2.1 q.2
  have hval : ∀ {S : ℝ × ℝ → IrrTotal Q → ℂ},
      ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 (moduliDim g N + 1))) 𝓘(ℝ, ℂ) ∞
        (fun q : (ℝ × ℝ) × IrrTotal Q => S q.1 q.2) → ∀ p, ContDiff ℝ ∞ fun z => S z p :=
    fun hS p => contMDiff_iff_contDiff.1 (hS.comp (contMDiff_id.prodMk contMDiff_const))
  have hb : ∀ᶠ z in 𝓝 (σ, τ), LinearIndependent ℂ (fun i => e i z) ∧
      Q.verlindeFibre k (Γ z.1 z.2) ((hΓ.1 z.1).1 z.2) ≤
        Submodule.span ℂ (range fun i => e i z) := by
    filter_upwards [hes, hU.mem_nhds ⟨hz₀, hz₀'⟩] with z hz hzU
    simpa only [hz] using (hs z hzU).2
  obtain ⟨O, x, m, hO, hzO, hm, hmS⟩ := FurtherTheory.Faithful.exists_coefficients
    (W := fun z : ℝ × ℝ => Q.verlindeFibre k (Γ z.1 z.2) ((hΓ.1 z.1).1 z.2))
    (fun i => hval (hem i)) hb
  have hsF : ∀ z ∈ U ∩ U', ∀ i, s i z ∈ Q.verlindeFibre k (Γ z.1 z.2) ((hΓ.1 z.1).1 z.2) ∧
      IsSectionOf hN k (Γ z.1 z.2) (κ z) (F i z) (s i z) := fun z hz i =>
    ⟨((hs z hz).1 i).1, ((hs z hz).1 i).2.2⟩
  have h₁ : ∀ᶠ z in 𝓝 (σ, τ), ∃ a : ℂ, ∀ i, planeDeriv (fun z : ℝ × ℝ => u (Γ z.1 z.2)
      (markingVelocity (fun σ => Γ σ z.2) z.1)) (1, 0) (e i) z = a • e i z := by
    filter_upwards [hes.eventually_nhds, hU.mem_nhds ⟨hz₀, hz₀'⟩] with z hz hzU
    obtain ⟨a, ha⟩ := hV.exists_hasDerivAt hκ hΓ.2.2 hF hsF (γ := fun σ => (σ, z.2)) (e := (1, 0))
      (t := z.1) (fun σ => Prod.ext (by simp) (by simp)) hzU (hs z hzU).2.1
    refine ⟨a, fun i => funext fun p => ?_⟩
    have h1 : ContinuousAt (fun σ : ℝ => (σ, z.2)) z.1 := by fun_prop
    have h2 := (hasDerivAt_slice₁ ((hval (hem i) p).differentiable (by simp)) z.1 z.2).unique
      ((ha i p).congr_of_eventuallyEq ((h1.eventually hz).mono fun σ h => congrFun (h i) p))
    rw [planeDeriv, h2, hz.self_of_nhds i]
    exact add_sub_cancel_left _ _
  have h₂ : ∀ᶠ z in 𝓝 (σ, τ), ∃ a : ℂ, ∀ i, planeDeriv (fun z : ℝ × ℝ => u (Γ z.1 z.2)
      (markingVelocity (Γ z.1) z.2)) (0, 1) (e i) z = a • e i z := by
    filter_upwards [hes.eventually_nhds, hU.mem_nhds ⟨hz₀, hz₀'⟩] with z hz hzU
    obtain ⟨a, ha⟩ := hV.exists_hasDerivAt hκ hΓ.2.2 hF hsF (γ := fun τ => (z.1, τ)) (e := (0, 1))
      (t := z.2) (fun σ => Prod.ext (by simp) (by simp)) hzU (hs z hzU).2.1
    refine ⟨a, fun i => funext fun p => ?_⟩
    have h1 : ContinuousAt (fun τ : ℝ => (z.1, τ)) z.2 := by fun_prop
    have h2 := (hasDerivAt_slice₂ ((hval (hem i) p).differentiable (by simp)) z.1 z.2).unique
      ((ha i p).congr_of_eventuallyEq ((h1.eventually hz).mono fun σ h => congrFun (h i) p))
    rw [planeDeriv, h2, hz.self_of_nhds i]
    exact add_sub_cancel_left _ _
  have key := exists_planeDeriv_sub_eq (X := IrrTotal Q) (e := e) (z := (σ, τ))
    (A₁ := fun z => u (Γ z.1 z.2) (markingVelocity (fun σ => Γ σ z.2) z.1))
    (A₂ := fun z => u (Γ z.1 z.2) (markingVelocity (Γ z.1) z.2)) (S := fun z => S z.1 z.2)
    (f := fun i z => ∑ j, m i j z * S z.1 z.2 (x j)) (fun i => hval (hem i)) hb.self_of_nhds.1
    (fun i p => (contDiff_operator₁ hu hΓ (hem i) (fun z => (he i z).1.1) p).contDiffAt)
    (fun i p => (contDiff_operator₂ hu hΓ (hem i) (fun z => (he i z).1.1) p).contDiffAt)
    h₁ h₂ (fun i => ContDiffAt.sum fun j _ => ((hm i j).contDiffAt (hO.mem_nhds hzO)).mul
      (hval (S := fun z => S z.1 z.2) hS (x j)).contDiffAt)
    ((hO.eventually_mem hzO).mono fun z hz => hmS z hz _ (hSV z.1 z.2))
  have hSd := hval (S := fun z => S z.1 z.2) hS
  have e₁ : ∀ {G : ℝ × ℝ → IrrTotal Q → ℂ}, (∀ p, Differentiable ℝ fun z => G z p) → ∀ σ τ,
      covDerivAlong markingVelocity u (fun σ => Γ σ τ) (fun σ => G (σ, τ)) σ =
        planeDeriv (fun z => u (Γ z.1 z.2) (markingVelocity (fun σ => Γ σ z.2) z.1)) (1, 0) G
          (σ, τ) := fun hG σ τ => funext fun p =>
    congrArg (· - _) (hasDerivAt_slice₁ (hG p) σ τ).deriv
  have e₂ : ∀ {G : ℝ × ℝ → IrrTotal Q → ℂ}, (∀ p, Differentiable ℝ fun z => G z p) → ∀ σ τ,
      covDerivAlong markingVelocity u (Γ σ) (fun τ => G (σ, τ)) τ =
        planeDeriv (fun z => u (Γ z.1 z.2) (markingVelocity (Γ z.1) z.2)) (0, 1) G (σ, τ) :=
    fun hG σ τ => funext fun p => congrArg (· - _) (hasDerivAt_slice₂ (hG p) σ τ).deriv
  have hd' : ∀ v p, ContDiff ℝ ∞ fun z => fderiv ℝ (fun z : ℝ × ℝ => S z.1 z.2 p) z v := fun v p =>
    ((hSd p).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hd : ∀ p, Differentiable ℝ fun z : ℝ × ℝ => S z.1 z.2 p := fun p =>
    (hSd p).differentiable (by simp)
  obtain ⟨r, hr⟩ := key
  refine ⟨r, fun p => ?_⟩
  have h1 : ∀ σ τ, covDerivAlong markingVelocity u (fun σ => Γ σ τ) (fun σ => S σ τ) σ = _ :=
    e₁ (G := fun z => S z.1 z.2) hd
  have h2 : ∀ σ τ, covDerivAlong markingVelocity u (Γ σ) (S σ) τ = _ :=
    e₂ (G := fun z => S z.1 z.2) hd
  simp only [h1, h2]
  rw [e₁ (G := planeDeriv _ (0, 1) fun z => S z.1 z.2) fun p => ((hd' _ p).sub (contDiff_operator₂
      hu hΓ hS (fun z => (hSV z.1 z.2).1) p)).differentiable (by simp),
    e₂ (G := planeDeriv _ (1, 0) fun z => S z.1 z.2) fun p => ((hd' _ p).sub (contDiff_operator₁
      hu hΓ hS (fun z => (hSV z.1 z.2).1) p)).differentiable (by simp)]
  exact congrFun hr p

end LaszloRoute

end
