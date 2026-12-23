/-
Lengths of vacua along families of unitary representations, from irreducible ones.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Sections.LogNorm
import Canon.Lemmas.FurtherProofs.LaszloCone.ConeCharts
import Canon.Lemmas.FurtherProofs.LaszloCone.Contraction
import Canon.Lemmas.FurtherProofs.LaszloCone.TupleChart
import Canon.Lemmas.FurtherProofs.LaszloSection.ConnectionForm
import Canon.Lemmas.FurtherProofs.ThetaMetric.FamilyVelocity
import Canon.Lemmas.FurtherProofs.ThetaMetric.ShortCurves
import Canon.Lemmas.FurtherProofs.ThetaMetric.TransportField

/-!
# The derivative of the length of a vacuum

A continuous function of unitary representations has along the smooth curves of irreducible ones the
logarithmic derivative of the square of the length of a vacuum.  Then it has this derivative along
all smooth families, reducible representations included.

## Main results

* `ThetaMetric.exists_shortCurve`: short curves from a representation to the irreducible ones next
  to it.
* `ThetaMetric.hasFDerivAt_log_of_irreducible`: the derivative.
-/

open FarTopology.ConformalBlocks FurtherTheory.Faithful FlatConnection LaszloLoops LaszloRoute
open QuantumRep.SUn FurtherProofs.LaszloSection Filter Set Topology
open scoped ContDiff MatrixGroups Matrix.Norms.L2Operator

noncomputable section

namespace ThetaMetric

variable {g N : ℕ}

/-- The values of a representation determine its topology. -/
theorem isInducing_value : IsInducing (Rep.value : Rep g N → Fin g × Fin 2 → Matrix _ _ ℂ) :=
  isInducing_entries

/-- A representation is determined by its values. -/
theorem injective_value : Function.Injective (Rep.value : Rep g N → _) :=
  injective_entries

/-- **Short curves** of irreducible representations. -/
theorem exists_shortCurve (hN : 0 < N) (a : Rep g N) :
    ∃ C, ∀ᶠ b in 𝓝 a, b.toModuli ∈ irreducibleModuli g N 0 → ∃ c : ℝ → Rep g N, c 0 = a ∧ c 1 = b ∧
      ∀ t ∈ Icc (0 : ℝ) 1, (t ≠ 0 → (c t).toModuli ∈ irreducibleModuli g N 0) ∧
        ContDiffAt ℝ ∞ (Rep.value ∘ c) t ∧
          ‖deriv (Rep.value ∘ c) t‖ ≤ C * ‖b.value - a.value‖ := by
  obtain ⟨z, hz⟩ : ∃ z : ℂ, (FreeGroup.lift (fun x => a.1 (some x))
      (FreeGroup.mk (surfaceWord g))).1 = z • 1 := ⟨_, congrArg Subtype.val (lift_variety a)⟩
  obtain ⟨C, hC⟩ := LaszloCone.exists_contraction hN hz
  have h1 : Tendsto (fun (b : Rep g N) x => b.1 (some x)) (𝓝 a) (𝓝 fun x => a.1 (some x)) :=
    (continuous_pi fun x => (continuous_apply (some x)).comp continuous_subtype_val).tendsto a
  refine ⟨C, ?_⟩
  filter_upwards [h1.eventually hC] with b hb hbI
  obtain ⟨c, hc0, hc1, hc⟩ := hb ((lift_variety b).trans (lift_variety a).symm)
    (LaszloCone.mk_mem_irreducibleModuli_iff.1 hbI)
  have hex : ∀ s, ∃ σ : Rep g N, FreeGroup.lift (c s) (FreeGroup.mk (surfaceWord g)) =
      FreeGroup.lift (fun x => a.1 (some x)) (FreeGroup.mk (surfaceWord g)) →
        (fun x => σ.1 (some x)) = c s := fun s => by
    by_cases hs : FreeGroup.lift (c s) (FreeGroup.mk (surfaceWord g)) =
      FreeGroup.lift (fun x => a.1 (some x)) (FreeGroup.mk (surfaceWord g))
    · obtain ⟨σ, hσ⟩ := exists_variety (hs.trans (lift_variety a))
      exact ⟨σ, fun _ => funext hσ⟩
    · exact ⟨a, fun h => absurd h hs⟩
  choose γ hγ using hex
  have hval : ∀ s, FreeGroup.lift (c s) (FreeGroup.mk (surfaceWord g)) =
      FreeGroup.lift (fun x => a.1 (some x)) (FreeGroup.mk (surfaceWord g)) →
        (γ s).value = values (c s) := fun s hs =>
    funext fun x => congrArg Subtype.val (congrFun (hγ s hs) x)
  refine ⟨γ, injective_value ?_, injective_value ?_, fun t ht => ?_⟩
  · rw [hval 0 (hc 0 (by simp)).1.self_of_nhds, hc0]
    rfl
  · rw [hval 1 (hc 1 (by simp)).1.self_of_nhds, hc1]
    rfl
  obtain ⟨h2, h3, h4, h5⟩ := hc t ht
  have h6 : Rep.value ∘ γ =ᶠ[𝓝 t] fun s => values (c s) := h2.mono fun s hs => hval s hs
  exact ⟨fun ht0 => LaszloCone.mk_mem_irreducibleModuli_iff.2 (hγ t h2.self_of_nhds ▸ h3 ht0),
    h4.congr_of_eventuallyEq h6, h6.deriv_eq ▸ h5⟩

variable {k : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)} {hN : 2 ≤ N}
  {φ : Module.Dual ℂ (vacuumModule hN k)} {Λ : Rep g N → ℝ}

/-- **The derivative along all families** from that along curves of irreducible representations. -/
theorem hasFDerivAt_log_of_irreducible (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    (hφ : φ ∈ vacuaFibre hN k (mirrorMarking h))
    (hΛ : ∀ ρ w, Glues h ρ w → φ (loopOrbitVector hN k w) ≠ 0 → 0 < Λ ρ ∧ ContinuousAt Λ ρ)
    (hd : ∀ (c : ℝ → Rep g N) t w, ContDiffAt ℝ ∞ (fun s => (c s).value) t →
      (∀ᶠ s in 𝓝 t, (c s).toModuli ∈ irreducibleModuli g N 0) → Glues h (c t) w →
        φ (loopOrbitVector hN k w) ≠ 0 → ∀ β : ℝ →L[ℝ] ℂ, (∀ v R,
          (∀ x i j, HasLineDerivAt ℝ (fun s => (c s).value x i j) ((R x * (c t).value x) i j) t v) →
            β v = vacuumForm hN h φ (c t).value R) →
              HasFDerivAt (fun s => Real.log (Λ (c s))) (-2 • Complex.reCLM ∘L β) t)
    {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T] {ρ : T → Rep g N}
    {t : T} (hρ : ∀ x i j, ContDiffAt ℝ ∞ (fun s => (ρ s).value x i j) t) {w : List (RootFactor N)}
    (hw : Glues h (ρ t) w) (h0 : φ (loopOrbitVector hN k w) ≠ 0) {β : T →L[ℝ] ℂ}
    (hβ : ∀ v, β v = vacuumForm hN h φ (ρ t).value fun x => velocity ρ t v (.of x)) :
    HasFDerivAt (fun s => Real.log (Λ (ρ s))) (-2 • Complex.reCLM ∘L β) t := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨J, L, P, hJ, hP⟩ := exists_isFrameField hg hh (ρ t) 1
  let G : Rep g N → ℂ := fun σ => φ (loopOrbitVector hN k (wordAt L σ.value))
  have hglue : ∀ σ : Rep g N, σ.value ∈ J → Glues h σ (wordAt L σ.value) := fun σ hσ => by
    obtain ⟨r, A, B, hr, hAB, -⟩ := hP.isFrameExpansion σ hσ
    exact hAB.isGluingOf hr
  have hcv : Continuous (Rep.value : Rep g N → _) := isInducing_value.continuous
  have hG : ∀ σ : Rep g N, σ.value ∈ J → ContinuousAt G σ := fun σ hσ =>
    ((contDiffOn_apply_family (fun v => contDiffOn_const) (loopOrbitVector_mem_finiteFamilies hN k
      hP.contDiffOn)).continuousOn.continuousAt (hP.isOpen.mem_nhds hσ)).comp hcv.continuousAt
  have hG0 : G (ρ t) ≠ 0 :=
    apply_ne_zero_of_glues hg hN hh hφ hw h0 (hP.isFrameExpansion (ρ t) hJ)
  -- the logarithm of the length less that of the value of the vacuum
  let U : Rep g N → ℝ := fun σ => Real.log (Λ σ) - 2 * Real.log ‖G σ‖
  let θ : Rep g N → (Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ) →L[ℝ] ℝ := fun σ =>
    (2 * k : ℝ) • Complex.reCLM ∘L transportForm σ.value L (P σ.value)
  have hnear : ∀ᶠ σ in 𝓝 (ρ t), σ.value ∈ J ∧ G σ ≠ 0 :=
    (hcv.continuousAt.eventually (hP.isOpen.mem_nhds hJ)).and ((hG _ hJ).eventually_ne hG0)
  obtain ⟨C, hC⟩ := exists_shortCurve (two_pos.trans_le hN) (ρ t)
  have key := isLittleO_of_shortCurves (U := U) (θ := θ) (a := ρ t)
    (I := {σ | σ.toModuli ∈ irreducibleModuli g N 0}) isInducing_value ?_ ?_ ?_ hC ?_
  · have h1 := hasFDerivAt_comp_of_isLittleO isInducing_value key rfl
      ((contDiffAt_value hρ).differentiableAt (by simp)).hasFDerivAt
    obtain ⟨β', hβ', hGd⟩ := hP.exists_hasFDerivAt hg hh hφ (contDiffAt_value hρ) hJ hG0
    obtain rfl : β' = β := ContinuousLinearMap.ext fun v =>
      (hβ' v _ (hasLineDerivAt_value hρ v)).trans (hβ v).symm
    refine ((h1.add ((hasFDerivAt_log_norm hGd hG0).const_mul 2)).congr_of_eventuallyEq
      (.of_forall fun s => (sub_add_cancel _ _).symm)).congr_fderiv (ContinuousLinearMap.ext
        fun v => ?_)
    change 2 * k * (transportForm (ρ t).value L (P (ρ t).value)
      (fderiv ℝ (fun s => (ρ s).value) t v)).re + 2 * ((G (ρ t))⁻¹ * (-G (ρ t) * (β' v + k *
        transportForm (ρ t).value L (P (ρ t).value)
          (fderiv ℝ (fun s => (ρ s).value) t v)))).re = (-2 : ℤ) • (β' v).re
    rw [neg_mul, mul_neg, inv_mul_cancel_left₀ hG0]
    simp
    ring
  · filter_upwards [hnear] with σ hσ
    obtain ⟨h1, h2⟩ := hΛ σ _ (hglue σ hσ.1) hσ.2
    exact (h2.log h1.ne').sub
      (continuousAt_const.mul ((hG σ hσ.1).norm.log (norm_ne_zero_iff.2 hσ.2)))
  · have h1 : Tendsto (Rep.value : Rep g N → _) (𝓝 (ρ t)) (𝓝[J ∩ range Rep.value] (ρ t).value) :=
      tendsto_nhdsWithin_iff.2 ⟨hcv.continuousAt, (hcv.continuousAt.eventually
        (hP.isOpen.mem_nhds hJ)).mono fun σ hσ => ⟨hσ, mem_range_self σ⟩⟩
    exact (((ContinuousLinearMap.compL ℝ _ ℂ ℝ Complex.reCLM).continuous.tendsto _).comp
      ((hP.continuousOn_transportForm _ ⟨hJ, mem_range_self _⟩).tendsto.comp h1)).const_smul _
  · exact (LaszloCone.hasConeCharts hg (two_pos.trans_le hN)).dense.preimage
      isOpenQuotientMap_mk.isOpenMap
  · filter_upwards [hnear] with σ hσ c s hcs hcI hc
    subst hcs
    obtain ⟨β', hβ', hGd⟩ := hP.exists_hasFDerivAt hg hh hφ hc hσ.1 hσ.2
    have h1 := hd c s _ hc hcI (hglue _ hσ.1) hσ.2 β' hβ'
    have h2 := (h1.sub ((hasFDerivAt_log_norm hGd hσ.2).const_mul 2)).hasDerivAt
    refine h2.congr_deriv ?_
    change (-2 : ℤ) • (β' 1).re - 2 * ((G (c s))⁻¹ * (-G (c s) * (β' 1 + k *
      transportForm (c s).value L (P (c s).value) (fderiv ℝ (fun s => (c s).value) s 1)))).re =
        2 * k * (transportForm (c s).value L (P (c s).value) (deriv (Rep.value ∘ c) s)).re
    rw [neg_mul, mul_neg, inv_mul_cancel_left₀ hσ.2, fderiv_apply_one_eq_deriv]
    simp [Function.comp_def]
    ring

end ThetaMetric
