/-
Paths of one-forms along paths of connections which no function of twin traces sees.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.Data
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.TimeSeparation

/-!
# Twin traces along paths of connections

The twin traces of an irreducible connection of a path differ from those at all other times, from
those of the two ends and from those of finitely many further connections.  A decaying path of forms
whose products with the derivatives of all functions of twin traces have integral zero is at this
time a multiple of the velocity plus a tangent to the gauge orbit.

## Main result

* `FurtherProofs.Orbifold.exists_eq_smul_add_covDeriv`: the statement.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed FarTopology.InstantonClosed MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)

/-- Loops tell connections apart which are no twins. -/
theorem exists_twin_ne {R : Set M} {x : M} {χ : (ℝ → M) → ℝ} {A B : Form M}
    (h : ¬IsTwin e R x χ A B) :
    ∃ c : {c : Fin 2 → ℝ → M // (∀ j, IsFlatPath x x (c j)) ∧ range (c 1) ⊆ R},
      χ (c.1 1) * twin (fun j => curveTransport e B (c.1 j) 1) ≠
        twin fun j => curveTransport e A (c.1 j) 1 := by
  simp only [IsTwin, not_forall] at h
  obtain ⟨c, hc, hcR, h⟩ := h
  exact ⟨⟨c, hc, hcR⟩, h⟩

/-- The twin traces of a uniform limit of connections. -/
theorem tendsto_twin {A : ℝ → Form M} (hA : ∀ t, IsConnection (A t)) {B : Form M}
    (hB : IsConnection B) {l : Filter ℝ}
    (h : ∀ i, TendstoUniformly (fun t => A t i) (B i) l) {c : Fin 2 → ℝ → M}
    (hc : ∀ j, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (c j)) :
    Tendsto (fun t => twin fun j => curveTransport e (A t) (c j) 1) l
      (𝓝 (twin fun j => curveTransport e B (c j) 1)) :=
  (contDiff_twin.continuous.tendsto _).comp
    (tendsto_pi_nhds.2 fun j => tendsto_curveTransport_uniform e (hc j) hA hB h)

/-- **Separation in time by twin traces.** -/
theorem exists_eq_smul_add_covDeriv [PreconnectedSpace M] {A w : ℝ → Form M} (hA : IsSmoothPath A)
    (hA' : ∀ t, IsConnection (A t)) (hw : IsSmoothPath w) (hw' : ∀ t, IsConnection (w t)) {C δ : ℝ}
    (hδ : 0 < δ) (hwb : ∀ t i x, ‖w t i x‖ ≤ C * Real.exp (-δ * |t|)) {α β : Form M}
    (hα : IsConnection α) (hβ : IsConnection β)
    (hlα : ∀ i, TendstoUniformly (fun t => A t i) (α i) atBot)
    (hlβ : ∀ i, TendstoUniformly (fun t => A t i) (β i) atTop) {t₀ : ℝ} {R : Set M} {x : M}
    (hR : Submodule.span ℝ (loopTransports e (A t₀) R x) = ⊤)
    (hv : ∀ ξ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ξ → (∀ x, (ξ x).re = 0) →
      covDeriv e (A t₀) ξ ≠ formVelocity A t₀)
    (hne : ∀ t ≠ t₀, ¬IsTwin e R x 1 (A t₀) (A t)) (hnα : ¬IsTwin e R x 1 (A t₀) α)
    (hnβ : ¬IsTwin e R x 1 (A t₀) β) {S : Set (((ℝ → M) → ℝ) × Form M)} (hS : S.Finite)
    (hnS : ∀ s ∈ S, ¬IsTwin e R x s.1 (A t₀) s.2)
    (h0 : ∀ (l : ℕ) (c : Fin l → Fin 2 → ℝ → M) (f : (Fin l → ℝ) → ℝ),
      (∀ k j, IsFlatPath x x (c k j)) → (∀ k, range (c k 1) ⊆ R) → ContDiff ℝ ∞ f →
      (∀ s ∈ S, ∀ᶠ v in 𝓝 fun k => s.1 (c k 1) * twin fun j => curveTransport e s.2 (c k j) 1,
        f v = 0) →
          ∫ t, fderiv ℝ f (fun k => twin fun j => curveTransport e (A t) (c k j) 1)
            (fun k => loopVariation e twin (c k) (A t) (w t)) = 0) :
    ∃ (r : ℝ) (ξ : M → ℍ[ℝ]), ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ξ ∧ (∀ x, (ξ x).re = 0) ∧
      w t₀ = r • formVelocity A t₀ + covDeriv e (A t₀) ξ := by
  let ι := {c : Fin 2 → ℝ → M // (∀ j, IsFlatPath x x (c j)) ∧ range (c 1) ⊆ R}
  have hc (c : ι) (j : Fin 2) : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (c.1 j) := (c.2.1 j).1
  have hv' := isConnection_formVelocity hA hA'
  have hsep₁ {B : Form M} (h : ¬IsTwin e R x 1 (A t₀) B) :
      ∃ c : ι, twin (fun j => curveTransport e B (c.1 j) 1) ≠
        twin fun j => curveTransport e (A t₀) (c.1 j) 1 := by
    simpa only [Pi.one_apply, one_mul] using exists_twin_ne e h
  have key := mul_deriv_eq_of_integral_eq_zero (ι := ι)
    (f := fun c t => twin fun j => curveTransport e (A t) (c.1 j) 1)
    (V := fun c t => loopVariation e twin c.1 (A t) (formVelocity A t))
    (D := fun c t => loopVariation e twin c.1 (A t) (w t)) (t₀ := t₀)
    (fun c t => InstantonKnot.hasDerivAt_loop_time e (hc c) contDiff_twin hA hA' t)
    (fun c => (InstantonKnot.contDiff_loopVariation_time e (hc c) contDiff_twin hA hA'
      (isSmoothPath_formVelocity hA)).continuous)
    (fun c => (InstantonKnot.contDiff_loopVariation_time e (hc c) contDiff_twin hA hA'
      hw).continuous)
    (fun c t => abs_twin_le fun j => norm_curveTransport e (hc c j) (hA' t) 1) hδ
    (fun c => by
      obtain ⟨K, -, hK⟩ := InstantonKnot.exists_abs_loopVariation_le e (hc c) contDiff_twin
      exact ⟨K * C, fun t => (hK _ _ _ (hA' t) ((norm_nonneg _).trans (hwb t 0 x))
        (hwb t)).trans_eq (mul_assoc _ _ _).symm⟩)
    (fun c => tendsto_twin e hA' hα hlα (hc c)) (fun c => tendsto_twin e hA' hβ hlβ (hc c))
    (hS.image fun s (c : ι) => s.1 (c.1 1) * twin fun j => curveTransport e s.2 (c.1 j) 1)
    (fun t ht => hsep₁ (hne t ht)) (hsep₁ hnα) (hsep₁ hnβ)
    (forall_mem_image.2 fun s hs => exists_twin_ne e (hnS s hs))
    fun l c f hf h => h0 l (fun k => (c k).1) f (fun k => (c k).2.1) (fun k => (c k).2.2) hf
      fun s hs => h _ (mem_image_of_mem _ hs)
  obtain ⟨c₀, hc₀⟩ : ∃ c : ι, loopVariation e twin c.1 (A t₀) (formVelocity A t₀) ≠ 0 := by
    by_contra! h
    obtain ⟨ξ, hξ, hξre, hξv⟩ := exists_covDeriv_eq_of_twin e (hA' t₀) hR (hv' t₀)
      fun c hc hcR => h ⟨c, hc, hcR⟩
    exact hv ξ hξ hξre hξv
  set r := loopVariation e twin c₀.1 (A t₀) (w t₀) /
    loopVariation e twin c₀.1 (A t₀) (formVelocity A t₀)
  obtain ⟨ξ, hξ, hξre, hξb⟩ := exists_covDeriv_eq_of_twin e (hA' t₀) hR
    (b := (1 : ℝ) • w t₀ - r • formVelocity A t₀)
    (fun i => ⟨(((hw' t₀).smul 1) i).1.sub (((hv' t₀).smul r) i).1, fun x => by
      simp [(hw' t₀ i).2 x, (hv' t₀ i).2 x]⟩)
    fun c hc' hcR => by
      rw [InstantonKnot.loopVariation_smul_sub_smul e (fun j => (hc' j).1) (hA' t₀) (hw' t₀)
        (hv' t₀), one_mul, sub_eq_zero, div_mul_eq_mul_div, eq_div_iff hc₀, mul_comm _
          (loopVariation e twin c (A t₀) (formVelocity A t₀))]
      exact key ⟨c, hc', hcR⟩ c₀
  exact ⟨r, ξ, hξ, hξre, by rw [hξb, one_smul, add_sub_cancel]⟩

end FurtherProofs.Orbifold
