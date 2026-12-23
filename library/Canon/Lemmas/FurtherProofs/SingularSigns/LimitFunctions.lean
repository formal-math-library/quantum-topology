/-
Spaces of limits as spaces of functions.
-/
import Canon.Lemmas.FurtherProofs.SingularSigns.Limits
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Spaces of limits as spaces of functions

The limits of good elements of a Banach space of functions in a stronger size may be given as
functions at every point.  If these functions are the limits at almost every point of the Cauchy
sequences in that size, then they are the space of limits.

## Main results

* `FurtherProofs.Orbifold.exists_tendsToBy_of_ae`: limits at almost every point.
* `FurtherProofs.Orbifold.exists_limitMap`: the space of limits by its functions.
-/

open Set Filter MeasureTheory Topology

noncomputable section

namespace FurtherProofs.Orbifold

variable {U W X M G : Type*} [AddCommGroup U] [Module ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [CompleteSpace W] [AddCommGroup X] [Module ℝ X] [MeasurableSpace M] {μ : Measure M}
  [NormedAddCommGroup G] [NormedSpace ℝ G] {i : U →ₗ[ℝ] W} {ν : Seminorm ℝ U}
  {L : W →L[ℝ] Lp G 2 μ} {g : X →ₗ[ℝ] M → G}

omit [NormedSpace ℝ G] in
/-- Limits in the mean are limits at almost all points. -/
private theorem ae_eq_of_tendsto {f : ℕ → Lp G 2 μ} {h : Lp G 2 μ} {k : M → G}
    (hf : Tendsto f atTop (𝓝 h)) (hk : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (k x))) :
    h =ᵐ[μ] k := by
  obtain ⟨n, hn, hn'⟩ := (tendstoInMeasure_of_tendsto_Lp hf).exists_seq_tendsto_ae
  filter_upwards [hn', hk] with x h1 h2
  exact tendsto_nhds_unique h1 (h2.comp hn.tendsto_atTop)

/-- Cauchy sequences in the size which have a limit at almost every point tend to it. -/
theorem exists_tendsToBy_of_ae (hi : ∃ C, ∀ w, ‖i w‖ ≤ C * ν w) {w : ℕ → U}
    (hw : Tendsto (fun n : ℕ × ℕ => ν (w n.1 - w n.2)) atTop (𝓝 0)) {k : M → G}
    (hk : ∀ᵐ x ∂μ, Tendsto (fun n => L (i (w n)) x) atTop (𝓝 (k x))) :
    ∃ J, TendsToBy i ν w J ∧ L J =ᵐ[μ] k := by
  obtain ⟨C, hC⟩ := hi
  have h : CauchySeq (fun n => i (w n)) := cauchySeq_iff_tendsto_dist_atTop_0.2 <|
    squeeze_zero (g := fun n => C * ν (w n.1 - w n.2)) (fun _ => dist_nonneg)
      (fun n => by simpa only [dist_eq_norm, map_sub] using hC (w n.1 - w n.2))
        (by simpa using hw.const_mul C)
  obtain ⟨J, hJ⟩ := cauchySeq_tendsto_of_complete h
  exact ⟨J, ⟨hJ, hw⟩, ae_eq_of_tendsto ((L.continuous.tendsto J).comp hJ) hk⟩

/-- **The space of limits by its functions.** -/
theorem exists_limitMap {X₀ : Submodule ℝ X} {p : U → Prop} (hL : Function.Injective L)
    (hi : ∃ C, ∀ w, ‖i w‖ ≤ C * ν w)
    (hp : ∀ w, ∃ v : ℕ → U, (∀ n, p (v n)) ∧ Tendsto (fun n => ν (v n - w)) atTop (𝓝 0))
    (h1 : ∀ u ∈ X₀, ∃ w : ℕ → U, Tendsto (fun n : ℕ × ℕ => ν (w n.1 - w n.2)) atTop (𝓝 0) ∧
      (∀ᵐ x ∂μ, Tendsto (fun n => L (i (w n)) x) atTop (𝓝 (g u x))) ∧
        (Tendsto (fun n => i (w n)) atTop (𝓝 0) → u = 0))
    (h2 : ∀ w : ℕ → U, (∀ n, p (w n)) →
      Tendsto (fun n : ℕ × ℕ => ν (w n.1 - w n.2)) atTop (𝓝 0) →
        ∃ u ∈ X₀, ∀ᵐ x ∂μ, Tendsto (fun n => L (i (w n)) x) atTop (𝓝 (g u x))) :
    ∃ e : X₀ →ₗ[ℝ] W, Function.Injective e ∧ (∀ u : X₀, L (e u) =ᵐ[μ] g u) ∧
      e.range = limitSpace i ν := by
  have key (u : X₀) : ∃ J ∈ limitSpace i ν, L J =ᵐ[μ] g u ∧ (J = 0 → u = 0) := by
    obtain ⟨w, hw, hwu, h0⟩ := h1 u u.2
    obtain ⟨J, hJ, hJu⟩ := exists_tendsToBy_of_ae hi hw hwu
    exact ⟨J, ⟨w, hJ⟩, hJu, fun hJ0 => Subtype.ext (h0 (hJ0 ▸ hJ.tendsto))⟩
  obtain ⟨C, hC⟩ := hi
  choose e he heg he0 using key
  have hu {J K : W} {k : M → G} (h : L J =ᵐ[μ] k) (h' : L K =ᵐ[μ] k) : J = K :=
    hL (Lp.ext (h.trans h'.symm))
  let f : X₀ →ₗ[ℝ] W :=
    { toFun := e
      map_add' u v := hu (heg _) <| by
        rw [map_add, Submodule.coe_add, map_add]
        exact (Lp.coeFn_add _ _).trans ((heg u).add (heg v))
      map_smul' c u := hu (heg _) <| by
        rw [map_smul, Submodule.coe_smul, map_smul]
        exact (Lp.coeFn_smul _ _).trans ((heg u).const_smul c) }
  refine ⟨f, (injective_iff_map_eq_zero f).2 he0, heg, le_antisymm ?_ fun J hJ => ?_⟩
  · rintro _ ⟨u, rfl⟩
    exact he u
  · obtain ⟨w, hw, hwp⟩ := exists_tendsToBy_of_dense (p := p) (fun u => (hp u).imp fun v hv =>
      ⟨hv.1, tendsto_iff_norm_sub_tendsto_zero.2 <|
        squeeze_zero (g := fun n => C * ν (v n - u)) (fun _ => norm_nonneg _)
          (fun n => by simpa only [map_sub] using hC (v n - u)) (by simpa using hv.2.const_mul C),
            hv.2⟩) hJ
    obtain ⟨u, hu', hwu⟩ := h2 w hwp hw.tendsto_sub
    exact ⟨⟨u, hu'⟩, hu (heg _) (ae_eq_of_tendsto ((L.continuous.tendsto J).comp hw.tendsto) hwu)⟩

end FurtherProofs.Orbifold
