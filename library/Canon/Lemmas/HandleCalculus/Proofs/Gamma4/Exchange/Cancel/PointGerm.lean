/-
A germ at a point which keeps a hyperplane, supported near the point.
-/
import Canon.Other.Proofs.Lemmas.Analysis.DiffeomorphStep
import Canon.Other.Proofs.Lemmas.Analysis.InverseFunctionChart

/-!
# Germs at a point which keep a hyperplane

At the fixed point of a smooth family of maps of space with bijective differentials there, the
germs that are those of diffeomorphisms keeping a hyperplane through the point and resting off a
given neighbourhood form an open and closed set of times.

## Main results

* `HandleCalculus.Gamma4.exists_pointGerm`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Gamma4

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **A germ at a point joined to the identity by germs keeping a hyperplane is that of a
diffeomorphism which keeps it and rests off a given neighbourhood of the point.** -/
theorem exists_pointGerm {φ : ℝ × E → E} (hφ : ContDiff ℝ ∞ φ) {p : E} {V N : Set E}
    (hV : IsOpen V) (hpV : p ∈ V) (hN : IsOpen N) (hpN : p ∈ N)
    (hfix : ∀ t ∈ Icc (0 : ℝ) 1, φ (t, p) = p)
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, Bijective (fderiv ℝ (fun z => φ (t, z)) p))
    (h0 : ∀ z, φ (0, z) = z) (ℓ : E →L[ℝ] ℝ)
    (hker : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ V, ℓ (φ (t, z)) = 0 ↔ ℓ z = 0) :
    ∃ H : E ≃ₘ[ℝ] E, (∀ᶠ z in 𝓝 p, H z = φ (1, z)) ∧ (∀ z, ℓ (H z) = 0 ↔ ℓ z = 0) ∧
      ∀ z ∉ N, H z = z := by
  let Good : Icc (0 : ℝ) 1 → Prop := fun t => ∃ H : E ≃ₘ[ℝ] E,
    (∀ᶠ z in 𝓝 p, H z = φ (t, z)) ∧ (∀ z, ℓ (H z) = 0 ↔ ℓ z = 0) ∧ ∀ z ∉ N, H z = z
  have key : ∀ t : Icc (0 : ℝ) 1, ∀ᶠ s : Icc (0 : ℝ) 1 in 𝓝 t, (Good s ↔ Good t) := by
    intro t
    obtain ⟨e, hpe, heV, hef, -, hes⟩ := Canon.exists_smoothChart hV
      (hφ.comp (contDiff_const.prodMk contDiff_id) :
        ContDiff ℝ ∞ fun z => φ ((t : ℝ), z)).contDiffOn
      hpV (hreg t t.2)
    have hep : e p = p := (hef hpe).trans (hfix t t.2)
    have hO : IsOpen (e.target ∩ N) := e.open_target.inter hN
    have hpO : p ∈ e.target ∩ N := ⟨hep ▸ e.map_source hpe, hpN⟩
    have hinv : ∀ z ∈ e.target, φ ((t : ℝ), e.symm z) = z := fun z hz =>
      (hef (e.map_target hz)).symm.trans (e.right_inv hz)
    have hstep := Canon.exists_diffeomorph_step (f := fun q : ℝ × E => φ (q.1, e.symm q.2) - q.2)
      (isOpen_univ.prod hO)
      ((hφ.comp_contDiffOn (contDiffOn_fst.prodMk (hes.comp contDiffOn_snd fun q hq => hq.2.1))).sub
        contDiffOn_snd)
      (t₀ := (t : ℝ)) isCompact_singleton hO (singleton_subset_iff.2 hpO)
      (fun z hz => ⟨trivial, hz⟩) (fun z hz => sub_eq_zero.2 (hinv z hz.1)) ℓ
    filter_upwards [continuous_subtype_val.continuousAt.eventually hstep] with s hs
    obtain ⟨H, hH, hHout, hHker⟩ := hs fun z hz hz0 => by
      obtain ⟨-, hzt, -⟩ := hz
      have hzV := heV (e.map_target hzt)
      have h1 : ℓ (e.symm z) = 0 := (hker t t.2 _ hzV).1 (by rw [hinv z hzt]; exact hz0)
      rw [map_sub, (hker s s.2 _ hzV).2 h1, hz0, sub_zero]
    rw [nhdsSet_singleton] at hH
    -- the step carries the germ at `t` to that at `s`
    have hcarry : ∀ᶠ z in 𝓝 p, H (φ ((t : ℝ), z)) = φ ((s : ℝ), z) := by
      have hc : Tendsto (fun z => φ ((t : ℝ), z)) (𝓝 p) (𝓝 p) :=
        (hφ.continuous.comp (continuous_const.prodMk continuous_id)).tendsto' _ _ (hfix t t.2)
      filter_upwards [hc.eventually hH, e.open_source.mem_nhds hpe] with z hz hz'
      rw [hz, add_sub_cancel, show φ ((t : ℝ), z) = e z from (hef hz').symm, e.left_inv hz']
    have hHN : ∀ z ∉ N, H z = z := fun z hz => hHout z fun h => hz h.2
    refine ⟨fun ⟨G, hG, hGker, hGN⟩ => ⟨G.trans H.symm, ?_, fun z => ?_, fun z hz => ?_⟩,
      fun ⟨G, hG, hGker, hGN⟩ => ⟨G.trans H, ?_, fun z => (hHker (G z)).trans (hGker z),
        fun z hz => (congrArg H (hGN z hz)).trans (hHN z hz)⟩⟩
    · filter_upwards [hG, hcarry] with z h1 h2
      show H.symm (G z) = _
      rw [h1, ← h2, H.symm_apply_apply]
    · show ℓ (H.symm (G z)) = 0 ↔ _
      rw [← hGker z, ← hHker (H.symm (G z)), H.apply_symm_apply]
    · show H.symm (G z) = z
      conv_lhs => rw [hGN z hz, ← hHN z hz, H.symm_apply_apply]
    · filter_upwards [hG, hcarry] with z h1 h2
      show H (G z) = _
      rw [h1, h2]
  have hconst := ((IsLocallyConstant.iff_eventually_eq Good).2 fun t => (key t).mono
    fun _ h => propext h).apply_eq_of_preconnectedSpace
    ⟨0, left_mem_Icc.2 zero_le_one⟩ ⟨1, right_mem_Icc.2 zero_le_one⟩
  exact hconst.mp ⟨Diffeomorph.refl _ E ∞, Eventually.of_forall fun z => (h0 z).symm,
    fun _ => Iff.rfl, fun _ _ => rfl⟩

end HandleCalculus.Gamma4

end
