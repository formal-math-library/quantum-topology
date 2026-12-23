/-
The bundle of a Hopf map for other functions with the same zeros.
-/
import Canon.Lemmas.Manifold.EquationSystem.Ratio
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.CoverRoots
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.RootEquation
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Factor
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.RootAt

/-!
# Hopf maps with the same zeros

On a simply connected manifold the bundle of a Hopf map is also that of another Hopf map with the
same zeros, if the orbifold is that of the other map and the zeros of each function are connected.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsHopfBy.exists_of_isHopfSpace`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Function Filter

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [OrbifoldSpace I M] [I.Boundaryless] [IsManifold I ∞ M]

/-- The ratio of two functions with the same simple connected zeros which have square roots on the
same orbifold. -/
private theorem exists_ratio {f g : M → ℂ} (hf : ContMDiff I 𝓘(ℝ, ℂ) ∞ f)
    (hg : ContMDiff I 𝓘(ℝ, ℂ) ∞ g) (hfs : ∀ x, f x = 0 → Surjective (mfderiv I 𝓘(ℝ, ℂ) f x))
    (hgs : ∀ x, g x = 0 → Surjective (mfderiv I 𝓘(ℝ, ℂ) g x)) (h0 : ∀ x, f x = 0 ↔ g x = 0)
    (hr : ∀ x, f x = 0 → ∃ r s : Cover I M → ℂ, IsRootAt I I proj g r (lift x) ∧
      ∀ᶠ z in 𝓝 (lift x), ContMDiffAt I 𝓘(ℝ, ℂ) ∞ s z ∧ s z ^ 2 = f (proj z))
    (hc : IsPreconnected {x | f x = 0}) : ∃ (σ : ℂ →ₐ[ℝ] ℂ) (a : M → ℂ),
      ContMDiff I 𝓘(ℝ, ℂ) ∞ a ∧ ∀ x, a x ≠ 0 ∧ g x = a x * σ (f x) := by
  refine Manifold.exists_eq_mul_algHom_of_isConformalAt hf hg (fun x => ?_) hfs hc
  by_cases hx : f x = 0
  · obtain ⟨r, s, h1, h2⟩ := hr x hx
    have h3 := h1.of_sq_eq (g := f) (.of_forall hg) (by rwa [proj_lift, ← h0])
      (by rw [proj_lift]; exact hgs x ((h0 x).1 hx)) (.of_forall hf)
      (by rw [proj_lift]; exact hfs x hx) (.of_forall fun x => (h0 x).2) (h2.mono fun _ h => h.1)
      (h2.mono fun _ h => h.2)
    have h4 := h3.isConformalAt h1 rfl (.of_forall hf) (by rw [proj_lift]; exact hfs x)
      (.of_forall hg) (by rw [proj_lift]; exact hgs x)
    rwa [proj_lift] at h4
  · exact .of_ne_zero (.of_forall hg) (.of_forall hf) (hx ∘ (h0 x).2) hx

/-- **The bundle of a Hopf map** is that of other Hopf maps with the same connected zeros. -/
theorem QuaternionBundle.IsHopfBy.exists_of_isHopfSpace [SimplyConnectedSpace M] {n : ℕ}
    {T : MetricFrame I M n} {F : QuaternionBundle T} {ψ ψ' : M → ℂ × ℂ} {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (h : F.IsHopfBy ψ U) (hψ : IsHopfMap I ψ) (hψ' : IsHopfMap I ψ') (hs : IsHopfSpace I ψ')
    (h1 : ∀ x, (ψ x).1 = 0 ↔ (ψ' x).1 = 0) (h2 : ∀ x, (ψ x).2 = 0 ↔ (ψ' x).2 = 0)
    (hc : IsPreconnected {x | (ψ x).1 = 0}) (hc' : IsPreconnected {x | (ψ x).2 = 0}) :
    ∃ U', F.IsHopfBy ψ' U' := by
  have h3 (L : ℂ × ℂ →L[ℝ] ℂ) (x : M) : ∃ r : Cover I M → ℂ × ℂ, ∀ᶠ z in 𝓝 (lift x),
      ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun z => L (r z)) z ∧ ((r z).1 ^ 2, (r z).2 ^ 2) = ψ (proj z) := by
    obtain ⟨W, r, V, hx, hr, -⟩ := h.exists_frame x
    refine ⟨r, ?_⟩
    filter_upwards [hr.isOpen.mem_nhds hx] with z hz
    exact ⟨L.contMDiff.contMDiffAt.comp z (hr.contMDiffOn.contMDiffAt (hr.isOpen.mem_nhds hz)),
      hr.sq_eq hz⟩
  obtain ⟨σ, a, ha, ha'⟩ := exists_ratio (contDiff_fst.contMDiff.comp hψ.contMDiff)
    (contDiff_fst.contMDiff.comp hψ'.contMDiff) (fun x => hψ.surjective_fst)
    (fun x => hψ'.surjective_fst) h1 (fun x hx => by
      obtain ⟨r, hr⟩ := hs.exists_isRootAt_of_ne_zero hψ' (c := .fst ℝ ℂ ℂ) (c' := .snd ℝ ℂ ℂ)
        (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ h h' => Prod.ext h h') (y := lift x)
        fun h0 => hψ'.ne_zero x (Prod.ext ((h1 x).1 hx) (by rwa [proj_lift] at h0))
      obtain ⟨s, hs⟩ := h3 (.fst ℝ ℂ ℂ) x
      exact ⟨r, _, hr, hs.mono fun z hz => ⟨hz.1, congrArg Prod.fst hz.2⟩⟩) hc
  obtain ⟨τ, b, hb, hb'⟩ := exists_ratio (contDiff_snd.contMDiff.comp hψ.contMDiff)
    (contDiff_snd.contMDiff.comp hψ'.contMDiff) (fun x => hψ.surjective_snd)
    (fun x => hψ'.surjective_snd) h2 (fun x hx => by
      obtain ⟨r, hr⟩ := hs.exists_isRootAt_of_ne_zero hψ' (c := .snd ℝ ℂ ℂ) (c' := .fst ℝ ℂ ℂ)
        (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ h h' => Prod.ext h' h) (y := lift x)
        fun h0 => hψ'.ne_zero x (Prod.ext (by rwa [proj_lift] at h0) ((h2 x).1 hx))
      obtain ⟨s, hs⟩ := h3 (.snd ℝ ℂ ℂ) x
      exact ⟨r, _, hr, hs.mono fun z hz => ⟨hz.1, congrArg Prod.snd hz.2⟩⟩) hc'
  obtain ⟨U', h'⟩ := h.exists_of_algHom σ τ
  exact h'.exists_of_mul (a := fun x => (a x, b x)) hs.contMDiff_proj (ha.prodMk_space hb)
    (fun x => ⟨(ha' x).1, (hb' x).1⟩) fun x => Prod.ext (ha' x).2 (hb' x).2

end FurtherProofs.Orbifold
