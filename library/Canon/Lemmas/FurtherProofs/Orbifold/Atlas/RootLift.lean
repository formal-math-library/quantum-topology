/-
Lifts of maps to branched double covers.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.Roots

/-!
# Lifts to branched double covers

Let a map to a manifold with a function come with a square root of its own for this function.  Near
each point over which the root fits, it lifts to the double cover which is branched along the zeros
of the function.

## Main result

* `FurtherProofs.Orbifold.IsRootAt.exists_lift`.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Module Manifold

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {N : Type*}
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] {F : Type*} [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] {K : Type*} [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K} [J.Boundaryless] {M : Type*} [TopologicalSpace M]
  [ChartedSpace K M] [IsManifold J ∞ M] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {p : N → M} {f : M → ℂ} {w : N → ℂ} {y : N}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ N] in
/-- A map to the target of a local diffeomorphism lifts. -/
private theorem lift_spec {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {L : Type*}
    [TopologicalSpace L] {I' : ModelWithCorners ℝ G L} {Z : Type*} [TopologicalSpace Z]
    [ChartedSpace L Z] (Θ : PartialDiffeomorph I I' N Z ∞) (hy : y ∈ Θ.source) {a : V → Z} {u : V}
    (hu : a u = Θ y) (ha : ∀ᶠ v in 𝓝 u, ContMDiffAt 𝓘(ℝ, V) I' ∞ a v) :
    Θ.symm (a u) = y ∧ ∀ᶠ v in 𝓝 u, ContMDiffAt 𝓘(ℝ, V) I ∞ (fun v => Θ.symm (a v)) v ∧
      Θ.symm (a v) ∈ Θ.source ∧ Θ (Θ.symm (a v)) = a v := by
  refine ⟨(congrArg Θ.symm hu).trans (Θ.left_inv hy), ?_⟩
  filter_upwards [ha, ha.self_of_nhds.continuousAt.eventually
    (Θ.open_target.mem_nhds (hu ▸ Θ.map_source hy))] with v hv hv'
  exact ⟨(Θ.contMDiffOn_invFun.contMDiffAt (Θ.open_target.mem_nhds hv')).comp v hv,
    Θ.map_target hv', Θ.right_inv hv'⟩

/-- **Lifts to a branched double cover.**  Let `g` be a map to the manifold and `c` a complex
function.  Where `c` is a square root of `f ∘ g` the map `g` lifts to the double cover.  The lift is
defined also near these points, and there its derivatives along them are those of `g`. -/
theorem IsRootAt.exists_lift (h : IsRootAt I J p f w y) (hE : finrank ℝ E = finrank ℝ F)
    (hf : ∀ᶠ x in 𝓝 (p y), ContMDiffAt J 𝓘(ℝ, ℂ) ∞ f x)
    (hs : f (p y) = 0 → Surjective (mfderiv J 𝓘(ℝ, ℂ) f (p y))) (g : V → M) (c : V → ℂ) :
    ∃ Y : V → N, ∀ u, g u = p y → c u ^ 2 = f (p y) →
      (∀ᶠ v in 𝓝 u, ContMDiffAt 𝓘(ℝ, V) J ∞ g v) → (∀ᶠ v in 𝓝 u, ContDiffAt ℝ ∞ c v) →
      Y u = y ∧ ∀ᶠ v in 𝓝 u, ContMDiffAt 𝓘(ℝ, V) I ∞ Y v ∧ (c v ^ 2 = f (g v) →
        p (Y v) = g v ∧ ∀ ξ, 2 * c v * fderiv ℝ c v ξ = fderiv ℝ (f ∘ g) v ξ →
          mfderiv 𝓘(ℝ, V) J (p ∘ Y) v ξ = mfderiv 𝓘(ℝ, V) J g v ξ) := by
  have hd := hf.self_of_nhds.mdifferentiableAt (by simp)
  by_cases h0 : f (p y) = 0
  · obtain ⟨m, hm⟩ := exists_finrank_eq_add_two (hs h0)
    obtain ⟨t, ht, ht0⟩ := exists_coordinates hm (hs h0)
    obtain ⟨Φ, hΦ, hΦe⟩ := isLocalDiffeomorphAt_prodMk hm hf ht ht0
    obtain ⟨Ψ, hΨ, hΨe⟩ := h.isLocalDiffeomorphAt (hE.trans hm) hd ht ht0
    refine ⟨fun v => Ψ.symm (c v, t (g v)), fun u hu hcu hg hc => ?_⟩
    have h1 : (c u, t (g u)) = Ψ y := by
      have h2 : w y ^ 2 = 0 := by rw [h.eventually_sq.self_of_nhds, h0]
      rw [h0] at hcu
      rw [pow_eq_zero_iff two_ne_zero] at hcu h2
      exact (Prod.ext (hcu.trans h2.symm) (congrArg t hu)).trans (hΨe hΨ)
    have hgc := hg.self_of_nhds.continuousAt
    have hgt : ∀ᶠ v in 𝓝 u, ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ (t ∘ g) v := by
      filter_upwards [hg, hgc.eventually (hu.symm ▸ ht)] with v hv hv' using hv'.comp v hv
    obtain ⟨h2, h3⟩ := lift_spec Ψ hΨ (a := fun v => (c v, t (g v))) h1 (by
      filter_upwards [hgt, hc] with v hv hv' using hv'.contMDiffAt.prodMk hv)
    refine ⟨h2, ?_⟩
    have h4 := h3.self_of_nhds.1.continuousAt.tendsto
    rw [h2] at h4
    have h5 : ∀ᶠ v in 𝓝 u, p (Ψ.symm (c v, t (g v))) = Φ.symm (c v ^ 2, t (g v)) := by
      filter_upwards [h3, h4.eventually h.eventually_sq, h4.eventually
        (h.eventually_contMDiffAt_proj.self_of_nhds.continuousAt.eventually
          (Φ.open_source.mem_nhds hΦ))] with v hv h6 h7
      obtain ⟨h8, h9⟩ := Prod.ext_iff.1 ((hΨe hv.2.1).trans hv.2.2)
      exact (Φ.left_inv h7).symm.trans (congrArg Φ.symm ((hΦe h7).symm.trans
        (Prod.ext (h6.symm.trans (congrArg (· ^ 2) h8)) h9)))
    have hgΦ := hgc.eventually (Φ.open_source.mem_nhds (hu.symm ▸ hΦ))
    have h6 : ∀ᶠ v in 𝓝 u, g v = Φ.symm (f (g v), t (g v)) := hgΦ.mono fun v hv =>
      (Φ.left_inv hv).symm.trans (congrArg Φ.symm (hΦe hv).symm)
    have hgf : ∀ᶠ v in 𝓝 u, ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, ℂ) ∞ (f ∘ g) v := by
      filter_upwards [hg, hgc.eventually (hu.symm ▸ hf)] with v hv hv' using hv'.comp v hv
    filter_upwards [h3, h5.eventually_nhds, h6.eventually_nhds, hgΦ, hgt, hgf, hc]
      with v hv h7 h8 h9 h10 h11 h12
    refine ⟨hv.1, fun hcv => ⟨?_, fun ξ hξ => ?_⟩⟩
    · rw [h7.self_of_nhds, hcv, ← h8.self_of_nhds]
    let D (b : ℂ × EuclideanSpace ℝ (Fin m)) : ℂ × EuclideanSpace ℝ (Fin m) →L[ℝ] F :=
      mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin m))) J Φ.symm b
    have h13 {a : V → ℂ} (ha : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, ℂ) ∞ a v) (hav : a v = f (g v)) :
        mfderiv 𝓘(ℝ, V) J (fun v => Φ.symm (a v, t (g v))) v ξ =
          D (f (g v), t (g v)) (fderiv ℝ a v ξ, fderiv ℝ (t ∘ g) v ξ) := by
      have h14 : (a v, t (g v)) = (f (g v), t (g v)) := Prod.ext hav rfl
      have h15 := Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds
        (h14.trans (hΦe h9) ▸ Φ.map_source h9 : (a v, t (g v)) ∈ Φ.target))
      have h16 := ha.mdifferentiableAt (by simp)
      have h17 := h10.mdifferentiableAt (by simp)
      refine (congrArg (fun L : V →L[ℝ] F => L ξ) (mfderiv_comp v
        (h15.mdifferentiableAt (by simp)) (h16.prodMk h17))).trans ?_
      rw [mfderiv_prodMk h16 h17, mfderiv_eq_fderiv, mfderiv_eq_fderiv]
      exact congrArg (fun b => D b (fderiv ℝ a v ξ, fderiv ℝ (t ∘ g) v ξ)) h14
    have h14 : fderiv ℝ (fun v => c v ^ 2) v ξ = fderiv ℝ (f ∘ g) v ξ := by
      rw [((h12.differentiableAt (by simp)).hasFDerivAt.pow 2).fderiv, ← hξ]
      simp
    have h15 := (h13 (h12.pow 2).contMDiffAt hcv).trans ((congrArg (fun b => D (f (g v), t (g v))
      (b, fderiv ℝ (t ∘ g) v ξ)) h14).trans (h13 h11 rfl).symm)
    exact (congrArg (fun L : V →L[ℝ] F => L ξ) (Filter.EventuallyEq.mfderiv_eq h7)).trans (h15.trans
      (congrArg (fun L : V →L[ℝ] F => L ξ) (Filter.EventuallyEq.mfderiv_eq h8)).symm)
  · obtain ⟨Φ, hy, hΦ⟩ := h.isLocalDiffeomorphAt_proj hE hd h0
    refine ⟨fun v => Φ.symm (g v), fun u hu hcu hg hc => ?_⟩
    obtain ⟨h1, h2⟩ := lift_spec Φ hy (hu.trans (hΦ hy)) hg
    refine ⟨h1, ?_⟩
    have h3 : ∀ᶠ v in 𝓝 u, p (Φ.symm (g v)) = g v :=
      h2.mono fun v hv => (hΦ hv.2.1).trans hv.2.2
    filter_upwards [h2, h3.eventually_nhds] with v hv hv'
    exact ⟨hv.1, fun _ => ⟨hv'.self_of_nhds, fun ξ _ => congrArg (fun L : V →L[ℝ] F => L ξ)
      (Filter.EventuallyEq.mfderiv_eq hv')⟩⟩

end FurtherProofs.Orbifold
