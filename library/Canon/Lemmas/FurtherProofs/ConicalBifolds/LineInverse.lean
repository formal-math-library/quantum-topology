/-
Inverses of maps which fix the points of a subspace.
-/
import Canon.Lemmas.FurtherProofs.ConicalBifolds.RadialCoordinates

/-!
# Maps which fix the points of a subspace

Smooth maps which fix the points of a subspace are local diffeomorphisms there as soon as they are
so in the normal directions, and then they have an inverse near each compact part of it.

## Main results

* `FoamBifolds.isLocalDiffeomorphAt_of_apply_zero`
* `FoamBifolds.exists_inverse_near`
-/

open scoped ContDiff Topology Manifold
open Set Filter InstantonWeb

noncomputable section

namespace FoamBifolds

/-- A smooth map which is a translation on `P` and whose derivative is injective on `Y` modulo `P`
is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_of_apply_zero {P Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ P] [FiniteDimensional ℝ Y]
    {f : P × Y → P × Y} {p c : P} (hf : ∀ᶠ q in 𝓝 (p, 0), ContDiffAt ℝ ∞ f q)
    (h0 : ∀ᶠ r in 𝓝 p, f (r, 0) = (r + c, 0))
    (hi : ∀ v, (fderiv ℝ f (p, 0) (0, v)).2 = 0 → v = 0) :
    IsLocalDiffeomorphAt 𝓘(ℝ, P × Y) 𝓘(ℝ, P × Y) ∞ f (p, 0) := by
  have : CompleteSpace P := FiniteDimensional.complete ℝ P
  have : CompleteSpace Y := FiniteDimensional.complete ℝ Y
  have hd := (hf.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have h1 (σ : P) : fderiv ℝ f (p, 0) (σ, 0) = (σ, 0) := by
    have h2 := HasFDerivAt.comp (f := fun r => (r, (0 : Y))) p hd (hasFDerivAt_prodMk_left p 0)
    have h3 : HasFDerivAt (fun r : P => (r + c, (0 : Y))) (.inl ℝ P Y) p :=
      ((hasFDerivAt_id p).add_const c).prodMk (hasFDerivAt_const 0 p)
    exact DFunLike.congr_fun (h2.unique (h3.congr_of_eventuallyEq h0)) σ
  have h2 : Function.Injective (fderiv ℝ f (p, 0)) := (injective_iff_map_eq_zero _).2 fun v hv => by
    have h3 : (v.1, 0) + fderiv ℝ f (p, 0) (0, v.2) = 0 := by
      rw [← hv, ← h1 v.1, ← map_add]
      simp
    have h4 : v.2 = 0 := hi _ (by simpa using congrArg Prod.snd h3)
    rw [h4, Prod.mk_zero_zero, map_zero, add_zero] at h3
    exact Prod.ext (congrArg Prod.fst h3 :) h4
  exact Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective hf hd
    ⟨h2, LinearMap.injective_iff_surjective.1 h2⟩

/-- Local diffeomorphisms which fix the points of a compact set have an inverse near it. -/
theorem exists_inverse_near {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : W → W}
    {C : Set W} (hC : IsCompact C)
    (hf : ∀ z ∈ C, f z = z ∧ IsLocalDiffeomorphAt 𝓘(ℝ, W) 𝓘(ℝ, W) ∞ f z) :
    ∃ g : W → W, ∀ z ∈ C, ∀ᶠ x in 𝓝 z, ContDiffAt ℝ ∞ g x ∧ f (g x) = x ∧ g (f x) = x := by
  obtain ⟨U, hU, hCU, hi⟩ := InjOn.exists_isOpen_superset (f := f) (s := C)
    (fun x hx y hy h => by rwa [(hf x hx).1, (hf y hy).1] at h) hC
    (fun x hx => (hf x hx).2.contMDiffAt.continuousAt) fun x hx => by
      obtain ⟨k, hk, -⟩ := exists_inverse_of_isLocalDiffeomorphAt (hf x hx).2
      exact ⟨_, hk, fun y hy z hz h => by rw [← hy.2.2.1, ← hz.2.2.1, h]⟩
  refine ⟨Function.invFunOn f U, fun z hz => ?_⟩
  obtain ⟨k, hk, hk'⟩ := exists_inverse_of_isLocalDiffeomorphAt (hf z hz).2
  rw [(hf z hz).1] at hk'
  have h1 : Tendsto k (𝓝 z) (𝓝 z) := by
    have h2 := hk.self_of_nhds
    rw [(hf z hz).1] at h2
    simpa only [ContinuousAt, h2.2.2.1] using h2.2.1.continuousAt
  have h2 : ∀ᶠ x in 𝓝 z, Function.invFunOn f U x = k x := by
    filter_upwards [hk', h1.eventually (hU.mem_nhds (hCU hz))] with x h3 h4
    have h5 := hi.leftInvOn_invFunOn h4
    rwa [h3] at h5
  filter_upwards [h2.eventually_nhds, hk', h1.eventually hk, hU.mem_nhds (hCU hz)]
    with x h3 h4 h5 h6
  have h7 := h5.2.1
  rw [h4] at h7
  exact ⟨h7.congr_of_eventuallyEq h3, by rw [h3.self_of_nhds, h4], hi.leftInvOn_invFunOn h6⟩

end FoamBifolds
