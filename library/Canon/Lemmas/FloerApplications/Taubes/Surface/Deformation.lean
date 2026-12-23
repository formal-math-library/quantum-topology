/-
The index of an operator on a punctured surface under deformations of its limits.
-/
import Canon.Lemmas.FloerApplications.Taubes.Surface.EndFunctions
import Canon.Lemmas.FloerApplications.Taubes.Surface.Persistence

/-!
# Deformations

The index of an operator of Cauchy-Riemann type on a punctured surface does not change if its limits
at the punctures are deformed through nondegenerate loops.

## Main result

* `FarFloer.Taubes.HasSurfaceIndex.deform`
-/

universe u

open EmbeddedContact EmbeddedContact.Ends Filter Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
  {X : v.Domain → ℂ} {T T' : v.Domain → ℂ →L[ℝ] ℂ} {n : ℤ}

/-- A continuous family of periodic functions converges uniformly. -/
private theorem eventually_forall_norm_sub_le {V : Type*} [NormedAddCommGroup V] {F : ℝ × ℝ → V}
    (hF : Continuous F) {S : Set ℝ} (hp : ∀ r ∈ S, Function.Periodic (fun t => F (r, t)) 1) {r : ℝ}
    (hr : r ∈ S) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ s in 𝓝[S] r, ∀ t, ‖F (s, t) - F (r, t)‖ ≤ ε := by
  have h1 : ∀ᶠ s in 𝓝 r, ∀ t ∈ Icc (0 : ℝ) 1, ‖F (s, t) - F (r, t)‖ < ε := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
    have h2 : Continuous fun q : ℝ × ℝ => ‖F (q.1, q.2) - F (r, q.2)‖ := by fun_prop
    exact h2.continuousAt.eventually_lt_const (by simpa using hε)
  filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with s hs hsS t
  obtain ⟨t', ht', h2⟩ := ((hp s hsS).sub (hp r hr)).exists_mem_Ico₀ one_pos t
  have h3 : F (s, t) - F (r, t) = F (s, t') - F (r, t') := h2
  rw [h3]
  exact (hs t' (Ico_subset_Icc_self ht')).le

/-- **Deformations** of the limits at the punctures do not change the index. -/
theorem HasSurfaceIndex.deform [CompactSpace v.Domain] [T2Space v.Domain]
    [IsManifold 𝓘(ℂ) ω v.Domain] (hX : IsSurfaceField v σ l X)
    {A : ℝ → v.Domain → ℝ → ℂ →L[ℝ] ℂ} (hT : IsSurfacePotential v σ l T (A 0))
    (hT' : IsSurfacePotential v σ l T' (A 1))
    (hc : ∀ p ∈ v.punctures, Continuous fun q : ℝ × ℝ => A q.1 p q.2)
    (hA : ∀ p ∈ v.punctures, ∀ r ∈ Icc (0 : ℝ) 1,
      IsSymmetricLoop (A r p) ∧ IsNondegeneratePotential (A r p))
    (hn : HasSurfaceIndex v σ X T n) : HasSurfaceIndex v σ X T' n := by
  refine isPreconnected_Icc.induction₂' (fun r s => ∀ T T', IsSurfacePotential v σ l T (A r) →
    IsSurfacePotential v σ l T' (A s) → HasSurfaceIndex v σ X T n → HasSurfaceIndex v σ X T' n)
    (fun r hr => ?_) (fun x y z _ hy _ h1 h2 T T' hT hT' hn => ?_) (left_mem_Icc.2 zero_le_one)
    (right_mem_Icc.2 zero_le_one) T T' hT hT' hn
  · obtain ⟨ε, hε, h⟩ := exists_forall_hasSurfaceIndex hX fun p hp => hA p hp r hr
    have h1 : ∀ᶠ s in 𝓝[Icc 0 1] r, ∀ p ∈ v.punctures, ∀ t, ‖A s p t - A r p t‖ ≤ ε :=
      (eventually_all_finset _).2 fun p hp => eventually_forall_norm_sub_le (hc p hp)
        (fun s hs => (hA p hp s hs).1.periodic) hr hε
    have h2 (p : v.Domain) (t : ℝ) : ‖A r p t - A r p t‖ ≤ ε := by simpa using hε.le
    filter_upwards [h1] with s hs
    exact ⟨fun T T' hT hT' => h T T' _ _ hT hT' (fun p hp t => ⟨h2 p t, hs p hp t⟩) n,
      fun T T' hT hT' => h T T' _ _ hT hT' (fun p hp t => ⟨hs p hp t, h2 p t⟩) n⟩
  · obtain ⟨S, hS, -⟩ := exists_isSurfacePotential σ l fun p hp => (hA p hp y hy).1
    exact h2 S T' hS hT' (h1 T S hT hS hn)

end FarFloer.Taubes
