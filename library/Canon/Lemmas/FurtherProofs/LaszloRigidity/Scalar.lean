/-
First order operators without vector field on finite dimensional spaces of holomorphic sections.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Rigidity.FirstOrder
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Operators without vector field on finite dimensional spaces

A first order operator with vector field zero on the sections of a holomorphic line bundle is the
multiplication by a holomorphic function.  If it preserves a finite dimensional space of holomorphic
sections, it has an eigenvector there, so this function is constant when the manifold is connected,
compact or not.

## Main results

* `LaszloRigidity.eq_of_eventually_eq`: the identity theorem for holomorphic functions;
* `LaszloRigidity.exists_scalar_of_finiteDimensional`: the operators are scalars.
-/

open Complex Filter FurtherTheory.Faithful Function Module Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace LaszloRigidity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [PreconnectedSpace M] {J : M → E → E}
  (hJ : ∀ x, HasHolomorphicFunctionsAt I J x)

include hJ

/-- **The identity theorem.** A holomorphic function on a connected manifold that is constant near a
point is constant. -/
theorem eq_of_eventually_eq {f : M → ℂ} (hf : ∀ x, IsHolomorphicFunctionAt I J f x) {c : ℂ} {x : M}
    (h : ∀ᶠ y in 𝓝 x, f y = c) (y : M) : f y = c := by
  have hclopen : IsClopen {x | ∀ᶠ y in 𝓝 x, f y = c} := by
    refine ⟨isClosed_of_closure_subset fun x hx => ?_, isOpen_setOfPred_eventually_nhds⟩
    obtain ⟨z, hxz, hz⟩ := exists_isHolomorphicChart (hJ x) (finrank_eq_two_mul (hJ x))
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 z.open_target _ (z.map_source hxz)
    have hopen : ∀ᶠ y in 𝓝 x, y ∈ z.source ∧ z y ∈ Metric.ball (z x) r :=
      (z.open_source.eventually_mem hxz).and
        ((z.continuousAt hxz).eventually (Metric.ball_mem_nhds _ hr))
    obtain ⟨y, ⟨hys, hyb⟩, hy⟩ := mem_closure_iff_nhds.1 hx _ hopen
    have han : AnalyticOnNhd ℂ (fun w => f (z.symm w)) (Metric.ball (z x) r) := fun w hw => by
      have h1 := hz.analyticAt (z.map_target (hball hw)) (.of_forall hf)
      rwa [z.right_inv (hball hw)] at h1
    have h0 := han.eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_const (v := c))
      (convex_ball _ _).isPreconnected hyb (by
        have hs : Tendsto z.symm (𝓝 (z y)) (𝓝 y) := z.tendsto_symm hys
        exact hs.eventually hy)
    filter_upwards [hopen] with x' hx'
    have h2 := h0 hx'.2
    simp only [z.left_inv hx'.1] at h2
    exact h2
  exact (hclopen.eq_univ ⟨x, h⟩ ▸ mem_univ y : y ∈ {x | ∀ᶠ y in 𝓝 x, f y = c}).self_of_nhds

/-- **Operators without vector field are scalars** on finite dimensional spaces of holomorphic
sections that they preserve. -/
theorem exists_scalar_of_finiteDimensional [T2Space M] {P : Type*} {L : HolomorphicLine I J P}
    {D : (P → ℂ) →ₗ[ℂ] P → ℂ} (hD : L.IsFirstOrder D) (h0 : L.IsFieldOf D 0)
    {V : Submodule ℂ (P → ℂ)} [FiniteDimensional ℂ V] (hV : ∀ s ∈ V, s ∈ L.sections)
    (hV' : ∀ s ∈ V, ∀ x, L.IsHolomorphicNear s x) (hDV : ∀ s ∈ V, D s ∈ V) :
    ∃ a : ℂ, ∀ s ∈ V, D s = a • s := by
  obtain ⟨a, ha, haD⟩ := hD.exists_isHolomorphicFunctionAt_mul h0
  obtain hs | hn := subsingleton_or_nontrivial V
  · refine ⟨0, fun s hs' => ?_⟩
    have h1 : s = 0 := congrArg Subtype.val (Subsingleton.elim (⟨s, hs'⟩ : V) 0)
    rw [h1, map_zero, smul_zero]
  · obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (D.restrict hDV)
    obtain ⟨s, hs⟩ := hc.exists_hasEigenvector
    have hDs : D s.1 = c • s.1 := congrArg Subtype.val hs.apply_eq_smul
    obtain ⟨p, hp⟩ : ∃ p, s.1 p ≠ 0 := by
      by_contra! h1
      exact hs.2 (Subtype.ext (funext h1))
    obtain ⟨e, he⟩ := L.exists_frame (L.proj p)
    obtain ⟨φ, hφ, hφs, -⟩ := he.2.2 s.1 (hV _ s.2)
    have h1 : φ (L.proj p) ≠ 0 := fun h2 => hp (by
      rw [(eventually_comap.1 hφs).self_of_nhds p rfl, h2, zero_mul])
    have h2 : ∀ᶠ x in 𝓝 (L.proj p), a x = c := by
      filter_upwards [hφ.continuous.continuousAt.eventually_ne h1, eventually_comap.1
        (he.2.1.and hφs)] with x hx hx'
      obtain ⟨q, rfl⟩ := L.surjective_proj x
      obtain ⟨h3, h4⟩ := hx' q rfl
      refine mul_right_cancel₀ (h4 ▸ mul_ne_zero hx h3 : s.1 q ≠ 0) ?_
      rw [← haD _ _ (hV _ s.2) (hV' _ s.2 _) q rfl, hDs]
      rfl
    refine ⟨c, fun s hs => funext fun p => ?_⟩
    rw [haD _ _ (hV _ hs) (hV' _ hs _) p rfl, eq_of_eventually_eq hJ ha h2]
    rfl

end LaszloRigidity
