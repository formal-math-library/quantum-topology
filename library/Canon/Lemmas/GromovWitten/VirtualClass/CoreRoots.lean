/-
Roots of polar functions on the curve of a vertex.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.GluedConnected
import Canon.Lemmas.GromovWitten.VirtualClass.PolarJoin
import Canon.Lemmas.StableMappingClass.Moduli.Maps.OpenEmbedding

/-!
# Roots on the curve of a vertex

A polar function with a pole at a mark has this pole on the curve itself, and not on a sphere joined
to it.  The whole disc of the root at this pole lies there too.

## Main results

* `GromovWitten.IsPolarJoin.exists_root_core`: the root comes from a map to the curve.
-/

open Function Set OnePoint Manifold StableMappingClass.Moduli Canon.Models.RiemannSphereOnePoint
open scoped Manifold ContDiff

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

namespace GromovWitten

variable {g n : ℕ} {μ : Fin n → ℕ} {C : StableNodalCurve g n} {x : ∀ i, ℂ × (Fin (μ i - 1) → ℂ)}
  {f : C.carrier → ℂ} {P : PolarMap μ} {t : Fin n → ℂ} {i : C.carrier → P.curve.carrier}
  {j : Fin n → OnePoint ℂ → P.curve.carrier}

/-- **The root at a pole of the curve** comes from a holomorphic embedding of the disc into it. -/
theorem IsPolarJoin.exists_root_core (h : IsPolarJoin C x f P t i j) {R : ℝ}
    {D : Fin n → ℂ → P.curve.carrier} (hD : P.IsRoots R D) {k : Fin n} (hk : (x k).1 ≠ 0) :
    ∃ v : ℂ → C.carrier, v 0 = C.mark k ∧ MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) v (rootDisc (μ k) R) ∧
      InjOn v (rootDisc (μ k) R) ∧ ∀ u ∈ rootDisc (μ k) R, i (v u) = D k u := by
  have := C.compactSpace
  have : Nonempty C.carrier := ⟨C.mark k⟩
  have hDd : ∀ u ∈ rootDisc (μ k) R, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (D k) u := fun u hu =>
    (hD.isLocalDiffeomorphAt k u hu).contMDiffAt.mdifferentiableAt (by simp)
  have hc : IsClopen (range i) :=
    ⟨(isCompact_range h.curve.1.continuous).isClosed, h.curve.2.isOpen_range⟩
  have hmem : ∀ u ∈ rootDisc (μ k) R, D k u ∈ range i := fun u hu => by
    have h0 : (0 : ℂ) ∈ rootDisc (μ k) R := by
      refine lt_of_le_of_lt (pow_le_pow_left₀ (norm_nonneg _) ?_ _) hu
      simp
    refine ((convex_rootDisc (μ k) R).isPreconnected.image (D k) fun u hu =>
      (hDd u hu).continuousAt.continuousWithinAt).subset_isClopen hc
        ⟨_, mem_image_of_mem _ h0, ?_⟩ (mem_image_of_mem _ hu)
    rw [hD.apply_zero, h.mark_curve k hk]
    exact mem_range_self _
  have hv : ∀ u ∈ rootDisc (μ k) R, i (invFun i (D k u)) = D k u := fun u hu =>
    invFun_eq (hmem u hu)
  refine ⟨fun u => invFun i (D k u), ?_, fun u hu => ?_, fun u hu u' hu' he => ?_, hv⟩
  · change invFun i (D k 0) = _
    rw [hD.apply_zero, h.mark_curve k hk, leftInverse_invFun h.curve.2.injective]
  · exact (((mdifferentiableOn_invFun h.curve.1 h.curve.2).mdifferentiableAt
      (h.curve.2.isOpen_range.mem_nhds (hmem u hu))).comp u (hDd u hu)).mdifferentiableWithinAt
  · exact hD.injOn k hu hu' ((hv u hu).symm.trans ((congrArg i he).trans (hv u' hu')))

end GromovWitten
