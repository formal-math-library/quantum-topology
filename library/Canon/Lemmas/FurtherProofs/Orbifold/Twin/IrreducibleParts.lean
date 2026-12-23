/-
Irreducible connections over the parts of an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Components.Part
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.Part

/-!
# Irreducibility over the parts

Let an orbifold of dimension three be a disjoint union of parts.  A connection is irreducible over a
region if and only if it is so over the part of the region in each of them.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsIrreducibleOver.comp`,
  `FurtherProofs.Orbifold.QuaternionBundle.isIrreducibleOver_of_parts`
-/

open scoped Manifold Quaternion Topology
open Set

noncomputable section

namespace FurtherProofs.Orbifold

variable {X X' : Type*} [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X] [TopologicalSpace X']
  [OrbifoldSpace (𝓡 3) X'] {T : MetricFrame (𝓡 3) X 3} {T' : MetricFrame (𝓡 3) X' 3}
  {F : QuaternionBundle T} {G : QuaternionBundle T'} {j : OpenPartialHomeomorph X' X} {R : Set X}
  {a : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- The covariant derivatives over a part. -/
private theorem covForm_comp (h : F.toMetricBundle.IsClopenPart G.toMetricBundle j) {f : X → ℍ[ℝ]}
    {y : X'} (hf : F.IsDiffAt f (j y)) : G.covForm (a ∘ j) (f ∘ j) y = F.covForm a f (j y) :=
  PiLp.ext fun i => congrArg (· + ⁅a (j y) i, f (j y)⁆) (h.deriv_comp hf i)

namespace QuaternionBundle

/-- **Irreducible connections** restrict to irreducible ones. -/
theorem IsIrreducibleOver.comp (hi : F.IsIrreducibleOver R a)
    (h : F.toMetricBundle.IsClopenPart G.toMetricBundle j) :
    G.IsIrreducibleOver (j ⁻¹' R) (a ∘ j) := by
  intro f hf y hy
  obtain ⟨g, rfl, h0⟩ : ∃ g : X → ℍ[ℝ], g ∘ j = f ∧ ∀ x ∉ range j, g =ᶠ[𝓝 x] 0 :=
    ⟨_, Function.extend_comp h.injective f 0, fun _ => h.extend_eventuallyEq f 0⟩
  refine hi g (fun x hx => ?_) (j y) hy
  by_cases hxj : x ∈ range j
  · obtain ⟨z, rfl⟩ := hxj
    obtain ⟨h1, h2, h3⟩ := hf z hx
    have h4 := (h.isIdentification.isSmoothAt_comp_iff (h.mem_source z)).1 h1
    exact ⟨h4, h2, (covForm_comp h h4.isDiffAt).symm.trans h3⟩
  · have h1 := h0 x hxj
    have h2 : g x = 0 := h1.eq_of_nhds
    refine ⟨(MetricBundle.isSmooth_zero.isSmoothAt x).congr_of_eventuallyEq h1,
      congrArg (fun q : ℍ[ℝ] => q.re) h2, PiLp.ext fun i => ?_⟩
    simp [covForm_apply, h2, Ring.lie_def,
      F.toMetricBundle.deriv_eq_zero_of_notMem_tsupport i (notMem_tsupport_iff_eventuallyEq.2 h1)]

/-- **Connections which are irreducible over the parts** are irreducible. -/
theorem isIrreducibleOver_of_parts {κ : Type*} {N : κ → Type*} [∀ k, TopologicalSpace (N k)]
    [∀ k, OrbifoldSpace (𝓡 3) (N k)] {T' : ∀ k, MetricFrame (𝓡 3) (N k) 3}
    {F' : ∀ k, QuaternionBundle (T' k)} {j : ∀ k, OpenPartialHomeomorph (N k) X}
    (h : ∀ k, F.toMetricBundle.IsClopenPart (F' k).toMetricBundle (j k))
    (hj : ∀ x, ∃ k y, j k y = x) (hi : ∀ k, (F' k).IsIrreducibleOver (j k ⁻¹' R) (a ∘ j k)) :
    F.IsIrreducibleOver R a := by
  intro f hf x hx
  obtain ⟨k, y, rfl⟩ := hj x
  refine hi k (f ∘ j k) (fun z hz => ?_) y hx
  obtain ⟨h1, h2, h3⟩ := hf (j k z) hz
  exact ⟨((h k).isIdentification.isSmoothAt_comp_iff ((h k).mem_source z)).2 h1, h2,
    (covForm_comp (h k) h1.isDiffAt).trans h3⟩

end QuaternionBundle

end FurtherProofs.Orbifold
