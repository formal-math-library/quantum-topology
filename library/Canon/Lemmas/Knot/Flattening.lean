/-
First-order obstructions to flattening a subset of space by a smooth chart.
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Obstructions to flattening by a chart

A chart of the smooth structure of `ℝ³` has an injective derivative.  Hence it cannot carry a
piece of a plane onto a piece of a closed half-plane with an interior point of the piece going to
the edge: a plane of tangent vectors would be squeezed into a line.
This file contains lemmas only; they use nothing but Mathlib, and serve to show that given sets
are not smooth surfaces, or are not surfaces with a given boundary, near given points.

* `Knot.false_of_lines_into_edge`, `Knot.false_of_coordPlane_into_edge`: the general obstruction;
* `Knot.false_of_chart_coordPlane_halfPlane`, `Knot.false_of_chart_plane_halfPlane`: no chart
  carries a plane to a half-plane around a point that goes to the edge.
-/

open scoped Topology Manifold ContDiff

namespace Knot

/-- If a real function on a normed space is differentiable at `q` and, along the line through `q`
in the direction `w`, its values near `q` are at least its value at `q`, then its derivative at
`q` vanishes on `w`. -/
theorem fderiv_apply_eq_zero_of_eventually_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : E → ℝ} {g' : E →L[ℝ] ℝ} {q w : E} (hg : HasFDerivAt g g' q)
    (hmin : ∀ᶠ t : ℝ in 𝓝 0, g q ≤ g (q + t • w)) : g' w = 0 := by
  have hline : HasDerivAt (fun t : ℝ => q + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add q
  have hg0 : HasFDerivAt g g' (q + (0 : ℝ) • w) := by simpa using hg
  have hcomp : HasDerivAt (fun t : ℝ => g (q + t • w)) (g' w) 0 :=
    hg0.comp_hasDerivAt (0 : ℝ) hline
  have hloc : IsLocalMin (fun t : ℝ => g (q + t • w)) 0 := by
    filter_upwards [hmin] with t ht
    simpa using ht
  exact hloc.hasDerivAt_eq_zero hcomp

/-- If `g ∘ f` is the identity near `a` and both maps are differentiable, at `a` and at `f a`,
then the derivative of `f` at `a` is injective. -/
theorem injective_of_hasFDerivAt_of_eventually_leftInverse {E E' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] {f : E → E'} {g : E' → E}
    {f' : E →L[ℝ] E'} {g' : E' →L[ℝ] E} {a : E} (hf : HasFDerivAt f f' a)
    (hg : HasFDerivAt g g' (f a)) (h : ∀ᶠ x in 𝓝 a, g (f x) = x) : Function.Injective f' := by
  have h1 : HasFDerivAt (g ∘ f) (g'.comp f') a := hg.comp a hf
  have h2 : HasFDerivAt (g ∘ f) (ContinuousLinearMap.id ℝ E) a :=
    (hasFDerivAt_id a).congr_of_eventuallyEq h
  have h3 : g'.comp f' = ContinuousLinearMap.id ℝ E := h1.unique h2
  intro v w hvw
  have := congrArg g' hvw
  have hv : g' (f' v) = v := by simpa using congrArg (fun L : E →L[ℝ] E => L v) h3
  have hw : g' (f' w) = w := by simpa using congrArg (fun L : E →L[ℝ] E => L w) h3
  rw [← hv, ← hw, this]

/-- **No flattening of two directions onto an edge.**  Let `ψ` be a map of normed spaces,
differentiable at `q` with injective derivative, and let `f`, `h` be real functions on the target,
differentiable at `ψ q`, whose derivatives there have at most a line as common kernel.  Then it is
impossible that, along two lines through `q` with independent directions `w₁`, `w₂`, the function
`f ∘ ψ` is constant near `q` and `h ∘ ψ` is at least its value at `q`: the derivative of `ψ` would
carry the plane of `w₁` and `w₂` into a line. -/
theorem false_of_lines_into_edge {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {ψ : E → E'} {D : E →L[ℝ] E'} {q : E}
    (hψ : HasFDerivAt ψ D q) (hD : Function.Injective D)
    {f h : E' → ℝ} {f' h' : E' →L[ℝ] ℝ} (hf : HasFDerivAt f f' (ψ q))
    (hh : HasFDerivAt h h' (ψ q)) {u : E'} (hker : ∀ v, f' v = 0 → h' v = 0 → ∃ c : ℝ, v = c • u)
    {w₁ w₂ : E} (hw : ∀ a b : ℝ, a • w₁ + b • w₂ = 0 → a = 0 ∧ b = 0)
    (H₁ : ∀ᶠ t : ℝ in 𝓝 0, f (ψ (q + t • w₁)) = f (ψ q) ∧ h (ψ q) ≤ h (ψ (q + t • w₁)))
    (H₂ : ∀ᶠ t : ℝ in 𝓝 0, f (ψ (q + t • w₂)) = f (ψ q) ∧ h (ψ q) ≤ h (ψ (q + t • w₂))) :
    False := by
  have key : ∀ w : E,
      (∀ᶠ t : ℝ in 𝓝 0, f (ψ (q + t • w)) = f (ψ q) ∧ h (ψ q) ≤ h (ψ (q + t • w))) →
      ∃ c : ℝ, D w = c • u := by
    intro w hev
    apply hker
    · exact fderiv_apply_eq_zero_of_eventually_le (g := f ∘ ψ) (g' := f'.comp D) (w := w)
        (hf.comp q hψ) (hev.mono fun t ht => ht.1.ge)
    · exact fderiv_apply_eq_zero_of_eventually_le (g := h ∘ ψ) (g' := h'.comp D) (w := w)
        (hh.comp q hψ) (hev.mono fun t ht => ht.2)
  obtain ⟨a, ha⟩ := key w₁ H₁
  obtain ⟨b, hb⟩ := key w₂ H₂
  have hzero : D (b • w₁ + (-a) • w₂) = D 0 := by
    rw [map_add, map_smul, map_smul, ha, hb, map_zero, smul_smul, smul_smul, ← add_smul]
    have : b * a + -a * b = 0 := by ring
    rw [this, zero_smul]
  obtain ⟨hb0, ha0⟩ := hw b (-a) (hD hzero)
  have h1 : D w₁ = D 0 := by rw [ha, neg_eq_zero.1 ha0, zero_smul, map_zero]
  have h2 := hw 1 0 (by rw [hD h1, smul_zero, zero_smul, add_zero])
  exact one_ne_zero h2.1

/-- **No flattening of a coordinate plane onto an edge.**  Let `ψ` be a map from `ℝ³` to a normed
space, differentiable at `q` with injective derivative, and let `f`, `h` be real functions on the
target, differentiable at `ψ q`, whose derivatives there have at most a line as common kernel.
Then it is impossible that, on the coordinate plane `yᵢ = qᵢ` near `q`, the function `f ∘ ψ` is
constant and `h ∘ ψ` is at least its value at `q`. -/
theorem false_of_coordPlane_into_edge {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {ψ : EuclideanSpace ℝ (Fin 3) → E'} {D : EuclideanSpace ℝ (Fin 3) →L[ℝ] E'}
    {q : EuclideanSpace ℝ (Fin 3)} (hψ : HasFDerivAt ψ D q) (hD : Function.Injective D)
    {f h : E' → ℝ} {f' h' : E' →L[ℝ] ℝ} (hf : HasFDerivAt f f' (ψ q))
    (hh : HasFDerivAt h h' (ψ q)) {u : E'} (hker : ∀ v, f' v = 0 → h' v = 0 → ∃ c : ℝ, v = c • u)
    (i : Fin 3)
    (H : ∀ᶠ y in 𝓝 q, y i = q i → f (ψ y) = f (ψ q) ∧ h (ψ q) ≤ h (ψ y)) : False := by
  have key : ∀ w : EuclideanSpace ℝ (Fin 3), w i = 0 →
      ∀ᶠ t : ℝ in 𝓝 0, f (ψ (q + t • w)) = f (ψ q) ∧ h (ψ q) ≤ h (ψ (q + t • w)) := by
    intro w hw
    have hcont : Filter.Tendsto (fun t : ℝ => q + t • w) (𝓝 0) (𝓝 q) := by
      have : Continuous fun t : ℝ => q + t • w := by fun_prop
      simpa using this.tendsto 0
    filter_upwards [hcont.eventually H] with t ht
    exact ht (by simp [hw])
  obtain ⟨j, k, hji, hki, hjk⟩ : ∃ j k : Fin 3, j ≠ i ∧ k ≠ i ∧ j ≠ k := by
    fin_cases i
    · exact ⟨1, 2, by decide, by decide, by decide⟩
    · exact ⟨0, 2, by decide, by decide, by decide⟩
    · exact ⟨0, 1, by decide, by decide, by decide⟩
  refine false_of_lines_into_edge hψ hD hf hh hker
    (w₁ := EuclideanSpace.single j 1) (w₂ := EuclideanSpace.single k 1) ?_
    (key _ (by simp [hji.symm])) (key _ (by simp [hki.symm]))
  intro a b hab
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v j) hab
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v k) hab
  simp [hjk, hjk.symm] at h1 h2
  exact ⟨h1, h2⟩

/-- **No half-plane chart at an interior point.**  A partial homeomorphism of `ℝ³` that is
differentiable at `q`, with inverse differentiable at the image of `q`, cannot carry the
coordinate plane `yᵢ = qᵢ` near `q` into the closed half-plane `y₀ = 0`, `y₁ ≥ 0` with `q` going
to the edge `y₁ = 0`. -/
theorem false_of_chart_coordPlane_halfPlane (τ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3))
    (EuclideanSpace ℝ (Fin 3))) {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ τ.source)
    (hτ : DifferentiableAt ℝ τ q) (hτ' : DifferentiableAt ℝ τ.symm (τ q)) (hedge : τ q 1 = 0)
    (i : Fin 3) (H : ∀ᶠ y in 𝓝 q, y i = q i → τ y 0 = 0 ∧ 0 ≤ τ y 1) : False := by
  have hD := injective_of_hasFDerivAt_of_eventually_leftInverse hτ.hasFDerivAt hτ'.hasFDerivAt
    (τ.eventually_left_inverse hq)
  have hq0 : τ q 0 = 0 := (H.self_of_nhds rfl).1
  refine false_of_coordPlane_into_edge (ψ := τ) hτ.hasFDerivAt hD
    (f := fun y => y 0) (h := fun y => y 1)
    (f' := EuclideanSpace.proj 0) (h' := EuclideanSpace.proj 1)
    (u := EuclideanSpace.single 2 1) ?_ ?_ ?_ i ?_
  · exact ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
  · exact ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ)
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
  · intro v hv0 hv1
    refine ⟨v 2, ?_⟩
    ext i
    fin_cases i
    · simpa using hv0
    · simpa using hv1
    · simp
  · filter_upwards [H] with y hy hy0
    rw [hq0, hedge]
    exact hy hy0

/-- The case of the plane `y₀ = q₀` of `Knot.false_of_chart_coordPlane_halfPlane`. -/
theorem false_of_chart_plane_halfPlane (τ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3))
    (EuclideanSpace ℝ (Fin 3))) {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ τ.source)
    (hτ : DifferentiableAt ℝ τ q) (hτ' : DifferentiableAt ℝ τ.symm (τ q)) (hedge : τ q 1 = 0)
    (H : ∀ᶠ y in 𝓝 q, y 0 = q 0 → τ y 0 = 0 ∧ 0 ≤ τ y 1) : False :=
  false_of_chart_coordPlane_halfPlane τ hq hτ hτ' hedge 0 H

/-- A chart of the smooth structure of `ℝ³` is differentiable at each point of its domain, and
its inverse is differentiable at the image of that point. -/
theorem differentiableAt_of_mem_maximalAtlas
    {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)))
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ φ.source) :
    DifferentiableAt ℝ φ p ∧ DifferentiableAt ℝ φ.symm (φ p) := by
  obtain ⟨h1, h2⟩ := (IsManifold.mem_maximalAtlas_iff_contMDiffOn φ).1 hφ
  rw [contMDiffOn_iff_contDiffOn] at h1 h2
  exact ⟨(h1.differentiableOn (by simp)).differentiableAt (φ.open_source.mem_nhds hp),
    (h2.differentiableOn (by simp)).differentiableAt (φ.open_target.mem_nhds (φ.map_source hp))⟩

/-- The derivative of `x ↦ 1 - x₀² - x₁²` on `ℝ³`. -/
theorem hasFDerivAt_one_sub_sq (p : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => 1 - x 0 ^ 2 - x 1 ^ 2)
      (-(2 * p 0) • (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
        - (2 * p 1) • (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) p := by
  have h0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => x 0)
      (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) p :=
    ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ)
      (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
  have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => x 1)
      (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) p :=
    ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ)
      (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
  refine (((hasFDerivAt_const (1 : ℝ) p).sub (h0.pow 2)).sub (h1.pow 2)).congr_fderiv ?_
  ext v
  simp

end Knot
