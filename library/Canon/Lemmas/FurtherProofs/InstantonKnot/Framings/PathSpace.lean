/-
Framings of equations on spaces of weighted paths of smooth vectors.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.FramingExistence
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.ScalePath

/-!
# Framings on spaces of paths

Let a real vector space `U₀` be identified with the paths of smooth vectors which are, for some `i`,
bounded with all the weights `(lo i j, hi i j)`.  On it the operator `d/dt - T + K(t)` of a solvable
operator `T` and a term of order zero has kernel and cokernel of finite dimension, so a framing, if
this holds for weighted weak solutions and these gain the weights of their right hand sides.

## Main definitions

* `FurtherProofs.InstantonKnot.IsPathSpace hT Φ lo hi`: the space as a space of paths.
* `FurtherProofs.InstantonKnot.IsPathOperator T K Φ D`: the operator on the space.

## Main results

* `FurtherProofs.InstantonKnot.IsPathSpace.exists_finite_kernel_cokernel`: finite dimensions.
* `FurtherProofs.InstantonKnot.IsPathSpace.exists_isFraming`: framings.
-/

open Set Module Filter Topology UniformSpace
open FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border)
open SpectralFlow (SolvableOperator)
open scoped ContDiff RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}
  {X : Type*} [AddCommGroup X] [Module ℝ X] {U₀ : Submodule ℝ X} {ι κ : Type*}

/-- The space `U₀` is by `Φ` the space of the paths of vectors which are, for some `i`, bounded in
every order with all the weights `(lo i j, hi i j)`. -/
structure IsPathSpace (hT : SolvableOperator T) (Φ : U₀ →ₗ[ℝ] ℝ → S) (lo hi : ι → κ → ℝ) :
    Prop where
  injective : Function.Injective Φ
  mem_range_iff (p : ℝ → S) :
    p ∈ LinearMap.range Φ ↔ ∃ i, ∀ j, p ∈ weightedPaths hT (lo i j) (hi i j)

/-- The map `D` is on `U₀` the operator `d/dt - T + K(t)`. -/
def IsPathOperator (T : End ℝ S) (K : ℝ → End ℝ S) (Φ : U₀ →ₗ[ℝ] ℝ → S) (D : X → X) : Prop :=
  ∀ u w : U₀, SolvesPath T K (Φ w) (Φ u) → D u = w

namespace IsPathSpace

variable {hT : SolvableOperator T} {Φ : U₀ →ₗ[ℝ] ℝ → S} {lo hi : ι → κ → ℝ}
  (h : IsPathSpace hT Φ lo hi) (hc : HasSmoothCore hT) {K : ℝ → End ℝ S}
  {B : ℝ →ᵇ (Completion S →L[ℝ] Completion S)} (hK : IsOrderZero hT K B) {D : X → X}
  (hD : IsPathOperator T K Φ D)

include h hc hK

/-- The operator keeps the space. -/
theorem exists_solvesPath [Nonempty κ] (u : U₀) : ∃ w : U₀, SolvesPath T K (Φ w) (Φ u) := by
  obtain ⟨i, hi'⟩ := (h.mem_range_iff _).1 ⟨u, rfl⟩
  choose f hf hs using fun j => hK.exists_solvesPath hc (hi' j)
  obtain ⟨w, hw⟩ := (h.mem_range_iff (f (Classical.arbitrary κ))).2
    ⟨i, fun j => (hs _).unique (hs j) ▸ hf j⟩
  exact ⟨w, hw ▸ hs _⟩

include hD

/-- The value of the operator solves the equation. -/
theorem solvesPath_iff [Nonempty κ] {u w : U₀} : SolvesPath T K (Φ w) (Φ u) ↔ D u = w := by
  refine ⟨hD u w, fun e => ?_⟩
  obtain ⟨w', hw'⟩ := h.exists_solvesPath hc hK u
  rwa [show w = w' from Subtype.ext (e.symm.trans (hD u w' hw'))]

/-- The operator is linear on the space. -/
theorem isLinearMap [Nonempty κ] : IsLinearMap ℝ fun u : U₀ => D u where
  map_add u v := by
    obtain ⟨w, hw⟩ := h.exists_solvesPath hc hK u
    obtain ⟨w', hw'⟩ := h.exists_solvesPath hc hK v
    rw [hD u w hw, hD v w' hw']
    exact hD (u + v) (w + w') (by simpa only [map_add] using hw.add hw')
  map_smul c u := by
    obtain ⟨w, hw⟩ := h.exists_solvesPath hc hK u
    rw [hD u w hw]
    exact hD (c • u) (c • w) (by simpa only [map_smul] using hw.smul c)

/-- **Weak solutions with the weights of the space** are paths of the space. -/
theorem exists_apply_eq [Nonempty κ] {i i' : ι} {f : U₀} {x : ℝ → Completion S}
    (hf : ∀ j, Φ f ∈ weightedPaths hT (lo i j) (hi i j))
    (hx : ∀ j, x ∈ weightedBounded (weightExponent (lo i' j) (hi i' j)) ∧
      ∃ k, lo i k ≤ lo i' j ∧ hi i' j ≤ hi i k)
    (hw : IsWeak toCompletion (-(toCompletion ∘ₗ T)) B (fun t => (Φ f t : Completion S)) x) :
    ∃ u : U₀, D u = f ∧ ∀ t, (Φ u t : Completion S) = x t := by
  have hsol : ∀ j, ∃ p ∈ weightedPaths hT (lo i' j) (hi i' j), SolvesPath T K (Φ f) p ∧
      ∀ t, (p t : Completion S) = x t := fun j => by
    obtain ⟨hxj, k, hk1, hk2⟩ := hx j
    exact hK.exists_mem_weightedPaths hc (weightedPaths_mono hk1 hk2 (hf k)) hxj hw
  choose p hp hps hpx using hsol
  obtain ⟨u, hu⟩ := (h.mem_range_iff (p (Classical.arbitrary κ))).2 ⟨i', fun j => by
    rw [show p (Classical.arbitrary κ) = p j from funext fun t =>
      Completion.coe_injective S ((hpx _ t).trans (hpx j t).symm)]
    exact hp j⟩
  exact ⟨u, hD u f (hu ▸ hps _), fun t => hu ▸ hpx _ t⟩

/-- **Finite kernel and cokernel.**  Let `P` be a space of weak paths which holds the weighted ones,
on which the kernel has finite dimension and the range finite codimension and whose solutions gain
the weights of their right hand sides.  Then the operator keeps `U₀` and has finite dimensional
kernel and cokernel on it. -/
theorem exists_finite_kernel_cokernel [Nonempty κ] {P : Submodule ℝ (ℝ → Completion S)}
    (hPU : ∀ i x, (∀ j, x ∈ weightedBounded (weightExponent (lo i j) (hi i j))) → x ∈ P)
    (hker : ∃ W : Submodule ℝ (ℝ → Completion S), FiniteDimensional ℝ W ∧
      ∀ x ∈ P, IsWeak toCompletion (-(toCompletion ∘ₗ T)) B 0 x → x ∈ W)
    (hcok : ∀ T₀ : Submodule ℝ (ℝ → Completion S), T₀ ≤ P →
      ∃ (n : ℕ) (z : Fin n → ℝ → Completion S), (∀ j, z j ∈ T₀) ∧ ∀ f ∈ T₀, ∃ c : Fin n → ℝ,
        ∃ x ∈ P, IsWeak toCompletion (-(toCompletion ∘ₗ T)) B (f - ∑ j, c j • z j) x)
    (hdecay : ∀ i f x, (∀ j, f ∈ weightedBounded (weightExponent (lo i j) (hi i j))) →
      x ∈ P → IsWeak toCompletion (-(toCompletion ∘ₗ T)) B f x →
      ∃ i', ∀ j, x ∈ weightedBounded (weightExponent (lo i' j) (hi i' j)) ∧
        ∃ k, lo i k ≤ lo i' j ∧ hi i' j ≤ hi i k) :
    (∀ u ∈ U₀, D u ∈ U₀) ∧
      (∃ N : Submodule ℝ X, FiniteDimensional ℝ N ∧ ∀ u ∈ U₀, D u = 0 → u ∈ N) ∧
      ∃ V : Submodule ℝ X, FiniteDimensional ℝ V ∧ V ≤ U₀ ∧
        ∀ f ∈ U₀, ∃ u ∈ U₀, f - D u ∈ V := by
  let Ψ : U₀ →ₗ[ℝ] ℝ → Completion S := (toCompletion : S →ₗ[ℝ] _).compLeft ℝ ∘ₗ Φ
  have hΨ : ∀ u, Ψ u = fun t => (Φ u t : Completion S) := fun u => rfl
  have hinj : Function.Injective Ψ := fun u v e => h.injective (funext fun t =>
    Completion.coe_injective S (congrFun e t))
  have hweights : ∀ u : U₀, ∃ i, ∀ j, Φ u ∈ weightedPaths hT (lo i j) (hi i j) := fun u =>
    (h.mem_range_iff _).1 ⟨u, rfl⟩
  have hP : ∀ u : U₀, Ψ u ∈ P := fun u => by
    obtain ⟨i, hi'⟩ := hweights u
    exact hPU i _ fun j => coe_mem_weightedBounded (hi' j)
  refine ⟨fun u hu => ?_, ?_, ?_⟩
  · obtain ⟨w, hw⟩ := h.exists_solvesPath hc hK ⟨u, hu⟩
    exact hD ⟨u, hu⟩ w hw ▸ w.2
  · obtain ⟨W, hW, hmem⟩ := hker
    have : FiniteDimensional ℝ (W.comap Ψ) :=
      FiniteDimensional.of_injective ((Ψ ∘ₗ (W.comap Ψ).subtype).codRestrict W fun u => u.2)
        fun u v e => Subtype.ext (hinj (congrArg Subtype.val e))
    refine ⟨(W.comap Ψ).map U₀.subtype, inferInstance, fun u hu h0 => ⟨⟨u, hu⟩, ?_, rfl⟩⟩
    refine hmem _ (hP ⟨u, hu⟩) ?_
    have e := hK.isWeak ((h.solvesPath_iff hc hK hD (u := ⟨u, hu⟩) (w := 0)).2 h0)
    simpa [hΨ, Pi.zero_def, Completion.coe_zero] using e
  · obtain ⟨n, z, hz, hsolve⟩ := hcok (LinearMap.range Ψ) (by rintro _ ⟨u, rfl⟩; exact hP u)
    choose w hw using hz
    refine ⟨Submodule.span ℝ (range fun k => (w k : X)),
      FiniteDimensional.span_of_finite ℝ (finite_range _),
      Submodule.span_le.2 (by rintro _ ⟨k, rfl⟩; exact (w k).2), fun f hf => ?_⟩
    obtain ⟨c, x, hxP, hxw⟩ := hsolve (Ψ ⟨f, hf⟩) (LinearMap.mem_range_self Ψ ⟨f, hf⟩)
    set g : U₀ := ⟨f, hf⟩ - ∑ k, c k • w k with hg
    rw [show Ψ ⟨f, hf⟩ - ∑ k, c k • z k = Ψ g by simp [g, map_sum, hw]] at hxw
    obtain ⟨i, hi'⟩ := hweights g
    obtain ⟨i', hi''⟩ := hdecay i _ x (fun j => coe_mem_weightedBounded (hi' j)) hxP hxw
    obtain ⟨u, hu, -⟩ := h.exists_apply_eq hc hK hD hi' hi'' hxw
    refine ⟨u, u.2, ?_⟩
    rw [hu, hg, Submodule.coe_sub, sub_sub_cancel, Submodule.coe_sum]
    exact Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/-- **Framings.**  The operator has a framing on the space, if one of the weights of each path is at
least as strong as `(a, b)`, the weighted kernel for `(a, b)` has finite dimension and the range
finite codimension, and a solution bounded with `(a, b)` gains the weights of its right hand
side. -/
theorem exists_isFraming [Nonempty κ] {a b : ℝ} (hne : ∀ i, ∃ j, lo i j ≤ a ∧ b ≤ hi i j)
    (hker : FiniteDimensional ℝ
      (weightedKernel toCompletion (-(toCompletion ∘ₗ T)) B (weightExponent a b)))
    (hcok : ∀ T₀ : Submodule ℝ (ℝ → Completion S), T₀ ≤ weightedBounded (weightExponent a b) →
      ∃ (n : ℕ) (z : Fin n → ℝ → Completion S), (∀ j, z j ∈ T₀) ∧
        ∀ f ∈ T₀, ∃! c : Fin n → ℝ, f - ∑ j, c j • z j ∈
          weightedRange toCompletion (-(toCompletion ∘ₗ T)) B (weightExponent a b))
    (hdecay : ∀ i f x, (∀ j, f ∈ weightedBounded (weightExponent (lo i j) (hi i j))) →
      x ∈ weightedBounded (weightExponent a b) →
      IsWeak toCompletion (-(toCompletion ∘ₗ T)) B f x →
      ∃ i', ∀ j, x ∈ weightedBounded (weightExponent (lo i' j) (hi i' j)) ∧
        ∃ k, lo i k ≤ lo i' j ∧ hi i' j ≤ hi i k)
    {Q₀ : Set (X → ℝ)} (hQ : ∀ q ∈ Q₀, IsLinearMap ℝ fun u : U₀ => q u)
    (hsep : ∀ u ∈ U₀, (∀ q ∈ Q₀, q u = 0) → u = 0) :
    ∃ β : Border X X, β.IsFraming D U₀ U₀ Q₀ := by
  obtain ⟨hmaps, hk, hco⟩ := h.exists_finite_kernel_cokernel hc hK hD
    (P := weightedBounded (weightExponent a b))
    (fun i x hx => let ⟨j, h1, h2⟩ := hne i; weightedBounded_weightExponent_mono h1 h2 (hx j))
    ⟨weightedKernel toCompletion (-(toCompletion ∘ₗ T)) B (weightExponent a b), hker,
      fun x hx e => ⟨hx, e⟩⟩
    (fun T₀ hT₀ => exists_complement_solutions (hcok T₀ hT₀)) hdecay
  exact FarTopology.InstantonClosed.Cylinder.exists_isFraming (h.isLinearMap hc hK hD) hmaps hk hco
    hQ hsep

end IsPathSpace

end FurtherProofs.InstantonKnot
