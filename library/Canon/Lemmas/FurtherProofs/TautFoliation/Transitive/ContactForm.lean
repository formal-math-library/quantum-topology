/-
A contact form near a Lipschitz one-form whose kernel leads to the part with positive volume.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.Transitive.Push

/-!
# Contact forms from curves in the kernel

On a closed three-manifold let `α` be a Lipschitz one-form with `α ∧ dα` non-negative.  If from
every point a chain of curves in the kernel of `α` leads to the part where `α ∧ dα` is positive,
then the positivity spreads along the chains, and there is a contact form near `α`.

## Main definitions

* `FurtherProofs.TautFoliation.IsPushed o α x`: some form pushes the planes of `α` at `x`.

## Main results

* `FurtherProofs.TautFoliation.exists_isContactForm_of_legendrianChains`: the contact form.
-/

open Set Filter Module
open scoped Manifold ContDiff Topology
open GaugeAnalysis.ContactExistence (Space3 frame IsPositiveAt)
open Manifold (formInChartB)

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.TautFoliation

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space3 M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- Either `α` has positive contact volume at `x`, or some form pushes the planes of `α` at `x`, and
pushes them backwards at most where the contact volume is positive. -/
def IsPushed (o : Manifold.Orientation (𝓡 3) M)
    (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (x : M) : Prop :=
  HasPositiveVolumeAt o α x ∨ ∃ β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ,
    (∀ y, IsLipschitzAt β y) ∧ HasPositiveCrossAt o α β x ∧
      ∀ y, ¬ HasPositiveVolumeAt o α y → HasNonnegCrossAt o α β y

/-- The planes are pushed at the beginning of a curve in the kernel if they are so at its end. -/
theorem IsPushed.of_isLegendrianStep [CompactSpace M] [T2Space M] (hα : ∀ x, IsLipschitzAt α x)
    {x y : M} (h : IsLegendrianStep α x y) (hy : IsPushed o α y) : IsPushed o α x := by
  rcases hy with hy | ⟨β₂, hβ₂, hy, hn₂⟩
  · rcases h.eq_or_exists_isLipschitzAt o hα (hy.eventually hα) with rfl | ⟨β, hβ, hx, hn⟩
    · exact Or.inl hy
    · exact Or.inr ⟨β, hβ, hx, hn⟩
  · obtain ⟨K, ⟨hK, hKc⟩, hKp⟩ := (compact_basis_nhds y).mem_iff.1 (hy.eventually hα hβ₂)
    rcases h.eq_or_exists_isLipschitzAt o hα hK with rfl | ⟨β₁, hβ₁, hx, hn₁⟩
    · exact Or.inr ⟨β₂, hβ₂, hy, hn₂⟩
    have hKn : ∀ᶠ t : ℝ in atTop, ∀ z ∈ K, HasNonnegCrossAt o α (β₁ + t • β₂) z :=
      hKc.induction_on (p := fun S => ∀ᶠ t : ℝ in atTop, ∀ z ∈ S,
        HasNonnegCrossAt o α (β₁ + t • β₂) z) (by simp)
        (fun S T hST hT => hT.mono fun t ht z hz => ht z (hST hz))
        (fun S T hS hT => by
          filter_upwards [hS, hT] with t h1 h2 z hz using hz.elim (h1 z) (h2 z))
        fun z hz => by
          obtain ⟨V, hV, h⟩ := (hKp hz).exists_nhds_eventually hα hβ₁ hβ₂
          exact ⟨V, mem_nhdsWithin_of_mem_nhds hV, h⟩
    obtain ⟨t, ht, ht0⟩ := (hKn.and (eventually_ge_atTop 0)).exists
    by_cases hxv : HasPositiveVolumeAt o α x
    · exact Or.inl hxv
    refine Or.inr ⟨β₁ + t • β₂, fun z => (hβ₁ z).add ((hβ₂ z).const_smul t),
      hx.add_smul (hn₂ x hxv) (hβ₁ x) (hβ₂ x) ht0, fun z hz => ?_⟩
    by_cases hzK : z ∈ K
    · exact ht z hzK
    · exact (hn₁ z hzK).add_smul (hn₂ z hz) (hβ₁ z) (hβ₂ z) ht0

/-- If the planes can be pushed everywhere, then one form pushes them everywhere. -/
theorem exists_forall_hasPositiveCrossAt [CompactSpace M] (hα : ∀ x, IsLipschitzAt α x)
    (h : ∀ x, IsPushed o α x) :
    ∃ β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ, (∀ x, IsLipschitzAt β x) ∧
      ∀ x, HasPositiveVolumeAt o α x ∨ HasPositiveCrossAt o α β x := by
  obtain ⟨β, hβ, h, -⟩ := isCompact_univ.induction_on (p := fun S : Set M =>
    ∃ β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ, (∀ x, IsLipschitzAt β x) ∧
      (∀ x ∈ S, ¬ HasPositiveVolumeAt o α x → HasPositiveCrossAt o α β x) ∧
      ∀ x, ¬ HasPositiveVolumeAt o α x → HasNonnegCrossAt o α β x)
    ⟨0, isLipschitzAt_zero, fun _ h => h.elim, fun x _ =>
      hasNonnegCrossAt_of_eventually_eq_zero (Eventually.of_forall fun _ => rfl)⟩
    (fun S T hST ⟨β, hβ, h, hn⟩ => ⟨β, hβ, fun x hx => h x (hST hx), hn⟩)
    (fun S T ⟨β₁, hβ₁, h₁, hn₁⟩ ⟨β₂, hβ₂, h₂, hn₂⟩ => ⟨β₁ + (1 : ℝ) • β₂,
      fun x => (hβ₁ x).add ((hβ₂ x).const_smul 1), fun x hx hv => hx.elim
        (fun hx => (h₁ x hx hv).add_smul (hn₂ x hv) (hβ₁ x) (hβ₂ x) zero_le_one)
        (fun hx => by
          have := (h₂ x hx hv).add_smul (hn₁ x hv) (hβ₂ x) (hβ₁ x) zero_le_one
          rwa [one_smul, add_comm, ← one_smul ℝ β₂] at this),
      fun x hv => (hn₁ x hv).add_smul (hn₂ x hv) (hβ₁ x) (hβ₂ x) zero_le_one⟩)
    (fun x _ => by
      rcases h x with hx | ⟨β, hβ, hx, hn⟩
      · exact ⟨_, mem_nhdsWithin_of_mem_nhds (hx.eventually hα), 0, isLipschitzAt_zero,
          fun y hy hv => (hv hy).elim, fun y _ =>
            hasNonnegCrossAt_of_eventually_eq_zero (Eventually.of_forall fun _ => rfl)⟩
      · exact ⟨_, mem_nhdsWithin_of_mem_nhds (hx.eventually hα hβ), β, hβ, fun y hy _ => hy, hn⟩)
  exact ⟨β, hβ, fun x => or_iff_not_imp_left.2 (h x (mem_univ x))⟩

/-- Positivity of the product of two forms on a frame is kept near a point by small changes. -/
theorem eventually_pos_wedgeOneAt_add_smul {a b : Space3 → Space3 [⋀^Fin 1]→L[ℝ] ℝ}
    {q : Space3 → Space3 [⋀^Fin 2]→L[ℝ] ℝ} {z : Space3} (ha : ContinuousAt a z)
    (hb : ContinuousAt b z) (hq : ContinuousAt q z) {v : Fin 3 → Space3}
    (h : 0 < Manifold.wedgeOneAt (ContinuousLinearMap.mul ℝ ℝ) (a z) (q z) v) :
    ∀ᶠ p : ℝ × Space3 in 𝓝 (0, z), 0 < Manifold.wedgeOneAt (ContinuousLinearMap.mul ℝ ℝ)
      (a p.2 + p.1 • b p.2) (q p.2) v := by
  have h1 {X : Type} [TopologicalSpace X] {g : Space3 → X} (hg : ContinuousAt g z) :
      ContinuousAt (fun p : ℝ × Space3 => g p.2) (0, z) :=
    ContinuousAt.comp (f := Prod.snd) hg continuousAt_snd
  have h2 := ((continuous_wedgeOneAt_apply v).tendsto _).comp
    (((h1 ha).add (continuousAt_fst.smul (h1 hb))).prodMk (h1 hq))
  refine h2.eventually (lt_mem_nhds ?_)
  simpa only [Pi.add_apply, Pi.smul_apply', zero_smul, add_zero] using h

/-- Positivity of the product with a two-form is kept by small changes of a Lipschitz one-form. -/
theorem eventually_forall_isPositiveAt_wedgeOne [CompactSpace M]
    {β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} (hα : ∀ x, IsLipschitzAt α x)
    (hβ : ∀ x, IsLipschitzAt β x) {η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : Manifold.IsSmoothForm (𝓡 3) η)
    (hp : ∀ x, IsPositiveAt o (Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) α η) x) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x, IsPositiveAt o
      (Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) (α + t • β) η) x := by
  have h := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
    (P := fun t x => IsPositiveAt o
      (Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) (α + t • β) η) x) fun x _ => ?_
  · exact h.mono fun t ht x => ht x (mem_univ x)
  obtain ⟨b, hb⟩ := GaugeAnalysis.ContactExistence.exists_positive_basis o x
  have hc {γ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} (hγ : IsLipschitzAt γ x) :
      ContinuousAt (formInChartB (𝓡 3) x γ) (extChartAt (𝓡 3) x x) := by
    obtain ⟨K, U, hU, hK⟩ := hγ
    exact hK.continuousOn.continuousAt hU
  have h1 := (eventually_forall_isPositiveAt_iff hb).self_of_nhds _ |>.1 (hp x)
  rw [Manifold.formInChart_wedgeOne] at h1
  have h2 := eventually_pos_wedgeOneAt_add_smul (hc (hα x)) (hc (hβ x))
    ((hη x).continuousOn.continuousAt (extChartAt_target_mem_nhds x)) h1
  have h3 : Tendsto (fun p : ℝ × M => (p.1, extChartAt (𝓡 3) x p.2)) (𝓝 (0, x))
      (𝓝 (0, extChartAt (𝓡 3) x x)) :=
    (continuous_fst.tendsto (0, x)).prodMk_nhds
      ((continuousAt_extChartAt x).tendsto.comp (continuous_snd.tendsto (0, x)))
  filter_upwards [h3.eventually h2, (continuous_snd.tendsto ((0 : ℝ), x)).eventually
    (eventually_forall_isPositiveAt_iff hb)] with p h5 h6
  rw [h6, Manifold.formInChart_wedgeOne, Manifold.formInChart_add, Manifold.formInChart_smul]
  exact h5

/-- **Contact forms from curves in the kernel.**  On a closed three-manifold let `α` be a Lipschitz
one-form with non-negative contact volume and positive product with the two-form `η`.  If from every
point a chain of curves in the kernel of `α` leads to a point near which the contact volume is
positive, then there is a contact form with positive product with `η`. -/
theorem exists_isContactForm_of_legendrianChains [CompactSpace M] [T2Space M]
    (hα : ∀ x, IsLipschitzAt α x) (hn : ∀ x, HasNonnegVolumeAt o α x)
    {η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ} (hη : Manifold.IsSmoothForm (𝓡 3) η)
    (hp : ∀ x, IsPositiveAt o (Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) α η) x)
    (h : ∀ x, ∃ y, Relation.ReflTransGen (IsLegendrianStep α) x y ∧ HasPositiveVolumeAt o α y) :
    ∃ α', Manifold3.IsContactForm o α' ∧
      ∀ x, IsPositiveAt o (Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) α' η) x := by
  obtain ⟨β, hβ, h⟩ := exists_forall_hasPositiveCrossAt (o := o) hα fun x => by
    obtain ⟨y, hxy, hy⟩ := h x
    exact hxy.head_induction_on (motive := fun x _ => IsPushed o α x) (Or.inl hy)
      fun h _ h' => h'.of_isLegendrianStep hα h
  have hv : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ x ∈ (univ : Set M), HasPositiveVolumeAt o (α + t • β) x :=
    isCompact_univ.induction_on (p := fun S : Set M => ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ x ∈ S,
      HasPositiveVolumeAt o (α + t • β) x) (by simp)
      (fun S T hST hT => hT.mono fun t ht x hx => ht x (hST hx))
      (fun S T hS hT => by
        filter_upwards [hS, hT] with t h1 h2 x hx using hx.elim (h1 x) (h2 x))
      fun x _ => by
        obtain ⟨V, hV, h⟩ := (hn x).exists_nhds_eventually (h x) hα hβ
        exact ⟨V, mem_nhdsWithin_of_mem_nhds hV, h⟩
  obtain ⟨t, hv, ht⟩ := (hv.and ((eventually_forall_isPositiveAt_wedgeOne hα hβ hη
    hp).filter_mono nhdsWithin_le_nhds)).exists
  exact exists_isContactForm_of_isLipschitzAt (fun x => (hα x).add ((hβ x).const_smul t))
    (fun x => hv x (mem_univ x)) hη ht

end FurtherProofs.TautFoliation
