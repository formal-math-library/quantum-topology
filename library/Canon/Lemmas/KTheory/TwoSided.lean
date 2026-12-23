/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.StrongFamily

/-!
# Continuous families of two-sided multiplications

A family of maps of the unitary group is two-sided when near each parameter it is the
multiplication from the left and from the right by strongly continuous families.  These families
compose, take strongly continuous families to such, and the phase between two of them is
continuous.

## Main results

* `KTheory.IsTwoSidedOn`: two-sided families, with composition and phases.
* `KTheory.IsTwoSidedOn.continuousOn_phase`: the phase between two of them.
-/

open Set
open scoped Topology

noncomputable section

namespace KTheory

variable {X Y H : Type*} [TopologicalSpace X] [TopologicalSpace Y] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A family of maps of the unitary group is, near each point of `s`, the two-sided multiplication
by strongly continuous families. -/
def IsTwoSidedOn (F : X → unitary (H →L[ℂ] H) → unitary (H →L[ℂ] H)) (s : Set X) : Prop :=
  ∀ x ∈ s, ∃ O, IsOpen O ∧ x ∈ O ∧ ∃ m m' : X → unitary (H →L[ℂ] H),
    IsStrongOn m (O ∩ s) ∧ IsStrongOn m' (O ∩ s) ∧ ∀ y ∈ O ∩ s, ∀ N, F y N = m y * N * m' y

/-- The multiplications by two strongly continuous families are two-sided. -/
theorem isTwoSidedOn_of_strong {F : X → unitary (H →L[ℂ] H) → unitary (H →L[ℂ] H)} {s : Set X}
    {m m' : X → unitary (H →L[ℂ] H)} (hm : IsStrongOn m s) (hm' : IsStrongOn m' s)
    (h : ∀ y ∈ s, ∀ N, F y N = m y * N * m' y) : IsTwoSidedOn F s :=
  fun _ _ => ⟨univ, isOpen_univ, trivial, m, m', hm.mono inter_subset_right,
    hm'.mono inter_subset_right, fun y hy => h y hy.2⟩

variable {F F' : X → unitary (H →L[ℂ] H) → unitary (H →L[ℂ] H)} {s t : Set X}

/-- Two-sidedness is local. -/
theorem isTwoSidedOn_of_nhds
    (h : ∀ x ∈ s, ∃ O, IsOpen O ∧ x ∈ O ∧ IsTwoSidedOn F (O ∩ s)) : IsTwoSidedOn F s := by
  intro x hx
  obtain ⟨O, hO, hxO, hF⟩ := h x hx
  obtain ⟨O', hO', hxO', m, m', hm, hm', he⟩ := hF x ⟨hxO, hx⟩
  exact ⟨O' ∩ O, hO'.inter hO, ⟨hxO', hxO⟩, m, m', hm.mono fun y hy => ⟨hy.1.1, hy.1.2, hy.2⟩,
    hm'.mono fun y hy => ⟨hy.1.1, hy.1.2, hy.2⟩, fun y hy => he y ⟨hy.1.1, hy.1.2, hy.2⟩⟩

/-- A smaller set. -/
theorem IsTwoSidedOn.mono (hF : IsTwoSidedOn F s) (h : t ⊆ s) : IsTwoSidedOn F t := fun x hx => by
  obtain ⟨O, hO, hxO, m, m', hm, hm', he⟩ := hF x (h hx)
  exact ⟨O, hO, hxO, m, m', hm.mono (inter_subset_inter_right O h),
    hm'.mono (inter_subset_inter_right O h), fun y hy => he y ⟨hy.1, h hy.2⟩⟩

/-- A family that agrees with a two-sided one is two-sided. -/
theorem IsTwoSidedOn.congr (hF : IsTwoSidedOn F s) (h : ∀ y ∈ s, ∀ N, F' y N = F y N) :
    IsTwoSidedOn F' s := fun x hx => by
  obtain ⟨O, hO, hxO, m, m', hm, hm', he⟩ := hF x hx
  exact ⟨O, hO, hxO, m, m', hm, hm', fun y hy N => (h y hy.2 N).trans (he y hy N)⟩

/-- Change of the parameter. -/
theorem IsTwoSidedOn.comp_param (hF : IsTwoSidedOn F s) {g : Y → X} {r : Set Y}
    (hg : ContinuousOn g r) (hm : MapsTo g r s) : IsTwoSidedOn (fun y => F (g y)) r := fun y hy => by
  obtain ⟨O, hO, hxO, m, m', hms, hms', he⟩ := hF (g y) (hm hy)
  obtain ⟨O', hO', he'⟩ := continuousOn_iff'.1 hg O hO
  have hsub : ∀ z ∈ O' ∩ r, g z ∈ O ∩ s := fun z hz =>
    ⟨((he'.symm ▸ hz : z ∈ g ⁻¹' O ∩ r)).1, hm hz.2⟩
  exact ⟨O', hO', ((he' ▸ ⟨hxO, hy⟩ : y ∈ O' ∩ r)).1, m ∘ g, m' ∘ g,
    hms.comp (hg.mono inter_subset_right) hsub, hms'.comp (hg.mono inter_subset_right) hsub,
    fun z hz => he _ (hsub z hz)⟩

/-- Compositions are two-sided. -/
theorem IsTwoSidedOn.comp (hF : IsTwoSidedOn F s) (hF' : IsTwoSidedOn F' s) :
    IsTwoSidedOn (fun x N => F x (F' x N)) s := fun x hx => by
  obtain ⟨O, hO, hxO, m, m', hm, hm', he⟩ := hF x hx
  obtain ⟨O', hO', hxO', k, k', hk, hk', he'⟩ := hF' x hx
  have h₁ : O ∩ O' ∩ s ⊆ O ∩ s := fun y hy => ⟨hy.1.1, hy.2⟩
  have h₂ : O ∩ O' ∩ s ⊆ O' ∩ s := fun y hy => ⟨hy.1.2, hy.2⟩
  exact ⟨O ∩ O', hO.inter hO', ⟨hxO, hxO'⟩, fun y => m y * k y, fun y => k' y * m' y,
    (hm.mono h₁).mul (hk.mono h₂), (hk'.mono h₂).mul (hm'.mono h₁), fun y hy N => by
      simp only [he' y (h₂ hy), he y (h₁ hy), mul_assoc]⟩

/-- A continuous phase times a two-sided family. -/
theorem IsTwoSidedOn.phase_mul (hF : IsTwoSidedOn F s) {θ : X → UnitAddCircle}
    (hθ : ContinuousOn θ s) : IsTwoSidedOn (fun x N => phase (θ x) * F x N) s := fun x hx => by
  obtain ⟨O, hO, hxO, m, m', hm, hm', he⟩ := hF x hx
  exact ⟨O, hO, hxO, fun y => phase (θ y) * m y, m',
    hm.phase_mul (hθ.mono inter_subset_right), hm',
    fun y hy N => by simp only [he y hy, mul_assoc]⟩

/-- Phases pass through two-sided families. -/
theorem IsTwoSidedOn.map_phase_mul (hF : IsTwoSidedOn F s) {x : X} (hx : x ∈ s)
    (θ : UnitAddCircle) (N : unitary (H →L[ℂ] H)) : F x (phase θ * N) = phase θ * F x N := by
  obtain ⟨O, hO, hxO, m, m', -, -, he⟩ := hF x hx
  rw [he x ⟨hxO, hx⟩, he x ⟨hxO, hx⟩, mul_phase_mul]
  simp only [mul_assoc]

/-- The values of a two-sided family are injective. -/
theorem IsTwoSidedOn.injective (hF : IsTwoSidedOn F s) {x : X} (hx : x ∈ s) :
    Function.Injective (F x) := fun N N' h => by
  obtain ⟨O, hO, hxO, m, m', -, -, he⟩ := hF x hx
  rw [he x ⟨hxO, hx⟩, he x ⟨hxO, hx⟩] at h
  exact mul_left_cancel (mul_right_cancel h)

/-- **Two-sided families keep strong continuity.** -/
theorem IsTwoSidedOn.apply (hF : IsTwoSidedOn F s) {N : X → unitary (H →L[ℂ] H)}
    (hN : IsStrongOn N s) : IsStrongOn (fun x => F x (N x)) s := fun v x hx => by
  obtain ⟨O, hO, hxO, m, m', hm, hm', he⟩ := hF x hx
  have h : IsStrongOn (fun y => F y (N y)) (O ∩ s) :=
    ((hm.mul (hN.mono inter_subset_right)).mul hm').congr fun y hy => he y hy _
  refine (continuousWithinAt_inter (hO.mem_nhds hxO)).1 ?_
  rw [inter_comm]
  exact h v x ⟨hxO, hx⟩

/-- **The phase between two two-sided families is continuous.** -/
theorem IsTwoSidedOn.continuousOn_phase [Nontrivial H] (hF : IsTwoSidedOn F s)
    (hF' : IsTwoSidedOn F' s) {θ : X → UnitAddCircle}
    (h : ∀ x ∈ s, F' x 1 = phase (θ x) * F x 1) : ContinuousOn θ s :=
  KTheory.continuousOn_phase (hF'.apply (isStrongOn_const 1 s)) (hF.apply (isStrongOn_const 1 s)) h

end KTheory
