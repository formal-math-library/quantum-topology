/-
Parts of a page with the points of the binding at which they arrive.
-/
import Canon.Lemmas.FloerApplications.Contact.Diagram.Strips
import Canon.Lemmas.FurtherProofs.ContactClass.TwistArc.CrossStrips

/-!
# Feet on the binding

A part of the page of angle `π` arrives at a point of the binding if it contains the points near it
on the same radius of the tube.  Disjoint parts arrive at different points.

## Main definitions

* `FurtherProofs.ContactClass.withFeet T S`: the part `S` with the points at which it arrives.

## Main results

* `FurtherProofs.ContactClass.disjoint_withFeet`: disjoint parts arrive at different points.
* `FurtherProofs.ContactClass.mem_withFeet`: a strip in a part arrives at the binding.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} {π : M → ℂ} {T : Knot.Tube L} {S S' : Set M}

/-- A part of the page of angle `π` with the points of the binding at which it arrives along a
radius of the tube. -/
def withFeet (T : Knot.Tube L) (S : Set M) : Set M :=
  S ∪ {x | ∃ (j : Fin n) (t η : ℝ), 0 < η ∧ x = T j (t, 0) ∧
    ∀ r : ℝ, 0 < r → r < η → T j (t, ((-r : ℝ) : ℂ)) ∈ S}

/-- The part itself. -/
theorem subset_withFeet : S ⊆ withFeet T S := subset_union_left

/-- A larger part arrives at more points. -/
theorem withFeet_mono (h : S ⊆ S') : withFeet T S ⊆ withFeet T S' :=
  union_subset_union h fun _ ⟨j, t, η, hη, hx, hS⟩ =>
    ⟨j, t, η, hη, hx, fun r h1 h2 => h (hS r h1 h2)⟩

/-- **Disjoint parts of a page arrive at different points of the binding.** -/
theorem disjoint_withFeet (hS : S ⊆ openPage L π) (hS' : S' ⊆ openPage L π) (h : Disjoint S S') :
    Disjoint (withFeet T S) (withFeet T S') := by
  have hB : ∀ (j : Fin n) (t : ℝ), T j (t, 0) ∉ openPage L π := fun j t ht =>
    ht.2 (mem_iUnion.2 ⟨j, t, (T.core' j t).symm⟩)
  refine disjoint_left.2 ?_
  rintro x (hx | ⟨j, t, η, hη, rfl, hj⟩) (hx' | ⟨j', t', η', hη', hx', hj'⟩)
  · exact disjoint_left.1 h hx hx'
  · exact hB j' t' (hx' ▸ hS hx)
  · exact hB j t (hS' hx')
  · obtain ⟨rfl, -, k, hk⟩ := T.injective hx'
    have hr : 0 < min η η' := lt_min hη hη'
    have h1 := hj (min η η' / 2) (by linarith) (by linarith [min_le_left η η'])
    have h2 := hj' (min η η' / 2) (by linarith) (by linarith [min_le_right η η'])
    have h3 : T j (t' + k * (2 * Real.pi), ((-(min η η' / 2) : ℝ) : ℂ)) =
        T j (t', ((-(min η η' / 2) : ℝ) : ℂ)) :=
      Function.Periodic.int_mul (f := fun u => T j (u, ((-(min η η' / 2) : ℝ) : ℂ)))
        (fun u => T.periodic j u _) k t'
    rw [show t = t' + k * (2 * Real.pi) by linarith, h3] at h1
    exact disjoint_left.1 h h1 h2

/-- A path in a part of the page that ends along a radius of the tube arrives at its end. -/
theorem mem_withFeet_of_straight_end {γ : ℝ → M} (hγ : ∀ s ∈ Ioo (0 : ℝ) 1, γ s ∈ S) {δ k x : ℝ}
    {j : Fin n} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hk : 0 < k)
    (h : ∀ s ∈ Icc (1 - δ) 1, γ s = T j (x, ((-(k * (1 - s)) : ℝ) : ℂ))) : γ 1 ∈ withFeet T S := by
  refine Or.inr ⟨j, x, k * δ, by positivity, by simp [h 1 ⟨by linarith, le_rfl⟩], fun r h0 hr => ?_⟩
  have h1 : 0 < r / k := by positivity
  have h2 : r / k < δ := by rwa [div_lt_iff₀ hk, mul_comm]
  have h3 := h (1 - r / k) ⟨by linarith, by linarith⟩
  rw [sub_sub_cancel, mul_div_cancel₀ _ hk.ne'] at h3
  exact h3 ▸ hγ _ ⟨by linarith, by linarith⟩

/-- An arc of a strip that runs in a part of the page arrives at its ends. -/
theorem mem_withFeet {κ : Type*} {δ : ℝ} {F : κ → ℝ × ℝ → M}
    (hF : FarFloer.Contact.IsStripSystem π T δ F) {i : κ} {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1)
    (hS : ∀ s ∈ Ioo (0 : ℝ) 1, F i (s, u) ∈ S) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    F i (s, u) ∈ withFeet T S := by
  have hδ := hF.le_quarter
  rcases hs.1.eq_or_lt with rfl | h
  · obtain ⟨j, t, c, k, hc, hk, -, h⟩ := hF.exists_end_zero i
    have h1 := mem_withFeet_of_straight_end (T := T) (γ := fun s => F i (1 - s, u))
      (fun s hs => hS _ ⟨by linarith [hs.2], by linarith [hs.1]⟩) hF.pos (by linarith) hk
      fun s hs => h _ ⟨by linarith [hs.2], by linarith [hs.1]⟩ u hu
    rwa [sub_self] at h1
  rcases hs.2.eq_or_lt with rfl | h'
  · obtain ⟨j, t, c, k, hc, hk, -, h⟩ := hF.exists_end_one i
    exact mem_withFeet_of_straight_end (γ := fun s => F i (s, u)) hS hF.pos (by linarith) hk
      fun s hs => h s hs u hu
  · exact subset_withFeet (hS s ⟨h, h'⟩)

end FurtherProofs.ContactClass

end
