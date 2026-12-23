/-
Page cuts with other parameters on the arcs.
-/
import Canon.Lemmas.FloerApplications.Contact.Diagram.PageCut
import Mathlib.Topology.Order.IntermediateValue

/-!
# Page cuts with other parameters

A page cut stays one if its arcs are numbered and parametrised in another way.

## Main results

* `FarFloer.Contact.IsPageCut.comp`: the change of the parameters.
-/

open Set Metric

noncomputable section

namespace FarFloer.Contact.IsPageCut

variable {M : Type*} [TopologicalSpace M] {κ κ' : Type*} {B : Set M} {π : M → ℂ} {Q : ℂ → M}
  {a : κ × Bool → ℝ → ℂ} {α : κ → ℝ → M}

/-- **A change of the parameters on the arcs.** -/
theorem comp (h : IsPageCut B π Q a α) (e : κ' ≃ κ) {φ : κ' → ℝ → ℝ}
    (hφ : ∀ i, ContinuousOn (φ i) (Icc (-1) 1)) (hmono : ∀ i, StrictMonoOn (φ i) (Icc (-1) 1))
    (h₀ : ∀ i, φ i (-1) = -1) (h₁ : ∀ i, φ i 1 = 1) :
    IsPageCut B π Q (fun p s => a (e p.1, p.2) (φ p.1 s)) fun i s => α (e i) (φ i s) := by
  have himage : ∀ i, φ i '' Icc (-1) 1 = Icc (-1) 1 := fun i => by
    rw [(hφ i).image_Icc_of_monotoneOn (by norm_num) (hmono i).monotoneOn, h₀, h₁]
  have hmaps : ∀ i, MapsTo (φ i) (Icc (-1) 1) (Icc (-1) 1) := fun i =>
    mapsTo_iff_image_subset.2 (himage i).subset
  have himage' : ∀ i, φ i '' Ioo (-1) 1 = Ioo (-1) 1 := fun i => by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨s, hs, rfl⟩
      have hs' := Ioo_subset_Icc_self hs
      refine ⟨?_, ?_⟩
      · rw [← h₀ i]
        exact hmono i ⟨le_rfl, by norm_num⟩ hs' hs.1
      · rw [← h₁ i]
        exact hmono i hs' ⟨by norm_num, le_rfl⟩ hs.2
    · have := intermediate_value_Ioo (by norm_num) (hφ i)
      rwa [h₀, h₁] at this
  have hside : ∀ (p : κ' × Bool) (S : Set ℝ),
      (fun s => a (e p.1, p.2) (φ p.1 s)) '' S = a (e p.1, p.2) '' (φ p.1 '' S) := fun p S =>
    image_comp (a (e p.1, p.2)) (φ p.1) S
  constructor
  · exact h.continuousOn
  · exact h.image_eq
  · exact fun p => (h.continuousOn_side _).comp (hφ p.1) (hmaps p.1)
  · exact fun p => (h.injOn_side _).comp (hmono p.1).injOn (hmaps p.1)
  · exact fun p s hs => h.norm_side _ _ (hmaps p.1 hs)
  · intro p q hpq
    rw [hside, hside, himage, himage]
    exact h.disjoint_side fun he => hpq (Prod.ext (e.injective (Prod.ext_iff.1 he).1)
      (Prod.ext_iff.1 he).2)
  · exact fun i b s hs => h.apply_side _ _ _ (hmaps i hs)
  · intro x y hx hy hxy
    refine (h.eq_or_of_apply_eq hx hy hxy).imp_right ?_
    rintro ⟨i, b, s, hs, rfl, rfl⟩
    obtain ⟨i, rfl⟩ := e.surjective i
    rw [← himage i] at hs
    obtain ⟨s, hs, rfl⟩ := hs
    exact ⟨i, b, s, hs, rfl, rfl⟩
  · intro x hx
    rw [h.mem_iff hx]
    refine and_congr_right fun _ => ⟨fun hp p => ?_, fun hp p => ?_⟩
    · rw [hside, himage']
      exact hp _
    · obtain ⟨i, hi⟩ := e.surjective p.1
      have := hp (i, p.2)
      rwa [hside, himage', hi] at this

end FarFloer.Contact.IsPageCut
