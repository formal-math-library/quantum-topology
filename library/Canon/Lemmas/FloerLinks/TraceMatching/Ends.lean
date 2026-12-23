/-
At time one a trace of an isotopy has carried the bottom web onto the top web.
-/
import Canon.Lemmas.FloerLinks.TraceMatching.Colourings

/-!
# Ends of traces

The points of a foam at height one are those of its top web, by the upper collar; those of a trace
are the images of the bottom web at time one.

## Main results

* `FloerLinks.TraceMatching.image_webSupport`: the isotopy ends on the top web.
-/

open GlFoam GlFoam.Triangulation FloerLinks.Trace Set

namespace FloerLinks.TraceMatching

variable {Γ Γ' : PlaneWeb} {ψ : FoamCat.PlaneIsotopy} {W : FoamBetween Γ Γ'}

/-- Points of a foam at height one lie on its top web. -/
theorem mem_webSupport_of_mem_foamSupport {q : ℝ × ℝ} (hq : (q, 1) ∈ FoamCat.foamSupport W) :
    q ∈ FoamCat.webSupport Γ' := by
  classical
  obtain ⟨t, ht⟩ := mem_iUnion.1 hq
  obtain ⟨ε, hε, fan, hfan, hcov⟩ := W.upper_collar
  obtain ⟨w, hw₀, hw, hsum⟩ := (mem_hull_iff t _).1 ht
  have hle : ∀ i, (W.vertex t i).2 ≤ 1 := fun i =>
    (W.mem_slab _ (Finset.mem_image.2 ⟨(t, i), Finset.mem_univ _, rfl⟩)).2
  have hone : ∀ i, 0 < w i → (W.vertex t i).2 = 1 := by
    intro i hi
    by_contra hne
    have : ∑ j, w j * (W.vertex t j).2 < ∑ j, w j := Finset.sum_lt_sum
      (fun j _ => mul_le_of_le_one_right (hw₀ j) (hle j))
      ⟨i, Finset.mem_univ _, mul_lt_of_lt_one_right hi (lt_of_le_of_ne (hle i) hne)⟩
    rw [hw] at this
    have h2 := congrArg Prod.snd hsum
    simp only [comb, Prod.snd_sum, Prod.smul_snd, smul_eq_mul] at h2
    linarith
  obtain ⟨i, hi⟩ : ∃ i, 0 < w i := by
    by_contra hno
    push Not at hno
    linarith [Finset.sum_nonpos fun i (_ : i ∈ Finset.univ) => hno i]
  obtain ⟨⟨e, j⟩, rfl⟩ := hcov t i (hone i hi)
  obtain ⟨-, r, hr⟩ := hfan e j
  refine mem_iUnion.2 ⟨e, ?_⟩
  have hseg : ∀ k, (W.vertex (fan (e, j)) k).2 = 1 →
      (W.vertex (fan (e, j)) k).1 ∈ segment ℝ (Γ'.tail e) (Γ'.head e) := by
    intro k hk
    rw [show k = k - r + r by simp, hr] at hk ⊢
    generalize k - r = l at hk ⊢
    have := hε.1
    fin_cases j <;> fin_cases l <;> simp [collarFan] at hk ⊢ <;>
      first
        | linarith
        | exact left_mem_segment ℝ _ _
        | exact right_mem_segment ℝ _ _
  have hq1 : q = ∑ k, w k • (W.vertex (fan (e, j)) k).1 := by
    have := congrArg Prod.fst hsum
    simpa [comb, Prod.fst_sum] using this.symm
  rw [hq1, ← Finset.sum_filter_of_ne (p := fun k => 0 < w k) fun k _ hk =>
    lt_of_le_of_ne (hw₀ k) fun h => hk (by rw [← h, zero_smul])]
  refine (convex_segment _ _).sum_mem (fun k _ => hw₀ k) ?_ fun k hk =>
    hseg k (hone k (Finset.mem_filter.1 hk).2)
  rw [← hw]
  exact Finset.sum_filter_of_ne fun k _ hk => lt_of_le_of_ne (hw₀ k) (Ne.symm hk)

/-- Segments of the top web lie in the foam at height one. -/
theorem mem_foamSupport_of_mem_segment {q : ℝ × ℝ} {e : Fin Γ'.numEdges}
    (hq : q ∈ segment ℝ (Γ'.tail e) (Γ'.head e)) : (q, 1) ∈ FoamCat.foamSupport W := by
  obtain ⟨u, v, hu, hv, huv, rfl⟩ := hq
  refine mem_iUnion.2 ⟨(W.topSide e).1, ?_⟩
  convert IsSpatial.mem_hull_of_mem_sidesAlong (V := W.vertex)
    (mem_sidesAlong_self (W.topSide e)) (θ := v) ⟨hv, by linarith⟩ using 1
  rw [(W.topSide_spec e).1, (W.topSide_spec e).2.1]
  refine Prod.ext ?_ (by simp)
  simp
  rw [show u = 1 - v by linarith]
  module

/-- **The isotopy ends on the top web.** -/
theorem image_webSupport (hW : FoamCat.IsTraceFoam ψ W) :
    ψ.toFun 1 '' FoamCat.webSupport Γ = FoamCat.webSupport Γ' := by
  ext q
  have hiff : (q, (1 : ℝ)) ∈ FoamCat.foamSupport W ↔ q ∈ ψ.toFun 1 '' FoamCat.webSupport Γ := by
    rw [hW.2]
    exact ⟨fun h => h.2, fun h => ⟨⟨zero_le_one, le_rfl⟩, h⟩⟩
  refine ⟨fun h => mem_webSupport_of_mem_foamSupport (hiff.2 h), fun h => ?_⟩
  obtain ⟨e, he⟩ := mem_iUnion.1 h
  exact hiff.1 (mem_foamSupport_of_mem_segment he)

/-- The difference of two isotopies keeps what both take to one place. -/
theorem image_trans_symm {ψ' : FoamCat.PlaneIsotopy} {S : Set (ℝ × ℝ)}
    (h : ψ.toFun 1 '' S = ψ'.toFun 1 '' S) : (ψ.toFun 1).trans (ψ'.toFun 1).symm '' S = S := by
  show ((ψ'.toFun 1).symm ∘ ψ.toFun 1) '' S = S
  rw [image_comp, h, ← image_comp, Homeomorph.symm_comp_self, image_id]

end FloerLinks.TraceMatching
