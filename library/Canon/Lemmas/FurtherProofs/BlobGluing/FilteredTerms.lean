/-
Some of the terms of a chain of the blob complex.
-/
import Canon.Lemmas.FurtherProofs.BlobGluing.Labels
import Canon.Lemmas.FurtherProofs.BlobGluing.BlobTerms

/-!
# Some of the terms of a chain

## Main results

* `FurtherProofs.BlobGluing.exists_terms_filter`: some of the terms of a chain of the blob complex
  form a chain.
-/

open PLBlob SystemOfFields

universe w

noncomputable section

namespace FurtherProofs.BlobGluing

variable {n : ℕ} {S : SystemOfFields (n + 1)} {X : Manifold (n + 1)} {K : Type w} [Field K]
  {U : LocalRelations S K} {C : Set (S.Field X.boundary)}

/-- Some of the terms of a chain, all or none of those that agree outside a blob. -/
theorem exists_terms_filter {q : ℕ} (z : (U.blobComplex C).X q) {F : S.Field X → Prop}
    (hF : ∀ B x x', terms U C q z (B, x) ≠ 0 → terms U C q z (B, x') ≠ 0 →
      ∀ b ∈ B, S.SameOutside b.map x x' → F x → F x') :
    ∃ z', ∀ a, (F a.2 → terms U C q z' a = terms U C q z a) ∧
      (¬F a.2 → terms U C q z' a = 0) := by
  classical
  suffices h : (terms U C q z).filter (fun a => F a.2) ∈ LinearMap.range (terms U C q) by
    obtain ⟨z', hz'⟩ := h
    exact ⟨z', fun a => ⟨fun h => hz' ▸ Finsupp.filter_apply_pos _ _ h,
      fun h => hz' ▸ Finsupp.filter_apply_neg _ _ h⟩⟩
  refine (mem_range_terms U C).2 fun Q hQ => ?_
  have hQ' : ((terms U C q z).filter fun a => F a.2).curry Q =
      ((terms U C q z).curry Q).filter F := Finsupp.ext fun x => by
    simp [Finsupp.filter_apply]
  rw [hQ'] at hQ ⊢
  obtain ⟨hq, h⟩ := (mem_range_terms U C).1 (LinearMap.mem_range_self (terms U C q) z) Q
    fun h => hQ (by rw [h, Finsupp.filter_zero])
  obtain ⟨hcut, hnull⟩ := Cuts.mem_labels.1 h
  refine ⟨hq, Cuts.mem_labels.2 ⟨fun x hx => hcut x ?_, fun b hb => ?_⟩⟩
  · rw [Finsupp.support_filter] at hx
    exact Finset.mem_of_mem_filter x hx
  · have hb' {x} (hx : x ∈ ((terms U C q z).curry Q).support) : S.IsCut {b} x :=
      (isCut_own.1 (hcut x hx).2).mono (Finset.singleton_subset_iff.2 hb)
    refine Cuts.filter_mem_null (fun x hx => isCut_own.2 (hb' hx)) (hnull b hb) F
      fun x hx x' hx' h => ?_
    exact hF Q x x' (by simpa using hx) (by simpa using hx') b hb
      ((outside_eq_iff (hb' hx) (Finset.mem_singleton_self b)).1 h)

end FurtherProofs.BlobGluing

end
