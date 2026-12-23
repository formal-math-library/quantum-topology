/-
The simple horizontal roots of a Coxeter element of an irreducible affine Coxeter group.
-/
import Canon.Lemmas.GarsideBaxter.Garside.Horizontal.System
import Canon.Lemmas.Links3.Proofs.GarsideBaxter.HorizontalRoots

/-!
# The simple horizontal roots of a Coxeter element

The proofs about the dual Artin group call a horizontal root simple if it is in every set of
horizontal roots of which it is a combination with nonnegative coefficients.

## Main results

* `Published3.Links.SimpleHorizontalRoots.isSimpleHorizontal_iff`: the simple horizontal roots
  agree.
* `Published3.Links.SimpleHorizontalRoots.horizontalRootSystem_eq`: the official horizontal roots
  come from the roots in the span of the horizontal system of the proofs.
-/

namespace Published3.Links.SimpleHorizontalRoots

open GarsideBaxter (nullForm IsHorizontalRoot IsSimpleHorizontal)
open HorizontalRoots (isHorizontalRoot_iff)
open CoxeterRoots (isRoot_iff_mem_rootSystem)

variable {B : Type*} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} {l : List B}
  (hM : M.IsIrreducibleAffine) (hl : l.Nodup) (hmem : ∀ b, b ∈ l)

include hM hl hmem in
/-- **The simple horizontal roots agree.** -/
theorem isSimpleHorizontal_iff {e : B → ℝ} : IsSimpleHorizontal M l e ↔
    e ∈ Coxeter.simpleHorizontalRoots M (M.toCoxeterSystem.wordProd l) := by
  have hH : ∀ β, β ∈ {β ∈ Coxeter.rootsAlong M
      (Coxeter.horizontalRootSystem M (M.toCoxeterSystem.wordProd l)) | 0 ≤ β} ↔
        IsHorizontalRoot M l β := fun β => (isHorizontalRoot_iff hM hl hmem).symm
  refine (and_congr (isHorizontalRoot_iff hM hl hmem) ⟨fun h he => ?_, fun h S b hS he => ?_⟩).trans
    and_assoc
  · obtain ⟨c, hc, he⟩ := Submodule.mem_span_set.1 he
    exact (hc (h c.support (fun g => c g) (fun g hg => ⟨(hH g).1 (hc hg).1, (c g).2⟩)
      he.symm)).2 rfl
  · by_contra heS
    have hs : ∑ g ∈ S, b g • g ∈ Submodule.span NNReal ({β ∈ Coxeter.rootsAlong M
        (Coxeter.horizontalRootSystem M (M.toCoxeterSystem.wordProd l)) | 0 ≤ β} \ {e}) :=
      sum_mem fun g hg => Submodule.smul_mem _ (⟨b g, (hS g hg).2⟩ : NNReal)
        (Submodule.subset_span ⟨(hH g).2 (hS g hg).1, ne_of_mem_of_not_mem hg heS⟩)
    exact h (by rwa [← he] at hs)

/-- The roots of the horizontal reflections are the roots in the span of the simples of the
horizontal system. -/
theorem rootsAlong_eq :
    Coxeter.rootsAlong M (Coxeter.horizontalRootSystem M (M.toCoxeterSystem.wordProd l)) =
      {α ∈ Coxeter.rootSystem M | α ∈ Submodule.span ℝ
        ((GarsideBaxter.horizontalSystem hM hl hmem).simples : Set (B → ℝ))} := by
  set H := GarsideBaxter.horizontalSystem hM hl hmem
  have hspan : ∀ β, IsHorizontalRoot M l β → β ∈ Submodule.span ℝ (H.simples : Set (B → ℝ)) :=
    fun β hβ => by
      obtain ⟨b, -, rfl⟩ := H.exists_combination β hβ.1 hβ.2.1 hβ.2.2
      exact sum_mem fun g hg => Submodule.smul_mem _ _ (Submodule.subset_span hg)
  have hiff := fun {α : B → ℝ} => isHorizontalRoot_iff hM hl hmem (α := α)
  ext α
  rw [Coxeter.mem_rootsAlong_horizontalRootSystem]
  simp only [Coxeter.mem_rootsAlong_horizontalRootSystem] at hiff
  refine ⟨fun h => ⟨h.1, ?_⟩, fun ⟨hα, h⟩ => ⟨hα, ?_⟩⟩
  · have hr := (isRoot_iff_mem_rootSystem M _).2 h.1
    rcases hr.nonneg_or_nonpos with hp | hn
    · exact hspan α (hiff.2 ⟨h, hp⟩)
    · refine neg_mem_iff.1 (hspan (-α) (hiff.2
        ⟨⟨(isRoot_iff_mem_rootSystem M _).1 hr.neg, fun v hv => ?_⟩, neg_nonneg.2 hn⟩))
      rw [map_neg, h.2 v hv, neg_zero]
  · have h0 : nullForm M l α = 0 := by
      have : Submodule.span ℝ (H.simples : Set (B → ℝ)) ≤ LinearMap.ker (nullForm M l) :=
        Submodule.span_le.2 fun g hg => H.defect g hg
      exact this h
    rcases ((isRoot_iff_mem_rootSystem M α).2 hα).isHorizontalRoot_or_neg h0 with h' | h'
    · exact (hiff.1 h').1.2
    · exact fun v hv => by simpa using (hiff.1 h').1.2 v hv

/-- **The horizontal system.** The official horizontal roots are those of the roots in the span of
its simples. -/
theorem horizontalRootSystem_eq :
    Coxeter.horizontalRootSystem M (M.toCoxeterSystem.wordProd l) =
      Coxeter.bilinearForm M '' {α ∈ Coxeter.rootSystem M | α ∈ Submodule.span ℝ
        ((GarsideBaxter.horizontalSystem hM hl hmem).simples : Set (B → ℝ))} := by
  rw [← rootsAlong_eq]
  ext x
  constructor
  · intro hx
    obtain ⟨α, hα, rfl⟩ := hx.1
    exact ⟨α, ⟨hα, hx⟩, rfl⟩
  · rintro ⟨α, hα, rfl⟩
    exact hα.2

end Published3.Links.SimpleHorizontalRoots
