/-
What lies in a disc cut off from a surface.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.PlanarRim

/-!
# What is cut off

An arc cuts a disc off a surface.  A connected part of the surface that does not meet the arc lies
in the disc or outside it.

## Main results

* `FurtherTheorems.GraphLikeBasis.IsCutOff.subset_or_disjoint`: connected sets are on one side.
* `FurtherTheorems.GraphLikeBasis.exists_image_Icc`: compact connected parts of an arc.
-/

open scoped Topology
open Set Function Jordan

namespace FurtherTheorems.GraphLikeBasis

variable {F : Type*} [TopologicalSpace F] {ρ : F → ℝ}

/-- A disc cut off is compact. -/
theorem IsCutOff.isCompact {A B : Set F} {p q : F} (hB : IsCutOff ρ A p q B) : IsCompact B := by
  obtain ⟨φ⟩ := hB.homeomorph
  have := φ.symm.compactSpace
  exact isCompact_iff_compactSpace.2 this

/-- A connected part of the surface off an arc is cut off, or does not meet what is cut off. -/
theorem IsCutOff.subset_or_disjoint [T2Space F] {A B S : Set F} {p q : F}
    (hB : IsCutOff ρ A p q B) (hS : IsPreconnected S) (hSρ : ∀ x ∈ S, 0 ≤ ρ x)
    (hSA : Disjoint S A) : S ⊆ B ∨ Disjoint S B := by
  by_contra! hcon
  obtain ⟨x, hx, hxB⟩ := not_subset.1 hcon.1
  obtain ⟨y, hy, hyB⟩ := not_disjoint_iff.1 hcon.2
  -- the part cut off is open in the surface
  choose! U hU hUS using fun z (hz : z ∈ B \ A) => _root_.mem_nhdsWithin.1 (hB.mem_nhdsWithin z hz)
  obtain ⟨z, hz, hzU, hzB⟩ := hS (⋃ z ∈ B \ A, U z) Bᶜ
    (isOpen_biUnion fun z hz => hU z hz) hB.isCompact.isClosed.isOpen_compl
    (fun z hz => by
      by_cases hzB : z ∈ B
      · exact Or.inl (mem_iUnion₂.2 ⟨z, ⟨hzB, disjoint_left.1 hSA hz⟩,
          (hUS z ⟨hzB, disjoint_left.1 hSA hz⟩).1⟩)
      · exact Or.inr hzB)
    ⟨y, hy, mem_iUnion₂.2 ⟨y, ⟨hyB, disjoint_left.1 hSA hy⟩,
      (hUS y ⟨hyB, disjoint_left.1 hSA hy⟩).1⟩⟩ ⟨x, hx, hxB⟩
  obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.1 hzU
  exact hzB ((hUS w hw).2 ⟨hzw, hSρ z hz⟩).1

/-- A connected compact part of an embedded interval is the image of an interval. -/
theorem exists_image_Icc [T2Space F] {c : ℝ → F} (hc : ContinuousOn c (Icc (-1) 1))
    (hi : InjOn c (Icc (-1) 1)) {I : Set F} (hI : IsCompact I) (hIc : IsPreconnected I)
    (hn : I.Nontrivial) (hsub : I ⊆ c '' Icc (-1) 1) :
    ∃ a b, a < b ∧ I = c '' Icc a b ∧ a ∈ Icc (-1 : ℝ) 1 ∧ b ∈ Icc (-1 : ℝ) 1 := by
  set d := invFunOn c (Icc (-1 : ℝ) 1)
  have hd : ContinuousOn d I := (continuousOn_invFunOn isCompact_Icc hc hi).mono hsub
  have hcd : ∀ x ∈ I, d x ∈ Icc (-1 : ℝ) 1 ∧ c (d x) = x := fun x hx =>
    ⟨invFunOn_mem (hsub hx), invFunOn_eq (hsub hx)⟩
  have hsub' : d '' I ⊆ Icc (-1) 1 := image_subset_iff.2 fun x hx => (hcd x hx).1
  have hcomp := hI.image_of_continuousOn hd
  have hconn : IsConnected (d '' I) := ⟨hn.nonempty.image d, hIc.image d hd⟩
  have heq := eq_Icc_csInf_csSup_of_connected_bdd_closed hconn hcomp.bddBelow hcomp.bddAbove
    hcomp.isClosed
  have hIeq : I = c '' (d '' I) := by
    rw [← image_comp]
    refine Subset.antisymm (fun x hx => ⟨x, hx, (hcd x hx).2⟩) ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [comp_apply, (hcd x hx).2]
    exact hx
  have hlt : sInf (d '' I) < sSup (d '' I) := by
    obtain ⟨x, hx, y, hy, hxy⟩ := hn
    by_contra! hle
    have h1 : (d '' I).Subsingleton := by
      rw [heq]
      exact subsingleton_Icc_of_ge hle
    exact hxy (by rw [← (hcd x hx).2, ← (hcd y hy).2,
      h1 (mem_image_of_mem d hx) (mem_image_of_mem d hy)])
  refine ⟨_, _, hlt, by rw [← heq]; exact hIeq, hsub' ?_, hsub' ?_⟩
  · exact hcomp.sInf_mem hconn.1
  · exact hcomp.sSup_mem hconn.1

end FurtherTheorems.GraphLikeBasis
