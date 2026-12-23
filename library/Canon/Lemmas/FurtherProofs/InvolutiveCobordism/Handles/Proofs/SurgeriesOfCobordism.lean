/-
A homology cobordism as surgeries on framed zero-spheres and on framed knots.
-/
import Canon.Lemmas.CWComplex.CircleReal
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Frame.Proofs.Trace.TwoHandleTrace
import Canon.Lemmas.FurtherProofs.InvolutiveCobordism.Handles.Proofs.HandleCount
import Canon.Lemmas.FurtherProofs.InvolutiveCobordism.Handles.Proofs.SurgerySequences
import Canon.Lemmas.FurtherProofs.InvolutiveCobordism.Proofs.HomologyCobordismCut

/-!
# Homology cobordisms as surgeries

A bordism with handles of index one and two which has, like its incoming end, no homology of degree
one and two over a field has as many two-handles as one-handles.  So a homology cobordism of
integral homology spheres, cut between its handles, leads from either end to one three-manifold by
surgeries on framed zero-spheres followed by as many surgeries on framed knots.

## Main results

* `FurtherProofs.InvolutiveCobordism.exists_isSurgerySequence`: a bordism with handles of index
  one and two.
* `FurtherProofs.InvolutiveCobordism.exists_surgeries_of_areHomologyCobordant`: a homology
  cobordism.
-/

open scoped Manifold ContDiff
open Set AlgebraicTopology FurtherProofs.RibbonDiagrams
open FurtherProofs.DInvariant.FloerAnalysis
open FurtherProofs.DInvariant

noncomputable section

namespace FurtherProofs.InvolutiveCobordism

/-- A path-connected space without homology of degree one and two over a field has alternating sum
one, and finite homology up to degree two. -/
theorem lowEuler_eq_one (K : Type) [Field K] {X : Type} [TopologicalSpace X] [PathConnectedSpace X]
    (h : ∀ k ∈ ({1, 2} : Set ℕ), Subsingleton ((singularChainComplexB K X).homology k)) :
    (∀ k ≤ 2, Module.Finite K ((singularChainComplexB K X).homology k)) ∧ lowEuler K X = 1 := by
  have h₁ := h 1 (Or.inl rfl)
  have h₂ := h 2 (Or.inr rfl)
  let b := pointClassBasisOfPathConnected K Unit (Classical.arbitrary X)
  refine ⟨fun k hk => ?_, ?_⟩
  · obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    exacts [.of_basis b, inferInstance, inferInstance]
  · rw [lowEuler, Module.finrank_eq_card_basis b, Module.finrank_zero_of_subsingleton,
      Module.finrank_zero_of_subsingleton]
    rfl

/-- **One-handles followed by as many two-handles.**  A bordism with handles of index one and two
from a connected three-manifold, both without homology of degree one and two over a field, leads to
its outgoing end by surgeries on framed zero-spheres and as many surgeries on framed knots. -/
theorem exists_isSurgerySequence (K : Type) [Field K] {M N : BordismB.ClosedOrientedManifold 3}
    {W : BordismB M N} [ConnectedSpace M.carrier]
    (hM : ∀ k ∈ ({1, 2} : Set ℕ), Subsingleton ((singularChainComplexB K M.carrier).homology k))
    (hW : ∀ k ∈ ({1, 2} : Set ℕ), Subsingleton ((singularChainComplexB K W.carrier).homology k))
    (h : HasHandlesIn W {1, 2}) :
    ∃ (Z : BordismB.ClosedOrientedManifold 3) (k : ℕ), IsSurgerySequence IsOneHandleSurgery k M Z ∧
      IsSurgerySequence IsTwoHandleSurgery k Z N := by
  obtain ⟨F₀, hF₀⟩ := h
  have : ConnectedSpace N.carrier := connectedSpace_outEnd F₀ hF₀
  have : ConnectedSpace W.carrier := FloerTheory.NegativeDefinite.connectedSpace_of_indices W F₀
    fun x hx => by rcases hF₀ x hx with h | h <;> rw [h] <;> norm_num
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ (3 + 1)) W.carrier
  have : PathConnectedSpace W.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M.carrier
  have : PathConnectedSpace M.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨F, c, hc₀, hc₁, hF⟩ := exists_separated F₀ hF₀
  -- as many handles of index one as of index two
  set C := {x | Manifold.IsCriticalPoint (𝓡∂ 4) F.toFun x} with hC
  have hfin : C.Finite := BordismPresentation.finite_setOf_isCriticalPoint F.contMDiff_toFun
    F.nondegenerate
  have hval : ∀ x ∈ C, F.toFun x ∈ Ioo (0 : ℝ) 1 := fun x hx => apply_mem_Ioo F
    (ModelWithCorners.disjoint_interior_boundary.notMem_of_mem_left (F.isInteriorPoint x hx))
  set A := C ∩ {x | F.toFun x ∈ Ioo 0 c}
  set B := C ∩ {x | F.toFun x ∈ Ioo c 1}
  have hA : ∀ x ∈ A, Manifold.morseIndexB (𝓡∂ 4) F.toFun x = 1 := fun x hx =>
    ((hF x hx.1).resolve_right fun h => lt_asymm h.2 hx.2.2).1
  have hB : ∀ x ∈ B, Manifold.morseIndexB (𝓡∂ 4) F.toFun x = 2 := fun x hx =>
    ((hF x hx.1).resolve_left fun h => lt_asymm h.2 hx.2.1).1
  have hAB : A.ncard = B.ncard := by
    obtain ⟨hM, eM⟩ := lowEuler_eq_one K hM
    have e := lowEuler_carrier K F (fun x hx => (hF x hx).imp And.left And.left) hM
    have hCAB : C = A ∪ B := Subset.antisymm (fun x hx => (hF x hx).imp
      (fun h => ⟨hx, (hval x hx).1, h.2⟩) fun h => ⟨hx, h.2, (hval x hx).2⟩)
      (union_subset inter_subset_left inter_subset_left)
    have hd : Disjoint A B := disjoint_left.2 fun x hx hx' => lt_asymm hx.2.2 hx'.2.1
    have hsum : ∀ {S : Set W.carrier} {i : ℕ}, S ⊆ C →
        (∀ x ∈ S, Manifold.morseIndexB (𝓡∂ 4) F.toFun x = i) →
        ∑ᶠ x ∈ S, (-1 : ℤ) ^ Manifold.morseIndexB (𝓡∂ 4) F.toFun x = S.ncard * (-1) ^ i := by
      intro S i hS hi
      rw [finsum_mem_congr rfl fun x hx => by rw [hi x hx],
        finsum_mem_eq_finite_toFinset_sum _ (hfin.subset hS), Finset.sum_const, nsmul_eq_mul,
        ncard_eq_toFinset_card _ (hfin.subset hS)]
    rw [(lowEuler_eq_one K hW).2, eM, ← hC, hCAB, finsum_mem_union hd
      (hfin.subset inter_subset_left) (hfin.subset inter_subset_left),
      hsum (S := A) inter_subset_left hA, hsum (S := B) inter_subset_left hB] at e
    omega
  -- the two parts
  obtain ⟨L, W₁, W₂, j₁, j₂, F₁, F₂, hG, hr₁, hr₂, hC₁, hI₁, hC₂, hI₂⟩ :=
    F.exists_isGluing_of_regular hc₀ hc₁ fun x e hx => by
      rcases hF x hx with h | h
      exacts [h.2.ne e, h.2.ne' e]
  have hF₁ : ∀ w, Manifold.IsCriticalPoint (𝓡∂ 4) F₁.toFun w →
      Manifold.morseIndexB (𝓡∂ 4) F₁.toFun w = 1 := fun w hw => (hI₁ w hw).trans (hA _ (hC₁.le hw))
  have hF₂ : ∀ w, Manifold.IsCriticalPoint (𝓡∂ 4) F₂.toFun w →
      Manifold.morseIndexB (𝓡∂ 4) F₂.toFun w = 2 := fun w hw => (hI₂ w hw).trans (hB _ (hC₂.le hw))
  have : ConnectedSpace L.carrier := connectedSpace_outEnd F₁ fun w hw => Or.inl (hF₁ w hw)
  refine ⟨L, A.ncard, isSurgerySequence_of_single (Or.inl rfl)
    (fun F hF h => isOneHandleSurgery_of_ncard F hF h) F₁ hF₁ ?_,
    isSurgerySequence_of_single (Or.inr rfl) (fun F hF h => ?_) F₂ hF₂ ?_⟩
  · rw [hC₁]
    exact ncard_preimage_of_injective_subset_range hG.injective_left
      fun x hx => hr₁ ▸ hx.2.2.le
  · obtain ⟨K, T, hT, hN, -⟩ :=
      FloerTheory.NegativeDefinite.exists_trace_of_hasTwoHandles _ ⟨F, hF, h⟩
    exact ⟨inferInstance, K, T, hT, hN⟩
  · rw [hC₂, hAB]
    exact ncard_preimage_of_injective_subset_range hG.injective_right
      fun x hx => hr₂ ▸ hx.2.1.le

/-- **A homology cobordism as surgeries.**  The ends of a homology cobordism lead to one connected
three-manifold without classes of degree one modulo two, each by surgeries on framed zero-spheres
followed by as many surgeries on framed knots. -/
theorem exists_surgeries_of_areHomologyCobordant {Y₀ Y₁ : BordismB.ClosedOrientedManifold 3}
    (h₀ : Manifold3.IsIntegralHomologySphere (𝓡 3) Y₀.carrier)
    (h₁ : Manifold3.IsIntegralHomologySphere (𝓡 3) Y₁.carrier)
    (h : Manifold.AreHomologyCobordant ℤ Y₀.orientation Y₁.orientation) :
    ∃ (M Z₀ Z₁ : BordismB.ClosedOrientedManifold 3) (k l : ℕ), ConnectedSpace M.carrier ∧
      Subsingleton (singularCohomologyB (ZMod 2) M.carrier (ZMod 2) 1) ∧
      IsSurgerySequence IsOneHandleSurgery k Y₀ Z₀ ∧ IsSurgerySequence IsTwoHandleSurgery k Z₀ M ∧
      IsSurgerySequence IsOneHandleSurgery l Y₁ Z₁ ∧
      IsSurgerySequence IsTwoHandleSurgery l Z₁ M := by
  obtain ⟨M, W₀, W₁, hM, hM₁, ⟨hI₀, hW₀⟩, hI₁, hW₁⟩ := exists_oneTwo_bordisms h₀ h₁ h
  have hY : ∀ {Y : BordismB.ClosedOrientedManifold 3},
      Manifold3.IsIntegralHomologySphere (𝓡 3) Y.carrier → ∀ k ∈ ({1, 2} : Set ℕ),
        Subsingleton ((singularChainComplexB (ZMod 2) Y.carrier).homology k) := by
    intro Y hY k hk
    have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) Y.carrier
    have : PathConnectedSpace Y.carrier := pathConnectedSpace_iff_connectedSpace.2 hY.2.2.2.2.1
    obtain ⟨h₁, h₂⟩ := subsingleton_singularCohomologyB_of_acyclic (ZMod 2) hY.2.2.2.2.2
      (subsingleton_homology_two hY)
    rcases hk with rfl | rfl <;> exact subsingleton_homology (ZMod 2) _
  have : ConnectedSpace Y₀.carrier := h₀.2.2.2.2.1
  have : ConnectedSpace Y₁.carrier := h₁.2.2.2.2.1
  obtain ⟨Z₀, k, hk, hk'⟩ := exists_isSurgerySequence (ZMod 2) (hY h₀) hW₀ hI₀
  obtain ⟨Z₁, l, hl, hl'⟩ := exists_isSurgerySequence (ZMod 2) (hY h₁) hW₁ hI₁
  exact ⟨M, Z₀, Z₁, k, l, hM, hM₁, hk, hk', hl, hl'⟩

end FurtherProofs.InvolutiveCobordism

end
