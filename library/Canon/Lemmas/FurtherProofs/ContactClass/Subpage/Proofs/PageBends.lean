/-
Bends off a page moved into the region of the basepoint.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.Proofs.OffBends
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.Proofs.StabilisedPage
import Canon.Lemmas.FurtherProofs.LightFloer.FloerAnalysis.INV.FreeJoined
import Canon.Lemmas.FurtherProofs.LightFloer.FloerAnalysis.INV.PointsJoined

/-!
# Bends off a page

When there is room on the surface of a stage off a closed set, a bend off this set is moved, by an
isotopy that rests on the set, to one whose chart meets the surface in the region of the basepoint.

## Main results

* `FurtherProofs.ContactClass.IsFreeOff.exists_clearBend`: the moved bend.
-/

open Set Filter Function Metric Topology FloerAnalysis HeegaardFloer Bridge.Stable
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Canon.ClosedOrientedManifold 3} {A : MOV.Stage M} {K V : Set M.carrier}

/-- **Bends off a closed set are moved into the region of the basepoint**, when there is room off
this set. -/
theorem IsFreeOff.exists_clearBend (hside : MOV.IsSide A.side) (hK : IsClosed K)
    {m : Fin A.diagram.k} (h : IsFreeOff K (range A.map)
      (range fun i => range (A.map ∘ A.diagram.lower i))
      (range fun i => range (A.map ∘ A.diagram.upper i)) (A.map (A.diagram.w m)))
    (hV : HandleCalculus.IsBendOff K A.side V) :
    ∃ (V' : Set M.carrier) (ψ : OpenPartialHomeomorph M.carrier (EuclideanSpace ℝ (Fin 3)))
      (H : ℝ → M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier), MOV.IsBendChart K A.side V' ψ ∧
      (∀ a, A.map a ∈ ψ.source → a ∈ connectedComponentIn
        (⋃ j, range (A.diagram.lower j) ∪ range (A.diagram.upper j))ᶜ (A.diagram.w m)) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun a : ℝ × M.carrier => H a.1 a.2) ∧
      (∀ q, H 0 q = q) ∧ (∀ τ, ∀ q ∈ K, H τ q = q) ∧ H 1 '' V' = V := by
  obtain ⟨N, hN⟩ := hside
  have hflat : IsFlatSide A.side := (isFlatSide_lowSide N).of_isFlowMovable hN
  have he := A.placed.isEmbedding
  have hKo : IsOpen (A.map ⁻¹' K)ᶜ := (hK.preimage he.continuous).isOpen_compl
  have hcl := fun i => (A.diagram.isClosed_circles i).1
  have hcu := fun i => (A.diagram.isClosed_circles i).2
  obtain ⟨h1, -, -, -, p, hp, hj⟩ := (isFreeOff_range_iff he).1 h
  -- the surface is connected off the set
  have hS : IsPreconnected (A.map ⁻¹' K)ᶜ := by
    rw [compl_union] at h1
    refine h1.subset_closure inter_subset_left ?_
    have hd : Dense (⋃ i, range (A.diagram.lower i))ᶜ :=
      (INV.dense_compl_marks' A.diagram).mono <| by
        rw [compl_subset_compl]
        exact subset_union_left.trans subset_union_left
    exact hd.open_subset_closure_inter hKo
  -- the piece
  set L : Set A.diagram.Surface := ⋃ j, range (A.diagram.lower j) ∪ range (A.diagram.upper j)
  have hL : IsClosed L := isClosed_iUnion_of_finite fun j => (hcl j).union (hcu j)
  have : LocallyConnectedSpace A.diagram.Surface := ChartedSpace.locallyConnectedSpace ℂ _
  set C : Set A.diagram.Surface := connectedComponentIn Lᶜ (A.diagram.w m)
  have hC : IsOpen C := hL.isOpen_compl.connectedComponentIn
  have hW : (C ∩ (A.map ⁻¹' K)ᶜ).Nonempty := by
    rw [← iUnion_union_distrib] at hj
    have hpC : p ∈ C := (isPathConnected_pathComponentIn hj.source_mem).isConnected.isPreconnected
      |>.subset_connectedComponentIn (mem_pathComponentIn_self hj.source_mem)
        (pathComponentIn_subset.trans fun x hx => hx.2) hj
    exact mem_closure_iff.1 hp C hC hpC
  obtain ⟨V', ψ, H, hψ, hψW, hH⟩ := exists_clearBend_off hK he A.placed.range_eq hflat.2 hS hV
    (hC.inter hKo) hW (disjoint_compl_left.mono_left inter_subset_right)
  exact ⟨V', ψ, H, hψ, fun a ha => (hψW a ha).1, hH⟩

end FurtherProofs.ContactClass

end
