/-
Disjoint neighbourhoods of the surfaces of separated places.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Counting
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.ThinRegions

/-!
# Neighbourhoods of the surfaces

## Main result

* `FurtherProofs.PropertyP.IsSeparated.exists_nhds`: disjoint invariant neighbourhoods of the
  surfaces of separated places.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- **The surfaces of separated places** have disjoint invariant neighbourhoods. -/
theorem IsSeparated.exists_nhds {G : Type} [Group G] [Finite G] {q : G → ℍ[ℝ]} {Y : Piece G q}
    {l : List (Place Y)} (hl : IsSeparated l) {N : Fin l.length → Set Y} (hN : ∀ i, IsOpen (N i))
    (hGN : ∀ i (g : G), ∀ x ∈ N i, g • x ∈ N i) (hlN : ∀ i, (l.get i).zeros ⊆ N i) :
    ∃ U : Fin l.length → Set Y, (∀ i, IsOpen (U i) ∧ (l.get i).zeros ⊆ U i ∧
      (∀ (g : G), ∀ x ∈ U i, g • x ∈ U i) ∧ IsCompact (closure (U i)) ∧
        closure (U i) ⊆ N i) ∧ Pairwise fun i j => Disjoint (U i) (U j) := by
  have hd : Pairwise fun i j => Disjoint (l.get i).zeros (l.get j).zeros := fun i j hij =>
    hij.lt_or_gt.elim (List.pairwise_iff_get.1 hl i j) fun h =>
      (List.pairwise_iff_get.1 hl j i h).symm
  obtain ⟨V, hV, hVd⟩ := Pairwise.exists_mem_filter_of_disjoint
    (l := fun i => 𝓝ˢ (l.get i).zeros) fun i j hij => separatedNhds_iff_disjoint.1
      (SeparatedNhds.of_isCompact_isCompact (l.get i).isCompact (l.get j).isCompact (hd hij))
  choose U hU hlU hGU hUc hUN using fun i => exists_invariant_nhds (I := 𝓡 4)
    Y.isTwist.contMDiff_smul (l.get i).isCompact ((hN i).inter (isOpen_iInter_of_finite
      fun g : G => (isOpen_interior (s := V i)).preimage
        (Y.isTwist.contMDiff_smul g).continuous)) (fun x hx => ⟨hlN i hx, mem_iInter.2 fun g =>
          subset_interior_iff_mem_nhdsSet.2 (hV i) ⟨(l.get i).smul_mem g hx.1,
            ((l.get i).apply_smul g hx.1).trans hx.2⟩⟩) fun g x hx => ⟨hGN i g x hx.1,
              mem_iInter.2 fun g' => by
                show g' • g • x ∈ interior (V i)
                rw [← mul_smul]
                exact mem_iInter.1 hx.2 (g' * g)⟩
  have hUV : ∀ i, U i ⊆ V i := fun i x hx => interior_subset (by
    rw [← one_smul G x]
    exact mem_iInter.1 (hUN i (subset_closure hx)).2 1)
  exact ⟨U, fun i => ⟨hU i, hlU i, hGU i, hUc i, (hUN i).trans inter_subset_left⟩,
    fun i j hij => (hVd hij).mono (hUV i) (hUV j)⟩

end FurtherProofs.PropertyP
