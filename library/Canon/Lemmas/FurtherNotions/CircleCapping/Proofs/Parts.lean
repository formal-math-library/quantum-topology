/-
Isotopies relative to half discs, collars and some components.
-/
import Canon.Lemmas.FurtherNotions.CircleCapping.Closing
import Canon.Lemmas.FurtherNotions.CircleCapping.Proofs.Isotopy
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.CappedParts

/-!
# Isotopies relative to half discs, collars and components

Families of isotopies of a capped surface relative to half discs, collars and some of the components
extend, if no other component is a disc or an annulus without half discs.

## Main results

* `FurtherNotions.CircleCapping.IsCollars.hasExtensions_union`
-/

open Set Function Topology TopologicalSpace Manifold StatementNotions.OpenModuli BordismB
open scoped ContDiff unitInterval

noncomputable section

namespace FurtherNotions.CircleCapping

variable {ι κ : Type} {M : CappedSurface ι} {s : κ → ι} {r R : ℝ} {c : κ → Cylinder → M.carrier}
  [Finite ι] [Finite κ]

/-- **Families of isotopies** relative to half discs, collars and components extend. -/
theorem IsCollars.hasExtensions_union (hc : IsCollars M s r R c) (hr : 0 < r) (hR : r < R)
    (hb : ∀ x : M.carrier, (connectedComponent x ∩ (𝓡∂ 2).boundary M.carrier).Nonempty)
    {E : Set M.carrier} (hE : IsClopen E) (hE' : ∀ i y, M.cap i y ∉ E)
    (h : ∀ x ∉ E, (∃ i, M.cap i ((𝓡∂ 2).symm 0) ∈ connectedComponent x) ∨
      IsEmpty (connectedComponent x ≃ₜ Metric.closedBall (0 : ℂ) 1) ∧
        IsEmpty (connectedComponent x ≃ₜ Circle × I)) :
    (smoothIsotopyGroup (𝓡∂ 2) (discs M r ∪ low c 1 ∪ E)).HasExtensions := by
  let U : Opens M.carrier := ⟨Eᶜ, hE.compl.isOpen⟩
  have hU : IsClosed (U : Set M.carrier) := hE.compl.isClosed
  have hcap : ∀ i, range (M.cap i) ⊆ U := fun i => range_subset_iff.2 (hE' i)
  have hval : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ ((↑) : U → M.carrier) :=
    isLocalDiffeomorph_subtype_val U
  have := preconnectedSpace_cylinder
  have hcU : ∀ k z, c k z ∈ U := fun k => by
    obtain ⟨y, hy⟩ := hc.exists_cap_eq hr k
    exact forall_mem_of_preconnectedSpace hU (hc.isLocalDiffeomorph k).contMDiff.continuous
      (hy ▸ hE' _ _)
  let c' : κ → Cylinder → U := fun k z => ⟨c k z, hcU k z⟩
  have hcl : ∀ k, IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ (c' k) := fun k z =>
    isLocalDiffeomorphAt_of_comp_left Subtype.val_injective (hval _) (hc.isLocalDiffeomorph k z)
  have hc' : IsCollars (M.part hU) (fun k => ⟨s k, hcap _⟩) r R c' :=
    { isLocalDiffeomorph := hcl
      injective := fun k z w h => hc.injective k (congrArg Subtype.val h)
      preserves := fun k z => .of_comp_left (M.orientation.restrictOpens_preserves U _)
        (hc.preserves k z) ((hval _).mdifferentiableAt (by simp))
        ((hcl k z).mdifferentiableAt (by simp))
      disjoint := fun k k' hk => disjoint_left.2 fun _ ⟨z, hz⟩ ⟨w, hw⟩ =>
        disjoint_left.1 (hc.disjoint hk) ⟨z, congrArg Subtype.val hz⟩ ⟨w, congrArg Subtype.val hw⟩
      subset := by
        rintro k _ ⟨y, hy, rfl⟩
        obtain ⟨z, hz, hzy⟩ := hc.subset k ⟨y, hy, rfl⟩
        exact ⟨z, hz, Subtype.ext hzy⟩
      notMem := fun k i hi y hy ⟨z, hz⟩ => hc.notMem k i.1
        (fun ⟨k', hk'⟩ => hi ⟨k', Subtype.ext hk'⟩) y hy ⟨z, congrArg Subtype.val hz⟩ }
  have hK : ((↑) : U → M.carrier) ⁻¹' (discs M r ∪ low c 1 ∪ E) =
      discs (M.part hU) r ∪ low c' 1 := by
    ext x
    constructor
    · rintro ((hx | hx) | hx)
      · obtain ⟨i, y, hy, hyx⟩ := mem_iUnion.1 hx
        exact .inl (mem_iUnion.2 ⟨⟨i, hcap i⟩, y, hy, Subtype.ext hyx⟩)
      · obtain ⟨k, z, hz, hzx⟩ := mem_iUnion.1 hx
        exact .inr (mem_iUnion.2 ⟨k, z, hz, Subtype.ext hzx⟩)
      · exact absurd hx x.2
    · rintro (hx | hx)
      · obtain ⟨i, y, hy, hyx⟩ := mem_iUnion.1 hx
        exact .inl (.inl (mem_iUnion.2 ⟨i, y, hy, congrArg Subtype.val hyx⟩))
      · obtain ⟨k, z, hz, hzx⟩ := mem_iUnion.1 hx
        exact .inl (.inr (mem_iUnion.2 ⟨k, z, hz, congrArg Subtype.val hzx⟩))
  have himg : ∀ x : U, ((↑) : U → M.carrier) '' connectedComponent x =
      connectedComponent (x : M.carrier) := fun x => image_connectedComponent_of_subset .subtypeVal
      ((IsClopen.connectedComponent_subset ⟨hU, U.isOpen⟩ x.2).trans Subtype.range_coe.ge)
  refine (hasExtensions_preimage_iff Subtype.val_injective hval ?_).1 (hK ▸ hc'.hasExtensions hr hR
    (fun x => ?_) fun x => ?_)
  · rw [Subtype.range_coe]
    exact (compl_compl E).subset.trans (interior_maximal subset_union_right hE.isOpen)
  · obtain ⟨_, h1, h2⟩ := hb (Subtype.val (p := (· ∈ U)) x)
    obtain ⟨y, hy, rfl⟩ := (himg x).ge h1
    exact ⟨y, hy, ((hval y).isBoundaryPoint_iff (by simp)).2 h2⟩
  · rcases h _ x.2 with ⟨i, hi⟩ | ⟨h1, h2⟩
    · obtain ⟨y, hy, hyi⟩ := (himg x).ge hi
      exact .inl ⟨⟨i, hcap i⟩, (Subtype.ext hyi : y = (M.part hU).cap ⟨i, hcap i⟩ _) ▸ hy⟩
    · let φ := (IsEmbedding.subtypeVal.homeomorphImage _).trans (Homeomorph.setCongr (himg x))
      exact .inr ⟨⟨fun g => h1.false (φ.symm.trans g)⟩, ⟨fun g => h2.false (φ.symm.trans g)⟩⟩

end FurtherNotions.CircleCapping
