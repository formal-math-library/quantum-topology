/-
Charts of the pieces of a space cut along a closed set, when the pieces are pairs of pants.
-/
import Canon.Lemmas.FurtherTheory.SeamSystem.Pants
import Mathlib.Topology.Connected.LocallyConnected

/-!
# Pieces with given ends

An open set whose ends are finitely many disjoint half-open annuli falls into components.  A
component that is a sphere with three punctures has the chart of `exists_pantsChart` for those
annuli that lie in it.

## Main results

* `FurtherTheory.SeamSystem.exists_pieceChart`
-/

open Set Topology Surface Function

noncomputable section

namespace FurtherTheory.SeamSystem

/-- **Charts of the pieces.** -/
theorem exists_pieceChart {S : Type*} [TopologicalSpace S] [T2Space S] [LocallyConnectedSpace S]
    {V : Set S} (hV : IsOpen V) {y : S} (hy : y ∈ V)
    (hW : IsOfType (connectedComponentIn V y) 0 0 3)
    {J : Type*} [Finite J] {k : J → Circle × ℝ → S}
    (hk : ∀ j, ContinuousOn (k j) (univ ×ˢ Ioo 0 1)) (hi : ∀ j, InjOn (k j) (univ ×ˢ Ioo 0 1))
    (hm : ∀ j, MapsTo (k j) (univ ×ˢ Ioo 0 1) V)
    (hd : Pairwise fun i j => Disjoint (k i '' (univ ×ˢ Ioo 0 1)) (k j '' (univ ×ˢ Ioo 0 1)))
    (hleave : ∀ j, ∀ L ⊆ V, IsCompact L →
      ∃ δ > 0, ∀ z : Circle, ∀ t ∈ Ioo 0 δ, t < 1 → k j (z, t) ∉ L)
    (hcore : ∀ δ ∈ Ioc (0 : ℝ) 1, IsCompact (V \ ⋃ j, k j '' (univ ×ˢ Ioo 0 δ))) :
    ∃ e : ({0, 1}ᶜ : Set ℂ) ≃ₜ connectedComponentIn V y, ∀ j (z : Circle),
      ∀ t ∈ Ioo (0 : ℝ) (1 / 2), ∀ h : k j (z, t) ∈ connectedComponentIn V y,
        (e.symm ⟨_, h⟩ : ℂ).im = 0 ↔ (z : ℂ).im = 0 := by
  classical
  set W := connectedComponentIn V y
  let w₀ : W := ⟨y, mem_connectedComponentIn hy⟩
  -- an annulus that meets the component lies in it
  have hJ : ∀ j, ∀ q ∈ univ ×ˢ Ioo (0 : ℝ) 1, k j q ∈ W → MapsTo (k j) (univ ×ˢ Ioo 0 1) W := by
    intro j q hq hqW
    have h : IsPreconnected (k j '' (univ ×ˢ Ioo 0 1)) :=
      (isPreconnected_univ.prod isPreconnected_Ioo).image _ (hk j)
    have h' := h.subset_connectedComponentIn (mem_image_of_mem _ hq) (hm j).image_subset
    rw [← connectedComponentIn_eq hqW] at h'
    exact mapsTo_iff_image_subset.2 h'
  set J' := {j : J // MapsTo (k j) (univ ×ˢ Ioo 0 1) W}
  set k' : J' → Circle × ℝ → W := fun j q => if h : k j q ∈ W then ⟨_, h⟩ else w₀
  have hk' : ∀ (j : J') {q}, q ∈ univ ×ˢ Ioo (0 : ℝ) 1 → (k' j q : S) = k j q := fun j q hq => by
    simp only [k', dif_pos (j.2 hq)]
  have hsub : ∀ {δ : ℝ}, δ ≤ 1 → (univ : Set Circle) ×ˢ Ioo 0 δ ⊆ univ ×ˢ Ioo 0 1 := fun hδ =>
    prod_mono_right (Ioo_subset_Ioo_right hδ)
  obtain ⟨e, he⟩ := exists_pantsChart hW (k := k')
    (fun j => IsInducing.subtypeVal.continuousOn_iff.2 ((hk j).congr fun q hq => hk' j hq))
    (fun j q hq q' hq' h => hi j hq hq' (by rw [← hk' j hq, ← hk' j hq', h]))
    (fun i j hij => disjoint_left.2 (by
      rintro _ ⟨q, hq, rfl⟩ ⟨q', hq', h⟩
      refine disjoint_left.1 (hd (Subtype.val_injective.ne hij)) (mem_image_of_mem _ hq)
        ⟨q', hq', ?_⟩
      rw [← hk' i hq, ← hk' j hq', h]))
    (fun j L hL => by
      obtain ⟨δ, hδ, h⟩ := hleave j (Subtype.val '' L) (by
        rintro _ ⟨x, -, rfl⟩
        exact connectedComponentIn_subset _ _ x.2) (hL.image continuous_subtype_val)
      refine ⟨δ, hδ, fun z t ht ht1 hmem => h z t ht ht1 ⟨_, hmem, hk' j ⟨mem_univ _, ht.1, ht1⟩⟩⟩)
    (fun δ hδ => by
      rw [IsInducing.subtypeVal.isCompact_iff]
      have hO : IsOpen (⋃ x ∈ V \ W, connectedComponentIn V x) :=
        isOpen_biUnion fun x _ => hV.connectedComponentIn
      convert (hcore δ hδ).diff hO using 1
      ext x
      constructor
      · rintro ⟨w, hw, rfl⟩
        refine ⟨⟨connectedComponentIn_subset _ _ w.2, fun h => hw ?_⟩, fun h => ?_⟩
        · obtain ⟨j, q, hq, hqw⟩ := mem_iUnion.1 h
          exact mem_iUnion.2 ⟨⟨j, hJ j q (hsub hδ.2 hq) (hqw ▸ w.2)⟩, q, hq,
            Subtype.ext ((hk' _ (hsub hδ.2 hq)).trans hqw)⟩
        · obtain ⟨x, hx, hxw⟩ := mem_iUnion₂.1 h
          refine hx.2 ?_
          rw [show W = connectedComponentIn V x from
            (connectedComponentIn_eq w.2).trans (connectedComponentIn_eq hxw).symm]
          exact mem_connectedComponentIn hx.1
      · rintro ⟨⟨hxV, hxk⟩, hxO⟩
        have hxW : x ∈ W := by_contra fun h => hxO
          (mem_iUnion₂.2 ⟨x, ⟨hxV, h⟩, mem_connectedComponentIn hxV⟩)
        refine ⟨⟨x, hxW⟩, fun h => hxk ?_, rfl⟩
        obtain ⟨j, q, hq, hqx⟩ := mem_iUnion.1 h
        exact mem_iUnion.2 ⟨j, q, hq, by rw [← hk' j (hsub hδ.2 hq), hqx]⟩)
  refine ⟨e, fun j z t ht h => ?_⟩
  have hq : ((z, t) : Circle × ℝ) ∈ univ ×ˢ Ioo (0 : ℝ) 1 := ⟨mem_univ _, ht.1, by linarith [ht.2]⟩
  have h' := he ⟨j, hJ j _ hq h⟩ z t ht
  rwa [show k' ⟨j, hJ j _ hq h⟩ (z, t) = ⟨_, h⟩ from Subtype.ext (hk' _ hq)] at h'

end FurtherTheory.SeamSystem
