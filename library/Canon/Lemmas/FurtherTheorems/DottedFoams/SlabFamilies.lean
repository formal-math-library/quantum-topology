/-
Families of diffeomorphisms of the slab: composition, reversal and local models.
-/
import Canon.Lemmas.GaugeAnalysis.FoamIsotopy.SlabFamily

/-!
# Families of diffeomorphisms of the slab

Families of diffeomorphisms of `[0, 1] × ℝ³` that fix the boundary can be composed and run
backwards, and each of their maps carries local models of a set to local models of its image.

## Main results

* `FurtherTheorems.DottedFoams.isSlabFamily_comp`, `isSlabFamily_reverse`: composition and reversal.
* `FurtherTheorems.DottedFoams.hasLocalModel_of_isSlabFamily`: local models are carried back.
-/

open scoped ContDiff
open Set

noncomputable section

namespace FurtherTheorems.DottedFoams

open InstantonWeb GaugeAnalysis.FoamIsotopy

variable {h k h' k' : ℝ × SpaceTime → SpaceTime}

/-- The family that does not move. -/
theorem isSlabFamily_id : IsSlabFamily (fun p => p.2) fun p => p.2 where
  smooth_left := contDiff_snd.contDiffOn
  smooth_right := contDiff_snd.contDiffOn
  mapsTo_left _ _ hq := hq
  mapsTo_right _ _ hq := hq
  left_inv _ _ _ := rfl
  right_inv _ _ _ := rfl
  fixed _ _ _ _ := rfl

/-- The composite of two families. -/
theorem isSlabFamily_comp (H' : IsSlabFamily h' k') (H : IsSlabFamily h k) :
    IsSlabFamily (fun p => h' (p.1, h p)) fun p => k (p.1, k' p) where
  smooth_left := H'.smooth_left.comp (contDiffOn_fst.prodMk H.smooth_left)
    fun p hp => ⟨mem_univ _, H.mapsTo_left p.1 _ hp.2⟩
  smooth_right := H.smooth_right.comp (contDiffOn_fst.prodMk H'.smooth_right)
    fun p hp => ⟨mem_univ _, H'.mapsTo_right p.1 _ hp.2⟩
  mapsTo_left s q hq := H'.mapsTo_left s _ (H.mapsTo_left s q hq)
  mapsTo_right s q hq := H.mapsTo_right s _ (H'.mapsTo_right s q hq)
  left_inv s q hq := by
    rw [H'.left_inv s _ (H.mapsTo_left s q hq), H.left_inv s q hq]
  right_inv s q hq := by
    rw [H.right_inv s _ (H'.mapsTo_right s q hq), H'.right_inv s q hq]
  fixed s q hq hb := by rw [H.fixed s q hq hb, H'.fixed s q hq hb]

/-- A family run backwards from its map at time one. -/
theorem isSlabFamily_reverse (H : IsSlabFamily h k) :
    IsSlabFamily (fun p => h (1 - p.1, k (1, p.2))) fun p => h (1, k (1 - p.1, p.2)) where
  smooth_left := H.smooth_left.comp ((contDiffOn_const.sub contDiffOn_fst).prodMk
    (H.smooth_right.comp (contDiffOn_const.prodMk contDiffOn_snd) fun _ hp => ⟨mem_univ _, hp.2⟩))
    fun p hp => ⟨mem_univ _, H.mapsTo_right 1 _ hp.2⟩
  smooth_right := H.smooth_left.comp (contDiffOn_const.prodMk (H.smooth_right.comp
    ((contDiffOn_const.sub contDiffOn_fst).prodMk contDiffOn_snd) fun _ hp => ⟨mem_univ _, hp.2⟩))
    fun p hp => ⟨mem_univ _, H.mapsTo_right _ _ hp.2⟩
  mapsTo_left s q hq := H.mapsTo_left _ _ (H.mapsTo_right 1 q hq)
  mapsTo_right s q hq := H.mapsTo_left 1 _ (H.mapsTo_right _ q hq)
  left_inv s q hq := by
    rw [H.left_inv _ _ (H.mapsTo_right 1 q hq), H.right_inv 1 q hq]
  right_inv s q hq := by
    rw [H.left_inv 1 _ (H.mapsTo_right _ q hq), H.right_inv _ q hq]
  fixed s q hq hb := by
    rw [H.symm.fixed 1 q hq hb, H.fixed _ q hq hb]

/-- A map of the family carries a set of events onto another exactly when it respects
membership. -/
theorem image_eq_iff (H : IsSlabFamily h k) {X Y : Set SpaceTime} (hX : X ⊆ Foam.slab)
    (hY : Y ⊆ Foam.slab) :
    (fun q => h (1, q)) '' X = Y ↔ ∀ q ∈ Foam.slab, h (1, q) ∈ Y ↔ q ∈ X := by
  constructor
  · rintro rfl q hq
    refine ⟨fun ⟨x, hx, e⟩ => ?_, fun hx => ⟨q, hx, rfl⟩⟩
    have e' := congrArg (fun y => k (1, y)) (show h (1, x) = h (1, q) from e)
    rw [H.left_inv 1 x (hX hx), H.left_inv 1 q hq] at e'
    exact e' ▸ hx
  · intro hm
    refine Subset.antisymm ?_ fun q hq => ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact (hm x (hX hx)).2 hx
    · refine ⟨k (1, q), (hm _ (H.mapsTo_right 1 q (hY hq))).1 ?_, H.right_inv 1 q (hY hq)⟩
      rwa [H.right_inv 1 q (hY hq)]

/-- The inner events stay inner. -/
theorem mapsTo_inner (H : IsSlabFamily h k) (s : ℝ) {q : SpaceTime} (hq : q.1 ∈ Ioo (0 : ℝ) 1) :
    (h (s, q)).1 ∈ Ioo (0 : ℝ) 1 := by
  have hs : q ∈ Foam.slab := ⟨Ioo_subset_Icc_self hq, mem_univ _⟩
  have hm := H.mapsTo_left s q hs
  by_contra hn
  have hb : (h (s, q)).1 = 0 ∨ (h (s, q)).1 = 1 := by
    by_contra! hb
    exact hn ⟨lt_of_le_of_ne hm.1.1 hb.1.symm, lt_of_le_of_ne hm.1.2 hb.2⟩
  have e := H.symm.fixed s _ hm hb
  rw [H.left_inv s q hs] at e
  exact hn (e ▸ hq)

/-- **Local models are carried back by the maps of the family.** -/
theorem hasLocalModel_of_isSlabFamily (H : IsSlabFamily h k) (s : ℝ) {X Y S : Set SpaceTime}
    (hXY : ∀ q ∈ Foam.slab, h (s, q) ∈ Y ↔ q ∈ X) {q : SpaceTime} (hq : q.1 ∈ Ioo (0 : ℝ) 1)
    (hm : HasLocalModel Y (h (s, q)) S) : HasLocalModel X q S := by
  have ho : IsOpen (Ioo (0 : ℝ) 1 ×ˢ (univ : Set Space)) := isOpen_Ioo.prod isOpen_univ
  have hsub : Ioo (0 : ℝ) 1 ×ˢ (univ : Set Space) ⊆ Foam.slab :=
    prod_mono Ioo_subset_Icc_self subset_rfl
  have hh : ContDiffOn ℝ ∞ (fun q => h (s, q)) (Ioo (0 : ℝ) 1 ×ˢ univ) :=
    H.smooth_left.comp (contDiffOn_const.prodMk contDiffOn_id) fun q hq => ⟨mem_univ _, hsub hq⟩
  have hk : ContDiffOn ℝ ∞ (fun q => k (s, q)) (Ioo (0 : ℝ) 1 ×ˢ univ) :=
    H.smooth_right.comp (contDiffOn_const.prodMk contDiffOn_id) fun q hq => ⟨mem_univ _, hsub hq⟩
  let e : OpenPartialHomeomorph SpaceTime SpaceTime :=
    { toFun := fun q => h (s, q)
      invFun := fun q => k (s, q)
      source := Ioo (0 : ℝ) 1 ×ˢ univ
      target := Ioo (0 : ℝ) 1 ×ˢ univ
      map_source' := fun q hq => ⟨mapsTo_inner H s hq.1, mem_univ _⟩
      map_target' := fun q hq => ⟨mapsTo_inner H.symm s hq.1, mem_univ _⟩
      left_inv' := fun q hq => H.left_inv s q (hsub hq)
      right_inv' := fun q hq => H.right_inv s q (hsub hq)
      open_source := ho
      open_target := ho
      continuousOn_toFun := hh.continuousOn
      continuousOn_invFun := hk.continuousOn }
  obtain ⟨φ, hp, h0, hs, ht, hφ⟩ := hm
  refine ⟨e.trans φ, ⟨⟨hq, mem_univ _⟩, hp⟩, h0, hs.comp (hh.mono inter_subset_left)
    fun x hx => hx.2, hk.comp (ht.mono inter_subset_left) fun x hx => hx.2, fun x hx => ?_⟩
  exact (hXY x (hsub hx.1)).symm.trans (hφ _ hx.2)

end FurtherTheorems.DottedFoams
