/-
Holes which are replaced by exchanging a part of a twisted space.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.LiftedPlaces
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.MoveHoles
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Slide

/-!
# Holes of an exchanged part

If every twisted space which contains a cylinder with holes can be changed in a part of the
cylinder, so that it contains the cylinder with other holes, then the first holes can be replaced by
the other ones.  The insertions before the holes do not change, and the places of the other ones are
cut down so that they do not meet the part which is exchanged.

## Main results

* `FurtherProofs.PropertyP.Place.exists_isImage`: images of places.
* `FurtherProofs.PropertyP.HoledCylinder.IsReplaceable.replaces`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

section Piece

variable {G : Type} [Group G] {q : G → ℍ[ℝ]} {X Y : Piece G q} {f : X → Y}

/-- The image of a place under an embedding of an open subset. -/
theorem Place.exists_isImage {U : Set X} (hf : Piece.IsPartOn f U) {p : Place X}
    (hp : p.region ⊆ U) : ∃ p' : Place Y, p.IsImage f p' := by
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨⟨∅, 0, isOpen_empty, fun _ _ h => h.elim, fun _ _ h => h.elim, fun _ h => h.elim,
      by simp⟩, by simp [eq_empty_of_isEmpty], fun x => (hX.false x).elim⟩
  obtain ⟨h, hh, h1⟩ := (hf.mono p.isOpen_region (fun g x hx => p.smul_mem g hx) hp).exists_inverse
  have h2 : MapsTo h (f '' p.region) p.region := by
    rintro _ ⟨x, hx, rfl⟩
    rwa [h1 x hx]
  refine ⟨⟨f '' p.region, p.toFun ∘ h, hh.isOpen, fun g _ hy => hh.smul_mem g hy, fun g y hy => ?_,
    p.contMDiffOn.comp hh.contMDiffOn h2, ?_⟩, rfl, fun x hx => congrArg p.toFun (h1 x hx)⟩
  · rw [Function.comp_apply, hh.map_smul g hy, p.apply_smul g (h2 hy), Function.comp_apply]
  · have h3 : {y | y ∈ f '' p.region ∧ (p.toFun ∘ h) y = 0} = f '' p.zeros := by
      ext y
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, h0⟩
        exact ⟨x, ⟨hx, (congrArg p.toFun (h1 x hx)).symm.trans h0⟩, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨mem_image_of_mem f hx.1, (congrArg p.toFun (h1 x hx.1)).trans hx.2⟩
    rw [h3]
    exact p.isCompact.image_of_continuousOn
      ((hf.contMDiffOn.continuousOn.mono hp).mono fun x hx => hx.1)

theorem isSeparated_iff_pairwise_map {l : List (Place X)} :
    IsSeparated l ↔ (l.map Place.zeros).Pairwise Disjoint := List.pairwise_map.symm

end Piece

/-- **Places are cut down** to an open subset which contains their surfaces, and mapped by an
embedding of this subset. -/
theorem IsInvariant.exists_isImage {n : Counting} (hn : IsInvariant n) {X : TwistedSpace}
    (hX : X.IsConnected) {Y : Piece (Fin 2 → ℤˣ) pairTwist} {f : X.toPiece → Y} {U : Set X.toPiece}
    (hf : Piece.IsPartOn f U) {l : List (Place X.toPiece)} (hl : ∀ p ∈ l, p.zeros ⊆ U) :
    ∃ (l₀ : List (Place X.toPiece)) (l' : List (Place Y)), List.Forall₂ (Place.IsImage f) l₀ l' ∧
      (∀ p ∈ l₀, p.region ⊆ U) ∧ l₀.map Place.zeros = l.map Place.zeros ∧
      l'.map Place.zeros = l.map (fun p => f '' p.zeros) ∧
      ∀ m, IsSeparated (m ++ l) → n X (m ++ l₀) = n X (m ++ l) := by
  induction l with
  | nil => exact ⟨[], [], .nil, by simp, rfl, rfl, fun _ _ => rfl⟩
  | cons p l ih =>
    obtain ⟨hp, hl⟩ := List.forall_mem_cons.1 hl
    obtain ⟨l₀, l', h1, h2, h3, h4, h5⟩ := ih hl
    have h6 : {x | x ∈ p.region ∩ U ∧ p.toFun x = 0} = p.zeros :=
      Subset.antisymm (fun x hx => ⟨hx.1.1, hx.2⟩) fun x hx => ⟨⟨hx.1, hp hx⟩, hx.2⟩
    let r := Slab.restrictPlace p (p.isOpen_region.inter hf.isOpen)
      (fun g x hx => ⟨p.smul_mem g hx.1, hf.smul_mem g hx.2⟩) inter_subset_left (h6 ▸ p.isCompact)
    have hr : r.zeros = p.zeros := h6
    obtain ⟨p', hp'⟩ := Place.exists_isImage hf (p := r) inter_subset_right
    refine ⟨r :: l₀, p' :: l', .cons hp' h1, List.forall_mem_cons.2 ⟨inter_subset_right, h2⟩,
      by rw [List.map_cons, List.map_cons, hr, h3], by
        rw [List.map_cons, List.map_cons, hp'.zeros_eq, hr, h4], fun m hm => ?_⟩
    have hs : ∀ p' : Place X.toPiece, IsSeparated (m ++ p' :: l) ↔ IsSeparated (p' :: (m ++ l)) :=
      fun p' => List.Perm.pairwise_iff (fun h => h.symm) List.perm_middle
    have h7 := (hs p).1 hm
    have h8 : IsSeparated (r :: (m ++ l)) := by
      rw [IsSeparated, List.pairwise_cons, hr]
      exact List.pairwise_cons.1 h7
    have h9 := (hs r).2 h8
    rw [List.append_cons, h5 _ (by rwa [← List.append_cons]), ← List.append_cons,
      hn.perm hX h9 List.perm_middle, hn.perm hX hm List.perm_middle]
    exact hn.move hX h8 h7 (Place.isMove_of_eqOn r.isOpen_region (fun g _ hx => r.smul_mem g hx)
      (subset_inter subset_rfl inter_subset_left)
      (union_subset (fun _ hx => hx.1) fun _ hx => (hr.symm.subset hx).1) fun _ _ => rfl)

namespace HoledCylinder

variable {n : Counting} {C : HoledCylinder} {F F' : ℝ × C → ℂ}

/-- **Holes are replaced by exchanging a part of the cylinder** after the time zero. -/
theorem IsReplaceable.replaces [CompactSpace C] (hn : IsInvariant n)
    {hF : ContMDiffOn (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ F C.region}
    (hF' : ContMDiffOn (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ F' C.region) {K : Set (ℝ × C)}
    (hK : K ⊆ Ioo (0 : ℝ) 1 ×ˢ univ) (h' : (C.withHole F' hF').IsClear)
    (h : (C.withHole F hF).IsReplaceable n F' K) : C.Replaces n F F' := by
  intro _ hC v hv hv1 X j hj l hX hl hlj
  obtain ⟨X', j', Z, ι, c, hj', hX', hZ, hc, h1⟩ := h hF' hv hv1 hj hX
  have hι := hZ.isPartOn
  have hZj : ∀ {x}, x ∈ Z → x ∈ range j := fun h => image_subset_range _ _ (hZ.subset_image h)
  have hlZ : ∀ p ∈ l, p.zeros ⊆ Zᶜ := fun p hp x hx h => disjoint_left.1 (hlj p hp) hx (hZj h)
  obtain ⟨l₀, l', h2, h3, h4, h5, h6⟩ := hn.exists_isImage hX hι hlZ
  have h7 : ∀ p ∈ l₀, Disjoint p.zeros (range j) := fun p hp => by
    obtain ⟨r, hr, hrp⟩ := List.mem_map.1 (h4 ▸ List.mem_map_of_mem (f := Place.zeros) hp)
    exact hrp ▸ hlj r hr
  refine ⟨hF', h', X', j', hj', l', c, hX', ?_, fun p hp => ?_, hc, fun w => ?_⟩
  · rw [isSeparated_iff_pairwise_map, h5, List.pairwise_map]
    exact hl.imp_of_mem fun hp hp' h => h.image hι.injOn (hlZ _ hp) (hlZ _ hp')
  · obtain ⟨r, hr, hrp⟩ := List.mem_map.1 (h5 ▸ List.mem_map_of_mem (f := Place.zeros) hp)
    rw [← hrp]
    refine disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hZ.notMem_range (disjoint_left.1 (hlj r hr) hx)
  · let C₁ := C.withHole F hF
    have hK' : ∀ {p : ℝ × C}, p.1 < 0 → p ∉ K := fun hp h => hp.not_gt (hK h).1.1
    have hS : ∀ {p : Place X.toPiece}, p ∈ earlyPlaces hC hj.isPart w →
        Disjoint p.region (j '' (C₁.base ⁻¹' K)) := fun hp => by
      rw [Slab.region_of_mem_places hp]
      refine Disjoint.image (disjoint_left.2 fun x hx => ?_) hj.isPart.injective.injOn
        (subset_univ _) (subset_univ _)
      exact hK' hx.2
    have hs : ∀ {l : List (Place X.toPiece)}, IsSeparated l →
        (∀ p ∈ l, Disjoint p.zeros (range j)) → IsSeparated (earlyPlaces hC hj.isPart w ++ l) :=
      fun hl hlj => Slab.isSeparated_places hl fun p hp x hx hxS =>
        (disjoint_left.1 (hlj p hp) hx (image_subset_range _ _ hxS)).elim
    have hl₀ : IsSeparated l₀ :=
      isSeparated_iff_pairwise_map.2 (h4 ▸ isSeparated_iff_pairwise_map.1 hl)
    have h8 := forall₂_isImage_places (C := C₁) hC h' hj.isPart hj'.isPart
      (fun g x hx => hι.map_smul g fun h => ?_) (fun x y hxy hx => hZ.apply_eq hxy (hK' hx)) w
    · refine (h1 _ _ (hs hl₀ h7) (fun p hp => ?_) (List.rel_append h8 h2)).trans
        (congrArg (fun k : ℤ => c * (k : ℚ)) (h6 _ (hs hl hlj)))
      rcases List.mem_append.1 hp with hp | hp
      · exact ⟨(hS hp).mono_left fun x hx => hx.1, (hS hp).mono_right hZ.subset_image⟩
      · exact ⟨(h7 p hp).mono_right (image_subset_range _ _),
          disjoint_left.2 fun x hx => h3 p hp hx⟩
    · obtain ⟨x', hx', h9⟩ := hZ.subset_image h
      exact hK' hx (hj.isPart.injective h9 ▸ hx')

end HoledCylinder

end FurtherProofs.PropertyP
