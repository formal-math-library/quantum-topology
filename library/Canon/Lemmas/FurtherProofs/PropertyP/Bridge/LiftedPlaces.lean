/-
Places in parts of a piece.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Slide
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.SurfaceNeck

/-!
# Lifted places

A place whose surface lies in the range of an embedding of pieces is lifted to the smaller piece.

## Main definitions

* `FurtherProofs.PropertyP.Place.comap`: the lift.

## Main results

* `FurtherProofs.PropertyP.SurfaceNeck.forall₂_isImage_places`: the copies of a surface in a neck.
* `FurtherProofs.PropertyP.IsInvariant.append_congr`: the regions of the places do not matter.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

section Piece

variable {G : Type} [Group G] {q : G → ℍ[ℝ]} {X Y Z : Piece G q} {f : X → Y} {g : Y → Z}

namespace Place

theorem isImage_map (hf : Piece.IsPart f) (p : Place X) : p.IsImage f (p.map hf) where
  region_eq := rfl
  apply_eq x _ := hf.injective.extend_apply _ _ x

theorem IsImage.zeros_eq {p : Place X} {p' : Place Y} (h : p.IsImage f p') :
    p'.zeros = f '' p.zeros := by
  ext y
  constructor
  · rintro ⟨hy, hy0⟩
    obtain ⟨x, hx, rfl⟩ := h.region_eq.subset hy
    exact ⟨x, ⟨hx, (h.apply_eq x hx).symm.trans hy0⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hx0⟩, rfl⟩
    exact ⟨h.region_eq.superset ⟨x, hx, rfl⟩, (h.apply_eq x hx).trans hx0⟩

/-- Images are taken in two steps. -/
theorem IsImage.of_comp (hf : Piece.IsPart f) {p : Place X} {p' : Place Z}
    (h : p.IsImage (g ∘ f) p') : (p.map hf).IsImage g p' where
  region_eq := h.region_eq.trans (image_comp g f _)
  apply_eq := by
    rintro _ ⟨x, hx, rfl⟩
    exact (h.apply_eq x hx).trans (hf.injective.extend_apply _ _ x).symm

/-- **The lift of a place** to a part of the piece which contains the surface. -/
def comap (hf : Piece.IsPart f) (p : Place Y) (hp : p.zeros ⊆ range f) : Place X where
  region := f ⁻¹' p.region
  toFun x := p.toFun (f x)
  isOpen_region := p.isOpen_region.preimage hf.contMDiff.continuous
  smul_mem g x hx := by
    rw [mem_preimage, hf.map_smul]
    exact p.smul_mem g hx
  apply_smul g x hx := by rw [hf.map_smul, p.apply_smul g hx]
  contMDiffOn := p.contMDiffOn.comp hf.contMDiff.contMDiffOn subset_rfl
  isCompact := (hf.isOpenEmbedding.isInducing.isCompact_preimage_iff hp).2 p.isCompact

/-- The lift is a lift, up to the region. -/
theorem map_comap (hf : Piece.IsPart f) (p : Place Y) (hp : p.zeros ⊆ range f) :
    p.zeros = ((p.comap hf hp).map hf).zeros ∧ p.IsMove ((p.comap hf hp).map hf) := by
  have h1 : p.zeros = ((p.comap hf hp).map hf).zeros := by
    rw [(isImage_map hf _).zeros_eq]
    exact (image_preimage_eq_of_subset hp).symm
  have h2 : ((p.comap hf hp).map hf).region ⊆ p.region := image_preimage_subset _ _
  refine ⟨h1, isMove_of_eqOn ((p.comap hf hp).map hf).isOpen_region
    (fun g x => ((p.comap hf hp).map hf).smul_mem g) (subset_inter h2 subset_rfl)
    (union_subset (h1 ▸ fun x hx => hx.1) fun x hx => hx.1) ?_⟩
  rintro _ ⟨x, -, rfl⟩
  exact (hf.injective.extend_apply (fun x => p.toFun (f x)) 0 x).symm

/-- **Lists of places are lifted**, up to the regions. -/
theorem exists_comap (hf : Piece.IsPart f) {l : List (Place Y)} (h : ∀ p ∈ l, p.zeros ⊆ range f) :
    ∃ l' : List (Place X), List.Forall₂ (fun p p' => p.zeros = p'.zeros ∧ p.IsMove p') l
      (l'.map (map hf)) ∧ ∀ P : Y → Prop, (∀ p ∈ l, ∀ y ∈ p.zeros, P y) →
        ∀ p ∈ l', ∀ x ∈ p.zeros, P (f x) := by
  induction l with
  | nil => exact ⟨[], .nil, by simp⟩
  | cons p l ih =>
    obtain ⟨hp, hl⟩ := List.forall_mem_cons.1 h
    obtain ⟨l', h1, h2⟩ := ih hl
    refine ⟨p.comap hf hp :: l', .cons (p.map_comap hf hp) h1, fun P hP => ?_⟩
    obtain ⟨hP1, hP2⟩ := List.forall_mem_cons.1 hP
    exact List.forall_mem_cons.2 ⟨fun x hx => hP1 _ hx, h2 P hP2⟩

/-- The points of the surfaces of a list of images. -/
theorem forall_zeros_iff {l : List (Place X)} {l' : List (Place Y)}
    (h : List.Forall₂ (IsImage f) l l') {P : Y → Prop} :
    (∀ p ∈ l', ∀ y ∈ p.zeros, P y) ↔ ∀ p ∈ l, ∀ x ∈ p.zeros, P (f x) := by
  induction h with
  | nil => simp
  | cons hp h ih =>
    rw [List.forall_mem_cons, List.forall_mem_cons, hp.zeros_eq, forall_mem_image, ih]

end Place

/-- Images of disjoint surfaces are disjoint. -/
theorem IsSeparated.of_isImage (hf : Piece.IsPart f) {l : List (Place X)} {l' : List (Place Y)}
    (h : List.Forall₂ (Place.IsImage f) l l') : IsSeparated l ↔ IsSeparated l' := by
  induction h with
  | nil => simp [IsSeparated]
  | @cons p p' l l' hp h ih =>
    rw [IsSeparated, IsSeparated, List.pairwise_cons, List.pairwise_cons]
    refine and_congr ?_ ih
    have h1 := Place.forall_zeros_iff h (P := (· ∉ p'.zeros))
    rw [hp.zeros_eq] at h1 ⊢
    simp only [hf.injective.mem_set_image] at h1
    simp only [disjoint_right]
    exact h1.symm

end Piece

/-- **The copies of a surface in a neck** are the images of those in a smaller space. -/
theorem SurfaceNeck.forall₂_isImage_places {K : SurfaceNeck} {X Y : TwistedSpace}
    {k : K.piece → X.toPiece} (hk : Piece.IsPart k) {f : X.toPiece → Y.toPiece}
    (hf : Piece.IsPart f) (m : ℕ) :
    List.Forall₂ (Place.IsImage f) (K.places hk m) (K.places (hf.comp hk) m) := by
  have h1 : ∀ i : ℕ, List.Forall₂ (Place.IsImage f)
      ((K.slab.map hk).places i (List.replicate m ⟨_, K.isAngle_slab.map hk⟩))
      ((K.slab.map (hf.comp hk)).places i
        (List.replicate m ⟨_, K.isAngle_slab.map (hf.comp hk)⟩)) := by
    induction m with
    | zero => exact fun i => .nil
    | succ m ih =>
      refine fun i => .cons ⟨image_comp f k _, ?_⟩ (ih _)
      rintro _ ⟨x, -, rfl⟩
      have h2 : ∀ {α : Type} [Zero α] (u : K.piece → α), Function.extend (f ∘ k) u 0 (f (k x)) =
          Function.extend k u 0 (k x) := fun u =>
        ((hf.comp hk).injective.extend_apply _ _ x).trans (hk.injective.extend_apply _ _ x).symm
      simp only [Slab.place, Slab.placeFun, Slab.map, h2]
  exact h1 0

/-- **The regions of places do not matter**: a list of places may be replaced by another one with
the same surfaces if each place can be moved to the new one. -/
theorem IsInvariant.append_congr {n : Counting} (hn : IsInvariant n) {X : TwistedSpace}
    (hX : X.IsConnected) {m l l' : List (Place X.toPiece)} (h : List.Forall₂ (fun p p' =>
      p.zeros = p'.zeros ∧ p.IsMove p') l l') (hl : IsSeparated (m ++ l)) :
    IsSeparated (m ++ l') ∧ n X (m ++ l) = n X (m ++ l') := by
  induction h generalizing m with
  | nil => exact ⟨hl, rfl⟩
  | @cons p p' l l' hp h ih =>
    have hs : ∀ (r : Place X.toPiece) (l : List (Place X.toPiece)), IsSeparated (m ++ r :: l) ↔
        IsSeparated (r :: (m ++ l)) := fun r l =>
      List.Perm.pairwise_iff (fun h => h.symm) List.perm_middle
    have h1 := (hs p l).1 hl
    have h2 : IsSeparated (p' :: (m ++ l)) := by
      rw [IsSeparated, List.pairwise_cons] at h1 ⊢
      rwa [← hp.1]
    obtain ⟨h3, h4⟩ := ih (m := p' :: m) h2
    refine ⟨(hs p' l').2 h3, ?_⟩
    rw [hn.perm hX hl List.perm_middle, hn.move hX h1 h2 hp.2]
    exact h4.trans (hn.perm hX ((hs p' l').2 h3) List.perm_middle).symm

end FurtherProofs.PropertyP
