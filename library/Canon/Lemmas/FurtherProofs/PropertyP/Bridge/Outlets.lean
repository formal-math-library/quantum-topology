/-
Two necks which are joined crosswise, and the ends on their sides.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Exchange
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.NeckConnected

/-!
# Outlets

A twisted space is cut at the middles of two necks.  If there are ends next to each of the halves of
the necks, every component of the rest has an end.

## Main definitions

* `FurtherProofs.PropertyP.Piece.IsSide M D`: an open set is divided into two open sets.
* `FurtherProofs.PropertyP.Piece.IsOutlet τ M O`: a connected set with an end.
* `FurtherProofs.PropertyP.SurfaceNeck.IsJoint k k' w hc m`: a piece which contains the inner half
  of a neck and the outer half of another one, joined to a new neck.
* `FurtherProofs.PropertyP.SurfaceNeck.IsCrossing k k' O`: two necks with ends next to them.

## Main results

* `FurtherProofs.PropertyP.SurfaceNeck.IsCrossing.hasEnds`: all components have ends.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

namespace Piece

variable {G : Type} [Group G] {q : G → ℍ[ℝ]} {X : Piece G q} {M D O : Set X} {τ : X → ℝ}

/-- The set `M` is the disjoint union of the open sets `D` and `M \ D`. -/
structure IsSide (M D : Set X) : Prop where
  subset : D ⊆ M
  isOpen : IsOpen D
  isOpen_diff : IsOpen (M \ D)
  smul_mem (g : G) : ∀ x ∈ D, g • x ∈ D

theorem IsSide.diff (hM : ∀ (g : G), ∀ x ∈ M, g • x ∈ M) (h : IsSide M D) : IsSide M (M \ D) where
  subset := sdiff_subset
  isOpen := h.isOpen_diff
  isOpen_diff := by
    rw [sdiff_sdiff_cancel_left h.subset]
    exact h.isOpen
  smul_mem g x hx := ⟨hM g x hx.1, fun h1 => hx.2 (by simpa using h.smul_mem g⁻¹ _ h1)⟩

/-- A side of a side is a side. -/
theorem IsSide.image {V : Opens X} (hV : IsSide M V) {D : Set (X.restrict V hV.smul_mem)}
    (hD : IsClopen D) (hDG : ∀ (g : G), ∀ x ∈ D, g • x ∈ D) :
    IsSide M ((Subtype.val : V → X) '' D) := by
  have key : ∀ v : X.restrict V hV.smul_mem → X, IsPart v → range v = V → IsSide M (v '' D) := by
    intro v hv hvV
    have h1 : v '' Dᶜ = (V : Set X) \ v '' D := by
      rw [image_compl_eq_range_sdiff_image hv.injective, hvV]
    have h2 : v '' D ⊆ V := (image_subset_range v D).trans hvV.le
    refine ⟨h2.trans hV.subset, hv.isOpenEmbedding.isOpenMap _ hD.isOpen, ?_, ?_⟩
    · rw [← sdiff_union_sdiff_cancel hV.subset h2, ← h1]
      exact hV.isOpen_diff.union (hv.isOpenEmbedding.isOpenMap _ hD.compl.isOpen)
    · rintro g _ ⟨x, hx, rfl⟩
      exact ⟨g • x, hDG g x hx, hv.map_smul g x⟩
  exact key _ (isEmbedding_val V hV.smul_mem).isPart Subtype.range_coe

/-- The set `O` is a connected part of `M`, up to the group, and goes out to late times. -/
structure IsOutlet (τ : X → ℝ) (M O : Set X) : Prop where
  subset : O ⊆ M
  subset_of_mem {D : Set X} {x : X} : IsSide M D → x ∈ O → x ∈ D → O ⊆ D
  exists_late (t : ℝ) : ∃ x ∈ O, t < τ x

/-- Connected pieces are outlets. -/
theorem IsConnected.isOutlet {Q : Piece G q} (hQ : Q.IsConnected) {f : Q → X} (hf : IsPart f)
    (hfM : ∀ x, f x ∈ M) (h : ∀ t, ∃ x, t < τ (f x)) : IsOutlet τ M (range f) where
  subset := range_subset_iff.2 hfM
  subset_of_mem {D x} hD := by
    rintro ⟨y, rfl⟩ hx
    exact range_subset_iff.2 (hQ.forall_mem hf hD.isOpen hD.isOpen_diff disjoint_sdiff_right
      hD.smul_mem (fun x => or_iff_not_imp_left.2 fun h1 => ⟨hfM x, h1⟩) ⟨y, hx⟩)
  exists_late t := (h t).imp' f fun x hx => ⟨mem_range_self x, hx⟩

end Piece

namespace SurfaceNeck

variable (K : SurfaceNeck) {X : TwistedSpace}

/-- The part of a space off the middles of two necks. -/
def between (k k' : K.piece → X.toPiece) : Set X.toPiece :=
  {x | ∀ y, ‖K.plane y‖ = 1 → k y ≠ x ∧ k' y ≠ x}

/-- The piece `W` without the middle of the neck `c` is contained in `X`, where the inner half of
`c` is that of `k` and the outer half is that of `k'`.  The other halves of `k` and `k'` lie
outside. -/
structure IsJoint (k k' : K.piece → X.toPiece) {W : Piece (Fin 2 → ℤˣ) pairTwist} (w : W → ℍ[ℝ])
    {c : K.piece → W} (hc : Piece.IsPart c) (m : K.cut hc → X.toPiece) : Prop where
  isPart : Piece.IsPart m
  carriesField : Piece.CarriesField m (fun x => w x.1) X.complexField
  carriesField_neck : Piece.CarriesField c (fun x => normalField K.normal (K.base x).2) w
  apply_inner (x : K.piece) (h : c x ∈ K.outside hc) : ‖K.plane x‖ < 1 → m ⟨c x, h⟩ = k x
  apply_outer (x : K.piece) (h : c x ∈ K.outside hc) : 1 < ‖K.plane x‖ → m ⟨c x, h⟩ = k' x
  left_notMem {x : K.piece} : 1 ≤ ‖K.plane x‖ → k x ∉ range m
  right_notMem {x : K.piece} : ‖K.plane x‖ ≤ 1 → k' x ∉ range m

/-- The necks `k` and `k'` are disjoint, and their halves lie in connected sets with ends.  The
inner half of `k` and the outer half of `k'` lie in the same set. -/
structure IsCrossing (k k' : K.piece → X.toPiece) (O : Fin 3 → Set X.toPiece) : Prop where
  isPart_left : Piece.IsPart k
  isPart_right : Piece.IsPart k'
  disjoint : Disjoint (range k) (range k')
  isOutlet (i : Fin 3) : Piece.IsOutlet X.time (K.between k k') (O i)
  left_inner {x : K.piece} : ‖K.plane x‖ < 1 → k x ∈ O 0
  right_outer {x : K.piece} : 1 < ‖K.plane x‖ → k' x ∈ O 0
  left_outer {x : K.piece} : 1 < ‖K.plane x‖ → k x ∈ O 1
  right_inner {x : K.piece} : ‖K.plane x‖ < 1 → k' x ∈ O 2

namespace IsCrossing

variable {K} {k k' : K.piece → X.toPiece} {O : Fin 3 → Set X.toPiece} (h : K.IsCrossing k k' O)

include h

theorem smul_mem_between (g : Fin 2 → ℤˣ) (x : X.toPiece) (hx : x ∈ K.between k k') :
    g • x ∈ K.between k k' := fun y hy => by
  have h1 := hx (g⁻¹ • y) (by rwa [plane, base_smul])
  rw [h.isPart_left.map_smul, h.isPart_right.map_smul] at h1
  exact ⟨fun h2 => h1.1 (by rw [h2, inv_smul_smul]), fun h2 => h1.2 (by rw [h2, inv_smul_smul])⟩

theorem isSide_between : Piece.IsSide (K.between k k') (K.between k k') where
  subset := subset_rfl
  isOpen := by
    convert (K.outside h.isPart_left).isOpen.inter (K.outside h.isPart_right).isOpen
    ext x
    exact ⟨fun hx => ⟨fun ⟨y, hy, hyx⟩ => (hx y hy).1 hyx, fun ⟨y, hy, hyx⟩ => (hx y hy).2 hyx⟩,
      fun hx y hy => ⟨fun hyx => hx.1 ⟨y, hy, hyx⟩, fun hyx => hx.2 ⟨y, hy, hyx⟩⟩⟩
  isOpen_diff := by simp
  smul_mem := h.smul_mem_between

/-- A side without outlets is empty. -/
theorem eq_empty (hX : X.IsConnected) {D : Set X.toPiece} (hD : Piece.IsSide (K.between k k') D)
    (hO : ∀ i, Disjoint D (O i)) : D = ∅ := by
  have h1 : ∀ x, k x ∉ D ∧ k' x ∉ D := fun x => by
    rcases lt_trichotomy ‖K.plane x‖ 1 with hx | hx | hx
    · exact ⟨disjoint_right.1 (hO 0) (h.left_inner hx), disjoint_right.1 (hO 2) (h.right_inner hx)⟩
    · exact ⟨fun h1 => (hD.subset h1 x hx).1 rfl, fun h1 => (hD.subset h1 x hx).2 rfl⟩
    · exact ⟨disjoint_right.1 (hO 1) (h.left_outer hx), disjoint_right.1 (hO 0) (h.right_outer hx)⟩
  have h2 : Dᶜ = K.between k k' \ D ∪ (range k ∪ range k') := by
    ext x
    constructor
    · intro hx
      by_cases hxM : x ∈ K.between k k'
      · exact .inl ⟨hxM, hx⟩
      · simp only [between, mem_ofPred, not_forall, not_and_or, not_not] at hxM
        obtain ⟨y, -, rfl | rfl⟩ := hxM
        exacts [.inr (.inl ⟨y, rfl⟩), .inr (.inr ⟨y, rfl⟩)]
    · rintro (hx | ⟨y, rfl⟩ | ⟨y, rfl⟩)
      exacts [hx.2, (h1 y).1, (h1 y).2]
  by_contra h3
  obtain ⟨y, -⟩ := K.exists_middle
  exact (h1 y).1 ((hX.2 D ⟨⟨h2 ▸ hD.isOpen_diff.union
    (h.isPart_left.isOpenEmbedding.isOpen_range.union h.isPart_right.isOpenEmbedding.isOpen_range)⟩,
      hD.isOpen⟩ hD.smul_mem (nonempty_iff_ne_empty.2 h3)).superset trivial)

/-- **All components have ends.** -/
theorem hasEnds (hX : X.IsConnected) {V : Opens X.toPiece} (hV : Piece.IsSide (K.between k k') V) :
    Piece.HasEnds (V := X.toPiece.restrict V hV.smul_mem) fun x : V => X.time x.1 := by
  intro D hD hDG hne t
  have h1 := hV.image hD hDG
  by_cases h2 : ∀ i, Disjoint ((Subtype.val : V → X.toPiece) '' D) (O i)
  · exact absurd (image_eq_empty.1 (h.eq_empty hX h1 h2)) hne.ne_empty
  · simp only [not_forall, not_disjoint_iff] at h2
    obtain ⟨i, x, hx, hxO⟩ := h2
    obtain ⟨y, hy, hyt⟩ := (h.isOutlet i).exists_late t
    obtain ⟨z, hz, rfl⟩ := (h.isOutlet i).subset_of_mem h1 hxO hx hy
    exact ⟨z, hz, hyt⟩

end IsCrossing

end SurfaceNeck

end FurtherProofs.PropertyP
