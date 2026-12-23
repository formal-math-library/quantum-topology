/-
Necks which are traded after they have been joined in another way.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Outlets
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.FamilyTrade

/-!
# Joined necks and trades

Two twisted spaces consist of the same part, and their necks are joined in different ways.  If all
necks are traded, then the new spaces consist of the same part, too.

## Main results

* `FurtherProofs.PropertyP.IsFamilyTrade.exists_late_of_isSide`: the ends of the new space.
* `FurtherProofs.PropertyP.IsFamilyTrade.exists_isCompact_isRotationAt`: the frames of the new
  part.
-/

open scoped Manifold ContDiff Quaternion
open Set Function Manifold TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

/-- What goes to a compact set when necks are joined. -/
theorem Piece.IsJoin.exists_isCompact_image {G : Type} [Group G] {q : G → ℍ[ℝ]} {P X Y : Piece G q}
    {I J : Type} [Finite I] [Finite J] {τ : P → ℝ} {e : J → P → X} {π : I × Bool → J}
    {c : I → P → Y} {V : Opens X} {hV : ∀ (g : G), ∀ x ∈ V, g • x ∈ V} {ι : X.restrict V hV → Y}
    (h : Piece.IsJoin τ e π c ι) (hτ : Continuous τ) (hτc : IsCompact {x | |τ x| ≤ 1}) {C : Set X}
    (hC : IsCompact C) : ∃ C', IsCompact C' ∧ ∀ x : X.restrict V hV, x.1 ∈ C → ι x ∈ C' := by
  have h1 : IsOpen (⋃ j, e j '' {x | |τ x| < 1}) := isOpen_iUnion fun j =>
    (h.isPart_old j).isOpenEmbedding.isOpenMap _ (isOpen_lt hτ.abs continuous_const)
  have h2 : IsCompact ((Subtype.val : V → X) ⁻¹' ((C \ ⋃ j, e j '' {x | |τ x| < 1}) \
      {y | y ∉ V ∧ ∀ j x, τ x = 0 → e j x ≠ y})) := by
    refine (Topology.IsInducing.subtypeVal.isCompact_preimage_iff fun y hy => ?_).2
      ((hC.diff h1).diff h.isOpen_rest)
    by_contra hyV
    refine hy.2 ⟨fun h2 => hyV ⟨⟨y, h2⟩, rfl⟩, fun j x hx hxy => hy.1.2 (mem_iUnion_of_mem j
      ⟨x, ?_, hxy⟩)⟩
    rw [mem_ofPred, hx, abs_zero]
    exact one_pos
  refine ⟨_, (h2.image h.isPart.contMDiff.continuous).union (isCompact_iUnion fun i => hτc.image
    (h.isPart_new i).contMDiff.continuous), fun x hx => ?_⟩
  by_cases h3 : x.1 ∈ ⋃ j, e j '' {x | |τ x| < 1}
  · obtain ⟨j, y, hy, h4⟩ := mem_iUnion.1 h3
    obtain ⟨k, rfl, hk⟩ := (h.mem_iff j y).1 (h4 ▸ x.2)
    exact .inr (mem_iUnion_of_mem k.1 ⟨y, (show |τ y| < 1 from hy).le, ((h.apply_eq_iff x k.1 y).2
      ⟨k.2, hk, h4⟩).symm⟩)
  · exact .inl ⟨x, ⟨⟨hx, h3⟩, fun h4 => h4.1 x.2⟩, rfl⟩

namespace IsFamilyTrade

variable {n : Counting} {P₀ P : Piece (Fin 2 → ℤˣ) pairTwist} {τ₀ : P₀ → ℝ}
  {τ : P → ℝ} {f : P₀ → P} {F : Fin 4 → (y : P) → TangentSpace (𝓡 4) y}
  {hF : IsLocalFrameOn (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ∞ F univ} {hFt : IsTwist F pairTwist}
  {w : P → ℍ[ℝ]} {X X' Y Y' : TwistedSpace} {I J : Type} [Finite J] {e : J → P₀ → X.toPiece}
  {e' : J → P → X'.toPiece} {U : Opens X.toPiece} {hU : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ U, g • x ∈ U}
  {κ : X.toPiece.restrict U hU → X'.toPiece} (hX : IsFamilyTrade n τ₀ τ f hF hFt w e e' κ)
  (hf : Piece.IsFar τ₀ τ f) (h0 : IsCompact {x | |τ₀ x| ≤ 5}) {π : I × Bool → J}
  {V : Opens X.toPiece} {hV : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ V, g • x ∈ V} {V' : Opens X'.toPiece}
  {hV' : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ V', g • x ∈ V'}
  (hκ : ∀ x (hx : x ∈ U), κ ⟨x, hx⟩ ∈ V' ↔ x ∈ V)

include hX in
omit [Finite J] in
/-- **Every part of the new space off the middles of the copies has an end** if the halves of the
new piece have. -/
theorem exists_late_of_isSide [Nonempty J] [Nonempty P] (hτ : Continuous τ) (hX' : X'.IsConnected)
    (hP : ∀ (b : Bool) (E : Set P), IsOpen E → E ⊆ Piece.half τ b → IsOpen (Piece.half τ b \ E) →
      E.Nonempty → ∀ C, IsCompact C → ∃ y ∈ E, |τ y| ≤ 4 ∧ y ∉ C) {D : Set X'.toPiece}
    (hD : Piece.IsSide {x | ∀ j y, τ y = 0 → e' j y ≠ x} D) (hD0 : D.Nonempty) (t : ℝ) :
    ∃ x ∈ D, t < X'.time x := by
  have h1 : ∀ {j y}, τ y ≠ 0 → ∀ i z, τ z = 0 → e' i z ≠ e' j y := fun {j y} hy i z hz hzy => by
    obtain ⟨-, rfl⟩ := hX.eq_of_eq' hzy
    exact hy hz
  by_cases hk : ∃ j y, e' j y ∈ D
  · obtain ⟨j, y, hy⟩ := hk
    obtain ⟨b, hb⟩ := Piece.exists_mem_half (τ := τ) (x := y) fun h => hD.subset hy j y h rfl
    have h2 {S : Set X'.toPiece} (hS : IsOpen S) : IsOpen (Piece.half τ b ∩ e' j ⁻¹' S) :=
      (Piece.isOpen_half hτ _).inter (hS.preimage (hX.isPart_new _).contMDiff.continuous)
    obtain ⟨z, hz, hz4, hzC⟩ := hP b _ (h2 hD.isOpen) inter_subset_left (by
      convert h2 hD.isOpen_diff using 1
      ext z
      exact ⟨fun hz => ⟨hz.1, h1 (Piece.ne_zero_of_mem_half hz.1), fun h => hz.2 ⟨hz.1, h⟩⟩,
        fun hz => ⟨hz.1, fun h => hz.2.2 h.2⟩⟩) ⟨y, hb, hy⟩ _
          (hX.isCompact_preimage (X'.isEndSystem.isCompact_le t) j)
    exact ⟨_, hz.2, not_le.1 fun h => hzC ⟨hz4, h⟩⟩
  · push Not at hk
    have h2 : Dᶜ = ({x | ∀ j y, τ y = 0 → e' j y ≠ x} \ D) ∪ ⋃ j, range (e' j) := by
      ext x
      refine ⟨fun hx => ?_, ?_⟩
      · by_cases h3 : x ∈ ⋃ j, range (e' j)
        · exact .inr h3
        · exact .inl ⟨fun j y _ hy => h3 (mem_iUnion_of_mem j ⟨y, hy⟩), hx⟩
      · rintro (hx | hx) hxD
        · exact hx.2 hxD
        · obtain ⟨j, y, rfl⟩ := mem_iUnion.1 hx
          exact hk j y hxD
    have h3 := hX'.2 D ⟨isOpen_compl_iff.1 (h2 ▸ hD.isOpen_diff.union (isOpen_iUnion fun j =>
      (hX.isPart_new j).isOpenEmbedding.isOpen_range)), hD.isOpen⟩ hD.smul_mem hD0
    exact (hk (Classical.arbitrary J) (Classical.arbitrary P) (h3 ▸ mem_univ _)).elim

include hX hf hκ in
/-- **The new map** turns the frames by rotations far out if the old one does. -/
theorem exists_isCompact_isRotationAt [Finite I] (hτ₀ : Continuous τ₀)
    (h0 : IsCompact {x | |τ₀ x| ≤ 5}) (h1 : IsCompact {y | 4 ≤ |τ y| ∧ |τ y| ≤ 5})
    {c : I → P₀ → Y.toPiece} {ι : X.toPiece.restrict V hV → Y.toPiece}
    (h : Piece.IsJoin τ₀ e π c ι) {c' : I → P → Y'.toPiece}
    {ι' : X'.toPiece.restrict V' hV' → Y'.toPiece} (h' : Piece.IsJoin τ e' π c' ι')
    {U' : Opens Y.toPiece} {hU' : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ U', g • x ∈ U'}
    {κ' : Y.toPiece.restrict U' hU' → Y'.toPiece} (hY : IsFamilyTrade n τ₀ τ f hF hFt w c c' κ')
    (hκι : ∀ x (hx : x ∈ U) (hxV : x ∈ V) (hxV' : κ ⟨x, hx⟩ ∈ V'), ∃ hx' : ι ⟨x, hxV⟩ ∈ U',
      ι' ⟨κ ⟨x, hx⟩, hxV'⟩ = κ' ⟨ι ⟨x, hxV⟩, hx'⟩)
    (hι : ∃ C, IsCompact C ∧ ∀ x : V, x.1 ∉ C → Piece.IsRotationAt ι x) :
    ∃ C, IsCompact C ∧ ∀ x : V', ι' x ∉ C → Piece.IsRotationAt ι' x := by
  obtain ⟨C₁, hC₁, h2⟩ := hι
  obtain ⟨C₂, hC₂, h3⟩ := hX.exists_isCompact
  obtain ⟨C₃, hC₃, h4⟩ := hY.exists_isCompact
  obtain ⟨C₄, hC₄, h5⟩ := h.exists_isCompact_image hτ₀ (h0.of_isClosed_subset
    (isClosed_le hτ₀.abs continuous_const) fun x (hx : |τ₀ x| ≤ 1) => hx.trans (by norm_num))
      (hC₁.union hC₂)
  obtain ⟨C₅, hC₅, h6⟩ := hY.exists_isCompact_image hf hτ₀ h1 (hC₃.union hC₄)
  choose C₆ hC₆ h7 using hX.exists_isCompact_new
  choose C₇ hC₇ h8 using hY.exists_isCompact_new
  refine ⟨C₅ ∪ ⋃ i, c' i '' (C₇ i ∪ ⋃ j, C₆ j), hC₅.union (isCompact_iUnion fun i =>
    ((hC₇ i).union (isCompact_iUnion hC₆)).image (h'.isPart_new i).contMDiff.continuous), ?_⟩
  rintro ⟨x, hxV'⟩ hx
  by_cases hxκ : x ∈ range κ
  · obtain ⟨⟨x, hxU⟩, rfl⟩ := hxκ
    have hW : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ V ⊓ U, g • x ∈ V ⊓ U := fun g x hx =>
      ⟨hV g x hx.1, hU g x hx.2⟩
    have hW1 := Piece.isEmbedding_codRestrict (Piece.isEmbedding_val (V ⊓ U) hW) U hU fun x => x.2.2
    have hW2 := Piece.isEmbedding_codRestrict (Piece.isEmbedding_val (V ⊓ U) hW) V hV fun x => x.2.1
    have hκV : ∀ x : (V ⊓ U : Opens X.toPiece), κ ⟨x.1, x.2.2⟩ ∈ V' := fun x => (hκ _ x.2.2).2 x.2.1
    have hιU : ∀ x : (V ⊓ U : Opens X.toPiece), ι ⟨x.1, x.2.1⟩ ∈ U' := fun x =>
      (hκι x.1 x.2.2 x.2.1 (hκV x)).choose
    let g : X.toPiece.restrict (V ⊓ U) hW → X'.toPiece.restrict V' hV' :=
      fun x : (V ⊓ U : Opens X.toPiece) => ⟨κ ⟨x.1, x.2.2⟩, hκV x⟩
    let g' : X.toPiece.restrict (V ⊓ U) hW → Y.toPiece.restrict U' hU' :=
      fun x : (V ⊓ U : Opens X.toPiece) => ⟨ι ⟨x.1, x.2.1⟩, hιU x⟩
    have hg : Piece.IsPart g := (hX.isPart.comp hW1.isPart).isPart_codRestrict V' hV' hκV
    have hg' : Piece.IsPart g' := (h.isPart.comp hW2.isPart).isPart_codRestrict U' hU' hιU
    have hgg' : ι' ∘ g = κ' ∘ g' := funext fun x => (hκι x.1 x.2.2 x.2.1 (hκV x)).choose_spec
    have hxV := (hκ x hxU).1 hxV'
    have h12 : ι ⟨x, hxV⟩ ∉ C₃ ∪ C₄ := fun h13 => hx (.inl (by
      obtain ⟨hx', h14⟩ := hκι x hxU hxV hxV'
      rw [h14]
      exact h6 ⟨_, hx'⟩ h13))
    have h13 : x ∉ C₁ ∪ C₂ := fun h14 => h12 (.inr (h5 ⟨x, hxV⟩ h14))
    refine Piece.IsRotationAt.of_comp (f := g) (x := (⟨x, hxV, hxU⟩ : (V ⊓ U : Opens X.toPiece)))
      h'.isPart hg ?_ ?_
    · rw [hgg']
      exact (h4 _ fun h15 => h12 (.inl h15)).comp hY.isPart hg'
        (((h2 ⟨x, hxV⟩ fun h15 => h13 (.inl h15)).comp h.isPart hW2.isPart
          (hW2.isRotationAt _)).codRestrict (h.isPart.comp hW2.isPart) hιU)
    · exact ((h3 ⟨x, hxU⟩ fun h15 => h13 (.inr h15)).comp hX.isPart hW1.isPart
          (hW1.isRotationAt _)).codRestrict (hX.isPart.comp hW1.isPart) hκV
  · obtain ⟨j, y, hy, rfl⟩ : ∃ j y, |τ y| ≤ 4 ∧ e' j y = x := by
      by_contra! h9
      exact hxκ ((hX.mem_range_iff x).2 h9)
    obtain ⟨k, rfl, hk⟩ := (h'.mem_iff j y).1 hxV'
    have hy' : y ∉ C₇ k.1 ∪ ⋃ j, C₆ j := fun h9 => hx (.inr (mem_iUnion_of_mem k.1
      ⟨y, h9, (h'.apply_eq k y hxV' hk).symm⟩))
    let H : Opens P := ⟨Piece.half τ k.2, Piece.isOpen_half hf.continuous k.2⟩
    have hH' := Piece.isEmbedding_val (X := P.reframe hF hFt) H (hf.smul_mem_half k.2)
    let g : (P.reframe hF hFt).restrict H (hf.smul_mem_half k.2) → X'.toPiece.restrict V' hV' :=
      fun y : H => ⟨e' (π k) y.1, h'.mem k y.2⟩
    have hg : Piece.IsPart g :=
      ((hX.isPart_reframe (π k)).comp hH'.isPart).isPart_codRestrict V' hV' fun y => h'.mem k y.2
    have hg' : ι' ∘ g = c' k.1 ∘ (Subtype.val : H → P) := funext fun y => h'.apply_eq k y.1 _ y.2
    refine Piece.IsRotationAt.of_comp (f := g) (x := (⟨y, hk⟩ : H)) h'.isPart hg ?_ ?_
    · rw [hg']
      exact Piece.IsRotationAt.comp (Y := P.reframe hF hFt) (hY.isPart_reframe k.1) hH'.isPart
        (h8 k.1 y (fun h9 => hy' (.inl h9)) hy) (hH'.isRotationAt _)
    · exact ((h7 (π k) y (fun h9 => hy' (.inr (mem_iUnion_of_mem _ h9))) hy).comp
        (hX.isPart_reframe (π k)) hH'.isPart (hH'.isRotationAt _)).codRestrict
          ((hX.isPart_reframe (π k)).comp hH'.isPart) fun y => h'.mem k y.2

end IsFamilyTrade

end FurtherProofs.PropertyP
