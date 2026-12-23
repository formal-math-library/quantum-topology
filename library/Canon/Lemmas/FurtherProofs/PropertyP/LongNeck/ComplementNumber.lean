/-
Spaces which are cut into two halves, with insertions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.LiftedPlaces
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.ConnectedSpace

/-!
# Numbers of spaces which are cut

A half is cut out of a twisted space.  Up to the frame the space is the union of the half and of the
rest along a neck.  Insertions off the neck are insertions in the union.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.IsComplement.exists_number`: the numbers are the same up to
  the sign.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP


/-- **Places are lifted** to an open subset of a piece which is a part of two others. -/
theorem Place.exists_isImage_isImage {G : Type} [Group G] {q : G → ℍ[ℝ]} {L X X' : Piece G q}
    {F : X' → X} {l : L → X} (hl : Piece.IsPart l) {i : L → X'} {U : Set L}
    (hi : Piece.IsPartOn i U) (h : ∀ x ∈ U, F (i x) = l x) {a : List (Place X)}
    (ha : ∀ p ∈ a, p.zeros ⊆ l '' U) :
    ∃ (b : List (Place L)) (b' : List (Place X')) (a' : List (Place X)),
      List.Forall₂ (IsImage i) b b' ∧ List.Forall₂ (IsImage F) b' a' ∧ (∀ p ∈ b, p.region ⊆ U) ∧
      List.Forall₂ (fun p p' => p.zeros = p'.zeros ∧ p.IsMove p') a a' := by
  let V : Opens L := ⟨U, hi.isOpen⟩
  have hV : ∀ (g : G), ∀ x ∈ V, g • x ∈ V := fun g x hx => hi.smul_mem g hx
  have hv := (Piece.isEmbedding_val V hV).isPart
  have hiv : Piece.IsPart (X := L.restrict V hV) fun x : V => i x :=
    Piece.isPartOn_iff_isPart_restrict.1 hi
  obtain ⟨c, hc, -⟩ := Place.exists_comap (hl.comp hv) (l := a) fun p hp => (ha p hp).trans (by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩)
  refine ⟨c.map (map hv), c.map (map hiv), _, ?_, ?_, ?_, hc⟩
  · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact List.forall₂_same.2 fun p _ => (isImage_map hiv p).of_comp (g := i) hv
  · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine List.forall₂_same.2 fun p _ => IsImage.of_comp (g := F) hiv ?_
    have h1 := isImage_map (hl.comp hv) p
    exact ⟨h1.region_eq.trans (image_congr fun x _ => (h x.1 x.2).symm), fun x hx =>
      (congrArg (p.map (hl.comp hv)).toFun (h x.1 x.2)).trans (h1.apply_eq x hx)⟩
  · intro p hp
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hp
    rintro _ ⟨x, -, rfl⟩
    exact x.2

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N]
  {f f' : Fin 3 → (y : N) → TangentSpace J y} {A A' : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}

/-- **The number of a space which is cut** into two halves is that of a union of them, up to the
sign, if the surfaces do not meet the neck and one of them is in the half which is cut out. -/
theorem TwistedHalf.IsComplement.exists_number {n : Counting} (hn : IsInvariant n)
    {L : TwistedHalf f A c} {R : TwistedHalf f' A' c} {X : TwistedSpace} (hX : X.IsConnected)
    {l : L.toPiece → X.toPiece} {φ : R.toPiece → X.toPiece} (h : L.IsComplement l φ)
    (hφ : Piece.IsPart φ) {T : ℝ} (hT : 1 ≤ T) {a : List (Place X.toPiece)} {p : Place X.toPiece}
    (ha : ∀ q ∈ a, Disjoint q.zeros (closure (range φ)))
    (hp : p.zeros ⊆ φ '' {x | R.neckTime x < 1 / 2}) (hap : IsSeparated (p :: a)) :
    ∃ (X' : TwistedSpace) (i : OpenPartialHomeomorph L.toPiece X')
      (k : OpenPartialHomeomorph R.toPiece X'), L.IsUnion R X' i k T ∧ X'.IsConnected ∧
      ∃ (a₁ : List (Place L.toPiece)) (p₁ : Place R.toPiece)
        (a' : List (Place X'.toPiece)) (p' : Place X'.toPiece),
        (∀ q ∈ a₁, q.region ⊆ {x | L.neckTime x < 1}) ∧ p₁.region ⊆ {x | R.neckTime x < 1} ∧
        List.Forall₂ (Place.IsImage i) a₁ a' ∧ Place.IsImage k p₁ p' ∧ IsSeparated (a' ++ [p']) ∧
        ∃ ε : ℤˣ, n X (p :: a) = ε * n X' (a' ++ [p']) := by
  obtain ⟨X', F, i, k, hu, ⟨hF, hFs, -, K, hK, hFK⟩, hFi, hFk⟩ := h.exists_isUnion T hT
  obtain ⟨σ, hσ⟩ := hu.exists_isLongNeck
  have hlc (x) (hx : l x ∉ closure (range φ)) : L.neckTime x = -1 :=
    h.neckTime_eq x fun h1 => hx (subset_closure h1)
  have hi : Piece.IsPartOn (X := L.toPiece) (Y := X'.toPiece) i {x | l x ∉ closure (range φ)} := by
    refine (IsLongNeck.isPartOn (L := L.toPiece) (X := X'.toPiece) hσ le_rfl).mono
      (isClosed_closure.isOpen_compl.preimage h.isPart.contMDiff.continuous)
      (fun g x hx h1 => hx ?_) fun x hx => ?_
    · have h2 := map_mem_closure (t := range φ) (X.toPiece.isTwist.contMDiff_smul g⁻¹).continuous
        h1 ?_
      · rwa [h.isPart.map_smul, inv_smul_smul] at h2
      · rintro _ ⟨y, rfl⟩
        exact ⟨g⁻¹ • y, hφ.map_smul _ _⟩
    · show L.neckTime x < 2 * T - 0
      rw [hlc x hx]
      linarith
  have hk : Piece.IsPartOn (X := R.toPiece) (Y := X'.toPiece) k {x | R.neckTime x < 1 / 2} := by
    have h1 : ∀ x, R.neckTime x < 1 / 2 → R.neckTime x < 2 * T := fun x hx => by linarith
    exact Piece.isPartOn_of_identification hσ.right.identification
      (isOpen_lt R.isNeckTimeFunction.contMDiff.continuous continuous_const)
      (fun x hx => hσ.right.source_eq.superset (h1 x hx))
      (fun g x hx => (R.isNeckTimeFunction.smul g x).trans_lt hx)
      fun g x hx => hσ.right.map_smul g x (h1 x hx)
  obtain ⟨a₁, a', a₀, ha1, ha2, ha3, ha4⟩ := Place.exists_isImage_isImage (F := F) h.isPart hi
    (fun x hx => hFi x fun h1 => hx (subset_closure h1)) (a := a) fun q hq x hx => by
      have h1 : x ∉ closure (range φ) := disjoint_left.1 (ha q hq) hx
      obtain ⟨y, rfl⟩ := h.compl_subset fun h2 => h1 (subset_closure h2)
      exact ⟨y, h1, rfl⟩
  obtain ⟨b₁, b', b₀, hb1, hb2, hb3, hb4⟩ := Place.exists_isImage_isImage (F := F) (a := [p]) hφ hk
    hFk fun q hq => List.mem_singleton.1 hq ▸ hp
  obtain ⟨p₀, _, hp4, h, rfl⟩ := List.forall₂_cons_left_iff.1 hb4
  obtain rfl := List.forall₂_nil_left_iff.1 h
  obtain ⟨p', _, hp2, h, rfl⟩ := List.forall₂_cons_right_iff.1 hb2
  obtain rfl := List.forall₂_nil_right_iff.1 h
  obtain ⟨p₁, _, hp1, h, rfl⟩ := List.forall₂_cons_right_iff.1 hb1
  obtain rfl := List.forall₂_nil_right_iff.1 h
  have hX' : X'.IsConnected := (hF.isConnected_iff hFs).2 hX
  -- the regions of the surfaces in the old space are changed
  have h1 : IsSeparated (p₀ :: a) := by
    rw [IsSeparated, List.pairwise_cons] at hap ⊢
    rwa [← hp4.1]
  have h2 := hn.append_congr (m := [p₀]) hX ha4 h1
  have h3 : List.Forall₂ (Place.IsImage F) (a' ++ [p']) (a₀ ++ [p₀]) :=
    List.rel_append ha2 (.cons hp2 .nil)
  have h4 : IsSeparated (a₀ ++ [p₀]) := h2.1.perm List.perm_append_comm fun h => h.symm
  have h5 := (IsSeparated.of_isImage hF h3).2 h4
  obtain ⟨ε, hε⟩ := hn.part hX' hF hFs ⟨K, hK, fun x hx => ⟨1, one_mem _, fun i =>
    (hFK x hx i).trans (by simp [Matrix.one_apply]; rfl)⟩⟩
  refine ⟨X', i, k, hu, hX', a₁, p₁, a', p', fun q hq x hx => ?_, fun x hx => ?_, ha1, hp1, h5, ε,
    ?_⟩
  · exact (hlc x (ha3 q hq hx)).trans_lt (by norm_num)
  · have h7 : R.neckTime x < 1 / 2 := hb3 p₁ List.mem_cons_self hx
    exact h7.trans (by norm_num)
  · rw [hn.move hX hap h1 hp4.2, ← hε _ _ h5 h3]
    exact h2.2.trans (hn.perm hX h2.1 List.perm_append_comm)

end FurtherProofs.PropertyP
