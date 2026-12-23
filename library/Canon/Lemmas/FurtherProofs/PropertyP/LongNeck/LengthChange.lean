/-
The numbers of unions of the same halves along necks of different lengths.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.LiftedPlaces
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.ConnectedSpace
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.StretchMap
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.Reframe

/-!
# Numbers of unions along necks of different lengths

The unions of two halves along necks of different lengths are the same space with another frame.  So
their numbers agree up to one sign for all insertions off the neck.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.IsUnion.exists_isPart`: the map between two unions.
* `FurtherProofs.PropertyP.TwistedHalf.IsUnion.exists_forall_number_eq`: the numbers.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

/-- Two images of places are carried to each other, up to the regions. -/
theorem Place.forall₂_isMove_map {G : Type} [Group G] {q : G → ℍ[ℝ]} {L X X' : Piece G q}
    {φ : X → X'} (hφ : Piece.IsPart φ) {i : L → X} {i' : OpenPartialHomeomorph L X'} {U : Set L}
    (hU : IsOpen U) (hUi : U ⊆ i'.source)
    (hg : ∀ (g : G), ∀ x ∈ U, g • x ∈ U ∧ i' (g • x) = g • i' x) (h : ∀ x ∈ U, φ (i x) = i' x)
    {l : List (Place L)} {l₁ : List (Place X)} {l₂ : List (Place X')}
    (hl : ∀ p ∈ l, p.zeros ⊆ U) (h₁ : List.Forall₂ (IsImage i) l l₁)
    (h₂ : List.Forall₂ (IsImage i') l l₂) :
    List.Forall₂ (fun p p' => p.zeros = p'.zeros ∧ p.IsMove p') (l₁.map (map hφ)) l₂ := by
  induction h₁ generalizing l₂ with
  | nil =>
    obtain rfl := List.forall₂_nil_left_iff.1 h₂
    exact .nil
  | @cons p p₁ l l₁ hp₁ _ ih =>
    obtain ⟨p₂, l₂, hp₂, hl₂, rfl⟩ := List.forall₂_cons_left_iff.1 h₂
    obtain ⟨hp, hl⟩ := List.forall_mem_cons.1 hl
    have hz : (p₁.map hφ).zeros = p₂.zeros := by
      rw [(isImage_map hφ p₁).zeros_eq, hp₁.zeros_eq, hp₂.zeros_eq, image_image]
      exact image_congr fun x hx => h x (hp hx)
    refine .cons ⟨hz, isMove_of_eqOn (U := i' '' (p.region ∩ U)) (i'.isOpen_image_of_subset_source
      (p.isOpen_region.inter hU) fun x hx => hUi hx.2) ?_ (subset_inter ?_ ?_) ?_ ?_⟩ (ih hl hl₂)
    · rintro g _ ⟨x, hx, rfl⟩
      exact ⟨g • x, ⟨p.smul_mem g hx.1, (hg g x hx.2).1⟩, (hg g x hx.2).2⟩
    · rintro _ ⟨x, hx, rfl⟩
      rw [(isImage_map hφ p₁).region_eq, hp₁.region_eq, ← h x hx.2]
      exact mem_image_of_mem φ (mem_image_of_mem i hx.1)
    · rw [hp₂.region_eq]
      exact image_mono inter_subset_left
    · rw [hz, union_self, hp₂.zeros_eq]
      exact image_mono fun x hx => ⟨hx.1, hp hx⟩
    · rintro _ ⟨x, hx, rfl⟩
      rw [hp₂.apply_eq x hx.1, ← h x hx.2, ← hp₁.apply_eq x hx.1]
      exact (isImage_map hφ p₁).apply_eq _ (hp₁.region_eq ▸ mem_image_of_mem i hx.1)

namespace TwistedHalf

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N]
  {f f' : Fin 3 → (y : N) → TangentSpace J y} {A A' : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  {L : TwistedHalf f A c} {R : TwistedHalf f' A' c} {X X' : TwistedSpace}
  {i : OpenPartialHomeomorph L.toPiece X} {k : OpenPartialHomeomorph R.toPiece X} {T r : ℝ}
  {i' : OpenPartialHomeomorph L.toPiece X'} {k' : OpenPartialHomeomorph R.toPiece X'} {T' : ℝ}

/-- The map between unions along necks of different lengths. -/
theorem IsUnion.exists_isPart (h : L.IsUnion R X i k T) (h' : L.IsUnion R X' i' k' T')
    (hr : r < 1) :
    ∃ φ : X.toPiece → X'.toPiece, Piece.IsPart φ ∧ Function.Surjective φ ∧
      (∃ K, IsCompact K ∧ ∀ x ∉ K, ∀ m,
        mfderiv (𝓡 4) (𝓡 4) φ x (X.toPiece.frame m x) = X'.toPiece.frame m (φ x)) ∧
      (∀ z, L.neckTime z < r → φ (i z) = i' z) ∧ ∀ z, R.neckTime z < r → φ (k z) = k' z := by
  obtain ⟨φ, e', K, ⟨hφ, he', ht'⟩, ⟨hK, hKe⟩, hP, -, hi, hk⟩ := h.exists_isFrameDiffeo h' hr
  have h1 : Piece.IsPart (X := X.toPiece) (Y := X.toPiece.reframe he' ht') (id : X → X) :=
    X.toPiece.isPart_reframe_symm he' ht' fun x =>
      ⟨frameMatrix X.isLocalFrameOn e' x, (hP x).det_pos, fun m =>
        (sum_frameMatrix_smul X.isLocalFrameOn e' m x).symm⟩
  have h2 : Piece.IsEmbedding (X := X.toPiece.reframe he' ht') (Y := X'.toPiece) φ :=
    ⟨φ.injective, φ.contMDiff, hφ.map_smul, fun m x => hφ.mfderiv_eq x m⟩
  exact ⟨φ, h2.isPart.comp h1, φ.surjective, ⟨K, hK, fun x hx m =>
    (congrArg (mfderiv (𝓡 4) (𝓡 4) φ x) (hKe x hx m)).symm.trans (hφ.mfderiv_eq x m)⟩, hi, hk⟩

/-- **The length of a neck matters only for the sign**: for insertions in front of the neck the
numbers of two unions agree up to a sign which does not depend on the insertions. -/
theorem IsUnion.exists_forall_number_eq {n : Counting} (hn : IsInvariant n) (hX : X.IsConnected)
    (h : L.IsUnion R X i k T) (h' : L.IsUnion R X' i' k' T') :
    ∃ ε : ℤˣ, ∀ (l : List (Place L.toPiece)) (m : List (Place R.toPiece)) l₁ m₁ l₂ m₂,
      (∀ p ∈ l, p.zeros ⊆ {x | L.neckTime x < 1}) → (∀ p ∈ m, p.zeros ⊆ {x | R.neckTime x < 1}) →
      List.Forall₂ (Place.IsImage i) l l₁ → List.Forall₂ (Place.IsImage k) m m₁ →
      List.Forall₂ (Place.IsImage i') l l₂ → List.Forall₂ (Place.IsImage k') m m₂ →
      IsSeparated (l₁ ++ m₁) → n X' (l₂ ++ m₂) = ε * n X (l₁ ++ m₁) := by
  obtain ⟨σ, hσ⟩ := h'.exists_isLongNeck
  have hT := h'.one_le
  have key (r : ℝ) : ∃ ε : ℤˣ, r < 1 → ∀ (l : List (Place L.toPiece)) (m : List (Place R.toPiece))
      l₁ m₁ l₂ m₂, (∀ p ∈ l, ∀ x ∈ p.zeros, L.neckTime x < r) →
      (∀ p ∈ m, ∀ x ∈ p.zeros, R.neckTime x < r) →
      List.Forall₂ (Place.IsImage i) l l₁ → List.Forall₂ (Place.IsImage k) m m₁ →
      List.Forall₂ (Place.IsImage i') l l₂ → List.Forall₂ (Place.IsImage k') m m₂ →
      IsSeparated (l₁ ++ m₁) → n X' (l₂ ++ m₂) = ε * n X (l₁ ++ m₁) := by
    rcases le_or_gt 1 r with hr | hr
    · exact ⟨1, fun h => absurd h hr.not_gt⟩
    obtain ⟨φ, hφ, hφs, ⟨K, hK, hKφ⟩, hi, hk⟩ := h.exists_isPart h' hr
    obtain ⟨ε, hε⟩ := hn.part hX hφ hφs ⟨K, hK, fun x hx => ⟨1, one_mem _, fun m =>
      (hKφ x hx m).trans (by simp [Matrix.one_apply])⟩⟩
    refine ⟨ε, fun _ l m l₁ m₁ l₂ m₂ hl hm hl₁ hm₁ hl₂ hm₂ hs => ?_⟩
    have h1 := Place.forall₂_isMove_map (X := X.toPiece) (X' := X'.toPiece) hφ
      (isOpen_lt L.isNeckTimeFunction.contMDiff.continuous continuous_const)
      (fun x (hx : L.neckTime x < r) => hσ.left.source_eq.superset (show _ < 2 * T' by linarith))
      (fun g x hx => ⟨(L.isNeckTimeFunction.smul g x).trans_lt hx, hσ.left.map_smul g x
        (by linarith [show L.neckTime x < r from hx])⟩) hi hl hl₁ hl₂
    have h2 := Place.forall₂_isMove_map (X := X.toPiece) (X' := X'.toPiece) hφ
      (isOpen_lt R.isNeckTimeFunction.contMDiff.continuous continuous_const)
      (fun x (hx : R.neckTime x < r) => hσ.right.source_eq.superset (show _ < 2 * T' by linarith))
      (fun g x hx => ⟨(R.isNeckTimeFunction.smul g x).trans_lt hx, hσ.right.map_smul g x
        (by linarith [show R.neckTime x < r from hx])⟩) hk hm hm₁ hm₂
    have h3 : List.Forall₂ (Place.IsImage φ) (l₁ ++ m₁) ((l₁ ++ m₁).map (Place.map hφ)) :=
      List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun p _ => Place.isImage_map hφ p)
    rw [← hε _ _ hs h3]
    refine (hn.append_congr (m := []) ((hφ.isConnected_iff hφs).1 hX) ?_
      ((IsSeparated.of_isImage hφ h3).1 hs)).2.symm
    rw [List.map_append]
    exact List.rel_append h1 h2
  choose ε hε using key
  obtain ⟨e, he⟩ : ∃ e, ∃ᶠ r in 𝓝[<] (1 : ℝ), ε r = e := by
    by_contra! h
    obtain ⟨r, h1, h2⟩ := ((h 1).and (h (-1))).exists
    exact (Int.units_eq_one_or (ε r)).elim h1 h2
  have hev {Y : Piece (Fin 2 → ℤˣ) pairTwist} {s : Y → ℝ} (hs : Continuous s) {l : List (Place Y)}
      (hl : ∀ p ∈ l, p.zeros ⊆ {x | s x < 1}) :
      ∀ᶠ r in 𝓝[<] (1 : ℝ), ∀ p ∈ l, ∀ x ∈ p.zeros, s x < r := by
    refine (eventually_all_finite (List.finite_toSet l)).2 fun p hp => ?_
    obtain ⟨a, ha, ha'⟩ := p.isCompact.exists_forall_le' (a := -1) hs.neg.continuousOn
      fun x hx => neg_lt_neg (hl p hp hx)
    filter_upwards [Ioo_mem_nhdsLT (neg_lt.1 ha)] with r hr x hx
    exact (le_neg.1 (ha' x hx)).trans_lt hr.1
  refine ⟨e, fun l m l₁ m₁ l₂ m₂ hl hm hl₁ hm₁ hl₂ hm₂ hs => ?_⟩
  obtain ⟨r, rfl, h1, h2, hr⟩ := (he.and_eventually
    ((hev L.isNeckTimeFunction.contMDiff.continuous hl).and
      ((hev R.isNeckTimeFunction.contMDiff.continuous hm).and self_mem_nhdsWithin))).exists
  exact hε r hr l m l₁ m₁ l₂ m₂ h1 h2 hl₁ hm₁ hl₂ hm₂ hs

end TwistedHalf

end FurtherProofs.PropertyP
