/-
Necks in twisted spaces which are replaced by other pieces.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.FrameRotation
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.LiftedPlaces
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.SwappedFamily

/-!
# Families of traded necks

Several necks in a twisted space are replaced by copies of one piece, and the numbers are multiplied
by a constant.

## Main definitions

* `FurtherProofs.PropertyP.IsFamilyTrade`: the new twisted space.

## Main results

* `FurtherProofs.PropertyP.IsFamilyTrade.option`: one more neck is traded.
* `FurtherProofs.PropertyP.exists_isFamilyTrade`: all necks of a finite family are traded.
-/

open scoped Manifold ContDiff Quaternion
open Set Function Manifold TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

section Images

variable {G : Type} [Group G] {q : G → ℍ[ℝ]} {X Y Z : Piece G q} {f : X → Y} {g : Y → Z}

theorem Place.IsImage.comp {p : Place X} {p' : Place Y} {p'' : Place Z} (hg : p'.IsImage g p'')
    (hf : p.IsImage f p') : p.IsImage (g ∘ f) p'' where
  region_eq := by rw [hg.region_eq, hf.region_eq, image_comp]
  apply_eq x hx := (hg.apply_eq _ (hf.region_eq.superset ⟨x, hx, rfl⟩)).trans (hf.apply_eq x hx)

theorem Place.forall₂_isImage (hf : Piece.IsPart f) (l : List (Place X)) :
    List.Forall₂ (Place.IsImage f) l (l.map (Place.map hf)) :=
  List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun p _ => p.isImage_map hf)

/-- Images of lists are taken in two steps. -/
theorem Place.forall₂_map_isImage (hf : Piece.IsPart f) {l : List (Place X)} {l' : List (Place Z)}
    (h : List.Forall₂ (Place.IsImage (g ∘ f)) l l') :
    List.Forall₂ (Place.IsImage g) (l.map (Place.map hf)) l' :=
  List.forall₂_map_left_iff.2 (h.imp fun _ _ hp => hp.of_comp hf)

theorem Place.forall₂_isImage_map (hg : Piece.IsPart g) {l : List (Place X)} {l' : List (Place Y)}
    (h : List.Forall₂ (Place.IsImage f) l l') :
    List.Forall₂ (Place.IsImage (g ∘ f)) l (l'.map (Place.map hg)) :=
  List.forall₂_map_right_iff.2 (h.imp fun _ _ hp => (Place.isImage_map hg _).comp hp)

/-- Surfaces off the old necks are off the new ones. -/
theorem Piece.IsSwap.disjoint_zeros {P₀ P : Piece G q} {τ₀ : P₀ → ℝ} {τ : P → ℝ} {k : P₀ → P}
    {J : Type} {e : J → P₀ → X} {e' : J → P → Y} {U : Opens X} {hU : ∀ (g : G), ∀ x ∈ U, g • x ∈ U}
    {ι : X.restrict U hU → Y} (h : Piece.IsSwap τ₀ τ k e e' ι) (hk : Piece.IsFar τ₀ τ k)
    {l : List (Place (X.restrict U hU))} {l₁ : List (Place X)} {l₂ : List (Place Y)}
    (hl₁ : List.Forall₂ (Place.IsImage (X := X.restrict U hU) (Subtype.val : U → X)) l l₁)
    (hl₂ : List.Forall₂ (Place.IsImage ι) l l₂)
    (hle : ∀ p ∈ l₁, ∀ j, Disjoint p.zeros (range (e j))) :
    ∀ p ∈ l₂, ∀ j, Disjoint p.zeros (range (e' j)) := fun p hp j => disjoint_left.2
  ((Place.forall_zeros_iff hl₂ (P := (· ∉ range (e' j)))).2 (fun p hp x hx ⟨y, hy⟩ => by
    obtain ⟨x₀, -, -, h2⟩ := (h.apply_eq_iff hk x j y).1 hy.symm
    exact (Place.forall_zeros_iff hl₁ (P := (· ∉ range (e j)))).1 (fun p hp x hx =>
      disjoint_left.1 (hle p hp j) hx) p hp x hx ⟨_, h2⟩) p hp)

end Images

/-- The twisted space `X'` is made from `X` by replacing the necks `e j` by copies of the piece `P`.
The copies have the same frame and the same complex structure, and the numbers `n` of both spaces
are proportional. -/
structure IsFamilyTrade (n : Counting) {P₀ P : Piece (Fin 2 → ℤˣ) pairTwist} (τ₀ : P₀ → ℝ)
    (τ : P → ℝ) (f : P₀ → P) {F : Fin 4 → (y : P) → TangentSpace (𝓡 4) y}
    (hF : IsLocalFrameOn (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ∞ F univ) (hFt : IsTwist F pairTwist)
    (w : P → ℍ[ℝ]) {X X' : TwistedSpace} {J : Type} (e : J → P₀ → X.toPiece)
    (e' : J → P → X'.toPiece) {U : Opens X.toPiece} {hU : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ U, g • x ∈ U}
    (κ : X.toPiece.restrict U hU → X'.toPiece) : Prop extends Piece.IsSwap τ₀ τ f e e' κ where
  carriesField : Piece.CarriesField κ (fun x : U => X.complexField x.1) X'.complexField
  carriesField_new (j : J) : Piece.CarriesField (X := P.reframe hF hFt) (e' j) w X'.complexField
  exists_isCompact : ∃ C, IsCompact C ∧ ∀ x : U, x.1 ∉ C → Piece.IsRotationAt κ x
  exists_isCompact_new (j : J) : ∃ C, IsCompact C ∧ ∀ y ∉ C, |τ y| ≤ 4 →
    Piece.IsRotationAt (X := P.reframe hF hFt) (e' j) y
  exists_number : ∃ c : ℚ, c ≠ 0 ∧ ∀ (l : List (Place (X.toPiece.restrict U hU))) l₁ l₂,
    IsSeparated l →
    List.Forall₂ (Place.IsImage (X := X.toPiece.restrict U hU) (Subtype.val : U → X.toPiece)) l l₁ →
    List.Forall₂ (Place.IsImage κ) l l₂ → (n X' l₂ : ℚ) = c * n X l₁

variable {n : Counting} {P₀ P : Piece (Fin 2 → ℤˣ) pairTwist} {τ₀ : P₀ → ℝ}
  {τ : P → ℝ} {f : P₀ → P} {F : Fin 4 → (y : P) → TangentSpace (𝓡 4) y}
  {hF : IsLocalFrameOn (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ∞ F univ} {hFt : IsTwist F pairTwist}
  {w : P → ℍ[ℝ]} {X X' X'' : TwistedSpace}

namespace IsFamilyTrade

variable {J : Type} {e : J → P₀ → X.toPiece} {e' : J → P → X'.toPiece} {U : Opens X.toPiece}
  {hU : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ U, g • x ∈ U} {κ : X.toPiece.restrict U hU → X'.toPiece}
  (h : IsFamilyTrade n τ₀ τ f hF hFt w e e' κ)

include h in
theorem isPart_reframe (j : J) : Piece.IsPart (X := P.reframe hF hFt) (e' j) :=
  (h.isPart_new j).reframe (h.carriesField_new j).isSpin

/-- **One more neck is traded.** -/
theorem option [Finite J] (hf : Piece.IsFar τ₀ τ f) (h0 : IsCompact {x | |τ₀ x| ≤ 5})
    {e₀ : P₀ → X.toPiece} (hd : ∀ j, Disjoint (range e₀) (range (e j))) {k : P₀ → X'.toPiece}
    (hk : ∀ x, k x = κ ⟨e₀ x, h.toIsSwap.mem_of_disjoint hd x⟩) {k' : P → X''.toPiece}
    {V : Opens X'.toPiece} {hV : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ V, g • x ∈ V}
    {κ' : X'.toPiece.restrict V hV → X''.toPiece}
    (h' : IsFamilyTrade n τ₀ τ f hF hFt w (fun _ : Unit => k) (fun _ => k') κ')
    (he₀ : Piece.IsPart e₀) {e'' : Option J → P → X''.toPiece} (h1 : e'' none = k')
    (h2 : ∀ j y, e'' (some j) y =
      κ' ⟨e' j y, h.toIsSwap.mem_of_disjoint' hf hd hk h'.toIsSwap j y⟩) :
    IsFamilyTrade (X := X) n τ₀ τ f hF hFt w (fun j : Option J => j.elim e₀ e) e''
      (hU := Piece.smul_mem_preimagePart h.isPart hV) fun x : Piece.preimagePart h.isPart V =>
        κ' ⟨κ ⟨x.1, x.2.1⟩, x.2.2⟩ := by
  have hs := h.toIsSwap.option hf hd hk h'.toIsSwap he₀ h1 h2
  have hO := Piece.smul_mem_preimagePart h.isPart hV
  have hi := Piece.isEmbedding_codRestrict (Piece.isEmbedding_val _ hO) U hU fun x => x.2.1
  have h3 : Piece.CarriesField (X := X.toPiece.restrict (Piece.preimagePart h.isPart V) hO)
      (fun x : Piece.preimagePart h.isPart V => κ ⟨x.1, x.2.1⟩) (fun x => X.complexField x.1)
      X'.complexField :=
    h.carriesField.comp (hi.carriesField fun _ => rfl) h.isPart hi.isPart
  obtain ⟨h4, h5⟩ := (h.isPart.comp hi.isPart).codRestrict h3 V hV fun x => x.2.2
  have h6 : ∀ j, Piece.IsPart (X := P.reframe hF hFt) (Y := X'.toPiece.restrict V hV)
      (fun y => (⟨e' j y, h.toIsSwap.mem_of_disjoint' hf hd hk h'.toIsSwap j y⟩ : V)) ∧
      Piece.CarriesField (X := P.reframe hF hFt) (Y := X'.toPiece.restrict V hV)
        (fun y => (⟨e' j y, h.toIsSwap.mem_of_disjoint' hf hd hk h'.toIsSwap j y⟩ : V)) w
        (fun x => X'.complexField x.1) := fun j =>
    (h.isPart_reframe j).codRestrict (h.carriesField_new j) V hV _
  refine ⟨hs, h'.carriesField.comp h5 h'.isPart h4, fun j => ?_, ?_, fun j => ?_, ?_⟩
  · cases j with
    | none => exact h1 ▸ h'.carriesField_new ()
    | some j =>
      rw [funext (h2 j)]
      exact h'.carriesField.comp (h6 j).2 h'.isPart (h6 j).1
  · obtain ⟨C, hC, h7⟩ := h.exists_isCompact
    obtain ⟨C', hC', h8⟩ := h'.exists_isCompact
    obtain ⟨C₁, hC₁, h9⟩ := h.toIsSwap.exists_isCompact_preimage hf h0 hC'
    refine ⟨C ∪ C₁, hC.union hC₁, fun x hx => ?_⟩
    exact (h8 ⟨_, x.2.2⟩ fun hx' => hx (.inr (h9 ⟨x.1, x.2.1⟩ hx'))).comp h'.isPart h4
      (((h7 ⟨x.1, x.2.1⟩ fun hx' => hx (.inl hx')).comp h.isPart hi.isPart
        (hi.isRotationAt x)).codRestrict (h.isPart.comp hi.isPart) fun x => x.2.2)
  · cases j with
    | none =>
      rw [h1]
      exact h'.exists_isCompact_new ()
    | some j =>
      obtain ⟨C, hC, h7⟩ := h.exists_isCompact_new j
      obtain ⟨C', hC', h8⟩ := h'.exists_isCompact
      refine ⟨_, hC.union (h.toIsSwap.isCompact_preimage hC' j), fun y hy hy' => ?_⟩
      rw [funext (h2 j)]
      exact (h8 ⟨e' j y, _⟩ fun hy'' => hy (.inr ⟨hy', hy''⟩)).comp h'.isPart (h6 j).1
        ((h7 y (fun h9 => hy (.inl h9)) hy').codRestrict (h.isPart_reframe j) _)
  · obtain ⟨c, hc, h7⟩ := h.exists_number
    obtain ⟨c', hc', h8⟩ := h'.exists_number
    refine ⟨c' * c, mul_ne_zero hc' hc, fun l l₁ l₂ hl hl₁ hl₂ => ?_⟩
    have h9 := Place.forall₂_isImage h4 l
    have h10 := (Piece.isEmbedding_val V hV).isPart
    rw [h8 (l.map (Place.map h4)) ((l.map (Place.map h4)).map (Place.map h10)) l₂
      ((IsSeparated.of_isImage h4 h9).1 hl) (Place.forall₂_map_isImage h4
        (Place.forall₂_isImage_map h10 h9)) (Place.forall₂_map_isImage h4 hl₂),
      h7 (l.map (Place.map hi.isPart)) l₁ _
        ((IsSeparated.of_isImage hi.isPart (Place.forall₂_isImage hi.isPart l)).1 hl)
        (Place.forall₂_map_isImage hi.isPart hl₁) (Place.forall₂_map_isImage hi.isPart
          (Place.forall₂_isImage_map h10 h9)), mul_assoc]

end IsFamilyTrade

/-- Two lists of images of the same places. -/
theorem Place.forall₂_isImage_id {G : Type} [Group G] {q : G → ℍ[ℝ]} {X Y : Piece G q} {f : X → Y}
    {l : List (Place X)} {l₁ l₂ : List (Place Y)} (h₁ : List.Forall₂ (Place.IsImage f) l l₁)
    (h₂ : List.Forall₂ (Place.IsImage f) l l₂) : List.Forall₂ (Place.IsImage id) l₁ l₂ := by
  induction h₁ generalizing l₂ with
  | nil =>
    cases h₂
    exact .nil
  | cons hp h ih =>
    cases h₂ with
    | cons hp' h' =>
      refine .cons ⟨by rw [image_id, hp.region_eq, hp'.region_eq], fun x hx => ?_⟩ (ih h')
      obtain ⟨y, hy, rfl⟩ := hp.region_eq.subset hx
      exact (hp'.apply_eq y hy).trans (hp.apply_eq y hy).symm

namespace IsFamilyTrade

theorem reindex {J J' : Type} (σ : J' ≃ J) {e : J → P₀ → X.toPiece} {e' : J → P → X'.toPiece}
    {U : Opens X.toPiece} {hU : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ U, g • x ∈ U}
    {κ : X.toPiece.restrict U hU → X'.toPiece} (h : IsFamilyTrade n τ₀ τ f hF hFt w e e' κ) :
    IsFamilyTrade n τ₀ τ f hF hFt w (e ∘ σ) (e' ∘ σ) κ where
  isPart_old j := h.isPart_old (σ j)
  disjoint_old _ _ hij := h.disjoint_old (σ.injective.ne hij)
  isPart := h.isPart
  isPart_new j := h.isPart_new (σ j)
  disjoint_new _ _ hij := h.disjoint_new (σ.injective.ne hij)
  mem_iff y := (h.mem_iff y).trans σ.surjective.forall
  mem_range_iff y := (h.mem_range_iff y).trans σ.surjective.forall
  apply_eq j := h.apply_eq (σ j)
  carriesField := h.carriesField
  carriesField_new j := h.carriesField_new (σ j)
  exists_isCompact := h.exists_isCompact
  exists_isCompact_new j := h.exists_isCompact_new (σ j)
  exists_number := h.exists_number

/-- Nothing is traded. -/
theorem of_isEmpty (hn : IsInvariant n) (hX : X.IsConnected) {J : Type} [IsEmpty J]
    (e : J → P₀ → X.toPiece) (e' : J → P → X.toPiece) :
    IsFamilyTrade (X := X) n τ₀ τ f hF hFt w e e' (U := ⊤) (hU := fun _ _ _ => trivial)
      Subtype.val where
  isPart_old j := isEmptyElim j
  disjoint_old i := isEmptyElim i
  isPart := (Piece.isEmbedding_val ⊤ _).isPart
  isPart_new j := isEmptyElim j
  disjoint_new i := isEmptyElim i
  mem_iff y := ⟨fun _ j => isEmptyElim j, fun _ => trivial⟩
  mem_range_iff y := ⟨fun _ j => isEmptyElim j, fun _ => ⟨⟨y, trivial⟩, rfl⟩⟩
  apply_eq j := isEmptyElim j
  carriesField := (Piece.isEmbedding_val ⊤ _).carriesField fun _ => rfl
  carriesField_new j := isEmptyElim j
  exists_isCompact := ⟨∅, isCompact_empty, fun x _ => (Piece.isEmbedding_val ⊤ _).isRotationAt x⟩
  exists_isCompact_new j := isEmptyElim j
  exists_number := by
    obtain ⟨ε, hε⟩ := hn.part hX Piece.IsPart.id surjective_id
      ⟨∅, isCompact_empty, fun x _ => Piece.IsEmbedding.id.isRotationAt x⟩
    refine ⟨(ε : ℤ), by simp, fun l l₁ l₂ hl hl₁ hl₂ => ?_⟩
    rw [hε l₁ l₂ ((IsSeparated.of_isImage (Piece.isEmbedding_val ⊤ _).isPart hl₁).1 hl)
      (Place.forall₂_isImage_id hl₁ hl₂), Int.cast_mul]

end IsFamilyTrade

/-- **All necks are traded** if every single neck can be. -/
theorem exists_isFamilyTrade {Q : Piece (Fin 2 → ℤˣ) pairTwist} {G : P₀ → Q} (hn : IsInvariant n)
    (hG : Piece.IsPart G) (hG' : Surjective G) (h0 : IsCompact {x | |τ₀ x| ≤ 5}) {s : Q → ℍ[ℝ]}
    (h : ∀ ⦃X : TwistedSpace⦄ ⦃k : Q → X.toPiece⦄, X.IsConnected → Piece.IsPart k →
      Piece.CarriesField k s X.complexField → Piece.IsFar τ₀ τ f ∧
        ∃ (X' : TwistedSpace) (k' : P → X'.toPiece) (U : Opens X.toPiece)
          (hU : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ U, g • x ∈ U) (κ : X.toPiece.restrict U hU → X'.toPiece),
          X'.IsConnected ∧
            IsFamilyTrade n τ₀ τ f hF hFt w (fun _ : Unit => k ∘ G) (fun _ => k') κ)
    (hX : X.IsConnected) {J : Type} [Finite J] {k : J → Q → X.toPiece}
    (hk : ∀ j, Piece.IsPart (k j)) (hks : ∀ j, Piece.CarriesField (k j) s X.complexField)
    (hkd : Pairwise (Disjoint on fun j => range (k j))) :
    ∃ (X' : TwistedSpace) (e' : J → P → X'.toPiece) (U : Opens X.toPiece)
      (hU : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ U, g • x ∈ U) (κ : X.toPiece.restrict U hU → X'.toPiece),
      X'.IsConnected ∧ IsFamilyTrade n τ₀ τ f hF hFt w (fun j => k j ∘ G) e' κ := by
  refine Finite.induction_empty_option (P := fun J : Type => ∀ {k : J → Q → X.toPiece},
    (∀ j, Piece.IsPart (k j)) → (∀ j, Piece.CarriesField (k j) s X.complexField) →
    (Pairwise (Disjoint on fun j => range (k j))) →
    ∃ (X' : TwistedSpace) (e' : J → P → X'.toPiece) (U : Opens X.toPiece)
      (hU : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ U, g • x ∈ U) (κ : X.toPiece.restrict U hU → X'.toPiece),
      X'.IsConnected ∧ IsFamilyTrade n τ₀ τ f hF hFt w (fun j => k j ∘ G) e' κ)
    (fun {α β} σ ih k hk hks hkd => ?_) (fun {k} hk hks hkd => ?_) (fun {α} _ ih k hk hks hkd => ?_)
    J hk hks hkd
  · obtain ⟨X', e', U, hU, κ, hX', h1⟩ := ih (k := k ∘ σ) (fun j => hk _) (fun j => hks _)
      fun i j hij => hkd (σ.injective.ne hij)
    refine ⟨X', e' ∘ σ.symm, U, hU, κ, hX', ?_⟩
    have h2 := h1.reindex σ.symm
    have h3 : (fun j => (k ∘ σ) j ∘ G) ∘ σ.symm = fun j => k j ∘ G := funext fun j => by simp
    rwa [h3] at h2
  · exact ⟨X, fun j => j.elim, ⊤, _, Subtype.val, hX, .of_isEmpty hn hX _ _⟩
  · obtain ⟨X', e', U, hU, κ, hX', h1⟩ := ih (k := k ∘ some) (fun j => hk _) (fun j => hks _)
      fun i j hij => hkd ((Option.some_injective α).ne hij)
    have hd : ∀ j, Disjoint (range (k none ∘ G)) (range (k (some j) ∘ G)) := fun j =>
      (hkd (Option.some_ne_none j).symm).mono (range_comp_subset_range _ _)
        (range_comp_subset_range _ _)
    have hm : ∀ x, k none x ∈ U := fun x => by
      obtain ⟨x, rfl⟩ := hG' x
      exact h1.toIsSwap.mem_of_disjoint hd x
    obtain ⟨h2, h3⟩ := (hk none).codRestrict (hks none) U hU hm
    obtain ⟨hf, X'', k', V, hV, κ', hX'', h4⟩ := h hX' (h1.isPart.comp h2)
      (h1.carriesField.comp h3 h1.isPart h2)
    have h5 := h1.option hf h0 hd (fun x => rfl) h4 ((hk none).comp hG) (e'' := fun j => j.elim k'
      fun j y => κ' ⟨e' j y, h1.toIsSwap.mem_of_disjoint' hf hd (fun x => rfl) h4.toIsSwap j y⟩) rfl
      fun j y => rfl
    have h6 : (fun j : Option α => j.elim (k none ∘ G) fun j => (k ∘ some) j ∘ G) =
      fun j => k j ∘ G := funext fun j => by cases j <;> rfl
    rw [h6] at h5
    exact ⟨X'', _, _, _, _, hX'', h5⟩

end FurtherProofs.PropertyP
