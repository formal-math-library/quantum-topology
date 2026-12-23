/-
Odd tori in several necks are removed.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Exchange
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.LiftedPlaces

/-!
# Several holes

An odd torus is removed in each of several disjoint necks.  The space with the new ends is an open
part of the old one.

## Main definitions

* `FurtherProofs.PropertyP.IsHoled n L e`: ends are made in the middles of the necks in `L`.

## Main results

* `FurtherProofs.PropertyP.Piece.IsPart.exists_lift`: embeddings are lifted to a smaller piece.
* `FurtherProofs.PropertyP.HasHoles.exists_isHoled`: several holes.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

/-- **Embeddings are lifted** to a part of the piece which contains the image. -/
theorem Piece.IsPart.exists_lift {G : Type} [Group G] {q : G → ℍ[ℝ]} {P X Y : Piece G q} {e : Y → X}
    {s : X → ℍ[ℝ]} {s' : Y → ℍ[ℝ]} {t : P → ℍ[ℝ]} {k : P → X} (he : Piece.IsPart e)
    (hes : Piece.CarriesField e s' s) (hk : Piece.IsPart k) (hks : Piece.CarriesField k t s)
    (h : range k ⊆ range e) :
    ∃ k' : P → Y, (∀ x, e (k' x) = k x) ∧ Piece.IsPart k' ∧ Piece.CarriesField k' t s' := by
  let U : Opens X := ⟨range e, he.isOpenEmbedding.isOpen_range⟩
  have hU : ∀ (g : G), ∀ x ∈ U, g • x ∈ U := by
    rintro g _ ⟨x, rfl⟩
    exact ⟨g • x, he.map_smul g x⟩
  obtain ⟨g, h1, h2, h3⟩ := he.exists_inverse hes U hU subset_rfl
  obtain ⟨h4, h5⟩ := hk.codRestrict hks U hU fun x => h ⟨x, rfl⟩
  exact ⟨_, fun x => h1 _, h2.comp h4, h3.comp h5 h2 h4⟩

/-- The twisted space `Y` is an open part of `X`: ends are made in the middles of the necks in the
list `L`, and this changes only the sign of the numbers with insertions off these necks. -/
structure IsHoled (n : Counting) {X Y : TwistedSpace}
    (L : List (Σ K : SurfaceNeck, K.piece → X.toPiece)) (e : Y.toPiece → X.toPiece) : Prop where
  isPart : Piece.IsPart e
  carriesField : Piece.CarriesField e Y.complexField X.complexField
  mem_or (x : X.toPiece) : x ∈ range e ∨ ∃ k ∈ L, ∃ y, ‖k.1.plane y‖ = 1 ∧ k.2 y = x
  exists_mem : ∀ k ∈ L, ∃ y, ‖k.1.plane y‖ = 1 ∧ k.2 y ∈ range e
  exists_late : ∀ k ∈ L, ∀ t, ∃ y, e y ∈ range k.2 ∧ t < Y.time y
  exists_sign : ∃ ε : ℤˣ, ∀ l l', IsSeparated l →
    (∀ p ∈ l', ∀ k ∈ L, Disjoint p.zeros (range k.2)) → List.Forall₂ (Place.IsImage e) l l' →
    n Y l = ε * n X l'

/-- One hole. -/
theorem SurfaceNeck.IsHole.exists_isHoled {n : Counting} {K : SurfaceNeck} {X Y : TwistedSpace}
    {k : K.piece → X.toPiece} {U : Opens X.toPiece}
    {hU : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ U, g • x ∈ U} {h : X.toPiece.restrict U hU → Y.toPiece}
    (hh : K.IsHole n k h) :
    ∃ e : Y.toPiece → X.toPiece, IsHoled n [⟨K, k⟩] e ∧ ∀ x, x ∈ range e ↔ x ∈ U := by
  have hid : Piece.IsPart (id : Y.toPiece → Y.toPiece) := .id
  have hidf : Piece.CarriesField (id : Y.toPiece → Y.toPiece) Y.complexField Y.complexField :=
    Piece.IsEmbedding.id.carriesField fun _ => rfl
  obtain ⟨g, hg, hgp, hgf⟩ := hh.isPart.exists_lift hh.carriesField hid hidf
    fun y _ => hh.surjective y
  have hv := Piece.isEmbedding_val U hU
  have hv' := hv.carriesField (s := fun x : U => X.complexField x.1) (s' := X.complexField)
    fun _ => rfl
  have hgh : ∀ x, g (h x) = x := fun x => hh.isPart.injective (hg _)
  refine ⟨_, ⟨hv.isPart.comp hgp, hv'.comp hgf hv.isPart hgp, fun x => ?_, ?_, ?_, ?_⟩, fun x =>
    ⟨?_, fun hx => ⟨h ⟨x, hx⟩, congrArg Subtype.val (hgh _)⟩⟩⟩
  · rcases hh.mem_or x with hx | hx
    · exact .inl ⟨h ⟨x, hx⟩, congrArg Subtype.val (hgh _)⟩
    · exact .inr ⟨_, List.mem_singleton_self _, hx⟩
  · simp only [List.forall_mem_singleton]
    obtain ⟨y, hy, hyU⟩ := hh.exists_mem
    exact ⟨y, hy, h ⟨_, hyU⟩, congrArg Subtype.val (hgh _)⟩
  · simp only [List.forall_mem_singleton]
    intro t
    obtain ⟨y, hy, hyt⟩ := hh.exists_late t
    exact ⟨_, ⟨y, (congrArg Subtype.val (hgh ⟨k y, hy⟩)).symm⟩, hyt⟩
  · obtain ⟨ε, hε⟩ := hh.exists_sign
    have h1 : ∀ l : List (Place Y.toPiece),
        List.Forall₂ (Place.IsImage h) (l.map (Place.map hgp)) l := fun l => by
      refine List.forall₂_map_left_iff.2 (List.forall₂_same.2 fun p _ => ⟨?_, ?_⟩)
      · refine Eq.trans ?_ (image_image h g p.region).symm
        simp [hg]
      · rintro _ ⟨y, -, rfl⟩
        exact (congrArg p.toFun (hg y)).trans (hgp.injective.extend_apply _ _ y).symm
    exact ⟨ε, fun l l' hl hl' h2 => hε (l.map (Place.map hgp)) l' l
      ((IsSeparated.of_isImage hh.isPart (h1 l)).2 hl)
      (fun p hp => hl' p hp ⟨K, k⟩ (List.mem_singleton_self _))
      (List.forall₂_map_left_iff.2 (h2.imp fun p p' hp => hp.of_comp hgp)) (h1 l)⟩
  · rintro ⟨y, rfl⟩
    exact (g y).2

/-- No hole. -/
theorem isHoled_nil {n : Counting} (hn : IsInvariant n) {X : TwistedSpace} (hX : X.IsConnected) :
    IsHoled n [] (id : X.toPiece → X.toPiece) := by
  refine ⟨.id, Piece.IsEmbedding.id.carriesField fun _ => rfl, fun x => .inl ⟨x, rfl⟩, by simp,
    by simp, 1, fun l l' hl _ h => ?_⟩
  rw [Units.val_one, one_mul]
  refine (hn.append_congr hX (m := []) (h.imp fun p p' hp => ?_) hl).2
  have h1 : p'.region = p.region := hp.region_eq.trans (image_id _)
  exact ⟨(hp.zeros_eq.trans (image_id _)).symm, Place.isMove_of_eqOn p.isOpen_region
    (fun g x => p.smul_mem g) (subset_inter subset_rfl h1.ge)
    (union_subset (fun x hx => hx.1) fun x hx => h1.le hx.1) fun x hx => (hp.apply_eq x hx).symm⟩

section

variable {n : Counting} {X Y Z : TwistedSpace} {L : List (Σ K : SurfaceNeck, K.piece → X.toPiece)}
  {e : Y.toPiece → X.toPiece} {K : SurfaceNeck} {k : K.piece → X.toPiece}

/-- Other necks are lifted to the space with holes. -/
theorem IsHoled.exists_isIn (he : IsHoled n L e) (hk : K.IsIn X k)
    (hkL : ∀ κ ∈ L, Disjoint (range k) (range κ.2)) :
    ∃ k' : K.piece → Y.toPiece, (∀ x, e (k' x) = k x) ∧ K.IsIn Y k' := by
  have h0 : range k ⊆ range e := by
    rintro _ ⟨x, rfl⟩
    refine (he.mem_or (k x)).resolve_right ?_
    rintro ⟨κ, hκ, y, -, hy⟩
    exact disjoint_range_iff.1 (hkL κ hκ) x y hy.symm
  obtain ⟨k', hk', hkp, hkf⟩ := he.isPart.exists_lift he.carriesField hk.isPart hk.carriesField h0
  exact ⟨k', hk', hkp, hkf⟩

/-- One more hole. -/
theorem IsHoled.cons (he : IsHoled n L e) {k' : K.piece → Y.toPiece} (hk' : ∀ x, e (k' x) = k x)
    {e' : Z.toPiece → Y.toPiece} (he' : IsHoled n [⟨K, k'⟩] e')
    (hkL : ∀ κ ∈ L, Disjoint (range k) (range κ.2)) : IsHoled n (⟨K, k⟩ :: L) (e ∘ e') := by
  have h1 : ∀ y, y ∈ range e' ∨ ∃ x, ‖K.plane x‖ = 1 ∧ k' x = y := fun y => by
    simpa only [List.mem_singleton, exists_eq_left] using he'.mem_or y
  have h2 : ∀ κ ∈ L, ∀ y, e y ∈ range κ.2 → y ∈ range e' := fun κ hκ y hy => by
    refine (h1 y).resolve_right ?_
    rintro ⟨x, -, rfl⟩
    rw [hk'] at hy
    exact disjoint_left.1 (hkL κ hκ) ⟨x, rfl⟩ hy
  have h3 := he'.exists_mem _ (List.mem_singleton_self _)
  have h4 := he'.exists_late _ (List.mem_singleton_self _)
  obtain ⟨ε, hε⟩ := he.exists_sign
  obtain ⟨ε', hε'⟩ := he'.exists_sign
  refine ⟨he.isPart.comp he'.isPart,
    he.carriesField.comp he'.carriesField he.isPart he'.isPart, fun x => ?_,
    List.forall_mem_cons.2 ⟨?_, fun κ hκ => ?_⟩, List.forall_mem_cons.2 ⟨fun t => ?_,
      fun κ hκ t => ?_⟩, ε' * ε, fun l l' hl hl' h5 => ?_⟩
  · rcases he.mem_or x with ⟨y, rfl⟩ | ⟨κ, hκ, hx⟩
    · rcases h1 y with ⟨z, rfl⟩ | ⟨z, hz, rfl⟩
      · exact .inl ⟨z, rfl⟩
      · exact .inr ⟨_, List.mem_cons_self, z, hz, (hk' z).symm⟩
    · exact .inr ⟨κ, List.mem_cons_of_mem _ hκ, hx⟩
  · obtain ⟨y, hy, z, hz⟩ := h3
    exact ⟨y, hy, z, (congrArg e hz).trans (hk' y)⟩
  · obtain ⟨y, hy, z, hz⟩ := he.exists_mem κ hκ
    obtain ⟨w, rfl⟩ := h2 κ hκ z (hz ▸ ⟨y, rfl⟩)
    exact ⟨y, hy, w, hz⟩
  · obtain ⟨y, ⟨z, hz⟩, hy⟩ := h4 t
    exact ⟨y, ⟨z, (hk' z).symm.trans (congrArg e hz)⟩, hy⟩
  · obtain ⟨r, hr⟩ := ((Z.isEndSystem.isCompact_le t).image
      (Y.isEndSystem.contMDiff.continuous.comp he'.isPart.contMDiff.continuous)).bddAbove
    obtain ⟨y, hy, hyr⟩ := he.exists_late κ hκ r
    obtain ⟨w, rfl⟩ := h2 κ hκ y hy
    exact ⟨w, hy, lt_of_not_ge fun h => (hr ⟨w, h, rfl⟩).not_gt hyr⟩
  · have h6 : List.Forall₂ (Place.IsImage e) (l.map (Place.map he'.isPart)) l' :=
      List.forall₂_map_left_iff.2 (h5.imp fun p p' hp => hp.of_comp he'.isPart)
    have h7 : List.Forall₂ (Place.IsImage e') l (l.map (Place.map he'.isPart)) :=
      List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun p _ => p.isImage_map _)
    have h8 := (Place.forall_zeros_iff h6 (P := (· ∉ range k))).1 fun p hp =>
      disjoint_left.1 (hl' p hp _ List.mem_cons_self)
    rw [hε' l _ hl (fun p hp => List.forall_mem_singleton.2 (disjoint_left.2 ?_)) h7,
      hε _ l' ((IsSeparated.of_isImage he'.isPart h7).1 hl)
        (fun p hp κ hκ => hl' p hp κ (List.mem_cons_of_mem _ hκ)) h6, Units.val_mul, mul_assoc]
    rintro _ hx ⟨z, rfl⟩
    exact h8 p hp _ hx ⟨z, (hk' z).symm⟩

end

/-- **Several holes.** -/
theorem HasHoles.exists_isHoled {n : Counting} (hH : HasHoles n) (hn : IsInvariant n)
    {X : TwistedSpace} (hX : X.IsConnected) {L : List (Σ K : SurfaceNeck, K.piece → X.toPiece)}
    (hL : ∀ k ∈ L, k.1.IsIn X k.2) (hd : L.Pairwise fun k k' => Disjoint (range k.2) (range k'.2)) :
    ∃ (Y : TwistedSpace) (e : Y.toPiece → X.toPiece), Y.IsConnected ∧ IsHoled n L e := by
  induction L with
  | nil => exact ⟨X, id, hX, isHoled_nil hn hX⟩
  | cons k L ih =>
    obtain ⟨hk, hL⟩ := List.forall_mem_cons.1 hL
    obtain ⟨hkL, hd⟩ := List.pairwise_cons.1 hd
    obtain ⟨Y, e, hY, he⟩ := ih hL hd
    obtain ⟨k', hk', hkY⟩ := he.exists_isIn hk hkL
    obtain ⟨Z, U, hU, h, hZ, hh⟩ := hH hkY hY
    obtain ⟨e', he', -⟩ := hh.exists_isHoled
    exact ⟨Z, e ∘ e', hZ, he.cons hk' he' hkL⟩

/-- **Numbers in the space with holes**, for insertions which are lifted. -/
theorem IsHoled.exists_places {n : Counting} (hn : IsInvariant n) {X Y : TwistedSpace}
    {L : List (Σ K : SurfaceNeck, K.piece → X.toPiece)} {e : Y.toPiece → X.toPiece}
    (he : IsHoled n L e) (hX : X.IsConnected) {l : List (Place X.toPiece)}
    (hl : ∀ p ∈ l, ∀ k ∈ L, Disjoint p.zeros (range k.2)) :
    ∃ (ε : ℤˣ) (l' : List (Place Y.toPiece)),
      (∀ P : X.toPiece → Prop, (∀ p ∈ l, ∀ x ∈ p.zeros, P x) → ∀ p ∈ l', ∀ x ∈ p.zeros, P (e x)) ∧
      ∀ m m', List.Forall₂ (Place.IsImage e) m' m → IsSeparated (m ++ l) →
        (∀ p ∈ m, ∀ k ∈ L, Disjoint p.zeros (range k.2)) →
        IsSeparated (m' ++ l') ∧ n X (m ++ l) = ε * n Y (m' ++ l') := by
  obtain ⟨ε, hε⟩ := he.exists_sign
  obtain ⟨l', h1, h2⟩ := Place.exists_comap he.isPart (l := l) fun p hp x hx =>
    (he.mem_or x).resolve_right fun ⟨k, hk, y, _, hy⟩ => disjoint_left.1 (hl p hp k hk) hx ⟨y, hy⟩
  refine ⟨ε, l', h2, fun m m' hm hml hmL => ?_⟩
  obtain ⟨h3, h4⟩ := hn.append_congr hX h1 hml
  have h5 : List.Forall₂ (Place.IsImage e) (m' ++ l') (m ++ l'.map (Place.map he.isPart)) :=
    List.rel_append hm (List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun p _ =>
      p.isImage_map _))
  have h6 := (IsSeparated.of_isImage he.isPart h5).2 h3
  refine ⟨h6, ?_⟩
  have h7 := h2 (fun x => ∀ k ∈ L, x ∉ range k.2) fun p hp x hx k hk =>
    disjoint_left.1 (hl p hp k hk) hx
  have h8 : ∀ p ∈ m ++ l'.map (Place.map he.isPart), ∀ k ∈ L, Disjoint p.zeros (range k.2) :=
    List.forall_mem_append.2 ⟨hmL, List.forall_mem_map.2 fun p hp k hk => by
      rw [(p.isImage_map he.isPart).zeros_eq, disjoint_left]
      rintro _ ⟨x, hx, rfl⟩
      exact h7 p hp x hx k hk⟩
  rw [h4, hε _ _ h6 h8 h5, ← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]

end FurtherProofs.PropertyP
