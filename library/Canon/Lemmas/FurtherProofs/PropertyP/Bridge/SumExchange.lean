/-
Two twisted spaces are cut at necks and joined crosswise.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.ExchangeSpace
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SumUnion
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.NeckLift

/-!
# Two spaces which are joined crosswise

Each of two twisted spaces is cut at the middle of a neck which does not separate it.  When the
halves of the necks are joined crosswise, the result is connected.

## Main results

* `FurtherProofs.PropertyP.SurfaceNeck.exists_isCut_of_isSum`: the two spaces are cut.
* `FurtherProofs.PropertyP.SurfaceNeck.IsExchange.isConnected_of_isSum`: the result is connected.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

/-- A piece is connected if it is covered by connected ones which meet one of them. -/
theorem Piece.isConnected_of_forall_exists {G A : Type} [Group G] {q : G → ℍ[ℝ]} {W : Piece G q}
    {Q : A → Piece G q} (hQ : ∀ a, (Q a).IsConnected) {g : ∀ a, Q a → W} (hg : ∀ a, IsPart (g a))
    (hW : ∀ w, ∃ a x, g a x = w) (b : A) (hb : ∀ a, ∃ x y, g a x = g b y) : W.IsConnected := by
  intro D hD hDG ⟨w, hw⟩
  have h1 : ∀ a, (∃ x, g a x ∈ D) → ∀ x, g a x ∈ D := fun a h =>
    (hQ a).forall_mem (hg a) hD.isOpen hD.compl.isOpen disjoint_compl_right hDG (fun x => em _) h
  have h2 : ∀ y, g b y ∈ D := by
    obtain ⟨a, x, rfl⟩ := hW w
    obtain ⟨x', y, hxy⟩ := hb a
    exact h1 b ⟨y, hxy ▸ h1 a ⟨x, hw⟩ x'⟩
  refine eq_univ_of_forall fun w => ?_
  obtain ⟨a, x, rfl⟩ := hW w
  obtain ⟨x', y, hxy⟩ := hb a
  exact h1 a ⟨x', hxy ▸ h2 y⟩ x

/-- A twisted space with an end is not compact. -/
theorem TwistedSpace.exists_notMem_of_isCompact {X : TwistedSpace} (hX : 0 < X.card)
    {C : Set X.toPiece} (hC : IsCompact C) : ∃ x, x ∉ C := by
  obtain ⟨r, hr⟩ := (hC.image (f := X.time) X.isEndSystem.contMDiff.continuous).bddAbove
  refine ⟨(X.ends ⟨0, hX⟩).toFun (max r 0 + 1, 0), fun h => ?_⟩
  have h1 := hr (mem_image_of_mem _ h)
  rw [X.isEndSystem.height _ _ _ (by positivity)] at h1
  linarith [le_max_left r 0]

namespace SurfaceNeck

/-- Necks are connected. -/
theorem isConnected_piece (K : SurfaceNeck) : K.piece.IsConnected :=
  IsLabelling.isConnected (hE := finrank_neck) (he := K.isLocalFrameOn)
    (isPreconnected_annulus (X := K) (-1) 1)

variable {K : SurfaceNeck} {X : Bool → TwistedSpace} {Z : TwistedSpace}
  {e : ∀ i, (X i).toPiece → Z.toPiece} (hZ : Z.IsSum X e) {k : ∀ i, K.piece → (X i).toPiece}
  (hk : ∀ i, Piece.IsPart (k i)) (hkc : ∀ i, (K.cut (hk i)).IsConnected) (hX : ∀ i, 0 < (X i).card)

include hZ hkc hX in
/-- **Two spaces are cut**, each at the middle of a neck. -/
theorem exists_isCut_of_isSum : ∃ (V : Opens Z.toPiece)
    (hV : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ V, g • x ∈ V),
    K.IsCut (fun i => e i ∘ k i) (fun i => e (!i) ∘ k (!i)) V ∧
      Piece.HasEnds (V := Z.toPiece.restrict V hV) (fun x : V => Z.time x.1) ∧
      ∀ i x, e i x ∈ V ↔ x ∈ K.outside (hk i) := by
  have he : ∀ i, Piece.IsPart (e i) := fun i => (hZ.isEmbedding i).isPart
  have hek : ∀ i, Piece.IsPart (e i ∘ k i) := fun i => (he i).comp (hk i)
  have hee : ∀ {i j x y}, e i x = e j y → (⟨i, x⟩ : Σ i, (X i).toPiece) = ⟨j, y⟩ := fun h =>
    hZ.bijective.1 h
  let V : Opens Z.toPiece := K.outside (hek false) ⊓ K.outside (hek true)
  have hVi : ∀ i, ∀ z ∈ V, z ∈ K.outside (hek i) := fun i z hz => by
    cases i
    exacts [hz.1, hz.2]
  have hVe : ∀ i x, e i x ∈ V ↔ x ∈ K.outside (hk i) := fun i x => by
    refine ⟨fun h ⟨y, hy, hyx⟩ => hVi i _ h ⟨y, hy, congrArg (e i) hyx⟩, fun h => ?_⟩
    have h1 : ∀ j, e i x ∈ K.outside (hek j) := by
      rintro j ⟨y, hy, hyx⟩
      have h2 := hee hyx
      obtain rfl : j = i := congrArg Sigma.fst h2
      exact h ⟨y, hy, eq_of_heq (Sigma.mk.inj h2).2⟩
    exact ⟨h1 _, h1 _⟩
  have hV : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ V, g • x ∈ V := fun g x hx =>
    ⟨K.smul_mem_outside _ g x hx.1, K.smul_mem_outside _ g x hx.2⟩
  have hkV : ∀ i x, e i (k i x) ∈ V ↔ ‖K.plane x‖ ≠ 1 := fun i x =>
    (hVe i _).trans (not_congr (hk i).injective.mem_set_image)
  refine ⟨V, hV, ⟨hek, fun i => hek _, fun i x hx => (hkV i x).2 hx.ne, fun i x hx =>
    (hkV _ x).2 hx.ne', fun i x hx => ⟨fun h => (hkV i x).1 h hx, fun h => (hkV _ x).1 h hx⟩,
    fun i => .inl ⟨!i, by cases i <;> rfl⟩, fun i => .inl ⟨!i, rfl⟩, fun {y} _ => ?_⟩, ?_, hVe⟩
  · by_cases hy : y ∈ V
    · exact .inl hy
    rcases not_and_or.1 hy with h1 | h1
    · obtain ⟨x, hx, hxy⟩ := not_not.1 h1
      exact .inr ⟨false, x, hx, .inl hxy⟩
    · obtain ⟨x, hx, hxy⟩ := not_not.1 h1
      exact .inr ⟨true, x, hx, .inl hxy⟩
  · intro D hD hDG ⟨⟨w, hwV⟩, hwD⟩ t
    obtain ⟨⟨i, x⟩, rfl⟩ := hZ.bijective.2 w
    have h1 := ((he i).comp (Piece.isEmbedding_val (K.outside (hk i))
      (K.smul_mem_outside (hk i))).isPart).isPart_codRestrict V hV fun x => (hVe i _).2 x.2
    have h2 := (hkc i).forall_mem h1 hD.isOpen hD.compl.isOpen disjoint_compl_right hDG
      (fun x => em _) ⟨⟨x, (hVe i x).1 hwV⟩, hwD⟩
    have h3 : IsCompact {z : Z.toPiece | Z.time z ≤ t} := Z.isEndSystem.isCompact_le t
    have h4 : IsClosed (range (e i)) := by
      have h5 : range (e i) = (range (e !i))ᶜ := by
        ext z
        obtain ⟨⟨j, z⟩, rfl⟩ := hZ.bijective.2 z
        constructor
        · rintro ⟨y, hy⟩ ⟨y', hy'⟩
          have h6 := congrArg Sigma.fst (hee (hy.trans hy'.symm))
          simp at h6
        · intro h6
          obtain rfl : j = i := by
            by_contra h7
            obtain rfl : j = !i := Bool.eq_not_of_ne h7
            exact h6 ⟨z, rfl⟩
          exact ⟨z, rfl⟩
      rw [h5]
      exact (he _).isOpenEmbedding.isOpen_range.isClosed_compl
    have h5 : IsCompact (e i ⁻¹' {z | Z.time z ≤ t}) :=
      (Topology.IsClosedEmbedding.mk (he i).isOpenEmbedding.isEmbedding h4).isCompact_preimage h3
    obtain ⟨y, hy⟩ := TwistedSpace.exists_notMem_of_isCompact (hX i)
      (h5.union (K.isCompact_middle.image (hk i).contMDiff.continuous))
    rw [mem_union, not_or] at hy
    exact ⟨_, h2 ⟨y, hy.2⟩, not_le.1 hy.1⟩

include hZ hkc in
/-- **Both spaces are joined** to a connected one, and none of the new necks separates it. -/
theorem IsExchange.isConnected_of_isSum {V : Opens Z.toPiece}
    {hV : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ V, g • x ∈ V}
    (hE : Piece.HasEnds (V := Z.toPiece.restrict V hV) fun x : V => Z.time x.1)
    (hVe : ∀ i x, e i x ∈ V ↔ x ∈ K.outside (hk i)) {Y : TwistedSpace}
    {d : Bool → K.piece → Y.toPiece} {ι : Z.toPiece.restrict V hV → Y.toPiece}
    (h : K.IsExchange (fun i => e i ∘ k i) (fun i => e (!i) ∘ k (!i)) d ι) :
    Y.IsConnected ∧ ∀ i (hd : Piece.IsPart (d i)), (K.cut hd).IsConnected := by
  have hkV : ∀ i x, ‖K.plane x‖ ≠ 1 → e i (k i x) ∈ V := fun i x hx =>
    (hVe i _).2 ((not_congr (hk i).injective.mem_set_image).2 hx)
  obtain ⟨z, hz⟩ := K.exists_inner
  obtain ⟨z', hz'⟩ := K.exists_outer
  -- the two cut spaces
  let m (i : Bool) (x : K.cut (hk i)) : Z.toPiece.restrict V hV := ⟨e i x.1, (hVe i _).2 x.2⟩
  have hm : ∀ i, Piece.IsPart (m i) := fun i =>
    ((hZ.isEmbedding i).isPart.comp (Piece.isEmbedding_val (K.outside (hk i))
      (K.smul_mem_outside (hk i))).isPart).isPart_codRestrict V hV fun x => (hVe i _).2 x.2
  have hmi : ∀ x : V, ∃ i y, m i y = x := fun ⟨w, hw⟩ => by
    obtain ⟨⟨i, x⟩, rfl⟩ := hZ.bijective.2 w
    exact ⟨i, ⟨x, (hVe i x).1 hw⟩, rfl⟩
  have hc : ∀ i (hd : Piece.IsPart (d i)), (K.cut hd).IsConnected := by
    intro i hd
    have h1 : ∀ x, ι x ∈ K.outside hd := fun x ⟨y, hy, hyx⟩ => h.notMem i hy ⟨x, hyx.symm⟩
    have h2 : ∀ y, d (!i) y ∈ K.outside hd := fun y ⟨y', _, hy⟩ =>
      disjoint_range_iff.1 (h.disjoint (i := i) (j := !i) (by simp)) y' y hy
    let Q : Option Bool → Piece (Fin 2 → ℤˣ) pairTwist
      | none => K.piece
      | some i => K.cut (hk i)
    let g : ∀ a, Q a → K.cut hd
      | none => fun y => ⟨d (!i) y, h2 y⟩
      | some i => fun x => ⟨ι (m i x), h1 _⟩
    refine Piece.isConnected_of_forall_exists (Q := Q) (g := g) ?_ ?_ ?_ none ?_
    · rintro (_ | i)
      exacts [K.isConnected_piece, hkc i]
    · rintro (_ | j)
      exacts [(h.isIn _).isPart.isPart_codRestrict _ _ h2,
        (h.isPart.comp (hm j)).isPart_codRestrict _ _ fun x => h1 _]
    · rintro ⟨w, hw⟩
      rcases h.mem_or w with ⟨x, rfl⟩ | ⟨j, x, hx, rfl⟩
      · obtain ⟨j, y, rfl⟩ := hmi x
        exact ⟨some j, y, rfl⟩
      · obtain rfl : j = !i := Bool.eq_not_of_ne fun hj => hw ⟨x, hx, by rw [hj]⟩
        exact ⟨none, x, rfl⟩
    · rintro (_ | j)
      · exact ⟨z, z, rfl⟩
      · by_cases hj : j = !i
        · subst hj
          exact ⟨⟨k (!i) z, (hVe _ _).1 (hkV _ _ hz.ne)⟩, z, Subtype.ext (h.apply_left (!i) z
            (hkV _ _ hz.ne) hz)⟩
        · obtain rfl : j = !!i := Bool.eq_not_of_ne hj
          exact ⟨⟨k (!!i) z', (hVe _ _).1 (hkV _ _ hz'.ne')⟩, z', Subtype.ext (h.apply_right (!i) z'
            (hkV _ _ hz'.ne') hz')⟩
  refine ⟨⟨?_, ?_⟩, hc⟩
  · obtain ⟨r, hr⟩ := h.exists_time
    obtain ⟨x, -, hxr⟩ := hE univ isClopen_univ (fun _ _ _ => trivial)
      ⟨⟨_, hkV false z hz.ne⟩, trivial⟩ (r + 2)
    have h1 := (hr x).1
    obtain ⟨j, -⟩ := Y.isEndSystem.exists_eq _ (h1 ▸ lateTime_pos_iff.2 (by linarith))
    exact j.pos
  · have hd := (h.isIn false).isPart
    let Q : Bool → Piece (Fin 2 → ℤˣ) pairTwist
      | false => K.piece
      | true => K.cut hd
    let g : ∀ a, Q a → Y.toPiece
      | false => d false
      | true => fun x => x.1
    refine Piece.isConnected_of_forall_exists (Q := Q) (g := g) ?_ ?_ ?_ false ?_
    · rintro (_ | _)
      exacts [K.isConnected_piece, hc false hd]
    · rintro (_ | _)
      exacts [hd, (Piece.isEmbedding_val _ _).isPart]
    · intro w
      by_cases hw : w ∈ K.outside hd
      · exact ⟨true, ⟨w, hw⟩, rfl⟩
      · obtain ⟨x, -, rfl⟩ := not_not.1 hw
        exact ⟨false, x, rfl⟩
    · rintro (_ | _)
      · exact ⟨z, z, rfl⟩
      · exact ⟨⟨d false z, (not_congr hd.injective.mem_set_image).2 hz.ne⟩, z, rfl⟩

end SurfaceNeck

end FurtherProofs.PropertyP
