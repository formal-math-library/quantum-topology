/-
A key that matches the crowded states of a link diagram in pairs.
-/
import Canon.Lemmas.FloerLinks.Detection.LayerCount.LinkPotential
import Canon.Lemmas.Grid.TileSurface.Acyclic

/-!
# Matching crowded states on the grid diagram of a link

For a corner drop `Ψ`, `FloerLinks.Detection.layerKey` orders the states by `Ψ`, then the
crowded ones before the others and by two potentials at their chosen tile: one of the cells
outside the tile and one of the cells at or above the second lowest point of the state in it.  The
key does not rise across a rectangle avoiding the forbidden cells, and a crowded state is an end
of exactly one such rectangle that keeps it
(`FloerLinks.Detection.existsUnique_rect_layerKey_eq`).

Unlike in `Grid.Diagram.tileKey` the diagram may have several components, so the potentials are
those of the weights balanced at the lower left corner of the tile.
-/

open Finset Grid
open Grid.Diagram (tileOf secondRow secondRow_eq outsideWeight aboveWeight)

namespace FloerLinks.Detection

variable {n : ℕ} (G : Grid.Diagram n)

/-- A potential of a weight balanced at the lower left corner of the tile `T`. -/
noncomputable def linkPotential (T : RectB n) (w : Fin n × Fin n → ℤ) :
    Equiv.Perm (Fin n) → ℤ :=
  (exists_weightPotential G (loopSum G T w) (sum_component_loopSum G T w)).choose

variable {G} {T : RectB n} {w : Fin n × Fin n → ℤ}

/-- The drop of a potential of a weight that is not negative across a rectangle without
decorations and without the lower left corner is positive, or the rectangle avoids the support
of the weight. -/
theorem linkPotential_tgt_lt_or_eq (hw : ∀ p, 0 ≤ w p) (r : EmptyRectB n)
    (hX : ∀ i, r.rect.chain (i, G.X i) = 0) (hO : ∀ i, r.rect.chain (i, G.O i) = 0)
    (hc : r.rect.chain (T.left, T.bottom) = 0) :
    linkPotential G T w r.tgt < linkPotential G T w r.src ∨
      (linkPotential G T w r.tgt = linkPotential G T w r.src ∧
        ∀ p, r.rect.chain p ≠ 0 → w p = 0) := by
  have h : linkPotential G T w r.src - linkPotential G T w r.tgt =
      ∑ p, r.rect.chain p * loopSum G T w p :=
    by
    rw [sum_congr rfl fun p _ => (smul_eq_mul (r.rect.chain p) (loopSum G T w p)).symm]
    exact (exists_weightPotential G _ (sum_component_loopSum G T w)).choose_spec r hX hO
  have hterm : ∀ p, r.rect.chain p * w p ≤ r.rect.chain p * loopSum G T w p := fun p => by
    by_cases hp : p = (T.left, T.bottom)
    · rw [hp, hc, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (le_loopSum G T hw hp) (r.rect.chain_nonneg p)
  have h0 : ∀ p, 0 ≤ r.rect.chain p * w p := fun p => mul_nonneg (r.rect.chain_nonneg p) (hw p)
  have hle : 0 ≤ ∑ p, r.rect.chain p * loopSum G T w p :=
    sum_nonneg fun p _ => (h0 p).trans (hterm p)
  rcases hle.eq_or_lt with e | e
  · refine Or.inr ⟨by omega, fun p hp => ?_⟩
    have hp0 := (sum_eq_zero_iff_of_nonneg fun p _ => (h0 p).trans (hterm p)).1 e.symm p
      (mem_univ p)
    have := hterm p
    exact (mul_eq_zero.1 (le_antisymm (hp0 ▸ this) (h0 p))).resolve_left hp
  · exact Or.inl (by omega)

/-- The potential is kept across a rectangle inside the tile avoiding the support of the
weight. -/
theorem linkPotential_tgt_eq (r : EmptyRectB n) (hX : ∀ i, r.rect.chain (i, G.X i) = 0)
    (hO : ∀ i, r.rect.chain (i, G.O i) = 0)
    (h : ∀ p, r.rect.chain p ≠ 0 → InTileBlock T p ∧ w p = 0) :
    linkPotential G T w r.tgt = linkPotential G T w r.src := by
  have h1 : linkPotential G T w r.src - linkPotential G T w r.tgt =
      ∑ p, r.rect.chain p * loopSum G T w p :=
    by
    rw [sum_congr rfl fun p _ => (smul_eq_mul (r.rect.chain p) (loopSum G T w p)).symm]
    exact (exists_weightPotential G _ (sum_component_loopSum G T w)).choose_spec r hX hO
  rw [sum_eq_zero fun p _ => ?_] at h1
  · omega
  · by_cases hp : r.rect.chain p = 0
    · rw [hp, zero_mul]
    · rw [loopSum_of_inTileBlock G T w (h p hp).1, (h p hp).2, mul_zero]

variable (G) {ι : Type*} [Nonempty ι]

open Classical in
/-- The key that orders the states: `Ψ`, doubled and raised by one at a crowded state, then the
potentials at the chosen tile of a crowded state. -/
noncomputable def layerKey (T : ι → RectB n) (Ψ : Equiv.Perm (Fin n) → ℤ)
    (x : Equiv.Perm (Fin n)) : ℤ ×ₗ (ℤ ×ₗ ℤ) :=
  if IsCrowded T x then
    toLex (2 * Ψ x + 1,
      toLex (linkPotential G (tileOf T x) (outsideWeight (tileOf T x)) x,
        linkPotential G (tileOf T x) (aboveWeight (tileOf T x) (secondRow T x)) x))
  else toLex (2 * Ψ x, toLex (0, 0))

variable {G} {T : ι → RectB n} {Q : Set (Fin n × Fin n)} {Ψ : Equiv.Perm (Fin n) → ℤ}

/-- The key of a crowded state. -/
theorem layerKey_of_isCrowded {x : Equiv.Perm (Fin n)} (h : IsCrowded T x) :
    layerKey G T Ψ x = toLex (2 * Ψ x + 1,
      toLex (linkPotential G (tileOf T x) (outsideWeight (tileOf T x)) x,
        linkPotential G (tileOf T x) (aboveWeight (tileOf T x) (secondRow T x)) x)) :=
  if_pos h

/-- The key of a state that is not crowded. -/
theorem layerKey_of_not_isCrowded {x : Equiv.Perm (Fin n)} (h : ¬ IsCrowded T x) :
    layerKey G T Ψ x = toLex (2 * Ψ x, toLex (0, 0)) :=
  if_neg h

/-- The first entry of the key is `2 Ψ` or `2 Ψ + 1`. -/
theorem layerKey_fst (x : Equiv.Perm (Fin n)) :
    2 * Ψ x ≤ (ofLex (layerKey G T Ψ x)).1 ∧ (ofLex (layerKey G T Ψ x)).1 ≤ 2 * Ψ x + 1 := by
  by_cases h : IsCrowded T x
  · rw [layerKey_of_isCrowded h]
    simp
  · rw [layerKey_of_not_isCrowded h]
    simp

omit [Nonempty ι] in
/-- A rectangle inside a tile and free of forbidden cells avoids them and the corners. -/
theorem avoids_of_inTileBlock (hT : BlocksFree Q T) {t : ι} (r : EmptyRectB n)
    (h : ∀ p, r.rect.chain p ≠ 0 → InTileBlock (T t) p) :
    r.rect.Avoids Q ∧ r.rect.Avoids (cornerCells T) :=
  ⟨fun p hp => by_contra fun hc => (hT t p (h p hc)).1 hp,
    fun p hp => by_contra fun hc => (hT t p (h p hc)).2 hp⟩

omit [Nonempty ι] in
/-- The two lowest points in a tile, the lower one on the left, span an empty rectangle inside it
and below the second one. -/
theorem exists_pair_rect (t : ι) {x : Equiv.Perm (Fin n)} {k₁ k₂ : Fin n}
    (hp : IsLowPair (T t) x k₁ k₂)
    (hlt : arcPos (T t).left k₁ < arcPos (T t).left k₂) :
    ∃ r : EmptyRectB n, r.src = x ∧ r.tgt = x * Equiv.swap k₁ k₂ ∧ r.rect.left = k₁ ∧
      r.rect.right = k₂ ∧ ∀ p, r.rect.chain p ≠ 0 →
        InTileBlock (T t) p ∧ arcPos (T t).bottom p.2 < arcPos (T t).bottom (x k₂) := by
  refine ⟨EmptyRectB.ofCols x k₁ k₂ hp.ne (hp.emptyAt hlt), rfl, rfl, rfl, rfl, fun p h => ?_⟩
  rw [EmptyRectB.chain_ofCols] at h
  by_cases hc : InArc k₁ k₂ p.1 ∧ InArc (x k₁) (x k₂) p.2
  · obtain ⟨e1, e2, e3⟩ := hp.chain_cases hlt hc.1 hc.2
    exact ⟨⟨e1, e2⟩, e3⟩
  · rw [if_neg hc] at h
    exact absurd rfl h

/-- A rectangle avoiding the corners keeps the chosen tile. -/
theorem tileOf_tgt (r : EmptyRectB n) (hc : r.rect.Avoids (cornerCells T)) :
    tileOf T r.tgt = tileOf T r.src := by
  unfold Diagram.tileOf
  rw [show (fun t => (tileColumns (T t) r.tgt).card) = fun t => (tileColumns (T t) r.src).card
    from funext (r.card_tileColumns_eq hc)]

variable (hQ : G.ContainsMarks Q) (hΨ : IsCornerDrop Q T Ψ)

include hQ hΨ in
/-- Across a rectangle avoiding `Q` from a crowded state the key drops, or the rectangle keeps it,
avoids the corners and joins the two lowest points of the chosen tile, the lower one on the
left. -/
theorem layerKey_tgt_lt_or (r : EmptyRectB n) (hr : r.rect.Avoids Q) (hcr : IsCrowded T r.src) :
    layerKey G T Ψ r.tgt < layerKey G T Ψ r.src ∨
      (layerKey G T Ψ r.tgt = layerKey G T Ψ r.src ∧
        ∀ k₁ k₂, IsLowPair (tileOf T r.src) r.src k₁ k₂ → r.rect.left = k₁ ∧ r.rect.right = k₂ ∧
          arcPos (tileOf T r.src).left k₁ < arcPos (tileOf T r.src).left k₂) := by
  have hX : ∀ i, r.rect.chain (i, G.X i) = 0 := fun i => hr _ (hQ i).1
  have hO : ∀ i, r.rect.chain (i, G.O i) = 0 := fun i => hr _ (hQ i).2
  by_cases hc₁ : r.rect.Avoids (cornerCells T)
  swap
  · refine Or.inl ?_
    have := (hΨ r hr).2 hc₁
    have h1 := (layerKey_fst (G := G) (T := T) (Ψ := Ψ) r.tgt).2
    have h2 := (layerKey_fst (G := G) (T := T) (Ψ := Ψ) r.src).1
    exact Prod.Lex.lt_iff.2 (Or.inl (by omega))
  have h₁ := (hΨ r hr).1 hc₁
  have htile := tileOf_tgt r hc₁
  have hcr' : IsCrowded T r.tgt := (r.isCrowded_iff hc₁).2 hcr
  rw [layerKey_of_isCrowded hcr, layerKey_of_isCrowded hcr', h₁, htile]
  simp only [Prod.Lex.toLex_lt_toLex, lt_irrefl, false_or, true_and, EmbeddingLike.apply_eq_iff_eq,
    Prod.mk.injEq]
  have hcorner : r.rect.chain ((tileOf T r.src).left, (tileOf T r.src).bottom) = 0 :=
    hc₁ _ ⟨_, Or.inl rfl⟩
  have hw₂ : ∀ p, 0 ≤ outsideWeight (tileOf T r.src) p := fun p => by
    unfold Diagram.outsideWeight; split_ifs <;> norm_num
  rcases linkPotential_tgt_lt_or_eq hw₂ r hX hO hcorner with h | ⟨h₂, hc₂⟩
  · exact Or.inl (Or.inl h)
  obtain ⟨k₁, k₂, hp⟩ := exists_isLowPair (T := tileOf T r.src) (two_le_crowdedTile hcr)
  have hblock : ∀ p, r.rect.chain p ≠ 0 → InTileBlock (tileOf T r.src) p := fun p hp => by
    by_contra hb
    have := hc₂ p hp
    rw [Diagram.outsideWeight, if_neg hb] at this
    exact one_ne_zero this
  have hL : InArc r.rect.left r.rect.right r.rect.left := by
    have := r.rect.left_ne_right; unfold InArc; omega
  have hB : InArc r.rect.bottom r.rect.top r.rect.bottom := by
    have := r.rect.bottom_ne_top; unfold InArc; omega
  have hcol : ∀ i, InArc r.rect.left r.rect.right i →
      InOpenArc (tileOf T r.src).left (tileOf T r.src).right i := fun i hi =>
    (hblock (i, r.rect.bottom) (by simp [RectB.chain, hi, hB])).1
  have hrow : ∀ j, InArc r.rect.bottom r.rect.top j →
      InOpenArc (tileOf T r.src).bottom (tileOf T r.src).top j := fun j hj =>
    (hblock (r.rect.left, j) (by simp [RectB.chain, hL, hj])).2
  obtain ⟨hmL, hmR, hLR, -⟩ := r.ends_inside hcol hrow
  have hsec : secondRow T r.tgt = secondRow T r.src := by
    have hp' : IsLowPair (tileOf T r.tgt) r.tgt (Equiv.swap r.rect.left r.rect.right k₁)
        (Equiv.swap r.rect.left r.rect.right k₂) := by
      rw [htile, r.tgt_eq]
      exact hp.mul_swap hmL hmR
    rw [secondRow_eq hcr' hp', secondRow_eq hcr hp, r.tgt_eq, Equiv.Perm.mul_apply,
      Equiv.swap_apply_self]
  have hw₃ : ∀ p, 0 ≤ aboveWeight (tileOf T r.src) (secondRow T r.src) p := fun p => by
    unfold Diagram.aboveWeight; split_ifs <;> norm_num
  rw [hsec]
  rcases linkPotential_tgt_lt_or_eq hw₃ r hX hO hcorner with h | ⟨h₃, hc₃⟩
  · exact Or.inl (Or.inr ⟨h₂, h⟩)
  refine Or.inr ⟨⟨h₂, h₃⟩, fun a b hab => ?_⟩
  obtain ⟨e1, e2⟩ : r.rect.left = a ∧ r.rect.right = b := by
    refine r.eq_pair_of_inside hab hcol hrow fun j hj => ?_
    have := hc₃ (r.rect.left, j) (by simp [RectB.chain, hL, hj])
    rw [Diagram.aboveWeight, secondRow_eq hcr hab] at this
    split_ifs at this with hle
    · omega
    · exact not_le.1 hle
  exact ⟨e1, e2, e1 ▸ e2 ▸ hLR⟩

include hQ hΨ in
/-- The rectangle between the two lowest points of the chosen tile keeps the key. -/
theorem layerKey_eq_of_pair {r : EmptyRectB n} (hr : r.rect.Avoids Q)
    (hc : r.rect.Avoids (cornerCells T)) (hcr : IsCrowded T r.src) {k₁ k₂ : Fin n}
    (hp : IsLowPair (tileOf T r.src) r.src k₁ k₂) (htgt : r.tgt = r.src * Equiv.swap k₁ k₂)
    (hin : ∀ p, r.rect.chain p ≠ 0 → InTileBlock (tileOf T r.src) p ∧
      arcPos (tileOf T r.src).bottom p.2 < arcPos (tileOf T r.src).bottom (r.src k₂)) :
    layerKey G T Ψ r.tgt = layerKey G T Ψ r.src := by
  have hX : ∀ i, r.rect.chain (i, G.X i) = 0 := fun i => hr _ (hQ i).1
  have hO : ∀ i, r.rect.chain (i, G.O i) = 0 := fun i => hr _ (hQ i).2
  have hcr' : IsCrowded T r.tgt := (r.isCrowded_iff hc).2 hcr
  have hp' : IsLowPair (tileOf T r.tgt) r.tgt k₂ k₁ := by
    rw [tileOf_tgt r hc, htgt]
    have := hp.mul_swap hp.1 hp.2.1
    rwa [Equiv.swap_apply_left, Equiv.swap_apply_right] at this
  have hsec : secondRow T r.tgt = secondRow T r.src := by
    rw [secondRow_eq hcr' hp', secondRow_eq hcr hp, htgt, Equiv.Perm.mul_apply,
      Equiv.swap_apply_left]
  rw [layerKey_of_isCrowded hcr, layerKey_of_isCrowded hcr', tileOf_tgt r hc, hsec,
    (hΨ r hr).1 hc,
    linkPotential_tgt_eq r hX hO fun p h =>
      ⟨(hin p h).1, by rw [Diagram.outsideWeight, if_pos (hin p h).1]⟩,
    linkPotential_tgt_eq r hX hO fun p h => ⟨(hin p h).1, by
      rw [Diagram.aboveWeight, secondRow_eq hcr hp, if_neg (not_le.2 (hin p h).2)]⟩]

include hQ hΨ in
/-- The key does not rise across a rectangle avoiding `Q`. -/
theorem layerKey_tgt_le (r : EmptyRectB n) (hr : r.rect.Avoids Q) :
    layerKey G T Ψ r.tgt ≤ layerKey G T Ψ r.src := by
  by_cases hc : r.rect.Avoids (cornerCells T)
  · by_cases hcr : IsCrowded T r.src
    · exact (layerKey_tgt_lt_or hQ hΨ r hr hcr).elim le_of_lt fun h => h.1.le
    · rw [layerKey_of_not_isCrowded hcr,
        layerKey_of_not_isCrowded (mt (r.isCrowded_iff hc).1 hcr), (hΨ r hr).1 hc]
  · have := (hΨ r hr).2 hc
    have h1 := (layerKey_fst (G := G) (T := T) (Ψ := Ψ) r.tgt).2
    have h2 := (layerKey_fst (G := G) (T := T) (Ψ := Ψ) r.src).1
    exact (Prod.Lex.lt_iff.2 (Or.inl (by omega))).le

include hΨ in
/-- A rectangle that avoids `Q` and keeps the key avoids the corners. -/
theorem avoids_of_layerKey_eq (r : EmptyRectB n) (hr : r.rect.Avoids Q)
    (h : layerKey G T Ψ r.tgt = layerKey G T Ψ r.src) : r.rect.Avoids (cornerCells T) := by
  by_contra hc
  have := (hΨ r hr).2 hc
  have h1 := (layerKey_fst (G := G) (T := T) (Ψ := Ψ) r.tgt).2
  have h2 := (layerKey_fst (G := G) (T := T) (Ψ := Ψ) r.src).1
  rw [h] at h1
  omega

include hQ hΨ in
/-- **A crowded state is an end of exactly one rectangle that avoids `Q` and keeps the key.** -/
theorem existsUnique_rect_layerKey_eq (hT : BlocksFree Q T) {a : Equiv.Perm (Fin n)}
    (hcr : IsCrowded T a) :
    ∃! r : EmptyRectB n, r.rect.Avoids Q ∧ (r.src = a ∨ r.tgt = a) ∧
      layerKey G T Ψ r.tgt = layerKey G T Ψ r.src := by
  obtain ⟨k₁, k₂, hp⟩ := exists_isLowPair (T := tileOf T a) (two_le_crowdedTile hcr)
  -- the possible rectangles at either end
  have key : ∀ r : EmptyRectB n, r.rect.Avoids Q → layerKey G T Ψ r.tgt = layerKey G T Ψ r.src →
      (r.src = a → r.rect.left = k₁ ∧ r.rect.right = k₂ ∧
        arcPos (tileOf T a).left k₁ < arcPos (tileOf T a).left k₂) ∧
      (r.tgt = a → r.rect.left = k₂ ∧ r.rect.right = k₁ ∧
        arcPos (tileOf T a).left k₂ < arcPos (tileOf T a).left k₁) := by
    intro r hr heq
    have hc := avoids_of_layerKey_eq hΨ r hr heq
    constructor
    · rintro rfl
      exact ((layerKey_tgt_lt_or hQ hΨ r hr hcr).resolve_left heq.not_lt).2 k₁ k₂ hp
    · rintro rfl
      have hcr' : IsCrowded T r.src := (r.isCrowded_iff hc).1 hcr
      obtain ⟨l₁, l₂, hl⟩ := exists_isLowPair (T := tileOf T r.src) (two_le_crowdedTile hcr')
      obtain ⟨e1, e2, hlt⟩ :=
        ((layerKey_tgt_lt_or hQ hΨ r hr hcr').resolve_left heq.not_lt).2 l₁ l₂ hl
      have hl' := hl.mul_swap hl.1 hl.2.1
      rw [Equiv.swap_apply_left, Equiv.swap_apply_right, ← e1, ← e2, ← r.tgt_eq,
        ← tileOf_tgt r hc, e1, e2] at hl'
      obtain ⟨rfl, rfl⟩ := hp.eq hl'
      rw [tileOf_tgt r hc]
      exact ⟨e1, e2, hlt⟩
  -- the rectangle
  have htile : tileOf T a = T (crowdedTile fun t => (tileColumns (T t) a).card) := rfl
  rcases lt_trichotomy (arcPos (tileOf T a).left k₁) (arcPos (tileOf T a).left k₂) with hlt | he |
    hlt
  · obtain ⟨r, hsrc, htgt, hl, hr, hin⟩ := exists_pair_rect (T := T) _ (htile ▸ hp) (htile ▸ hlt)
    obtain ⟨hrQ, hc⟩ := avoids_of_inTileBlock hT r fun p h => (hin p h).1
    refine ⟨r, ⟨hrQ, Or.inl hsrc, ?_⟩, fun r' hr' => ?_⟩
    · exact layerKey_eq_of_pair hQ hΨ hrQ hc (hsrc ▸ hcr) (hsrc ▸ hp) (hsrc.symm ▸ htgt)
        fun p h => by rw [hsrc, htile]; exact hin p h
    · obtain ⟨h1, hor, heq⟩ := hr'
      rcases hor with h | h
      · obtain ⟨e1, e2, -⟩ := (key r' h1 heq).1 h
        exact EmptyRectB.ext_cols (h.trans hsrc.symm) (e1.trans hl.symm) (e2.trans hr.symm)
      · exact absurd hlt (not_lt.2 ((key r' h1 heq).2 h).2.2.le)
  · exact absurd (arcPos_injective _ he) hp.ne
  · have hp' := hp.mul_swap hp.1 hp.2.1
    rw [Equiv.swap_apply_left, Equiv.swap_apply_right, htile] at hp'
    obtain ⟨r, hsrc, htgt, hl, hr, hin⟩ := exists_pair_rect (T := T) _ hp' (htile ▸ hlt)
    obtain ⟨hrQ, hc⟩ := avoids_of_inTileBlock hT r fun p h => (hin p h).1
    have ha : r.tgt = a := by
      rw [htgt, Equiv.swap_comm k₂ k₁, mul_assoc, Equiv.swap_mul_self, mul_one]
    have hts : tileOf T r.src = tileOf T a := by rw [← tileOf_tgt r hc, ha]
    refine ⟨r, ⟨hrQ, Or.inr ha, ?_⟩, fun r' hr' => ?_⟩
    · refine layerKey_eq_of_pair hQ hΨ hrQ hc ((r.isCrowded_iff hc).1 (ha ▸ hcr))
        (k₁ := k₂) (k₂ := k₁) (by rw [hts, hsrc, htile]; exact hp') (hsrc.symm ▸ htgt) fun p h => ?_
      rw [hts, hsrc, htile]
      exact hin p h
    · obtain ⟨h1, hor, heq⟩ := hr'
      rcases hor with h | h
      · exact absurd hlt (not_lt.2 ((key r' h1 heq).1 h).2.2.le)
      · obtain ⟨e1, e2, -⟩ := (key r' h1 heq).2 h
        refine EmptyRectB.ext_cols ?_ (e1.trans hl.symm) (e2.trans hr.symm)
        have h3 := r'.tgt_eq
        rw [h, e1, e2, Equiv.swap_comm] at h3
        rw [hsrc, h3, mul_assoc, Equiv.swap_mul_self, mul_one]

end FloerLinks.Detection
