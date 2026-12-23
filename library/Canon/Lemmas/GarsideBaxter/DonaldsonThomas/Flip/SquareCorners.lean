import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Flip.LiftedChart
import Canon.Lemmas.FareySet.FlipSurface

/-!
# The corners of an exchanged square

Let a square `a b c d` of a lifted triangulation be cut by a lift `b d` of the exchanged edge, and
let the corners `(b, d, a)` and `(d, b, c)` lie over `(f₁, k₁)` and `(f₂, k₂)`.  After the exchange
a corner keeps its face, or it is a translate of a corner of the new faces `c a b` and `a c d`.
Away from the new diagonal the first side of a corner is the first side of a corner before the
exchange, as `Surface.DiagonalExchange.perm` says, and the two corners differ only in the third
cusp, which on a side of the square is the opposite cusp of the other diagonal.

## Main statements

* `GarsideBaxter.DonaldsonThomas.flipCorner_cases`: the corners after the exchange.
* `GarsideBaxter.DonaldsonThomas.flipCorner_eq_diag_iff`: the corners on the new diagonal.
* `GarsideBaxter.DonaldsonThomas.flipCorner_diag_adjacent`: the two corners on one lift of it.
* `GarsideBaxter.DonaldsonThomas.exists_oldCorner`: the corner before the exchange with the same
  first side.
* `GarsideBaxter.DonaldsonThomas.exists_adjacent_corners_flip`: glued sides lift to adjacent
  corners after the exchange.
-/

open Surface FareySet FareySet.IdealTriangulation

namespace GarsideBaxter.DonaldsonThomas

variable {S : Type*} [TopologicalSpace S] {C : Type*} [CircularOrder C] {G : Type*} [Group G]
  [MulAction G C] [IsFareyAction G C] {X : Type*} [TopologicalSpace X] [MulAction G X]
  [SimplyConnectedSpace X] {p : X → S} {cusp : C → Filter X} {ι : Type*}
  {U : FareySet.IdealTriangulation G p cusp ι} {i : ι} {a b c d : C} {n : ℕ}
  {side : Fin n → Fin 3 → ι} {π : C × C × C → Fin n × Fin 3} {f₁ f₂ : Fin n} {k₁ k₂ : Fin 3}

omit [IsFareyAction G C] in
/-- The corners on the two sides of the old diagonal. -/
theorem isCorner_oldDiagonal (h : U.IsFlippableSquare i a b c d) :
    IsCorner U.label b d a ∧ IsCorner U.label d b c := by
  obtain ⟨⟨q1, q2, e1, e2, e3, e4, e5⟩, -⟩ := id h
  obtain ⟨g1, g2⟩ := h.1.sbtw_faces
  exact ⟨⟨g2.cyclic_right, e5, e4, e1⟩, ⟨g1.cyclic_right, by rwa [Sym2.eq_swap], e2, e3⟩⟩

omit [IsFareyAction G C] in
/-- The other corners of the two old faces. -/
theorem cornerMap_square (h : U.IsFlippableSquare i a b c d) (hπ : IsCornerMap G U.label side π)
    (h₁ : π (b, d, a) = (f₁, k₁)) (h₂ : π (d, b, c) = (f₂, k₂)) :
    π (d, a, b) = (f₁, k₁ + 1) ∧ π (a, b, d) = (f₁, k₁ + 2) ∧
      π (b, c, d) = (f₂, k₂ + 1) ∧ π (c, d, b) = (f₂, k₂ + 2) := by
  obtain ⟨o₁, o₂⟩ := isCorner_oldDiagonal h
  have p₁ : π (d, a, b) = (f₁, k₁ + 1) := by rw [hπ.rotate b d a o₁, h₁]
  have p₂ : π (b, c, d) = (f₂, k₂ + 1) := by rw [hπ.rotate d b c o₂, h₂]
  refine ⟨p₁, ?_, p₂, ?_⟩
  · rw [hπ.rotate d a b o₁.rotate, p₁, add_assoc]
    rfl
  · rw [hπ.rotate b c d o₂.rotate, p₂, add_assoc]
    rfl

/-- A corner map does not see the group. -/
theorem cornerMap_smul (hπ : IsCornerMap G U.label side π) (g : G) {v x y : C}
    (hc : IsCorner U.label v x y) :
    IsCorner U.label (g • v) (g • x) (g • y) ∧ π (g • v, g • x, g • y) = π (v, x, y) := by
  have hg := (isCorner_smul_iff (fun g x y => U.label_smul_mk g x y) g).2 hc
  exact ⟨hg, (hπ.eq_iff _ _ _ _ _ _ hg hc).2 ⟨g⁻¹, by simp⟩⟩

variable (h : U.IsFlippableSquare i a b c d) (hπ : IsCornerMap G U.label side π)
  (h₁ : π (b, d, a) = (f₁, k₁)) (h₂ : π (d, b, c) = (f₂, k₂))
include h hπ h₁ h₂

/-- **The corners after the exchange**: a translate of a corner of one of the two new faces, which
goes to the face `f₁` or `f₂`, or a corner of another face, which stays. -/
theorem flipCorner_cases {v x y : C} (hc : IsCorner (U.flipLabel i a c) v x y) :
    (∃ (j : Fin 3) (g : G), (v, x, y) = g • newCorner a b c d false j ∧
        flipCorner G π a b c d (v, x, y) = (f₁, k₁ + j)) ∨
      (∃ (j : Fin 3) (g : G), (v, x, y) = g • newCorner a b c d true j ∧
        flipCorner G π a b c d (v, x, y) = (f₂, k₂ + j)) ∨
      (IsCorner U.label v x y ∧ flipCorner G π a b c d (v, x, y) = π (v, x, y) ∧
        (π (v, x, y)).1 ≠ f₁ ∧ (π (v, x, y)).1 ≠ f₂) := by
  rcases h.isCorner_flipLabel_cases hc with ⟨e, j, g, hp⟩ | ⟨hco, m1, m2, m3⟩
  · have hv := h.flipCorner_smul_newCorner π e j g
    rw [← hp] at hv
    cases e
    · refine Or.inl ⟨j, g, hp, ?_⟩
      rw [hv, if_neg Bool.false_ne_true, h₁]
    · refine Or.inr (Or.inl ⟨j, g, hp, ?_⟩)
      rw [hv, if_pos rfl, h₂]
  refine Or.inr (Or.inr ⟨hco, flipCorner_of_not π fun ⟨e, j, g, hp⟩ =>
    h.not_isCorner_smul_newCorner e j g hp hco, ?_⟩)
  obtain ⟨o₁, o₂⟩ := isCorner_oldDiagonal h
  -- a corner over an old face is a translate of one of its corners, and has a side over `i`
  have key : ∀ {u w z : C}, IsCorner U.label u w z → U.label s(u, w) = some i →
      (π (v, x, y)).1 ≠ (π (u, w, z)).1 := by
    intro u w z hu hl hface
    have h3 : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
    have hq : π (v, x, y) = ((π (u, w, z)).1, (π (u, w, z)).2 +
        ((π (v, x, y)).2 - (π (u, w, z)).2)) := by rw [add_sub_cancel, ← hface]
    generalize (π (v, x, y)).2 - (π (u, w, z)).2 = j at hq
    rcases h3 j with rfl | rfl | rfl
    · rw [add_zero] at hq
      obtain ⟨g, hg⟩ := (hπ.eq_iff _ _ _ _ _ _ hu hco).1 hq.symm
      simp only [Prod.smul_mk, Prod.mk.injEq] at hg
      exact m1 (by rw [← hg.1, ← hg.2.1, U.label_smul_mk, hl])
    · rw [← hπ.rotate u w z hu] at hq
      obtain ⟨g, hg⟩ := (hπ.eq_iff _ _ _ _ _ _ hu.rotate hco).1 hq.symm
      simp only [Prod.smul_mk, Prod.mk.injEq] at hg
      exact m3 (by rw [← hg.1, ← hg.2.2, U.label_smul_mk, hl])
    · have hr : π (z, u, w) = ((π (u, w, z)).1, (π (u, w, z)).2 + 2) := by
        rw [hπ.rotate w z u hu.rotate, hπ.rotate u w z hu, add_assoc]
        rfl
      rw [← hr] at hq
      obtain ⟨g, hg⟩ := (hπ.eq_iff _ _ _ _ _ _ hu.rotate.rotate hco).1 hq.symm
      simp only [Prod.smul_mk, Prod.mk.injEq] at hg
      exact m2 (by rw [← hg.2.1, ← hg.2.2, U.label_smul_mk, hl])
  have k1 := key o₁ h.2.1
  have k2 := key o₂ (by rw [Sym2.eq_swap]; exact h.2.1)
  rw [h₁] at k1
  rw [h₂] at k2
  exact ⟨k1, k2⟩

/-- The corners after the exchange whose first side is over the new diagonal. -/
theorem flipCorner_eq_diag_iff (hf : f₁ ≠ f₂) {v x y : C}
    (hc : IsCorner (U.flipLabel i a c) v x y) :
    (flipCorner G π a b c d (v, x, y) = (f₁, k₁) ∨ flipCorner G π a b c d (v, x, y) = (f₂, k₂)) ↔
      ∃ g : G, s(v, x) = s(g • a, g • c) := by
  constructor
  · intro hq
    rcases flipCorner_cases h hπ h₁ h₂ hc with
      ⟨j, g, hp, hv⟩ | ⟨j, g, hp, hv⟩ | ⟨-, hv, o₁, o₂⟩ <;>
      simp only [hv, Prod.ext_iff, hf, hf.symm, false_and, or_false, false_or,
        true_and, add_eq_left] at hq
    · subst hq
      refine ⟨g, ?_⟩
      obtain ⟨rfl, rfl, -⟩ : v = g • c ∧ x = g • a ∧ y = g • b := by
        simpa [newCorner] using hp
      exact Sym2.eq_swap
    · subst hq
      refine ⟨g, ?_⟩
      obtain ⟨rfl, rfl, -⟩ : v = g • a ∧ x = g • c ∧ y = g • d := by
        simpa [newCorner] using hp
      rfl
    · rcases hq with hq | hq
      exacts [absurd hq.1 o₁, absurd hq.1 o₂]
  · intro hd
    obtain ⟨g, hp | hp⟩ := h.eq_smul_of_isCorner_flipLabel hc hd
    · left
      rw [hp, h.flipCorner_smul_newCorner π, if_neg Bool.false_ne_true, h₁, add_zero]
    · right
      rw [hp, h.flipCorner_smul_newCorner π, if_pos rfl, h₂, add_zero]

omit hπ in
/-- The two corners on one lift of the new diagonal are translates of `(c, a, b)` and `(a, c, d)`
by one element. -/
theorem flipCorner_diag_adjacent {v x y z : C}
    (hc : IsCorner (U.flipLabel i a c) v x y) (hc' : IsCorner (U.flipLabel i a c) x v z)
    (hd : ∃ g : G, s(v, x) = s(g • a, g • c)) :
    ∃ g : G, (v, x, y, z) = g • (c, a, b, d) ∧ flipCorner G π a b c d (v, x, y) = (f₁, k₁) ∧
        flipCorner G π a b c d (x, v, z) = (f₂, k₂) ∨
      (v, x, y, z) = g • (a, c, d, b) ∧ flipCorner G π a b c d (v, x, y) = (f₂, k₂) ∧
        flipCorner G π a b c d (x, v, z) = (f₁, k₁) := by
  have e₁ : ∀ g : G, flipCorner G π a b c d (g • c, g • a, g • b) = (f₁, k₁) := fun g => by
    have := h.flipCorner_smul_newCorner π false 0 g
    rwa [if_neg Bool.false_ne_true, h₁, add_zero] at this
  have e₂ : ∀ g : G, flipCorner G π a b c d (g • a, g • c, g • d) = (f₂, k₂) := fun g => by
    have := h.flipCorner_smul_newCorner π true 0 g
    rwa [if_pos rfl, h₂, add_zero] at this
  obtain ⟨g, hp | hp⟩ := h.eq_smul_of_isCorner_flipLabel hc hd
  · obtain ⟨rfl, rfl, rfl⟩ : v = g • c ∧ x = g • a ∧ y = g • b := by
      simpa [newCorner] using hp
    obtain rfl : z = g • d := IsCorner.unique h.not_crosses_flipLabel hc'
      ((isCorner_smul_iff (flipLabel_smul_mk U i a c) g).2 h.isCorner_flipLabel_snd)
    exact ⟨g, Or.inl ⟨rfl, e₁ g, e₂ g⟩⟩
  · obtain ⟨rfl, rfl, rfl⟩ : v = g • a ∧ x = g • c ∧ y = g • d := by
      simpa [newCorner] using hp
    obtain rfl : z = g • b := IsCorner.unique h.not_crosses_flipLabel hc'
      ((isCorner_smul_iff (flipLabel_smul_mk U i a c) g).2 h.isCorner_flipLabel_fst)
    exact ⟨g, Or.inr ⟨rfl, e₂ g, e₁ g⟩⟩

/-- **The corner before the exchange on the same side.**  Off the new diagonal the first side of a
corner after the exchange is the first side of a corner before it, over the side given by the
permutation of the sides; the third cusp is the same off the square and the far end of the other
diagonal on it. -/
theorem exists_oldCorner (hf : f₁ ≠ f₂) {v x y : C} (hc : IsCorner (U.flipLabel i a c) v x y)
    (hd : ¬ ∃ g : G, s(v, x) = s(g • a, g • c)) :
    ∃ y₀, IsCorner U.label v x y₀ ∧
      DiagonalExchange.perm f₁ k₁ f₂ k₂ (flipCorner G π a b c d (v, x, y)) = π (v, x, y₀) ∧
      ((y₀ = y ∧ flipCorner G π a b c d (v, x, y) = π (v, x, y) ∧
          (π (v, x, y)).1 ≠ f₁ ∧ (π (v, x, y)).1 ≠ f₂) ∨
        ∃ g : G,
          ((v, x, y, y₀) = g • (d, a, c, b) ∧
              flipCorner G π a b c d (v, x, y) = (f₂, k₂ + 2) ∧ π (v, x, y₀) = (f₁, k₁ + 1)) ∨
            ((v, x, y, y₀) = g • (a, b, c, d) ∧
              flipCorner G π a b c d (v, x, y) = (f₁, k₁ + 1) ∧ π (v, x, y₀) = (f₁, k₁ + 2)) ∨
            ((v, x, y, y₀) = g • (b, c, a, d) ∧
              flipCorner G π a b c d (v, x, y) = (f₁, k₁ + 2) ∧ π (v, x, y₀) = (f₂, k₂ + 1)) ∨
            ((v, x, y, y₀) = g • (c, d, a, b) ∧
              flipCorner G π a b c d (v, x, y) = (f₂, k₂ + 1) ∧ π (v, x, y₀) = (f₂, k₂ + 2))) := by
  obtain ⟨o₁, o₂⟩ := isCorner_oldDiagonal h
  obtain ⟨p₁, p₂, p₃, p₄⟩ := cornerMap_square h hπ h₁ h₂
  rcases flipCorner_cases h hπ h₁ h₂ hc with
    ⟨j, g, hp, hv⟩ | ⟨j, g, hp, hv⟩ | ⟨hco, hv, n₁, n₂⟩
  · rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) j with rfl | rfl | rfl
    · exact absurd ((flipCorner_eq_diag_iff h hπ h₁ h₂ hf hc).1 (Or.inl (by rw [hv, add_zero]))) hd
    · obtain ⟨rfl, rfl, rfl⟩ : v = g • a ∧ x = g • b ∧ y = g • c := by
        simpa [newCorner, rotCorner] using hp
      obtain ⟨hg, hgπ⟩ := cornerMap_smul hπ g o₁.rotate.rotate
      rw [p₂] at hgπ
      refine ⟨_, hg, ?_, Or.inr ⟨g, Or.inr (Or.inl ⟨rfl, hv, hgπ⟩)⟩⟩
      rw [hv, hgπ, DiagonalExchange.perm_fst_add_one k₁ k₂ hf]
    · obtain ⟨rfl, rfl, rfl⟩ : v = g • b ∧ x = g • c ∧ y = g • a := by
        simpa [newCorner, rotCorner] using hp
      obtain ⟨hg, hgπ⟩ := cornerMap_smul hπ g o₂.rotate
      rw [p₃] at hgπ
      refine ⟨_, hg, ?_, Or.inr ⟨g, Or.inr (Or.inr (Or.inl ⟨rfl, hv, hgπ⟩))⟩⟩
      rw [hv, hgπ, DiagonalExchange.perm_fst_add_two k₁ k₂ hf]
  · rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) j with rfl | rfl | rfl
    · exact absurd ((flipCorner_eq_diag_iff h hπ h₁ h₂ hf hc).1 (Or.inr (by rw [hv, add_zero]))) hd
    · obtain ⟨rfl, rfl, rfl⟩ : v = g • c ∧ x = g • d ∧ y = g • a := by
        simpa [newCorner, rotCorner] using hp
      obtain ⟨hg, hgπ⟩ := cornerMap_smul hπ g o₂.rotate.rotate
      rw [p₄] at hgπ
      refine ⟨_, hg, ?_, Or.inr ⟨g, Or.inr (Or.inr (Or.inr ⟨rfl, hv, hgπ⟩))⟩⟩
      rw [hv, hgπ, DiagonalExchange.perm_snd_add_one k₁ k₂ hf]
    · obtain ⟨rfl, rfl, rfl⟩ : v = g • d ∧ x = g • a ∧ y = g • c := by
        simpa [newCorner, rotCorner] using hp
      obtain ⟨hg, hgπ⟩ := cornerMap_smul hπ g o₁.rotate
      rw [p₁] at hgπ
      refine ⟨_, hg, ?_, Or.inr ⟨g, Or.inl ⟨rfl, hv, hgπ⟩⟩⟩
      rw [hv, hgπ, DiagonalExchange.perm_snd_add_two k₁ k₂]
  · refine ⟨y, hco, ?_, Or.inl ⟨rfl, hv, n₁, n₂⟩⟩
    rw [hv, DiagonalExchange.perm_of_ne] <;> intro e
    exacts [n₁ (congrArg Prod.fst e), n₁ (congrArg Prod.fst e), n₂ (congrArg Prod.fst e),
      n₂ (congrArg Prod.fst e)]

omit hπ h₁ h₂ in
/-- Glued sides lift to adjacent corners after the exchange. -/
theorem exists_adjacent_corners_flip {M : Type*} [TopologicalSpace M] {P : Finset M}
    {μ : Surface.IdealTriangulation ↥((P : Set M)ᶜ) (Fin n) ι}
    (hμ : IsCornerMap G (U.flipLabel i a c) μ.side (flipCorner G π a b c d))
    {q q' : Fin n × Fin 3} (hq : μ.IsMate q q') :
    ∃ v x y z, IsCorner (U.flipLabel i a c) v x y ∧ IsCorner (U.flipLabel i a c) x v z ∧
      flipCorner G π a b c d (v, x, y) = q ∧ flipCorner G π a b c d (x, v, z) = q' := by
  refine exists_adjacent_corners hμ (flipLabel_map_smul U i a c) (fun s t j hs ht => ?_)
    h.not_crosses_flipLabel (fun g _ _ _ hb => (btw_smul_iff g).2 hb) hq
  rcases (h.flipLabel_eq_some_iff s j).1 hs with ⟨⟨g, rfl⟩, rfl⟩ | ⟨hj, hs'⟩
  · rcases (h.flipLabel_eq_some_iff t j).1 ht with ⟨⟨g', rfl⟩, -⟩ | ⟨hj, -⟩
    · exact ⟨g' * g⁻¹, by simp [mul_smul]⟩
    · exact absurd rfl hj
  · rcases (h.flipLabel_eq_some_iff t j).1 ht with ⟨-, rfl⟩ | ⟨-, ht'⟩
    · exact absurd rfl hj
    · exact U.exists_smul_eq s t j hs' ht'

end GarsideBaxter.DonaldsonThomas
