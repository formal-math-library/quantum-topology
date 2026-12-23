/-
The arcs of a diagram in a disc, numbered.
-/
import Canon.Lemmas.FloerLinks.MoveStep.MoveMaps
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceSecondAntiCycle

/-!
# Numbered arcs in a disc

The segments in a disc of a diagram whose part there consists of `a` arcs, none closed, are the
segments `g i k`, `k < L i`, of `a` chains.

## Main definitions and results

* `FloerLinks.MovePlacement.IsArcIndex`: such a numbering.
* `FloerLinks.MovePlacement.exists_isArcIndex`: it exists for the shapes of moves.
* `FloerLinks.MovePlacement.IsArcIndex.sameArc_iff`, `…precedes_iff`, `…joins_iff`: how arcs,
  their order and their ends read in it.
-/

noncomputable section

open Set GlFoam FoamCat

namespace FloerLinks.MovePlacement

/-- The segments in the disc are `g i k`, `k < L i`, following one another along `a` arcs. -/
structure IsArcIndex (D : DrawnDiagram) (U : Set (ℝ × ℝ)) {a : ℕ} (L : Fin a → ℕ)
    (g : Fin a → ℕ → Fin D.numEdges) : Prop where
  length_pos : ∀ i, 0 < L i
  inDisc : ∀ i, ∀ k < L i, InDisc D U (g i k)
  isEntry : ∀ i, IsEntry D U (g i 0)
  next : ∀ i k, k + 1 < L i → D.tail (g i (k + 1)) = D.head (g i k)
  isExit : ∀ i, IsExit D U (g i (L i - 1))
  cover : ∀ e, InDisc D U e → ∃ i, ∃ k < L i, g i k = e
  inj : ∀ i j, ∀ k < L i, ∀ l < L j, g i k = g j l → i = j ∧ k = l

variable {D : DrawnDiagram} {U : Set (ℝ × ℝ)}

/-- The segment after a segment. -/
def nextEdge (D : DrawnDiagram) (e : Fin D.numEdges) : Fin D.numEdges :=
  (D.existsUnique_next e).exists.choose

theorem tail_nextEdge (e : Fin D.numEdges) : D.tail (nextEdge D e) = D.head e :=
  (D.existsUnique_next e).exists.choose_spec

theorem nextEdge_injective : Function.Injective (nextEdge D) := fun e e' h =>
  D.head_injective (by rw [← tail_nextEdge, h, tail_nextEdge])

/-- The shape of a move has an arc index. -/
theorem exists_isArcIndex {m a k : ℕ} (h : IsMoveShape D U m a k) :
    ∃ L g, IsArcIndex (a := a) D U L g := by
  classical
  obtain ⟨-, hcard, hcov, -, -⟩ := h
  set En := {e | IsEntry D U e} with hEn
  have hcard' : En.ncard = a := hcard
  obtain ⟨ε⟩ : Nonempty (Fin a ≃ En) :=
    ⟨(Finite.equivFinOfCardEq (by rw [Nat.card_coe_set_eq]; exact hcard')).symm⟩
  -- an arc that never left the disc would come back to its entry from inside
  have hleave : ∀ x, IsEntry D U x → ∃ k, ¬InDisc D U ((nextEdge D)^[k] x) := by
    intro x hx
    by_contra hcon
    push Not at hcon
    obtain ⟨p, q, hpq, he⟩ := Finite.exists_ne_map_eq_of_infinite fun k => (nextEdge D)^[k] x
    wlog hlt : p < q generalizing p q
    · exact this q p hpq.symm he.symm (lt_of_le_of_ne (not_lt.1 hlt) hpq.symm)
    have hback : (nextEdge D)^[q - p] x = x := by
      refine nextEdge_injective.iterate p ?_
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hlt.le]
      exact he.symm
    obtain ⟨d, hd⟩ : ∃ d, q - p = d + 1 := ⟨q - p - 1, by omega⟩
    refine hx.2 ((nextEdge D)^[d] x) ?_ (hcon d)
    rw [← tail_nextEdge]
    rw [hd, Function.iterate_succ_apply'] at hback
    rw [hback]
  set L : Fin a → ℕ := fun i => Nat.find (hleave _ (ε i).2) with hL
  set g : Fin a → ℕ → Fin D.numEdges := fun i k => (nextEdge D)^[k] (ε i).1 with hg
  have hpos : ∀ i, 0 < L i := fun i => by
    rw [Nat.pos_iff_ne_zero]
    intro h0
    have := Nat.find_spec (hleave _ (ε i).2)
    rw [show Nat.find (hleave _ (ε i).2) = 0 from h0] at this
    exact this (ε i).2.1
  have hin : ∀ i, ∀ k < L i, InDisc D U (g i k) := fun i k hk =>
    not_not.1 (Nat.find_min (hleave _ (ε i).2) hk)
  have hnext : ∀ i k, g i (k + 1) = nextEdge D (g i k) := fun i k =>
    Function.iterate_succ_apply' _ _ _
  refine ⟨L, g, hpos, hin, fun i => (ε i).2, fun i k _ => by rw [hnext, tail_nextEdge],
    fun i => ⟨hin i _ (Nat.sub_lt (hpos i) one_pos), fun e' he' => ?_⟩, ?_, ?_⟩
  · have : e' = g i (L i) := by
      conv_rhs => rw [← Nat.sub_add_cancel (hpos i), hnext]
      exact D.tail_injective (he'.trans (tail_nextEdge _).symm)
    rw [this]
    exact Nat.find_spec (hleave _ (ε i).2)
  · intro e he
    obtain ⟨x, hx, hxe⟩ := hcov e he
    have hclosed : ∀ y, Relation.ReflTransGen (DiscNeighbours D U) x y →
        ∃ i, ∃ k < L i, g i k = y := by
      intro y hy
      induction hy with
      | refl =>
        obtain ⟨i, hi⟩ := ε.surjective ⟨x, hx⟩
        exact ⟨i, 0, hpos i, congrArg Subtype.val hi⟩
      | @tail b z _ hstep ih =>
        obtain ⟨i, k, hk, rfl⟩ := ih
        obtain ⟨-, hz, hz' | hz'⟩ := hstep
        · have hzn : z = g i (k + 1) := by
            rw [hnext]; exact D.tail_injective (hz'.trans (tail_nextEdge _).symm)
          refine ⟨i, k + 1, lt_of_le_of_ne hk fun e => ?_, hzn.symm⟩
          have := Nat.find_spec (hleave _ (ε i).2)
          rw [show Nat.find (hleave _ (ε i).2) = k + 1 from e.symm] at this
          exact this (hzn ▸ hz : InDisc D U (g i (k + 1)))
        · obtain ⟨d, rfl⟩ : ∃ d, k = d + 1 := by
            rcases k with _ | d
            · exact absurd hz ((ε i).2.2 z hz'.symm)
            · exact ⟨d, rfl⟩
          refine ⟨i, d, by omega, D.head_injective ?_⟩
          rw [← hz', hnext, tail_nextEdge]
    exact hclosed e hxe
  · intro i j k hk l hl e
    wlog hkl : k ≤ l generalizing i j k l
    · exact (this j i l hl k hk e.symm (le_of_not_ge hkl)).imp Eq.symm Eq.symm
    have e' : (ε i).1 = g j (l - k) := by
      refine nextEdge_injective.iterate k ?_
      simp only [hg] at e ⊢
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hkl]
      exact e
    rcases Nat.eq_zero_or_pos (l - k) with h0 | h0
    · rw [h0] at e'
      exact ⟨ε.injective (Subtype.ext e'), by omega⟩
    · exfalso
      obtain ⟨d, hd⟩ : ∃ d, l - k = d + 1 := ⟨l - k - 1, by omega⟩
      rw [hd, hnext] at e'
      refine (ε i).2.2 (g j d) ?_ (hin j d (by omega))
      rw [e', tail_nextEdge]

namespace IsArcIndex

variable {a : ℕ} {L : Fin a → ℕ} {g : Fin a → ℕ → Fin D.numEdges} (h : IsArcIndex D U L g)
include h

theorem arc_of_neighbours {i : Fin a} {k : ℕ} (hk : k < L i) {y : Fin D.numEdges}
    (hy : DiscNeighbours D U (g i k) y) :
    ∃ l < L i, g i l = y := by
  obtain ⟨-, hz, hz' | hz'⟩ := hy
  · rcases Nat.lt_or_ge (k + 1) (L i) with hk' | hk'
    · exact ⟨k + 1, hk', D.tail_injective ((h.next i k hk').trans hz'.symm)⟩
    · exact absurd hz ((h.isExit i).2 y (by rw [show L i - 1 = k by omega]; exact hz'))
  · rcases k with _ | d
    · exact absurd hz ((h.isEntry i).2 y hz'.symm)
    · exact ⟨d, by omega, D.head_injective ((h.next i d hk).symm.trans hz')⟩

theorem precedes_next {i : Fin a} {k l : ℕ} (hkl : k ≤ l) (hl : l < L i) :
    Precedes D U (g i k) (g i l) := by
  induction l with
  | zero => rw [Nat.le_zero.1 hkl]; exact .refl
  | succ l ih =>
    rcases eq_or_lt_of_le hkl with rfl | hlt
    · exact .refl
    · exact (ih (Nat.lt_succ_iff.1 hlt) (by omega)).tail
        ⟨h.inDisc i l (by omega), h.inDisc i _ hl, h.next i l hl⟩

theorem sameArc_iff {i j : Fin a} {k l : ℕ} (hk : k < L i) (hl : l < L j) :
    SameArc D U (g i k) (g j l) ↔ i = j := by
  constructor
  · intro hs
    have key : ∀ y, SameArc D U (g i k) y → ∃ l < L i, g i l = y := by
      intro y hy
      induction hy with
      | refl => exact ⟨k, hk, rfl⟩
      | tail _ hstep ih =>
        obtain ⟨l, hl, rfl⟩ := ih
        exact h.arc_of_neighbours hl hstep
    obtain ⟨l', hl', e⟩ := key _ hs
    exact (h.inj i j l' hl' l hl e).1
  · rintro rfl
    rcases le_total k l with hle | hle
    · exact Relation.ReflTransGen.mono (fun x y hxy => ⟨hxy.1, hxy.2.1, .inl hxy.2.2⟩)
        _ _ (h.precedes_next hle hl)
    · exact Relation.ReflTransGen.mono (fun x y hxy => ⟨hxy.2.1, hxy.1, .inr hxy.2.2⟩) _ _
        (h.precedes_next hle hk).swap

theorem precedes_iff {i j : Fin a} {k l : ℕ} (hk : k < L i) (hl : l < L j) :
    Precedes D U (g i k) (g j l) ↔ i = j ∧ k ≤ l := by
  constructor
  · intro hs
    have key : ∀ y, Precedes D U (g i k) y → ∃ l, k ≤ l ∧ l < L i ∧ g i l = y := by
      intro y hy
      induction hy with
      | refl => exact ⟨k, le_rfl, hk, rfl⟩
      | @tail b z _ hstep ih =>
        obtain ⟨l, hkl, hl, rfl⟩ := ih
        obtain ⟨-, hz, hz'⟩ := hstep
        rcases Nat.lt_or_ge (l + 1) (L i) with hl' | hl'
        · exact ⟨l + 1, by omega, hl', D.tail_injective ((h.next i l hl').trans hz'.symm)⟩
        · exact absurd hz ((h.isExit i).2 z (by rw [show L i - 1 = l by omega]; exact hz'))
    obtain ⟨l', hkl, hl', e⟩ := key _ hs
    obtain ⟨rfl, rfl⟩ := h.inj i j l' hl' l hl e
    exact ⟨rfl, hkl⟩
  · rintro ⟨rfl, hkl⟩
    exact h.precedes_next hkl hl

theorem eq_of_isEntry {i : Fin a} {k : ℕ} (hk : k < L i) (he : IsEntry D U (g i k)) :
    k = 0 := by
  rcases k with _ | d
  · rfl
  · exact absurd (h.inDisc i d (by omega)) (he.2 _ (h.next i d hk).symm)

theorem eq_of_isExit {i : Fin a} {k : ℕ} (hk : k < L i) (he : IsExit D U (g i k)) :
    k = L i - 1 := by
  by_contra hne
  exact he.2 _ (h.next i k (by omega)) (h.inDisc i (k + 1) (by omega))

theorem joins_iff {p q : ℝ × ℝ} :
    Joins D U p q ↔ ∃ i, D.tail (g i 0) = p ∧ D.head (g i (L i - 1)) = q := by
  constructor
  · rintro ⟨x, y, hx, hy, hxy, rfl, rfl⟩
    obtain ⟨i, k, hk, rfl⟩ := h.cover x hx.1
    obtain ⟨j, l, hl, rfl⟩ := h.cover y hy.1
    obtain ⟨rfl, -⟩ := (h.precedes_iff hk hl).1 hxy
    obtain rfl := h.eq_of_isEntry hk hx
    obtain rfl := h.eq_of_isExit hl hy
    exact ⟨i, rfl, rfl⟩
  · rintro ⟨i, rfl, rfl⟩
    exact ⟨_, _, h.isEntry i, h.isExit i,
      h.precedes_next (Nat.zero_le _) (Nat.sub_lt (h.length_pos i) one_pos), rfl, rfl⟩

theorem startsTogether_iff {D' : DrawnDiagram} {L' : Fin a → ℕ}
    {g' : Fin a → ℕ → Fin D'.numEdges} (h' : IsArcIndex D' U L' g')
    (htail : ∀ i, D.tail (g i 0) = D'.tail (g' i 0)) {i j : Fin a} {k l : ℕ} (hk : k < L i)
    (hl : l < L' j) :
    StartsTogether D D' U (g i k) (g' j l) ↔ i = j := by
  constructor
  · rintro ⟨x, x', hx, hx', e, hp, hp'⟩
    obtain ⟨i₀, k₀, hk₀, rfl⟩ := h.cover x hx.1
    obtain ⟨j₀, l₀, hl₀, rfl⟩ := h'.cover x' hx'.1
    obtain ⟨rfl, -⟩ := (h.precedes_iff hk₀ hk).1 hp
    obtain ⟨rfl, -⟩ := (h'.precedes_iff hl₀ hl).1 hp'
    obtain rfl := h.eq_of_isEntry hk₀ hx
    obtain rfl := h'.eq_of_isEntry hl₀ hx'
    rw [← htail] at e
    exact (h.inj i₀ j₀ 0 hk₀ 0 (h.length_pos j₀) (D.tail_injective e)).1
  · rintro rfl
    exact ⟨_, _, h.isEntry i, h'.isEntry i, htail i,
      h.precedes_next (Nat.zero_le _) hk, h'.precedes_next (Nat.zero_le _) hl⟩

/-- The arcs may be numbered anew. -/
theorem reindex (σ : Fin a ≃ Fin a) : IsArcIndex D U (fun i => L (σ i)) fun i => g (σ i) where
  length_pos i := h.length_pos _
  inDisc i := h.inDisc _
  isEntry i := h.isEntry _
  next i := h.next _
  isExit i := h.isExit _
  cover e he := by
    obtain ⟨i, k, hk, he⟩ := h.cover e he
    obtain ⟨j, rfl⟩ := σ.surjective i
    exact ⟨j, k, hk, he⟩
  inj i j k hk l hl e := (h.inj _ _ k hk l hl e).imp (fun e => σ.injective e) id

/-- With the same ends, the arcs of another diagram can be numbered alike. -/
theorem exists_alike {D' : DrawnDiagram} {L' : Fin a → ℕ} {g' : Fin a → ℕ → Fin D'.numEdges}
    (h' : IsArcIndex D' U L' g') (hj : ∀ p q, Joins D U p q ↔ Joins D' U p q) :
    ∃ σ : Fin a ≃ Fin a, ∀ i, D.tail (g i 0) = D'.tail (g' (σ i) 0) ∧
      D.head (g i (L i - 1)) = D'.head (g' (σ i) (L' (σ i) - 1)) := by
  choose f hf hf' using fun i => h'.joins_iff.1 ((hj _ _).1 (h.joins_iff.2 ⟨i, rfl, rfl⟩))
  have hinj : Function.Injective f := fun i j e => by
    refine (h.inj i j 0 (h.length_pos i) 0 (h.length_pos j) (D.tail_injective ?_)).1
    rw [← hf i, ← hf j, e]
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj),
    fun i => ⟨(hf i).symm, (hf' i).symm⟩⟩

end IsArcIndex

end FloerLinks.MovePlacement

end
