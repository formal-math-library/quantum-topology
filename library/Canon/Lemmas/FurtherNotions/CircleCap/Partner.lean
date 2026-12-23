/-
Partners in a pairing of surfaces.
-/
import Canon.Lemmas.FurtherNotions.CircleCap.ChordBoundary
import Canon.Lemmas.FurtherNotions.CircleCap.MergeAt

/-!
# Partners

In a pairing of surfaces every one with the edge of the pairing, and every one where it is missing,
has a partner.

## Main definitions

* `FurtherNotions.CircleCap.IsPartner`: partners.

## Main results

* `FurtherNotions.CircleCap.IsPairing.exists_isPartner_of_edge`,
  `FurtherNotions.CircleCap.IsPairing.exists_isPartner_of_missing`.
-/

universe w u

noncomputable section

namespace FurtherNotions.CircleCap

open Equiv Perm ChainFactorization ChainFactorization.CellItem List
open ChainFactorization.CellList (boundaryChain)

variable {K : Type w} [Field K] [CharZero K] {L : Type u} {d : ℤ} {α β : OpenClosedBoundary L}

/-- The brane before the first slot of a disc is the last one. -/
theorem labelBefore_eq_lastBrane {l : CellList α β} (hl : l.IsNodal) {z : ℕ × Option L}
    {B : List (ℕ × Option L)} (hB : B ≠ []) (hz : disc (z :: B) ∈ l) :
    l.labelBefore z.1 = lastBrane B := by
  obtain ⟨X, e, rfl⟩ := (eq_nil_or_concat' B).resolve_left hB
  rw [← CellList.next_of_infix hl.nodup_slots hz (.refl _)
    (infix_wrap (a := e) (b := z) (X := z :: X) (T := X ++ [e]) rfl rfl),
    CellList.labelBefore_next, CellList.labelAfter_eq hl.nodup_slots hz (v := e.2) (by simp [word])]
  simp [lastBrane]

variable {p q : ℕ} {lp lq : Option L} {A B : List (ℕ × Option L)} {R : CellList α β}

/-- The branes beside an edge that joins two discs. -/
theorem eq_lastBrane_of_joined (h : (joined p q lp lq A B R).IsNodal) (hA : A ≠ [])
    (hB : B ≠ []) : lp = lastBrane B ∧ lq = lastBrane A := by
  obtain ⟨h₁, h₂⟩ := h.edge_labels p q (by simp)
  rw [CellList.labelAfter_eq h.nodup_slots (x := disc ((p, lp) :: A)) (v := lp) (by simp)
    (by simp [word]), labelBefore_eq_lastBrane h (z := (q, lq)) hB (by simp)] at h₁
  rw [CellList.labelAfter_eq h.nodup_slots (x := disc ((q, lq) :: B)) (v := lq) (by simp)
    (by simp [word]), labelBefore_eq_lastBrane h (z := (p, lp)) hA (by simp)] at h₂
  exact ⟨h₁, h₂⟩

omit [CharZero K] in
/-- Signs of chains are moved to the other side. -/
theorem exists_unit_smul {x y : SurfaceChains K d α β} {u : ℤˣ} (h : x = ((u : ℤ) : K) • y) :
    y = ((u : ℤ) : K) • x := by
  rw [h, chains_smul_smul, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
    Int.cast_one, chains_one_smul]

variable {S : Type*} {M : CellList α β → S → Prop} {E : CellList α β → S → ℕ → Prop}
  {V : CellList α β → S → ℕ → ℕ → Prop} {s : S} {b c r : ℕ} {l l' t t' : CellList α β}

variable (K d M E V) in
/-- The surface `t` is the surface `l` with the edge of the pairing. -/
structure IsPartner (s : S) (b c r : ℕ) (l t : CellList α β) : Prop where
  left : M l s
  missing : V l s b c
  right : M t s
  edge : E t s r
  isChord : IsChord l.next l.opposite t.next t.opposite r (t.opposite r) b c
  mergeAt_eq : ∃ u : ℤˣ, mergeAt K d M E t = ((u : ℤ) : K) • chainClass K d l
  boundary_mem : ∃ u : ℤˣ, boundaryChain K d α β (chainClass K d l) -
    ((u : ℤ) : K) • chainClass K d t ∈ chordChains K d M l.next l.opposite s b c

namespace IsPairing

variable [SMul (Perm ℕ) S] {W : Type*} [LT W] {rank : CellList α β → S → W}
  (h : IsPairing K d M E V rank)

include h

/-- Other representatives of the surface without the edge. -/
theorem isPartner_left (hp : IsPartner K d M E V s b c r l t) (hl : IsSame K d l l') :
    IsPartner K d M E V s b c r l' t where
  left := h.of_isSame hl hp.left
  missing := h.missing_of_isSame hl hp.left hp.missing
  right := hp.right
  edge := hp.edge
  isChord := by rw [hl.next_eq, hl.opposite_eq]; exact hp.isChord
  mergeAt_eq := by
    obtain ⟨u, hu⟩ := hp.mergeAt_eq
    obtain ⟨v, hv⟩ := hl.chainClass_eq
    exact ⟨u * v, by rw [hu, hv, chains_smul_smul, Units.val_mul, Int.cast_mul]⟩
  boundary_mem := by
    obtain ⟨u, hu⟩ := hp.boundary_mem
    obtain ⟨v, hv⟩ := hl.symm.chainClass_eq
    refine ⟨v * u, ?_⟩
    have := Submodule.smul_mem _ ((v : ℤ) : K) hu
    rwa [smul_sub, ← map_smul, ← hv, chains_smul_smul, ← Int.cast_mul, ← Units.val_mul,
      ← hl.next_eq, ← hl.opposite_eq] at this

/-- Other representatives of the surface with the edge. -/
theorem isPartner_right (hβ : β.numClosed = 0) (hp : IsPartner K d M E V s b c r l t)
    (ht : IsSame K d t t') : IsPartner K d M E V s b c r l t' where
  left := hp.left
  missing := hp.missing
  right := h.of_isSame ht hp.right
  edge := h.edge_of_isSame ht hp.right hp.edge
  isChord := by rw [ht.next_eq, ht.opposite_eq]; exact hp.isChord
  mergeAt_eq := by
    obtain ⟨κ, hκ⟩ := h.exists_mergeMap hβ
    obtain ⟨u, hu⟩ := hp.mergeAt_eq
    obtain ⟨v, hv⟩ := ht.symm.chainClass_eq
    refine ⟨v * u, ?_⟩
    rw [← hκ t' s (h.of_isSame ht hp.right), hv, map_smul, hκ t s hp.right, hu, chains_smul_smul,
      Units.val_mul, Int.cast_mul]
  boundary_mem := by
    obtain ⟨u, hu⟩ := hp.boundary_mem
    obtain ⟨v, hv⟩ := ht.chainClass_eq
    exact ⟨u * v, by rwa [hv, chains_smul_smul, ← Int.cast_mul, ← Units.val_mul] at hu⟩

/-- **Two discs joined by the edge of the pairing** are the partner of the disc merged from them. -/
theorem isPartner_joined (hβ : β.numClosed = 0) {x x' y y' : ℕ × Option L}
    (ht : M (joined p q lp lq (x :: x' :: A) (y :: y' :: B) R) s)
    (hr : E (joined p q lp lq (x :: x' :: A) (y :: y' :: B) R) s p)
    (hl : M (disc (x :: x' :: A ++ y :: y' :: B) :: R) s) :
    IsPartner K d M E V s y.1 x.1 p (disc (x :: x' :: A ++ y :: y' :: B) :: R)
      (joined p q lp lq (x :: x' :: A) (y :: y' :: B) R) := by
  have hS := h.isNodal ht
  have hC := isChord_cut hS
  have hn := (slots_cut_perm (p := p) (q := q) (lp := lp) (lq := lq) (A := x :: x' :: A)
    (B := y :: y' :: B) (R := R)).nodup_iff.1 hS.nodup_slots
  simp only [nodup_cons, mem_cons, not_or] at hn
  obtain ⟨rfl, rfl⟩ := eq_lastBrane_of_joined hS (by simp) (by simp)
  exact
  { left := hl
    missing := (h.missing_iff hl ht hC).2 hr
    right := ht
    edge := hr
    isChord := by rwa [hC.opposite_p]
    mergeAt_eq := ⟨1, by
      rw [h.mergeAt_eq ht hr, hC.opposite_p, merge_eq]
      · simp [chains_one_smul]
      · simpa [CellList.slots, word] using hS.nodup_slots
      · simpa [ends, flatMap_def] using hS.nodup_ends⟩
    boundary_mem := h.boundary_sub_mem_chordChains hl hβ hn.1.1 hn.1.2 hn.2.1 }

/-- **Every surface with the edge of the pairing has a partner.** -/
theorem exists_isPartner_of_edge (hβ : β.numClosed = 0) (ht : M t s) (hr : E t s r) :
    ∃ l b c, IsPartner K d M E V s b c r l t := by
  obtain ⟨lr, lq, x, x', y, y', A, B, R, h₁⟩ := h.exists_isSame hβ ht hr
  have h₂ := h.of_isSame h₁ ht
  have h₃ := h.edge_of_isSame h₁ ht hr
  exact ⟨_, _, _, h.isPartner_right hβ (h.isPartner_joined hβ h₂ h₃
    (h.mem_merge (by simp) (by simp) h₂ h₃)) h₁.symm⟩

/-- **Every surface where the edge of the pairing is missing has a partner.** -/
theorem exists_isPartner_of_missing (hβ : β.numClosed = 0) (hl : M l s) (hv : V l s b c) :
    ∃ t r, IsPartner K d M E V s b c r l t := by
  obtain ⟨h₁, h₂, h₃⟩ := h.corners_ne hl hv
  obtain ⟨lb, lc, y', x', A, B, R, h₄⟩ := exists_isSame_chord (K := K) (d := d) (h.isNodal hl) hβ
    (h.sameCycle hl hv) h₁ h₂ h₃
  have h₅ := h.of_isSame h₄ hl
  obtain ⟨p, q, hpq, hp, hq⟩ :=
    exists_fresh (disc ((c, lc) :: x' :: A ++ (b, lb) :: y' :: B) :: R : CellList α β)
  have h₆ := (isSame_cut (K := K) (d := d) (isNodal_cut (pre := []) (post := R)
    (P := (c, lc) :: x' :: A) (B := (b, lb) :: y' :: B) (Q := [])
    (by simpa using h.isNodal h₅) hpq (by simpa using hp) (by simpa using hq)
    (by simp [CutCond]))).right
  simp only [nil_append] at h₆
  have h₇ := h.mem_cut (by simp) (by simp) h₆ h₅
  exact ⟨_, p, h.isPartner_left (h.isPartner_joined hβ h₇ ((h.missing_iff h₅ h₇
    (isChord_cut h₆)).1 (h.missing_of_isSame h₄ hl hv)) h₅) h₄.symm⟩

end IsPairing

end FurtherNotions.CircleCap

end
