/-
The boundary of a surface of a kind with a pairing.
-/
import Canon.Lemmas.FurtherNotions.CircleCap.Boundary
import Canon.Lemmas.FurtherNotions.CircleCap.ListPairing

/-!
# The boundary of a surface

In the boundary of a surface every disc is cut along its chords.  So the surfaces of a kind with a
pairing are a subcomplex, and every chord occurs once.

## Main definitions

* `FurtherNotions.CircleCap.chordChains`: the chains of those that come from one surface by a chord
  other than a given one.

## Main results

* `FurtherNotions.CircleCap.IsPairing.boundary_mem_chainsOf`: the subcomplex.
* `FurtherNotions.CircleCap.IsPairing.boundary_sub_mem_chordChains`: the term of one chord.
-/

universe w u

noncomputable section

namespace FurtherNotions.CircleCap

open Equiv Perm ChainFactorization ChainFactorization.CellItem List
open ChainFactorization.CellList (boundaryChain)

variable {K : Type w} [Field K] [CharZero K] {L : Type u} {d : ℤ} {α β : OpenClosedBoundary L}
  {p q : ℕ}

/-- Renaming the slots. -/
theorem slots_map (f : ℕ → ℕ) (l : CellList α β) :
    CellList.slots (l.map (mapSlots f)) = l.slots.map f := by
  simp [CellList.slots, flatMap_map, map_flatMap, word_mapSlots]
  rfl

/-- The two halves of a disc of a surface give a surface. -/
theorem isNodal_cut {pre post : CellList α β} {P B Q : List (ℕ × Option L)}
    (hl : CellList.IsNodal (pre ++ disc (P ++ (B ++ Q)) :: post)) (hpq : p ≠ q)
    (hp : p ∉ CellList.slots (pre ++ disc (P ++ (B ++ Q)) :: post))
    (hq : q ∉ CellList.slots (pre ++ disc (P ++ (B ++ Q)) :: post)) (hc : CutCond (2 ≤ ·) P B Q) :
    CellList.IsNodal (pre ++ (cutItems disc p q P B Q ++ post)) := by
  obtain ⟨f, hfp, hfq, -⟩ := exists_boundaryTerms_eq (d := 0) hl hpq hp hq
  have e : (pre ++ disc (P ++ (B ++ Q)) :: post).map (mapSlots f) = pre.map (mapSlots f) ++
      disc (P.map (Prod.map f id) ++ (B.map (Prod.map f id) ++ Q.map (Prod.map f id))) ::
        post.map (mapSlots f) := by simp [mapSlots]
  have h₁ : ∀ a ∈ CellList.slots ((pre ++ disc (P ++ (B ++ Q)) :: post).map (mapSlots f)),
      2 ≤ a := fun a ha => by
    rw [slots_map] at ha
    obtain ⟨b, hb, rfl⟩ := mem_map.1 ha
    have h₁ : f b ≠ 0 := hfp ▸ f.injective.ne (ne_of_mem_of_not_mem hb hp)
    have h₂ : f b ≠ 1 := hfq ▸ f.injective.ne (ne_of_mem_of_not_mem hb hq)
    omega
  have h₂ := hl.map_slots f
  rw [e] at h₁ h₂
  have h₃ := h₂.split h₁ (cutItems_mem_splitTerms 0 (by simpa [CutCond] using hc))
  rw [← hfp, ← hfq, cutItems_map, append_assoc, ← map_append, ← map_append] at h₃
  rw [← FurtherTheory.Costello.map_mapSlots_symm f (pre ++ _)]
  exact h₃.map_slots f.symm

variable {pre post : CellList α β} {P B Q : List (ℕ × Option L)}

omit [CharZero K] in
/-- The two halves of a disc in front. -/
theorem isSame_cut (h : CellList.IsNodal (pre ++ (cutItems disc p q P B Q ++ post))) :
    IsSame K d (pre ++ (cutItems disc p q P B Q ++ post))
      (joined p q (lastBrane B) (lastBrane P) (Q ++ P) B (pre ++ post)) := by
  have h₁ := IsSame.perm (K := K) (d := d) h (l' := edge p q :: disc (P ++ (p, lastBrane B) :: Q) ::
    disc (B ++ [(q, lastBrane P)]) :: (pre ++ post))
    ((perm_append_comm_assoc _ _ _).trans ((perm_append_comm (l₁ := [disc _, disc _])
      (l₂ := [edge p q])).append_right _))
  have h₂ := IsSame.rotate (K := K) (d := d) (pre := [edge p q]) h₁.right
  have h₃ := IsSame.rotate (K := K) (d := d)
    (pre := [edge p q, disc ((p, lastBrane B) :: Q ++ P)]) h₂.right
  exact (h₁.trans h₂).trans h₃

omit [CharZero K] in
/-- A disc with a marked word in front. -/
theorem isSame_disc (h : CellList.IsNodal (pre ++ disc (P ++ (B ++ Q)) :: post)) :
    IsSame K d (pre ++ disc (P ++ (B ++ Q)) :: post) (disc (Q ++ P ++ B) :: (pre ++ post)) := by
  have h₁ := IsSame.perm (K := K) (d := d) h perm_middle
  rw [← append_assoc P B Q] at h₁ ⊢
  have h₂ := IsSame.rotate (K := K) (d := d) (pre := []) h₁.right
  rw [append_assoc Q P B]
  exact h₁.trans h₂

/-- A letter with a name that occurs once splits a word in one way. -/
theorem append_cons_inj {u u' v v' : List (ℕ × Option L)} {a a' : ℕ × Option L}
    (h : u ++ a :: v = u' ++ a' :: v') (ha : a.1 = a'.1)
    (hn : ((u ++ a :: v).map Prod.fst).Nodup) : u = u' ∧ a = a' ∧ v = v' := by
  induction u generalizing u' with
  | nil =>
    cases u' with
    | nil => simpa using h
    | cons e u' =>
      simp only [nil_append, cons_append, cons.injEq] at h
      simp [h.2, ha] at hn
  | cons e u ih =>
    cases u' with
    | nil =>
      simp only [nil_append, cons_append, cons.injEq] at h
      exact absurd (by simp [h.1, ← ha]) (nodup_cons.1 hn).1
    | cons e' u' =>
      simp only [cons_append, cons.injEq] at h
      simp only [cons_append, map_cons, nodup_cons] at hn
      obtain ⟨h₁, h₂⟩ := ih h.2 hn.2
      exact ⟨by rw [h.1, h₁], h₂⟩

/-- Another chord of the first disc, or a chord of another disc, has other corners. -/
theorem eq_of_chord {x y z w : ℕ × Option L} {A B Z W Q : List (ℕ × Option L)} {R : CellList α β}
    (hn : (CellList.slots (disc (x :: A ++ y :: B) :: R)).Nodup)
    (h : disc (x :: A ++ y :: B) :: R = pre ++ disc (P ++ (w :: W ++ Q)) :: post) (hP : P ≠ [])
    (hZ : Q ++ P = z :: Z) (hwz : w.1 = y.1 ∧ z.1 = x.1 ∨ z.1 = y.1 ∧ w.1 = x.1) :
    pre = [] ∧ P = x :: A ∧ w :: W = y :: B := by
  cases pre with
  | cons e pre =>
    obtain ⟨rfl, rfl⟩ : disc (x :: A ++ y :: B) = e ∧
        R = pre ++ disc (P ++ (w :: W ++ Q)) :: post := by simpa using h
    have hw : w.1 ∈ CellList.slots (pre ++ disc (P ++ (w :: W ++ Q)) :: post) :=
      CellList.mem_slots.2 ⟨_, mem_append_right _ mem_cons_self, by simp [word]⟩
    rw [FurtherTheory.Costello.slots_cons, nodup_append] at hn
    refine absurd rfl (hn.2.2 w.1 ?_ w.1 hw)
    rcases hwz with ⟨h, -⟩ | ⟨-, h⟩ <;> simp [word, h]
  | nil =>
    obtain ⟨h', rfl⟩ : x :: A ++ y :: B = P ++ (w :: W ++ Q) ∧ R = post := by simpa using h
    rw [FurtherTheory.Costello.slots_cons, nodup_append] at hn
    replace hn : ((x :: A ++ y :: B).map Prod.fst).Nodup := hn.1
    rcases hwz with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · obtain ⟨rfl, rfl, rfl⟩ := append_cons_inj h' h₁.symm hn
      cases Q with
      | nil => simp
      | cons e Q =>
        obtain ⟨rfl, -⟩ : e = z ∧ _ := by simpa using hZ
        simp [h₂] at hn
    · obtain ⟨e, P, rfl⟩ := exists_cons_of_ne_nil hP
      obtain ⟨rfl, h₃⟩ : x = e ∧ A ++ y :: B = P ++ (w :: W ++ Q) := by simpa using h'
      rw [cons_append, h₃] at hn
      simp [h₂] at hn

/-- There is room for two new slots. -/
theorem exists_fresh (l : CellList α β) : ∃ p q, p ≠ q ∧ p ∉ l.slots ∧ q ∉ l.slots := by
  obtain ⟨p, hp⟩ := Infinite.exists_notMem_finset l.slots.toFinset
  obtain ⟨q, hq⟩ := Infinite.exists_notMem_finset (p :: l.slots).toFinset
  simp only [mem_toFinset, mem_cons, not_or] at hp hq
  exact ⟨p, q, Ne.symm hq.1, hp, hq.2⟩

variable {S : Type*} {M : CellList α β → S → Prop}

variable (K d M) in
/-- The chains of the surfaces of a kind that come from a surface by a chord other than that between
the corners `b` and `c`. -/
def chordChains (σ τ : Perm ℕ) (s : S) (b c : ℕ) : Submodule K (SurfaceChains K d α β) :=
  .span K {x | ∃ (t : CellList α β) (p q b' c' : ℕ), M t s ∧
    IsChord σ τ t.next t.opposite p q b' c' ∧ ¬ (b' = b ∧ c' = c) ∧ ¬ (c' = b ∧ b' = c) ∧
      x = chainClass K d t}

namespace IsPairing

variable [SMul (Perm ℕ) S] {E : CellList α β → S → ℕ → Prop} {V : CellList α β → S → ℕ → ℕ → Prop}
  {W : Type*} [LT W] {rank : CellList α β → S → W} (h : IsPairing K d M E V rank) {s : S}

include h

omit [CharZero K] in
/-- **Cutting a disc is a chord**, and keeps the kind of the surface. -/
theorem exists_isChord (hl : M (pre ++ disc (P ++ (B ++ Q)) :: post) s) (hpq : p ≠ q)
    (hp : p ∉ CellList.slots (pre ++ disc (P ++ (B ++ Q)) :: post))
    (hq : q ∉ CellList.slots (pre ++ disc (P ++ (B ++ Q)) :: post)) (hc : CutCond (2 ≤ ·) P B Q) :
    M (pre ++ (cutItems disc p q P B Q ++ post)) s ∧
      ∃ w W z Z, B = w :: W ∧ Q ++ P = z :: Z ∧
        IsChord (CellList.next (pre ++ disc (P ++ (B ++ Q)) :: post))
          (CellList.opposite (pre ++ disc (P ++ (B ++ Q)) :: post))
          (CellList.next (pre ++ (cutItems disc p q P B Q ++ post)))
          (CellList.opposite (pre ++ (cutItems disc p q P B Q ++ post))) p q w.1 z.1 := by
  have h₁ := isSame_cut (K := K) (d := d) (isNodal_cut (h.isNodal hl) hpq hp hq hc)
  have h₂ := isSame_disc (K := K) (d := d) (h.isNodal hl)
  obtain ⟨-, hB, hPQ⟩ := hc
  obtain ⟨w, w', W, rfl⟩ := exists_eq_cons_cons hB
  obtain ⟨z, z', Z, h₃⟩ := exists_eq_cons_cons (v := Q ++ P) (by simp; omega)
  rw [h₃] at h₁ h₂
  refine ⟨h.of_isSame h₁.symm (h.mem_cut (by simp) (by simp) h₁.right (h.of_isSame h₂ hl)), w, _, z,
    _, rfl, h₃, ?_⟩
  have := isChord_cut h₁.right
  rwa [h₁.next_eq, h₁.opposite_eq, h₂.next_eq, h₂.opposite_eq] at this

/-- **The surfaces of the kind are a subcomplex.** -/
theorem boundary_mem_chainsOf (hβ : β.numClosed = 0) {x : SurfaceChains K d α β}
    (hx : x ∈ chainsOf K d M) : boundaryChain K d α β x ∈ chainsOf K d M := by
  refine (chainsOf_le_iff (N := (chainsOf K d M).comap (boundaryChain K d α β))).2
    (fun l s hl => ?_) hx
  obtain ⟨p, q, hpq, hp, hq⟩ := exists_fresh l
  change boundaryChain K d α β (chainClass K d l) ∈ chainsOf K d M
  refine boundary_mem (h.isNodal hl) hβ hpq hp hq fun pre post P B Q e hc => ?_
  subst e
  exact chainClass_mem_chainsOf (h.exists_isChord hl hpq hp hq hc).1

/-- **The boundary of a surface of the kind, up to other chords**. -/
theorem boundary_sub_mem_chordChains {x x' y y' : ℕ × Option L} {A B : List (ℕ × Option L)}
    {R : CellList α β} (hl : M (disc (x :: x' :: A ++ y :: y' :: B) :: R) s)
    (hβ : β.numClosed = 0) (hpq : p ≠ q)
    (hp : p ∉ CellList.slots (disc (x :: x' :: A ++ y :: y' :: B) :: R))
    (hq : q ∉ CellList.slots (disc (x :: x' :: A ++ y :: y' :: B) :: R)) : ∃ u : ℤˣ,
      boundaryChain K d α β (chainClass K d (disc (x :: x' :: A ++ y :: y' :: B) :: R)) -
        ((u : ℤ) : K) • chainClass K d (joined p q (lastBrane (y :: y' :: B))
          (lastBrane (x :: x' :: A)) (x :: x' :: A) (y :: y' :: B) R) ∈
        chordChains K d M (CellList.next (disc (x :: x' :: A ++ y :: y' :: B) :: R))
          (CellList.opposite (disc (x :: x' :: A ++ y :: y' :: B) :: R)) s y.1 x.1 := by
  have hc : CutCond (2 ≤ ·) (x :: x' :: A) (y :: y' :: B) [] := by simp [CutCond]
  obtain ⟨v, hv⟩ := (isSame_cut (K := K) (d := d) (isNodal_cut (pre := []) (post := R)
    (by simpa using h.isNodal hl) hpq (by simpa using hp) (by simpa using hq) hc)).chainClass_eq
  have hS (pre post : CellList α β) (P B' Q : List (ℕ × Option L))
      (e : disc (x :: x' :: A ++ y :: y' :: B) :: R = pre ++ disc (P ++ (B' ++ Q)) :: post)
      (hc : CutCond (2 ≤ ·) P B' Q)
      (h' : ¬ (pre = [] ∧ P = x :: x' :: A ∧ B' = y :: y' :: B)) :
      chainClass K d (pre ++ (cutItems disc p q P B' Q ++ post)) ∈
        chordChains K d M (CellList.next (disc (x :: x' :: A ++ y :: y' :: B) :: R))
          (CellList.opposite (disc (x :: x' :: A ++ y :: y' :: B) :: R)) s y.1 x.1 := by
    have hn := (h.isNodal hl).nodup_slots
    rw [e] at hl hp hq ⊢
    obtain ⟨h₁, w, W, z, Z, rfl, h₃, h₄⟩ := h.exists_isChord hl hpq hp hq hc
    exact Submodule.subset_span ⟨_, p, q, w.1, z.1, h₁, h₄,
      fun h₅ => h' (eq_of_chord hn e hc.1 h₃ (Or.inl h₅)),
      fun h₅ => h' (eq_of_chord hn e hc.1 h₃ (Or.inr h₅)), rfl⟩
  obtain ⟨u, hu⟩ := boundary_sub_mem (h.isNodal hl) hβ hpq hp hq (by simp) (by simp) hS
  refine ⟨u * v, ?_⟩
  simp only [nil_append] at hv
  rwa [hv, chains_smul_smul, ← Int.cast_mul, ← Units.val_mul] at hu

end IsPairing

end FurtherNotions.CircleCap

end
