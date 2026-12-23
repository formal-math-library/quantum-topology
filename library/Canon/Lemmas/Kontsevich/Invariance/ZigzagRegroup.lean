/-
The sum over the words of chords on a curve with a zigzag, regrouped as a Cauchy product.
-/
import Canon.Lemmas.Kontsevich.Invariance.WordSum
import Canon.Lemmas.Kontsevich.Invariance.ZigzagKappa
import Canon.Lemmas.Kontsevich.Invariance.ZigzagPicture

/-!
# Regrouping the words with a zigzag

When an edge `e₀` of a closed curve with `c` edges is replaced by a zigzag of three edges, the
words of chords that consist of a part above the zigzag, a part of chords among the three edges
of the zigzag and a part below it correspond to the triples of a word on the closed zigzag and
two words on the curve without the zigzag: the chords of the zigzag go to their places in the
zigzag, the chords above and below go to the chords of the collapsed curve.  By
`Kontsevich.Invariance.wordSign_smul_of_wordDiagram_zigzag` the signed class of such a word is
the product of the signed classes of the word on the closed zigzag and of the outer word, so a
sum over the words with a zigzag, cut into three parts, is a Cauchy product.

* `Kontsevich.Invariance.sum_isEndChord`, `Kontsevich.Invariance.sum_inZig`: the correspondences
  of the single chords.
* `Kontsevich.Invariance.sum_zigzag_triples`: the correspondence of the triples of words.
* `Kontsevich.Invariance.sum_zigzag_regroup`: the sum as a Cauchy product.
-/

open Finset ChordDiagram

namespace Kontsevich

namespace Invariance

variable {c : ℕ}

/-- The number of the image of an edge of the curve with a zigzag. -/
theorem val_zigCollapse (e₀ : Fin c) (k : Fin (c + 2)) :
    (zigCollapse e₀ k : ℕ) =
      if (k : ℕ) ≤ e₀ then (k : ℕ) else if (k : ℕ) ≤ e₀ + 2 then (e₀ : ℕ) else k - 2 := by
  unfold zigCollapse
  split_ifs <;> rfl

/-- The number of the place of an edge in the zigzag. -/
theorem val_zigPlace (e₀ : Fin c) (k : Fin (c + 2)) :
    (zigPlace e₀ k : ℕ) = if (k : ℕ) ≤ e₀ then 0 else if (k : ℕ) = e₀ + 1 then 1 else 2 := by
  unfold zigPlace
  split_ifs <;> rfl

/-- The edge of the curve with a zigzag over an edge of the curve without it: the end edge
`e₀ + 2` of the zigzag over `e₀` if `t` is true, the end edge `e₀` if not. -/
def zigLift (e₀ : Fin c) (t : Bool) (y : Fin c) : Fin (c + 2) :=
  ⟨if (y : ℕ) < e₀ then (y : ℕ) else if (y : ℕ) = e₀ then (if t then (e₀ : ℕ) + 2 else e₀)
    else y + 2, by split_ifs <;> omega⟩

/-- The edge of the zigzag at a place. -/
def zigEdge (e₀ : Fin c) (i : Fin 3) : Fin (c + 2) := ⟨(e₀ : ℕ) + i, by omega⟩

/-- A chord of the curve with a zigzag that meets the zigzag at most in one of its end edges:
the edge `e₀ + 2` if `t` is true, the edge `e₀` if not. -/
def IsEndChord (e₀ : Fin c) (t : Bool) (q : Fin (c + 2) × Fin (c + 2)) : Prop :=
  ∀ k, (k = q.1 ∨ k = q.2) → InZig e₀ k → (k : ℕ) = if t then (e₀ : ℕ) + 2 else e₀

/-- Whether a chord meets the zigzag at most in one of its end edges is decidable. -/
instance (e₀ : Fin c) (t : Bool) : DecidablePred (IsEndChord e₀ t) := fun q => by
  unfold IsEndChord InZig
  infer_instance

/-- Whether an edge is an edge of the zigzag is decidable. -/
instance (e₀ : Fin c) : DecidablePred (InZig e₀) := fun k => by
  unfold InZig
  infer_instance

/-- The increasing chords that meet the zigzag at most in one end edge correspond to the
increasing chords of the curve without the zigzag. -/
theorem sum_isEndChord {M : Type*} [AddCommMonoid M] (e₀ : Fin c) (t : Bool)
    (G : Fin c × Fin c → M) :
    (∑ x : Fin (c + 2) × Fin (c + 2), if x.1 < x.2 ∧ IsEndChord e₀ t x then
        G (Prod.map (zigCollapse e₀) (zigCollapse e₀) x) else 0) =
      ∑ y : Fin c × Fin c, if y.1 < y.2 then G y else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_nbij' (Prod.map (zigCollapse e₀) (zigCollapse e₀))
    (Prod.map (zigLift e₀ t) (zigLift e₀ t)) ?_ ?_ ?_ ?_ fun _ _ => rfl
  · rintro ⟨x1, x2⟩ hx
    rw [Finset.mem_filter] at hx ⊢
    obtain ⟨-, h1, h2⟩ := hx
    refine ⟨Finset.mem_univ _, ?_⟩
    have ha := h2 x1 (Or.inl rfl)
    have hb := h2 x2 (Or.inr rfl)
    unfold InZig at ha hb
    have h1' : (x1 : ℕ) < x2 := h1
    show (zigCollapse e₀ x1 : ℕ) < zigCollapse e₀ x2
    simp only [val_zigCollapse]
    cases t <;> simp only [Bool.false_eq_true, if_true, if_false] at ha hb <;>
      split_ifs <;> omega
  · rintro ⟨y1, y2⟩ hy
    rw [Finset.mem_filter] at hy ⊢
    obtain ⟨-, hy⟩ := hy
    have hy' : (y1 : ℕ) < y2 := hy
    have hy1 := y1.2
    have hy2 := y2.2
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · show (zigLift e₀ t y1 : ℕ) < zigLift e₀ t y2
      simp only [zigLift]
      cases t <;> simp only [Bool.false_eq_true, if_true, if_false] <;> split_ifs <;> omega
    · rintro k (rfl | rfl) hk
      · have hk' : (e₀ : ℕ) ≤ zigLift e₀ t y1 ∧ (zigLift e₀ t y1 : ℕ) ≤ e₀ + 2 := hk
        show (zigLift e₀ t y1 : ℕ) = _
        simp only [zigLift] at hk' ⊢
        cases t <;> simp only [Bool.false_eq_true, if_true, if_false] at hk' ⊢ <;>
          split_ifs at hk' ⊢ <;> omega
      · have hk' : (e₀ : ℕ) ≤ zigLift e₀ t y2 ∧ (zigLift e₀ t y2 : ℕ) ≤ e₀ + 2 := hk
        show (zigLift e₀ t y2 : ℕ) = _
        simp only [zigLift] at hk' ⊢
        cases t <;> simp only [Bool.false_eq_true, if_true, if_false] at hk' ⊢ <;>
          split_ifs at hk' ⊢ <;> omega
  · rintro ⟨x1, x2⟩ hx
    rw [Finset.mem_filter] at hx
    obtain ⟨-, -, h2⟩ := hx
    have ha := h2 x1 (Or.inl rfl)
    have hb := h2 x2 (Or.inr rfl)
    unfold InZig at ha hb
    have hx1 := x1.2
    have hx2 := x2.2
    have he := e₀.2
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · show (zigLift e₀ t (zigCollapse e₀ x1) : ℕ) = x1
      simp only [zigLift, val_zigCollapse]
      cases t <;> simp only [Bool.false_eq_true, if_true, if_false] at ha ⊢ <;>
        split_ifs <;> omega
    · show (zigLift e₀ t (zigCollapse e₀ x2) : ℕ) = x2
      simp only [zigLift, val_zigCollapse]
      cases t <;> simp only [Bool.false_eq_true, if_true, if_false] at hb ⊢ <;>
        split_ifs <;> omega
  · rintro ⟨y1, y2⟩ -
    have hy1 := y1.2
    have hy2 := y2.2
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · show (zigCollapse e₀ (zigLift e₀ t y1) : ℕ) = y1
      simp only [zigLift, val_zigCollapse]
      cases t <;> simp only [Bool.false_eq_true, if_true, if_false] <;> split_ifs <;> omega
    · show (zigCollapse e₀ (zigLift e₀ t y2) : ℕ) = y2
      simp only [zigLift, val_zigCollapse]
      cases t <;> simp only [Bool.false_eq_true, if_true, if_false] <;> split_ifs <;> omega

/-- The increasing chords among the three edges of the zigzag correspond to the increasing
chords of the closed zigzag. -/
theorem sum_inZig {M : Type*} [AddCommMonoid M] (e₀ : Fin c) (G : Fin 3 × Fin 3 → M) :
    (∑ x : Fin (c + 2) × Fin (c + 2), if x.1 < x.2 ∧ InZig e₀ x.1 ∧ InZig e₀ x.2 then
        G (Prod.map (zigPlace e₀) (zigPlace e₀) x) else 0) =
      ∑ y : Fin 3 × Fin 3, if y.1 < y.2 then G y else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_nbij' (Prod.map (zigPlace e₀) (zigPlace e₀))
    (Prod.map (zigEdge e₀) (zigEdge e₀)) ?_ ?_ ?_ ?_ fun _ _ => rfl
  · rintro ⟨x1, x2⟩ hx
    rw [Finset.mem_filter] at hx ⊢
    obtain ⟨-, h1, ha, hb⟩ := hx
    refine ⟨Finset.mem_univ _, ?_⟩
    have ha' : (e₀ : ℕ) ≤ x1 ∧ (x1 : ℕ) ≤ e₀ + 2 := ha
    have hb' : (e₀ : ℕ) ≤ x2 ∧ (x2 : ℕ) ≤ e₀ + 2 := hb
    have h1' : (x1 : ℕ) < x2 := h1
    show (zigPlace e₀ x1 : ℕ) < zigPlace e₀ x2
    simp only [val_zigPlace]
    split_ifs <;> omega
  · rintro ⟨y1, y2⟩ hy
    rw [Finset.mem_filter] at hy ⊢
    obtain ⟨-, hy⟩ := hy
    have hy' : (y1 : ℕ) < y2 := hy
    have hy1 := y1.2
    have hy2 := y2.2
    refine ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
    · show (e₀ : ℕ) + y1 < e₀ + y2
      omega
    · show (e₀ : ℕ) ≤ e₀ + y1 ∧ (e₀ : ℕ) + y1 ≤ e₀ + 2
      omega
    · show (e₀ : ℕ) ≤ e₀ + y2 ∧ (e₀ : ℕ) + y2 ≤ e₀ + 2
      omega
  · rintro ⟨x1, x2⟩ hx
    rw [Finset.mem_filter] at hx
    obtain ⟨-, -, ha, hb⟩ := hx
    have ha' : (e₀ : ℕ) ≤ x1 ∧ (x1 : ℕ) ≤ e₀ + 2 := ha
    have hb' : (e₀ : ℕ) ≤ x2 ∧ (x2 : ℕ) ≤ e₀ + 2 := hb
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · show (e₀ : ℕ) + zigPlace e₀ x1 = x1
      simp only [val_zigPlace]
      split_ifs <;> omega
    · show (e₀ : ℕ) + zigPlace e₀ x2 = x2
      simp only [val_zigPlace]
      split_ifs <;> omega
  · rintro ⟨y1, y2⟩ -
    have hy1 := y1.2
    have hy2 := y2.2
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · show (zigPlace e₀ (zigEdge e₀ y1) : ℕ) = y1
      simp only [val_zigPlace, zigEdge]
      split_ifs <;> omega
    · show (zigPlace e₀ (zigEdge e₀ y2) : ℕ) = y2
      simp only [val_zigPlace, zigEdge]
      split_ifs <;> omega

variable (R : Type*) [CommRing R]

/-- The signed class of the chord diagram of a word of chords, given as a list. -/
noncomputable def wordClass (up : Fin c → Bool) (l : List (Fin c × Fin c)) : ReducedSpace R 1 :=
  (wordSign up l.get : R) • ReducedSpace.of R (wordDiagram up l.get)

variable {R}

/-- The signed class of the word of a function. -/
theorem wordClass_ofFn (up : Fin c → Bool) {m : ℕ} (W : Fin m → Fin c × Fin c) :
    wordClass R up (List.ofFn W) = (wordSign up W : R) • ReducedSpace.of R (wordDiagram up W) := by
  have key : ∀ (l : List (Fin c × Fin c)) (h : l.length = m),
      (∀ i : Fin l.length, l.get i = W (Fin.cast h i)) →
      wordClass R up l = (wordSign up W : R) • ReducedSpace.of R (wordDiagram up W) := by
    intro l h hl
    subst h
    have : l.get = W := funext fun i => hl i
    rw [← this]
    rfl
  exact key _ (List.length_ofFn) fun i => by
    rw [List.get_eq_getElem, List.getElem_ofFn]
    rfl

/-- The signed class of a word with a zigzag is the product of the signed classes of the word of
the chords of the zigzag and of the word of the outer chords. -/
theorem wordClass_zigzag (up : Fin c → Bool) (e₀ : Fin c)
    (u z v : List (Fin (c + 2) × Fin (c + 2)))
    (hu : ∀ q ∈ u, q.1 < q.2 ∧ IsEndChord e₀ (up e₀) q)
    (hz : ∀ q ∈ z, q.1 < q.2 ∧ InZig e₀ q.1 ∧ InZig e₀ q.2)
    (hv : ∀ q ∈ v, q.1 < q.2 ∧ IsEndChord e₀ (!up e₀) q) :
    wordClass R (zigUp up e₀) (u ++ z ++ v) =
      wordClass R ![up e₀, !up e₀, up e₀] (z.map (Prod.map (zigPlace e₀) (zigPlace e₀))) *
        wordClass R up ((u ++ v).map (Prod.map (zigCollapse e₀) (zigCollapse e₀))) := by
  unfold wordClass
  rw [Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]
  refine wordSign_smul_of_wordDiagram_zigzag up e₀ u z v (fun q hq => ⟨(hu q hq).1.ne, ?_⟩)
    (fun q hq => ⟨(hz q hq).1.ne, (hz q hq).2⟩) (fun q hq => ⟨(hv q hq).1.ne, ?_⟩)
  · exact (hu q hq).2
  · intro k hk hin
    have := (hv q hq).2 k hk hin
    rw [this]
    cases up e₀ <;> rfl

/-- A sum over the triples of words of chords above, inside and below the zigzag, as a sum over
the triples of words of increasing chords on the curve without the zigzag, on the closed
zigzag, and on the curve without the zigzag. -/
theorem sum_zigzag_triples {M : Type*} [AddCommMonoid M] (up : Fin c → Bool) (e₀ : Fin c)
    (i m₁ j : ℕ)
    (F : List (Fin c × Fin c) → List (Fin 3 × Fin 3) → List (Fin c × Fin c) → M) :
    (∑ U : Fin i → Fin (c + 2) × Fin (c + 2), ∑ Z : Fin m₁ → Fin (c + 2) × Fin (c + 2),
      ∑ V : Fin j → Fin (c + 2) × Fin (c + 2),
        if (∀ q ∈ List.ofFn U, q.1 < q.2 ∧ IsEndChord e₀ (up e₀) q) ∧
            (∀ q ∈ List.ofFn Z, q.1 < q.2 ∧ InZig e₀ q.1 ∧ InZig e₀ q.2) ∧
            (∀ q ∈ List.ofFn V, q.1 < q.2 ∧ IsEndChord e₀ (!up e₀) q) then
          F ((List.ofFn U).map (Prod.map (zigCollapse e₀) (zigCollapse e₀)))
            ((List.ofFn Z).map (Prod.map (zigPlace e₀) (zigPlace e₀)))
            ((List.ofFn V).map (Prod.map (zigCollapse e₀) (zigCollapse e₀)))
        else 0) =
      ∑ U : Fin i → Fin c × Fin c, ∑ Z : Fin m₁ → Fin 3 × Fin 3, ∑ V : Fin j → Fin c × Fin c,
        if (∀ q ∈ List.ofFn U, q.1 < q.2) ∧ (∀ q ∈ List.ofFn Z, q.1 < q.2) ∧
            (∀ q ∈ List.ofFn V, q.1 < q.2) then
          F (List.ofFn U) (List.ofFn Z) (List.ofFn V)
        else 0 := by
  have hV := fun G : List (Fin c × Fin c) → M =>
    sum_ofFn_map (Prod.map (zigCollapse e₀) (zigCollapse e₀))
      (fun q : Fin (c + 2) × Fin (c + 2) => q.1 < q.2 ∧ IsEndChord e₀ (!up e₀) q)
      (fun q : Fin c × Fin c => q.1 < q.2) (sum_isEndChord e₀ (!up e₀)) j G
  have hZ := fun G : List (Fin 3 × Fin 3) → M =>
    sum_ofFn_map (Prod.map (zigPlace e₀) (zigPlace e₀))
      (fun q : Fin (c + 2) × Fin (c + 2) => q.1 < q.2 ∧ InZig e₀ q.1 ∧ InZig e₀ q.2)
      (fun q : Fin 3 × Fin 3 => q.1 < q.2) (sum_inZig e₀) m₁ G
  have hU := fun G : List (Fin c × Fin c) → M =>
    sum_ofFn_map (Prod.map (zigCollapse e₀) (zigCollapse e₀))
      (fun q : Fin (c + 2) × Fin (c + 2) => q.1 < q.2 ∧ IsEndChord e₀ (up e₀) q)
      (fun q : Fin c × Fin c => q.1 < q.2) (sum_isEndChord e₀ (up e₀)) i G
  -- the three conditions, one after the other
  have nest : ∀ {α₁ α₂ α₃ : Type} [Fintype α₁] [Fintype α₂] [Fintype α₃] (a : α₁ → Prop)
      (b : α₂ → Prop) (d : α₃ → Prop) [DecidablePred a] [DecidablePred b] [DecidablePred d]
      (H : α₁ → α₂ → α₃ → M),
      (∑ x, ∑ y, ∑ w, if a x ∧ b y ∧ d w then H x y w else 0) =
        ∑ x, if a x then ∑ y, if b y then ∑ w, if d w then H x y w else 0 else 0 else 0 := by
    intro α₁ α₂ α₃ _ _ _ a b d _ _ _ H
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h1 : a x
    · rw [if_pos h1]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases h2 : b y
      · rw [if_pos h2]
        refine Finset.sum_congr rfl fun w _ => ?_
        simp only [h1, h2, true_and]
      · rw [if_neg h2]
        refine Finset.sum_eq_zero fun w _ => ?_
        rw [if_neg fun h => h2 h.2.1]
    · rw [if_neg h1]
      refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun w _ => ?_
      rw [if_neg fun h => h1 h.1]
  rw [nest, nest]
  refine Eq.trans ?_ ((hU fun u => ∑ Z : Fin m₁ → Fin 3 × Fin 3,
    if ∀ q ∈ List.ofFn Z, q.1 < q.2 then ∑ V : Fin j → Fin c × Fin c,
      if ∀ q ∈ List.ofFn V, q.1 < q.2 then F u (List.ofFn Z) (List.ofFn V) else 0 else 0).trans
    (Finset.sum_congr rfl fun U _ => by split_ifs <;> rfl))
  refine Finset.sum_congr rfl fun U _ => ?_
  by_cases h1 : ∀ q ∈ List.ofFn U, q.1 < q.2 ∧ IsEndChord e₀ (up e₀) q
  · rw [if_pos h1, if_pos h1]
    refine Eq.trans ?_ ((hZ fun z => ∑ V : Fin j → Fin c × Fin c,
      if ∀ q ∈ List.ofFn V, q.1 < q.2 then
        F ((List.ofFn U).map (Prod.map (zigCollapse e₀) (zigCollapse e₀))) z (List.ofFn V)
      else 0).trans (Finset.sum_congr rfl fun Z _ => by split_ifs <;> rfl))
    refine Finset.sum_congr rfl fun Z _ => ?_
    by_cases h2 : ∀ q ∈ List.ofFn Z, q.1 < q.2 ∧ InZig e₀ q.1 ∧ InZig e₀ q.2
    · rw [if_pos h2, if_pos h2]
      refine Eq.trans ?_ ((hV fun v =>
        F ((List.ofFn U).map (Prod.map (zigCollapse e₀) (zigCollapse e₀)))
          ((List.ofFn Z).map (Prod.map (zigPlace e₀) (zigPlace e₀))) v).trans
        (Finset.sum_congr rfl fun V _ => by split_ifs <;> rfl))
      exact Finset.sum_congr rfl fun V _ => by split_ifs <;> rfl
    · rw [if_neg h2, if_neg h2]
  · rw [if_neg h1, if_neg h1]

/-- A sum over the ways to cut a word into three parts, as a sum over the ways to cut off a
beginning and then to cut the rest. -/
theorem sum_slabIndex {X M : Type*} [AddCommMonoid M] (m : ℕ) (L : List X)
    (f : List X → List X → List X → M) :
    ∑ ik ∈ slabIndex m, f (L.take ik.1) ((L.drop ik.1).take (ik.2 - ik.1)) (L.drop ik.2) =
      ∑ k ∈ range (m + 1), ∑ k' ∈ range (m - k + 1),
        f (L.take k) ((L.drop k).take k') ((L.drop k).drop k') := by
  unfold slabIndex
  rw [Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun y => y - k) (fun k' => k + k') ?_ ?_ ?_ ?_ ?_
  · intro y hy
    rw [Finset.mem_filter, Finset.mem_range] at hy
    rw [Finset.mem_range]
    omega
  · intro k' hk'
    rw [Finset.mem_range] at hk'
    rw [Finset.mem_filter, Finset.mem_range]
    omega
  · intro y hy
    rw [Finset.mem_filter, Finset.mem_range] at hy
    show k + (y - k) = y
    omega
  · intro k' _
    show k + k' - k = k'
    omega
  · intro y hy
    rw [Finset.mem_filter, Finset.mem_range] at hy
    have h1 : y = k + (y - k) := by omega
    show f (L.take k) ((L.drop k).take (y - k)) (L.drop y) = _
    conv_lhs => rw [h1, ← List.drop_drop]
    rw [Nat.add_sub_cancel_left]

open Classical in
/-- **Regrouping the words with a zigzag.**  The sum over the words of increasing chords on the
curve with a zigzag and over the ways to cut a word into a part above the zigzag, a part of
chords of the zigzag and a part below it, of the signed class of the word with coefficients that
depend on the three parts, is the Cauchy product of the sum over the words on the closed zigzag
and of the sum over the words on the curve without the zigzag, cut into two parts. -/
theorem sum_zigzag_regroup (up : Fin c → Bool) (e₀ : Fin c) (m : ℕ)
    (α β : List (Fin c × Fin c) → R) (γ : List (Fin 3 × Fin 3) → R) :
    (∑ W : Fin m → Fin (c + 2) × Fin (c + 2),
      if ∀ j, (W j).1 < (W j).2 then
        (∑ ik ∈ slabIndex m,
          if IsAboveWord up e₀ ((List.ofFn W).take ik.1) ∧
              IsZigWord e₀ (((List.ofFn W).drop ik.1).take (ik.2 - ik.1)) ∧
              IsBelowWord up e₀ ((List.ofFn W).drop ik.2) then
            α (((List.ofFn W).take ik.1).map (Prod.map (zigCollapse e₀) (zigCollapse e₀))) *
              γ ((((List.ofFn W).drop ik.1).take (ik.2 - ik.1)).map
                (Prod.map (zigPlace e₀) (zigPlace e₀))) *
              β (((List.ofFn W).drop ik.2).map (Prod.map (zigCollapse e₀) (zigCollapse e₀)))
          else 0) •
          (((wordSign (zigUp up e₀) W : ℤ) : R) •
            ReducedSpace.of R (wordDiagram (zigUp up e₀) W))
      else 0) =
    ∑ x ∈ antidiagonal m,
      (∑ z : Fin x.1 → Fin 3 × Fin 3,
        if ∀ j, (z j).1 < (z j).2 then
          (((wordSign ![up e₀, !up e₀, up e₀] z : ℤ) : R) * γ (List.ofFn z)) •
            ReducedSpace.of R (wordDiagram ![up e₀, !up e₀, up e₀] z)
        else 0) *
      (∑ w : Fin x.2 → Fin c × Fin c,
        if ∀ j, (w j).1 < (w j).2 then
          (((wordSign up w : ℤ) : R) *
            ∑ k ∈ range (x.2 + 1), α ((List.ofFn w).take k) * β ((List.ofFn w).drop k)) •
            ReducedSpace.of R (wordDiagram up w)
        else 0) := by
  -- the term of a triple of words on the curve without the zigzag and on the closed zigzag
  obtain ⟨T', hT'⟩ : ∃ T' : List (Fin c × Fin c) → List (Fin 3 × Fin 3) →
      List (Fin c × Fin c) → ReducedSpace R 1, ∀ u z v, T' u z v =
        (α u * γ z * β v) •
          (wordClass R ![up e₀, !up e₀, up e₀] z * wordClass R up (u ++ v)) :=
    ⟨_, fun _ _ _ => rfl⟩
  -- the term of a triple of words on the curve with the zigzag
  obtain ⟨T, hT⟩ : ∃ T : List (Fin (c + 2) × Fin (c + 2)) → List (Fin (c + 2) × Fin (c + 2)) →
      List (Fin (c + 2) × Fin (c + 2)) → ReducedSpace R 1, ∀ u z v, T u z v =
        if (∀ q ∈ u, q.1 < q.2 ∧ IsEndChord e₀ (up e₀) q) ∧
            (∀ q ∈ z, q.1 < q.2 ∧ InZig e₀ q.1 ∧ InZig e₀ q.2) ∧
            (∀ q ∈ v, q.1 < q.2 ∧ IsEndChord e₀ (!up e₀) q) then
          T' (u.map (Prod.map (zigCollapse e₀) (zigCollapse e₀)))
            (z.map (Prod.map (zigPlace e₀) (zigPlace e₀)))
            (v.map (Prod.map (zigCollapse e₀) (zigCollapse e₀)))
        else 0 :=
    ⟨_, fun _ _ _ => rfl⟩
  have hbelow : ∀ q : Fin (c + 2) × Fin (c + 2),
      (∀ k, (k = q.1 ∨ k = q.2) → InZig e₀ k → (k : ℕ) = if up e₀ then (e₀ : ℕ) else e₀ + 2) ↔
        IsEndChord e₀ (!up e₀) q := by
    intro q
    unfold IsEndChord
    cases up e₀ <;> exact Iff.rfl
  -- a word with the zigzag, cut into three parts
  have hpt : ∀ u z v : List (Fin (c + 2) × Fin (c + 2)), (∀ q ∈ u ++ z ++ v, q.1 < q.2) →
      (if IsAboveWord up e₀ u ∧ IsZigWord e₀ z ∧ IsBelowWord up e₀ v then
          α (u.map (Prod.map (zigCollapse e₀) (zigCollapse e₀))) *
            γ (z.map (Prod.map (zigPlace e₀) (zigPlace e₀))) *
            β (v.map (Prod.map (zigCollapse e₀) (zigCollapse e₀)))
        else 0) • wordClass R (zigUp up e₀) (u ++ z ++ v) = T u z v := by
    intro u z v hl
    have hlu : ∀ q ∈ u, q.1 < q.2 := fun q hq =>
      hl q (List.mem_append_left _ (List.mem_append_left _ hq))
    have hlz : ∀ q ∈ z, q.1 < q.2 := fun q hq =>
      hl q (List.mem_append_left _ (List.mem_append_right _ hq))
    have hlv : ∀ q ∈ v, q.1 < q.2 := fun q hq => hl q (List.mem_append_right _ hq)
    by_cases hC : IsAboveWord up e₀ u ∧ IsZigWord e₀ z ∧ IsBelowWord up e₀ v
    · have hu : ∀ q ∈ u, q.1 < q.2 ∧ IsEndChord e₀ (up e₀) q := fun q hq =>
        ⟨hlu q hq, hC.1 q hq⟩
      have hz : ∀ q ∈ z, q.1 < q.2 ∧ InZig e₀ q.1 ∧ InZig e₀ q.2 := fun q hq =>
        ⟨hlz q hq, hC.2.1 q hq⟩
      have hv : ∀ q ∈ v, q.1 < q.2 ∧ IsEndChord e₀ (!up e₀) q := fun q hq =>
        ⟨hlv q hq, (hbelow q).1 (hC.2.2 q hq)⟩
      rw [if_pos hC, hT, if_pos ⟨hu, hz, hv⟩, hT', wordClass_zigzag up e₀ u z v hu hz hv,
        List.map_append]
    · rw [if_neg hC, zero_smul, hT, if_neg]
      rintro ⟨hu, hz, hv⟩
      exact hC ⟨fun q hq => (hu q hq).2, fun q hq => (hz q hq).2,
        fun q hq => (hbelow q).2 (hv q hq).2⟩
  have hzero : ∀ u z v : List (Fin (c + 2) × Fin (c + 2)), ¬ (∀ q ∈ u ++ z ++ v, q.1 < q.2) →
      T u z v = 0 := by
    intro u z v hl
    rw [hT, if_neg]
    rintro ⟨hu, hz, hv⟩
    refine hl fun q hq => ?_
    rw [List.mem_append, List.mem_append] at hq
    rcases hq with (hq | hq) | hq
    · exact (hu q hq).1
    · exact (hz q hq).1
    · exact (hv q hq).1
  have hsplit : ∀ (L : List (Fin (c + 2) × Fin (c + 2))) (k k' : ℕ),
      L.take k ++ (L.drop k).take k' ++ (L.drop k).drop k' = L := by
    intro L k k'
    rw [List.append_assoc, List.take_append_drop, List.take_append_drop]
  -- the left side, word by word
  have hL : ∀ W : Fin m → Fin (c + 2) × Fin (c + 2),
      (if ∀ j, (W j).1 < (W j).2 then
        (∑ ik ∈ slabIndex m,
          if IsAboveWord up e₀ ((List.ofFn W).take ik.1) ∧
              IsZigWord e₀ (((List.ofFn W).drop ik.1).take (ik.2 - ik.1)) ∧
              IsBelowWord up e₀ ((List.ofFn W).drop ik.2) then
            α (((List.ofFn W).take ik.1).map (Prod.map (zigCollapse e₀) (zigCollapse e₀))) *
              γ ((((List.ofFn W).drop ik.1).take (ik.2 - ik.1)).map
                (Prod.map (zigPlace e₀) (zigPlace e₀))) *
              β (((List.ofFn W).drop ik.2).map (Prod.map (zigCollapse e₀) (zigCollapse e₀)))
          else 0) •
          (((wordSign (zigUp up e₀) W : ℤ) : R) •
            ReducedSpace.of R (wordDiagram (zigUp up e₀) W))
      else 0) =
      ∑ k ∈ range (m + 1), ∑ k' ∈ range (m - k + 1),
        T ((List.ofFn W).take k) (((List.ofFn W).drop k).take k')
          (((List.ofFn W).drop k).drop k') := by
    intro W
    by_cases hW : ∀ j, (W j).1 < (W j).2
    · have hW' : ∀ q ∈ List.ofFn W, q.1 < q.2 := List.forall_mem_ofFn_iff.2 hW
      rw [if_pos hW, sum_slabIndex m (List.ofFn W) (fun u z v =>
        if IsAboveWord up e₀ u ∧ IsZigWord e₀ z ∧ IsBelowWord up e₀ v then
          α (u.map (Prod.map (zigCollapse e₀) (zigCollapse e₀))) *
            γ (z.map (Prod.map (zigPlace e₀) (zigPlace e₀))) *
            β (v.map (Prod.map (zigCollapse e₀) (zigCollapse e₀)))
        else 0), Finset.sum_smul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun k' _ => ?_
      have h3 := hpt ((List.ofFn W).take k) (((List.ofFn W).drop k).take k')
        (((List.ofFn W).drop k).drop k') (by rw [hsplit]; exact hW')
      rw [hsplit, wordClass_ofFn] at h3
      exact h3
    · rw [if_neg hW]
      refine (Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun k' _ => ?_).symm
      refine hzero _ _ _ ?_
      rw [hsplit]
      exact fun h => hW (List.forall_mem_ofFn_iff.1 h)
  rw [Finset.sum_congr rfl fun W _ => hL W, sum_ofFn_sum_take_take_drop m T]
  -- the triples of words on the curve without the zigzag and on the closed zigzag
  have hB : ∀ i j k : ℕ,
      (∑ U : Fin i → Fin (c + 2) × Fin (c + 2), ∑ Z : Fin j → Fin (c + 2) × Fin (c + 2),
        ∑ V : Fin k → Fin (c + 2) × Fin (c + 2),
          T (List.ofFn U) (List.ofFn Z) (List.ofFn V)) =
      ∑ U : Fin i → Fin c × Fin c, ∑ Z : Fin j → Fin 3 × Fin 3, ∑ V : Fin k → Fin c × Fin c,
        if (∀ q ∈ List.ofFn U, q.1 < q.2) ∧ (∀ q ∈ List.ofFn Z, q.1 < q.2) ∧
            (∀ q ∈ List.ofFn V, q.1 < q.2) then
          T' (List.ofFn U) (List.ofFn Z) (List.ofFn V)
        else 0 := by
    intro i j k
    refine Eq.trans (Finset.sum_congr rfl fun U _ => Finset.sum_congr rfl fun Z _ =>
      Finset.sum_congr rfl fun V _ => ?_) ((sum_zigzag_triples up e₀ i j k T').trans
        (Finset.sum_congr rfl fun U _ => Finset.sum_congr rfl fun Z _ =>
          Finset.sum_congr rfl fun V _ => by split_ifs <;> rfl))
    rw [hT]
  rw [Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hB x.1 y.1 y.2,
    sum_antidiagonal_antidiagonal_comm m (fun i j k => ∑ U : Fin i → Fin c × Fin c,
      ∑ Z : Fin j → Fin 3 × Fin 3, ∑ V : Fin k → Fin c × Fin c,
        if (∀ q ∈ List.ofFn U, q.1 < q.2) ∧ (∀ q ∈ List.ofFn Z, q.1 < q.2) ∧
            (∀ q ∈ List.ofFn V, q.1 < q.2) then
          T' (List.ofFn U) (List.ofFn Z) (List.ofFn V)
        else 0)]
  refine Finset.sum_congr rfl fun x _ => ?_
  -- the right side: the words of the curve without the zigzag, cut into two parts
  obtain ⟨g, hg⟩ : ∃ g : (Fin x.1 → Fin 3 × Fin 3) → List (Fin c × Fin c) →
      List (Fin c × Fin c) → ReducedSpace R 1, ∀ z u v, g z u v =
        if (∀ q ∈ u, q.1 < q.2) ∧ (∀ q ∈ List.ofFn z, q.1 < q.2) ∧ (∀ q ∈ v, q.1 < q.2) then
          T' u (List.ofFn z) v
        else 0 :=
    ⟨_, fun _ _ _ => rfl⟩
  have hC : ∀ (z : Fin x.1 → Fin 3 × Fin 3) (w : Fin x.2 → Fin c × Fin c),
      (if ∀ j, (z j).1 < (z j).2 then
          (((wordSign ![up e₀, !up e₀, up e₀] z : ℤ) : R) * γ (List.ofFn z)) •
            ReducedSpace.of R (wordDiagram ![up e₀, !up e₀, up e₀] z)
        else 0) *
        (if ∀ j, (w j).1 < (w j).2 then
          (((wordSign up w : ℤ) : R) *
            ∑ k ∈ range (x.2 + 1), α ((List.ofFn w).take k) * β ((List.ofFn w).drop k)) •
            ReducedSpace.of R (wordDiagram up w)
        else 0) =
      ∑ k ∈ range (x.2 + 1), g z ((List.ofFn w).take k) ((List.ofFn w).drop k) := by
    intro z w
    by_cases hz : ∀ j, (z j).1 < (z j).2
    · have hz' : ∀ q ∈ List.ofFn z, q.1 < q.2 := List.forall_mem_ofFn_iff.2 hz
      by_cases hw : ∀ j, (w j).1 < (w j).2
      · have hw' : ∀ q ∈ List.ofFn w, q.1 < q.2 := List.forall_mem_ofFn_iff.2 hw
        have h1 : ∀ k ∈ range (x.2 + 1), g z ((List.ofFn w).take k) ((List.ofFn w).drop k) =
            (α ((List.ofFn w).take k) * γ (List.ofFn z) * β ((List.ofFn w).drop k)) •
              ((((wordSign ![up e₀, !up e₀, up e₀] z : ℤ) : R) •
                ReducedSpace.of R (wordDiagram ![up e₀, !up e₀, up e₀] z)) *
              (((wordSign up w : ℤ) : R) • ReducedSpace.of R (wordDiagram up w))) := by
          intro k _
          rw [hg, if_pos ⟨fun q hq => hw' q (List.mem_of_mem_take hq), hz',
            fun q hq => hw' q (List.mem_of_mem_drop hq)⟩, hT', List.take_append_drop,
            wordClass_ofFn, wordClass_ofFn]
        rw [if_pos hz, if_pos hw, Finset.sum_congr rfl h1, ← Finset.sum_smul,
          smul_mul_smul_comm, smul_mul_smul_comm, smul_smul]
        congr 1
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => by ring
      · rw [if_neg hw, mul_zero]
        refine (Finset.sum_eq_zero fun k _ => ?_).symm
        rw [hg, if_neg]
        rintro ⟨h1, -, h2⟩
        have hw' : ∀ q ∈ List.ofFn w, q.1 < q.2 := by
          intro q hq
          rw [← List.take_append_drop k (List.ofFn w), List.mem_append] at hq
          exact hq.elim (h1 q) (h2 q)
        exact hw (List.forall_mem_ofFn_iff.1 hw')
    · rw [if_neg hz, zero_mul]
      refine (Finset.sum_eq_zero fun k _ => ?_).symm
      rw [hg, if_neg]
      rintro ⟨-, h1, -⟩
      exact hz (List.forall_mem_ofFn_iff.1 h1)
  rw [Finset.sum_mul_sum, Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ => hC z w,
    Finset.sum_congr rfl fun z _ => sum_ofFn_sum_take_drop x.2 (g z), Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun U _ => Finset.sum_congr rfl fun Z _ =>
    Finset.sum_congr rfl fun V _ => ?_
  rw [hg]

end Invariance

end Kontsevich
