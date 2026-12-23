/-
The arcs of the pretzel code with three bands.
-/
import Canon.Diagram.Montesinos
import Canon.Lemmas.Diagram.DetachThread
import Canon.Lemmas.Diagram.TangleSumTwist

/-!
# The code of a pretzel diagram with three bands

The darts of the code are read through the number of their crossing and their position at it.  A
vertical band has its crossings numbered from the bottom; in the row the bands follow one another
from left to right.

## Main results

* `Diagram.PretzelRow.pretzel_three_code`: the arcs and the overcrossings of `pretzel [a, b, c]`.
-/

namespace Diagram.PretzelRow

open Sum (inl inr)

/-- A place of a four-ended code: a dart, by the number of its crossing, or an end. -/
abbrev RowPlace : Type := (ℕ × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2)

/-- The place of a point of a four-ended code. -/
def rowPlace {n : ℕ} : (Fin n × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2) → RowPlace :=
  Sum.map (fun d => (d.1.val, d.2)) id

/-- The arcs of a vertical band of `n` crossings. -/
def bandEdge (n : ℕ) : RowPlace → RowPlace
  | inl (c, i) =>
    if i = 0 then (if c + 1 < n then inl (c + 1, 1) else inr endNW)
    else if i = 1 then (if c = 0 then inr endSW else inl (c - 1, 0))
    else if i = 2 then (if c = 0 then inr endSE else inl (c - 1, 3))
    else (if c + 1 < n then inl (c + 1, 2) else inr endNE)
  | inr e =>
    if e = endSW then (if n = 0 then inr endNW else inl (0, 1))
    else if e = endSE then (if n = 0 then inr endNE else inl (0, 2))
    else if e = endNW then (if n = 0 then inr endSW else inl (n - 1, 0))
    else (if n = 0 then inr endSE else inl (n - 1, 3))

/-- The move of the crossings of the right summand. -/
def shiftPlace (m : ℕ) : RowPlace → RowPlace := Sum.map (fun d => (m + d.1, d.2)) id

/-- A place of the left summand in the sum. -/
def leftPlace (m : ℕ) (g : RowPlace → RowPlace) : RowPlace → RowPlace
  | inl d => inl d
  | inr e =>
    if e = endNE then shiftPlace m (g (inr endNW))
    else if e = endSE then shiftPlace m (g (inr endSW)) else inr e

/-- A place of the right summand in the sum. -/
def rightPlace (m : ℕ) (f : RowPlace → RowPlace) : RowPlace → RowPlace
  | inl d => shiftPlace m (inl d)
  | inr e =>
    if e = endNW then f (inr endNE) else if e = endSW then f (inr endSE) else inr e

/-- The arcs of the sum of two codes with the arcs `f` and `g`, the first with `m` crossings. -/
def sumEdge (m : ℕ) (f g : RowPlace → RowPlace) : RowPlace → RowPlace
  | inl (c, i) =>
    if c < m then leftPlace m g (f (inl (c, i))) else rightPlace m f (g (inl (c - m, i)))
  | inr e =>
    if e = endSW ∨ e = endNW then leftPlace m g (f (inr e)) else rightPlace m f (g (inr e))

/-- The arcs of the numerator closure of a code with the arcs `f`. -/
def closeEdge (f : RowPlace → RowPlace) (d : ℕ × ZMod 4) : RowPlace :=
  match f (inl d) with
  | inl d' => inl d'
  | inr e =>
    f (inr (if e = endNW then endNE else if e = endNE then endNW
      else if e = endSW then endSE else endSW))

/-- The four positions of a dart at its crossing. -/
theorem rowDart_cases : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide

/-- What is known of a part of the row: its crossings, its arcs, its overcrossings, and that its
four ends lead to crossings. -/
structure IsRowPart (T : TangleB.PD 2 2) (n : ℕ) (f : RowPlace → RowPlace) (ov : ℕ → Bool) :
    Prop where
  count : T.numCrossings = n
  loops : T.loops = 0
  edge : ∀ x, rowPlace (T.edge x) = f (rowPlace x)
  overs : ∀ c, T.oddOver c = ov c.val
  ends : ∀ e, ∃ d, f (inr e) = inl d

/-- The arcs of a vertical band, empty or not. -/
theorem iterate_vTwist_edge (pos : Bool) : ∀ n : ℕ,
    ((vTwist pos)^[n] inftyTangle).numCrossings = n ∧
      ((vTwist pos)^[n] inftyTangle).loops = 0 ∧
      (∀ c, ((vTwist pos)^[n] inftyTangle).oddOver c = pos) ∧
      ∀ x, rowPlace (((vTwist pos)^[n] inftyTangle).edge x) = bandEdge n (rowPlace x) := by
  intro n
  induction n with
  | zero =>
    refine ⟨rfl, rfl, fun c => c.elim0, ?_⟩
    rintro (⟨c, -⟩ | e)
    · exact c.elim0
    · rcases e with k | k <;> fin_cases k <;> rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    generalize (vTwist pos)^[n] inftyTangle = T at ih ⊢
    obtain ⟨hn, hl, ho, he⟩ := ih
    subst hn
    refine ⟨rfl, hl, fun c => ?_, ?_⟩
    · show (if h : c.val < T.numCrossings then T.oddOver ⟨c.val, h⟩ else pos) = pos
      split_ifs with h
      · exact ho _
      · rfl
    have e0 : (1 : ZMod 4) - 0 = 1 := by decide
    have e3 : (1 : ZMod 4) - 3 = 2 := by decide
    obtain ⟨K, hK, hKs, hKe, hK1, hK2, hD1, hD2⟩ :=
      exists_thread_detach_detach_extendEdge (κ := fun i : ZMod 4 => 1 - i) (i₁ := 0) (i₂ := 3)
        (b₁ := endNW) (b₂ := endNE) T.edge_edge T.edge_ne (by decide) (by decide) (by decide)
        (by decide) (by decide)
    -- the old places in the new code
    set km : RowPlace → RowPlace := Sum.elim inl fun e =>
      if e = endNW then inl (T.numCrossings, 1)
      else if e = endNE then inl (T.numCrossings, 2) else inr e with hkm
    have hKv : ∀ z : (Fin T.numCrossings × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2), rowPlace (K z) = km (rowPlace z) := by
      rintro (⟨c, i⟩ | e)
      · rw [hKs]
        simp [km, rowPlace]
      · by_cases h1 : e = endNW
        · subst h1
          rw [hK1]
          simp [km, rowPlace, e0]
        by_cases h2 : e = endNE
        · subst h2
          rw [hK2]
          simp [km, rowPlace, e3]
        rw [hKe e h1 h2]
        simp [km, rowPlace, h1, h2]
    have hcomm : ∀ z : (Fin T.numCrossings × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2), km (bandEdge T.numCrossings (rowPlace z)) =
        bandEdge (T.numCrossings + 1) (km (rowPlace z)) := by
      rintro (⟨c, i⟩ | e)
      · have hc := c.isLt
        by_cases h : c.val + 1 < T.numCrossings <;> by_cases h0 : c.val = 0 <;>
          obtain rfl | rfl | rfl | rfl := rowDart_cases i <;> simp +decide [rowPlace, km, bandEdge, h, hc, h0] <;>
            first | omega | (split_ifs <;> simp_all +decide <;> omega)
      · by_cases h0 : T.numCrossings = 0 <;> rcases e with e | e <;> fin_cases e <;>
          simp +decide [rowPlace, km, bandEdge, h0]
    have hKx : ∀ z, rowPlace ((vTwist pos T).edge (K z)) =
        bandEdge (T.numCrossings + 1) (rowPlace (K z)) := fun z => by
      exact (congrArg rowPlace (hK z)).trans (((hKv _).trans (congrArg km (he z))).trans
        ((hcomm z).trans (congrArg (bandEdge _) (hKv z).symm)))
    rintro (⟨c, i⟩ | e)
    · rcases Fin.eq_castSucc_or_eq_last c with ⟨c', rfl⟩ | rfl
      · have := hKx (inl (c', i))
        rw [hKs] at this
        exact this
      obtain rfl | rfl | rfl | rfl := rowDart_cases i
      · show rowPlace ((vTwist pos T).edge (inl (Fin.last _, 0))) = _
        rw [show (vTwist pos T).edge (inl (Fin.last _, 0)) = inr endNW from hD1]
        simp +decide [rowPlace, bandEdge]
      · have := hKx (inr endNW)
        rw [hK1, e0] at this
        exact this
      · have := hKx (inr endNE)
        rw [hK2, e3] at this
        exact this
      · show rowPlace ((vTwist pos T).edge (inl (Fin.last _, 3))) = _
        rw [show (vTwist pos T).edge (inl (Fin.last _, 3)) = inr endNE from hD2]
        simp +decide [rowPlace, bandEdge]
    · by_cases h1 : e = endNW
      · subst h1
        have e' : (vTwist pos T).edge (inr endNW) = inl (Fin.last _, 0) :=
          (congrArg (vTwist pos T).edge hD1).symm.trans ((vTwist pos T).edge_edge _)
        rw [e']
        simp +decide [rowPlace, bandEdge]
        rfl
      by_cases h2 : e = endNE
      · subst h2
        have e' : (vTwist pos T).edge (inr endNE) = inl (Fin.last _, 3) :=
          (congrArg (vTwist pos T).edge hD2).symm.trans ((vTwist pos T).edge_edge _)
        rw [e']
        simp +decide [rowPlace, bandEdge]
        rfl
      have := hKx (inr e)
      rw [hKe e h1 h2] at this
      exact this

/-- A vertical band that is not empty is a part of a row. -/
theorem isRowPart_band {a : ℤ} (ha : a ≠ 0) :
    IsRowPart (rationalTangle [0, a]) a.natAbs (bandEdge a.natAbs) fun _ => decide (0 < a) := by
  obtain ⟨h1, h2, h3, h4⟩ := iterate_vTwist_edge (decide (0 < a)) a.natAbs
  refine ⟨h1, h2, h4, h3, fun e => ?_⟩
  have hn : a.natAbs ≠ 0 := Int.natAbs_ne_zero.2 ha
  rcases e with e | e <;> fin_cases e <;> simp +decide [bandEdge, hn]

/-- A sum of two parts is a part. -/
theorem IsRowPart.tangleSum {S T : TangleB.PD 2 2} {m n : ℕ} {f g : RowPlace → RowPlace}
    {ov ov' : ℕ → Bool} (hS : IsRowPart S m f ov) (hT : IsRowPart T n g ov') :
    IsRowPart (Diagram.tangleSum S T) (m + n) (sumEdge m f g)
      fun c => if c < m then ov c else ov' (c - m) := by
  obtain ⟨rfl, hSl, hSe, hSo, hSn⟩ := hS
  obtain ⟨rfl, hTl, hTe, hTo, hTn⟩ := hT
  have hS' : ∀ e, ∃ d, S.edge (inr e) = inl d := fun e => by
    obtain ⟨d, hd⟩ := hSn e
    have h := hSe (inr e)
    rcases hz : S.edge (inr e) with d' | e'
    · exact ⟨d', rfl⟩
    · rw [hz] at h
      exact absurd (h.trans hd) (by simp [rowPlace])
  have hT' : ∀ e, ∃ d, T.edge (inr e) = inl d := fun e => by
    obtain ⟨d, hd⟩ := hTn e
    have h := hTe (inr e)
    rcases hz : T.edge (inr e) with d' | e'
    · exact ⟨d', rfl⟩
    · rw [hz] at h
      exact absurd (h.trans hd) (by simp [rowPlace])
  obtain ⟨a, ha⟩ := hS' endNE
  obtain ⟨a', ha'⟩ := hS' endSE
  obtain ⟨b, hb⟩ := hT' endNW
  obtain ⟨b', hb'⟩ := hT' endSW
  -- the arcs before the pairs are cut out
  set e := Sum.map S.edge T.edge with hedef
  have h2 : ∀ x, e (e x) = x := by rintro (x | x) <;> simp [e, S.edge_edge, T.edge_edge]
  have h : ∀ x, e x ≠ x := by rintro (x | x) <;> simp [e, S.edge_ne, T.edge_ne]
  set e₁ := detach e (inl (inr endNE)) (inr (inr endNW))
  set σ := detach e₁ (inl (inr endSE)) (inr (inr endSW))
  have h21 : ∀ x, e₁ (e₁ x) = x := detach_detach h2 _ _
  have h1 : ∀ x, e₁ x ≠ x := detach_ne h _ _
  have hσ : ∀ x, σ (σ x) = x := detach_detach h21 _ _
  have hσ1 : σ (inl (inl a)) = inr (inl b) := by
    refine detach_of_pair h21 ?_ (by simp) (by simp) (by simp) (by simp)
    have := detach_partner h2 h (a := (inl (inr endNE) : _ ⊕ _)) (b := inr (inr endNW)) (by simp)
    simpa [e, ha, hb] using this
  have hσ2 : σ (inl (inl a')) = inr (inl b') := by
    have ea : e₁ (inl (inr endSE)) = inl (inl a') :=
      detach_of_pair h2 (by simp [e, ha']) (by simp) (by simp) (by simp) (by simp)
    have eb : e₁ (inr (inr endSW)) = inr (inl b') :=
      detach_of_pair h2 (by simp [e, hb']) (by simp) (by simp) (by simp) (by simp)
    have := detach_partner h21 h1
      (a := (inl (inr endSE) : _ ⊕ _)) (b := inr (inr endSW)) (by simp)
    rwa [ea, eb] at this
  have hplain : ∀ x, (x ≠ inl (inr endNE) ∧ x ≠ inr (inr endNW) ∧ x ≠ inl (inr endSE) ∧
      x ≠ inr (inr endSW)) → (e x ≠ inl (inr endNE) ∧ e x ≠ inr (inr endNW) ∧
      e x ≠ inl (inr endSE) ∧ e x ≠ inr (inr endSW)) → σ x = e x := fun x hx hx' =>
    detach_of_pair h21 (detach_of_pair h2 rfl hx.1 hx'.1 hx.2.1 hx'.2.1) hx.2.2.1 hx'.2.2.1
      hx.2.2.2 hx'.2.2.2
  -- read at the places of the sum
  let v : ((Fin S.numCrossings × ZMod 4) ⊕ Fin 2 ⊕ Fin 2) ⊕
      ((Fin T.numCrossings × ZMod 4) ⊕ Fin 2 ⊕ Fin 2) → RowPlace :=
    Sum.elim rowPlace fun y => shiftPlace S.numCrossings (rowPlace y)
  have f1 : f (inr endNE) = inl (a.1.val, a.2) := by
    have h := hSe (inr endNE)
    rw [ha] at h
    exact h.symm
  have f2 : f (inr endSE) = inl (a'.1.val, a'.2) := by
    have h := hSe (inr endSE)
    rw [ha'] at h
    exact h.symm
  have g1 : g (inr endNW) = inl (b.1.val, b.2) := by
    have h := hTe (inr endNW)
    rw [hb] at h
    exact h.symm
  have g2 : g (inr endSW) = inl (b'.1.val, b'.2) := by
    have h := hTe (inr endSW)
    rw [hb'] at h
    exact h.symm
  have hvS : ∀ z, z ≠ inr endNE → z ≠ inr endSE →
      v (σ (inl z)) = leftPlace S.numCrossings g (f (rowPlace z)) := by
    intro z z1 z2
    rw [← hSe]
    by_cases c1 : S.edge z = inr endNE
    · have hz : z = inl a := by rw [← ha, ← c1, S.edge_edge]
      subst hz
      rw [c1, hσ1]
      simp [v, leftPlace, rowPlace, g1, shiftPlace]
    by_cases c2 : S.edge z = inr endSE
    · have hz : z = inl a' := by rw [← ha', ← c2, S.edge_edge]
      subst hz
      rw [c2, hσ2]
      simp [v, leftPlace, rowPlace, g2, shiftPlace]
    rw [hplain (inl z) (by simp [z1, z2]) (by simp [e, c1, c2])]
    rcases hz : S.edge z with d | e'
    · simp [v, e, hz, leftPlace, rowPlace]
    · rw [hz] at c1 c2
      simp only [Sum.inr.injEq] at c1 c2
      simp [v, e, hz, leftPlace, rowPlace, c1, c2]
  have hvT : ∀ z, z ≠ inr endNW → z ≠ inr endSW →
      v (σ (inr z)) = rightPlace S.numCrossings f (g (rowPlace z)) := by
    intro z z1 z2
    rw [← hTe]
    by_cases c1 : T.edge z = inr endNW
    · have hz : z = inl b := by rw [← hb, ← c1, T.edge_edge]
      subst hz
      rw [c1, ← hσ1, hσ]
      simp [v, rightPlace, rowPlace, f1]
    by_cases c2 : T.edge z = inr endSW
    · have hz : z = inl b' := by rw [← hb', ← c2, T.edge_edge]
      subst hz
      rw [c2, ← hσ2, hσ]
      simp [v, rightPlace, rowPlace, f2]
    rw [hplain (inr z) (by simp [z1, z2]) (by simp [e, c1, c2])]
    rcases hz : T.edge z with d | e'
    · simp [v, e, hz, rightPlace, rowPlace, shiftPlace]
    · rw [hz] at c1 c2
      simp only [Sum.inr.injEq] at c1 c2
      simp [v, e, hz, rightPlace, rowPlace, shiftPlace, c1, c2]
  have hv : ∀ x, v (sumIncl S.numCrossings T.numCrossings x) = rowPlace x := by
    rintro (⟨c, i⟩ | k | k)
    · by_cases hc : c.val < S.numCrossings
      · simp [v, sumIncl, hc, rowPlace]
      · simp [v, sumIncl, hc, rowPlace, shiftPlace]
        omega
    · fin_cases k <;> rfl
    · fin_cases k <;> rfl
  refine ⟨rfl, ?_, ?_, fun c => ?_, ?_⟩
  · show S.loops + T.loops + _ = 0
    rw [hSl, hTl, if_neg fun hh => absurd (ha.symm.trans hh.1) (by simp)]
  · intro x
    obtain ⟨x', hx'⟩ := exists_detach_detach_sumIncl S T x
    have heq : (Diagram.tangleSum S T).edge x = x' := pull_eq (sumProj_sumIncl _ _) hx'
    rw [heq]
    refine Eq.trans (hv x').symm ?_
    rw [← hx']
    show v (σ (sumIncl _ _ x)) = _
    rcases x with ⟨c, i⟩ | k | k
    · by_cases hc : c.val < S.numCrossings
      · simp only [sumIncl, hc, dite_true]
        rw [hvS _ (by simp) (by simp)]
        simp [sumEdge, rowPlace, hc]
      · simp only [sumIncl, hc, dite_false]
        rw [hvT _ (by simp) (by simp)]
        simp [sumEdge, rowPlace, hc]
    · fin_cases k <;> simp only [sumIncl] <;> simp <;>
        first | (rw [hvS _ (by simp) (by simp)]; rfl) | (rw [hvT _ (by simp) (by simp)]; rfl)
    · fin_cases k <;> simp only [sumIncl] <;> simp <;>
        first | (rw [hvS _ (by simp) (by simp)]; rfl) | (rw [hvT _ (by simp) (by simp)]; rfl)
  · show (if h : c.val < S.numCrossings then S.oddOver ⟨c.val, h⟩ else T.oddOver _) = _
    split_ifs with hc <;> simp [hSo, hTo]
  · intro e'
    obtain ⟨p, hp⟩ := hSn e'
    obtain ⟨q, hq⟩ := hTn e'
    rcases e' with k | k <;> fin_cases k <;> simp at hp hq <;>
      simp [sumEdge, leftPlace, rightPlace, shiftPlace, hp, hq]

/-- **The code of a pretzel diagram with three bands.** -/
theorem pretzel_three_code {a b c : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    (pretzel [a, b, c]).numCrossings = a.natAbs + b.natAbs + c.natAbs ∧
      (pretzel [a, b, c]).loops = 0 ∧
      (∀ d : (pretzel [a, b, c]).Dart,
        (inl (((pretzel [a, b, c]).edge d).1.val, ((pretzel [a, b, c]).edge d).2) : RowPlace) =
          closeEdge (sumEdge a.natAbs (bandEdge a.natAbs)
            (sumEdge b.natAbs (bandEdge b.natAbs) (bandEdge c.natAbs))) (d.1.val, d.2)) ∧
      ∀ x, (pretzel [a, b, c]).oddOver x = if x.val < a.natAbs then decide (0 < a)
        else if x.val < a.natAbs + b.natAbs then decide (0 < b) else decide (0 < c) := by
  have h := (isRowPart_band ha).tangleSum ((isRowPart_band hb).tangleSum (isRowPart_band hc))
  set T := Diagram.tangleSum (rationalTangle [0, a])
    (Diagram.tangleSum (rationalTangle [0, b]) (rationalTangle [0, c]))
  have hP : pretzel [a, b, c] = numerator T := by
    simp [pretzel, closedRow, tangleSum_rightUnit, T]
  rw [hP]
  obtain ⟨hn, hl, he, ho, hne⟩ := h
  set f := sumEdge a.natAbs (bandEdge a.natAbs)
    (sumEdge b.natAbs (bandEdge b.natAbs) (bandEdge c.natAbs))
  have hend : ∀ e, ∃ d, T.edge (inr e) = inl d := fun e => by
    obtain ⟨d, hd⟩ := hne e
    have h' := he (inr e)
    rcases hz : T.edge (inr e) with d' | e'
    · exact ⟨d', rfl⟩
    · rw [hz] at h'
      exact absurd (h'.trans hd) (by simp [rowPlace])
  obtain ⟨p, hp⟩ := hend endNW
  obtain ⟨p', hp'⟩ := hend endNE
  obtain ⟨q, hq⟩ := hend endSW
  obtain ⟨q', hq'⟩ := hend endSE
  refine ⟨by rw [show (numerator T).numCrossings = T.numCrossings from rfl, hn]; ring, ?_, ?_,
    fun x => ?_⟩
  · show T.loops + _ + _ = 0
    rw [hl, if_neg (by simp [hp]), if_neg]
    rw [detach_of_pair T.edge_edge hq (by simp) (by simp) (by simp) (by simp)]
    simp
  · suffices h : ∀ d : Fin T.numCrossings × ZMod 4,
        rowPlace (inl ((numerator T).edge d) : (Fin T.numCrossings × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2)) =
          closeEdge f (d.1.val, d.2) from h
    intro d
    set e₁ := detach T.edge (inr endNW) (inr endNE)
    set σ := detach e₁ (inr endSW) (inr endSE)
    have h21 : ∀ x, e₁ (e₁ x) = x := detach_detach T.edge_edge _ _
    have h1 : ∀ x, e₁ x ≠ x := detach_ne T.edge_ne _ _
    have hσ : ∀ x, σ (σ x) = x := detach_detach h21 _ _
    have hσ1 : σ (inl p) = inl p' := by
      refine detach_of_pair h21 ?_ (by simp) (by simp) (by simp) (by simp)
      have := detach_partner T.edge_edge T.edge_ne (a := inr endNW) (b := inr endNE) (by simp)
      rwa [hp, hp'] at this
    have hσ2 : σ (inl q) = inl q' := by
      have eq1 : e₁ (inr endSW) = inl q :=
        detach_of_pair T.edge_edge hq (by simp) (by simp) (by simp) (by simp)
      have eq2 : e₁ (inr endSE) = inl q' :=
        detach_of_pair T.edge_edge hq' (by simp) (by simp) (by simp) (by simp)
      have := detach_partner h21 h1 (a := inr endSW) (b := inr endSE) (by simp)
      rwa [eq1, eq2] at this
    obtain ⟨d', hd'⟩ : ∃ d', σ (inl d) = inl d' := exists_detach_detach_inl T (by decide) d
    have heq : (numerator T).edge d = d' := pull_eq (ι := Sum.inl) (fun _ => rfl) hd'
    rw [heq]
    show rowPlace (inl d') = closeEdge f (d.1.val, d.2)
    rw [← hd', closeEdge, show f (inl (d.1.val, d.2)) = _ from (he (inl d)).symm]
    rcases hz : T.edge (inl d) with z | e
    · rw [show σ (inl d) = inl z from detach_of_pair h21
        (detach_of_pair T.edge_edge hz (by simp) (by simp) (by simp) (by simp))
        (by simp) (by simp) (by simp) (by simp)]
      rfl
    · have hd : inl d = T.edge (inr e) := by rw [← hz, T.edge_edge]
      refine Eq.trans (congrArg rowPlace ?_) (he (inr _))
      rcases e with k | k <;> obtain rfl | rfl := (show k = 0 ∨ k = 1 by omega)
      · show σ (inl d) = T.edge (inr endSE)
        rw [hd, show T.edge (inr (inl _)) = _ from hq, hq', hσ2]
      · show σ (inl d) = T.edge (inr endSW)
        rw [hd, show T.edge (inr (inl _)) = _ from hq', hq, ← hσ2, hσ]
      · show σ (inl d) = T.edge (inr endNE)
        rw [hd, show T.edge (inr (inr _)) = _ from hp, hp', hσ1]
      · show σ (inl d) = T.edge (inr endNW)
        rw [hd, show T.edge (inr (inr _)) = _ from hp', hp, ← hσ1, hσ]
  · show PD.overOfOdd T.oddOver (x, 1) = _
    simp [PD.overOfOdd]
    refine (ho x).trans ?_
    split_ifs <;> first | rfl | omega

end Diagram.PretzelRow
