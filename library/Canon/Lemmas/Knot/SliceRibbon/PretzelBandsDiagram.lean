/-
The arcs of a pretzel diagram with three bands.
-/
import Canon.Diagram.Montesinos
import Canon.Lemmas.Diagram.Detach
import Mathlib.Data.Fin.VecNotation

/-!
# The arcs of a pretzel diagram with three bands

The pretzel diagram `P(x, y, z)` with `x`, `y`, `z` different from `0` consists of three vertical
bands.  The crossings of a band are numbered from the bottom to the top, the bands from the left
to the right; a crossing has its darts `0`, `1`, `2`, `3` at its top left, bottom left, bottom
right and top right corners.

* `Diagram.IsThreeBands D n o`: the diagram `D` consists of three such bands with `n i` crossings,
  in which `o i` tells whether the strand through the darts `1` and `3` is the upper one.
* `Diagram.isThreeBands_pretzel`: the pretzel diagram is one.
-/

namespace Diagram

/-- The number of the first crossing of each of three bands. -/
def bandStart (n : Fin 3 → ℕ) : Fin 3 → ℕ :=
  ![0, n 0, n 0 + n 1]

/-- A diagram made of three vertical bands of crossings, neighbouring bands joined at the top and
at the bottom, the last one to the first. -/
structure IsThreeBands (D : PD) (n : Fin 3 → ℕ) (o : Fin 3 → Bool) : Prop where
  /-- The crossings are those of the three bands. -/
  numCrossings : D.numCrossings = n 0 + n 1 + n 2
  /-- There is no component without crossings. -/
  loops : D.loops = 0
  /-- The upper strand at the crossings of a band. -/
  oddOver : ∀ (i : Fin 3) (c : D.Crossing), bandStart n i ≤ c.val → c.val < bandStart n i + n i →
    D.oddOver c = o i
  /-- The arcs inside a band. -/
  inner : ∀ (i : Fin 3) (c c' : D.Crossing), bandStart n i ≤ c.val →
    c.val + 1 < bandStart n i + n i → c'.val = c.val + 1 →
    D.edge (c, 0) = (c', 1) ∧ D.edge (c, 3) = (c', 2)
  /-- The arcs between the tops of neighbouring bands. -/
  top : ∀ (i : Fin 3) (c c' : D.Crossing), c.val + 1 = bandStart n i + n i →
    c'.val + 1 = bandStart n (i + 1) + n (i + 1) → D.edge (c, 3) = (c', 0)
  /-- The arcs between the bottoms of neighbouring bands. -/
  bottom : ∀ (i : Fin 3) (c c' : D.Crossing), c.val = bandStart n i →
    c'.val = bandStart n (i + 1) → D.edge (c, 2) = (c', 1)

/-- A tangle diagram that is one vertical band of `n` crossings, numbered from the bottom. -/
structure IsBandTangle (T : TangleB.PD 2 2) (n : ℕ) (pos : Bool) : Prop where
  /-- The number of crossings. -/
  numCrossings : T.numCrossings = n
  /-- There is no component without crossings. -/
  loops : T.loops = 0
  /-- The upper strand at every crossing. -/
  oddOver : ∀ c, T.oddOver c = pos
  /-- The arcs between neighbouring crossings. -/
  inner : ∀ c c' : Fin T.numCrossings, c'.val = c.val + 1 →
    T.edge (Sum.inl (c, 0)) = Sum.inl (c', 1) ∧ T.edge (Sum.inl (c, 3)) = Sum.inl (c', 2)
  /-- The two upper ends. -/
  top : ∀ c : Fin T.numCrossings, c.val + 1 = n →
    T.edge (Sum.inl (c, 0)) = Sum.inr endNW ∧ T.edge (Sum.inl (c, 3)) = Sum.inr endNE
  /-- The two lower ends. -/
  bottom : ∀ c : Fin T.numCrossings, c.val = 0 →
    T.edge (Sum.inl (c, 1)) = Sum.inr endSW ∧ T.edge (Sum.inl (c, 2)) = Sum.inr endSE

/-- One more crossing on top of a band. -/
theorem IsBandTangle.vTwist {T : TangleB.PD 2 2} {n : ℕ} {pos : Bool}
    (h : IsBandTangle T n pos) (hn : 0 < n) : IsBandTangle (vTwist pos T) (n + 1) pos := by
  obtain ⟨hN, hl, ho, hi, ht, hb⟩ := h
  set E : (Fin (T.numCrossings + 1) × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2) →
      (Fin (T.numCrossings + 1) × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2) :=
    extendEdge T.edge (fun i => 1 - i) with hE
  set t : Fin (T.numCrossings + 1) := Fin.last _ with ht'
  have h2 : ∀ x, E (E x) = x := extendEdge_extendEdge T.edge_edge (by decide)
  have hne : ∀ x, E x ≠ x := extendEdge_ne T.edge_ne (by decide)
  have h21 := detach_detach h2 (Sum.inr endNW) (Sum.inl (t, 0))
  have hne1 := detach_ne hne (Sum.inr endNW) (Sum.inl (t, 0))
  have old : ∀ c i y, T.edge (Sum.inl (c, i)) = y →
      E (Sum.inl (c.castSucc, i)) = joinLastCrossing (Sum.inl y) := by
    intro c i y hy
    simp [hE, extendEdge, splitLastCrossing, hy]
  have new : ∀ i, E (Sum.inl (t, i)) = Sum.inl (t, 1 - i) := by
    intro i
    simp [hE, ht', extendEdge, splitLastCrossing, joinLastCrossing]
  have hlt : ∀ c : Fin T.numCrossings, c.castSucc ≠ t := fun c => Fin.castSucc_ne_last c
  obtain ⟨d, hd⟩ : ∃ d : Fin T.numCrossings, d.val + 1 = n :=
    ⟨⟨n - 1, by omega⟩, by simp only; omega⟩
  have hNW : E (Sum.inr endNW) = Sum.inl (d.castSucc, 0) := by
    have := congrArg E (old d 0 _ (ht d hd).1)
    rw [h2] at this
    exact this.symm
  have hNE : E (Sum.inr endNE) = Sum.inl (d.castSucc, 3) := by
    have := congrArg E (old d 3 _ (ht d hd).2)
    rw [h2] at this
    exact this.symm
  -- the values of the new pairing
  set F : (Fin (T.numCrossings + 1) × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2) →
      (Fin (T.numCrossings + 1) × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2) :=
    detach (detach E (Sum.inr endNW) (Sum.inl (t, 0))) (Sum.inr endNE) (Sum.inl (t, 3)) with hF
  have keep : ∀ x y, E x = y → x ≠ Sum.inr endNW → y ≠ Sum.inr endNW → x ≠ Sum.inl (t, 0) →
      y ≠ Sum.inl (t, 0) → x ≠ Sum.inr endNE → y ≠ Sum.inr endNE → x ≠ Sum.inl (t, 3) →
      y ≠ Sum.inl (t, 3) → F x = y := by
    intro x y hxy a1 a2 a3 a4 a5 a6 a7 a8
    exact detach_of_pair h21 (detach_of_pair h2 hxy a1 a2 a3 a4) a5 a6 a7 a8
  have z : (0 : ZMod 4) ≠ 3 ∧ (3 : ZMod 4) ≠ 0 ∧ (1 : ZMod 4) ≠ 0 ∧ (1 : ZMod 4) ≠ 3 ∧
      (2 : ZMod 4) ≠ 0 ∧ (2 : ZMod 4) ≠ 3 ∧ (1 - 3 : ZMod 4) = 2 := by decide
  have j0 : F (Sum.inl (t, 0)) = Sum.inr endNW :=
    detach_of_pair h21 (detach_right hne (by simp)) (by simp) (by simp) (by simp [z]) (by simp)
  have j3 : F (Sum.inl (t, 3)) = Sum.inr endNE := detach_right hne1 (by simp)
  have p0 : F (Sum.inl (d.castSucc, 0)) = Sum.inl (t, 1) := by
    have p := detach_partner h2 hne (a := Sum.inr endNW) (b := Sum.inl (t, 0)) (by simp)
    rw [hNW, new, sub_zero] at p
    exact detach_of_pair h21 p (by simp) (by simp) (by simp [hlt]) (by simp [z])
  have p3 : F (Sum.inl (d.castSucc, 3)) = Sum.inl (t, 2) := by
    have e1 : detach E (Sum.inr endNW) (Sum.inl (t, 0)) (Sum.inr endNE) =
        Sum.inl (d.castSucc, 3) :=
      detach_of_pair h2 hNE (by simp) (by simp) (by simp) (by simp [hlt])
    have e2 : detach E (Sum.inr endNW) (Sum.inl (t, 0)) (Sum.inl (t, 3)) = Sum.inl (t, 2) :=
      detach_of_pair h2 ((new 3).trans (by rw [z.2.2.2.2.2.2])) (by simp) (by simp) (by simp [z])
        (by simp [z])
    have p := detach_partner h21 hne1 (a := Sum.inr endNE) (b := Sum.inl (t, 3)) (by simp)
    rwa [e1, e2] at p
  have hinner : ∀ c c' : Fin T.numCrossings, c'.val = c.val + 1 →
      F (Sum.inl (c.castSucc, 0)) = Sum.inl (c'.castSucc, 1) ∧
        F (Sum.inl (c.castSucc, 3)) = Sum.inl (c'.castSucc, 2) := by
    intro c c' hcc
    obtain ⟨a, b⟩ := hi c c' hcc
    exact ⟨keep _ _ (old _ 0 _ a) (by simp) (by simp) (by simp [hlt])
        (by simp [hlt]) (by simp) (by simp) (by simp [hlt])
        (by simp [hlt]),
      keep _ _ (old _ 3 _ b) (by simp) (by simp) (by simp [hlt])
        (by simp [hlt]) (by simp) (by simp) (by simp [hlt])
        (by simp [hlt])⟩
  have hbottom : ∀ c : Fin T.numCrossings, c.val = 0 →
      F (Sum.inl (c.castSucc, 1)) = Sum.inr endSW ∧
        F (Sum.inl (c.castSucc, 2)) = Sum.inr endSE := by
    intro c hc
    obtain ⟨a, b⟩ := hb c hc
    exact ⟨keep _ _ (old _ 1 _ a) (by simp) (by simp) (by simp [hlt])
        (by simp) (by simp) (by simp) (by simp [hlt])
        (by simp),
      keep _ _ (old _ 2 _ b) (by simp) (by simp) (by simp [hlt])
        (by simp) (by simp) (by simp) (by simp [hlt])
        (by simp)⟩
  refine ⟨by show T.numCrossings + 1 = n + 1; omega, hl, fun c => ?_, fun c c' hcc => ?_,
    fun c hc => ?_, fun c hc => ?_⟩
  · show (if h : c.val < T.numCrossings then T.oddOver ⟨c.val, h⟩ else pos) = pos
    split
    · exact ho _
    · rfl
  · have hc : c.val < T.numCrossings := by
      have : c'.val < T.numCrossings + 1 := c'.isLt
      omega
    obtain ⟨c, rfl⟩ : ∃ x : Fin T.numCrossings, c = Fin.castSucc x := ⟨⟨c.val, hc⟩, rfl⟩
    change (c' : ℕ) = c.val + 1 at hcc
    by_cases hc' : c'.val < T.numCrossings
    · obtain ⟨c', rfl⟩ : ∃ x : Fin T.numCrossings, c' = Fin.castSucc x :=
        ⟨⟨c'.val, hc'⟩, rfl⟩
      exact hinner c c' hcc
    · obtain rfl : c' = t := Fin.ext (by
        show c'.val = T.numCrossings
        have : c'.val < T.numCrossings + 1 := c'.isLt
        omega)
      obtain rfl : c = d := Fin.ext (by
        simp only [ht', Fin.val_last] at hcc
        omega)
      exact ⟨p0, p3⟩
  · obtain rfl : c = t := Fin.ext (by
      show c.val = T.numCrossings
      omega)
    exact ⟨j0, j3⟩
  · obtain ⟨c₀, rfl⟩ : ∃ c₀ : Fin T.numCrossings, c = c₀.castSucc :=
      ⟨⟨c.val, by omega⟩, rfl⟩
    exact hbottom c₀ hc

/-- A band of one crossing. -/
theorem isBandTangle_one (pos : Bool) : IsBandTangle (vTwist pos inftyTangle) 1 pos := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩ <;> revert pos <;> decide

/-- The tangle of a vertical band. -/
theorem isBandTangle_rationalTangle {k : ℤ} (hk : k ≠ 0) :
    IsBandTangle (rationalTangle [0, k]) k.natAbs (decide (0 < k)) := by
  obtain ⟨m, hm⟩ : ∃ m, k.natAbs = m + 1 := ⟨k.natAbs - 1, by omega⟩
  rw [hm]
  show IsBandTangle ((Diagram.vTwist (decide (0 < k)))^[k.natAbs] inftyTangle) _ _
  rw [hm]
  clear hm hk
  induction m with
  | zero => exact isBandTangle_one _
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact ih.vTwist (by omega)

/-- The upper strand at a crossing of the first summand. -/
theorem oddOver_tangleSum_castAdd {S T : TangleB.PD 2 2} (c : Fin S.numCrossings) :
    (tangleSum S T).oddOver (Fin.castAdd _ c) = S.oddOver c :=
  dif_pos c.isLt

/-- The upper strand at a crossing of the second summand. -/
theorem oddOver_tangleSum_natAdd {S T : TangleB.PD 2 2} (c : Fin T.numCrossings) :
    (tangleSum S T).oddOver (Fin.natAdd _ c) = T.oddOver c := by
  refine (dif_neg (by simp)).trans (congrArg T.oddOver (Fin.ext ?_))
  simp

/-- A dart of the first summand, seen in the sum. -/
theorem sumIncl_castAdd {m n : ℕ} (c : Fin m) (i : ZMod 4) :
    sumIncl m n (Sum.inl (Fin.castAdd n c, i)) = Sum.inl (Sum.inl (c, i)) := by
  simp [sumIncl]

/-- A dart of the second summand, seen in the sum. -/
theorem sumIncl_natAdd {m n : ℕ} (c : Fin n) (i : ZMod 4) :
    sumIncl m n (Sum.inl (Fin.natAdd m c, i)) = Sum.inr (Sum.inl (c, i)) := by
  simp [sumIncl]

/-- An arc of the first summand that meets no joined end, in the sum. -/
theorem edge_tangleSum_left {S T : TangleB.PD 2 2} {c c' : Fin S.numCrossings} {i i' : ZMod 4}
    (h : S.edge (Sum.inl (c, i)) = Sum.inl (c', i')) :
    (tangleSum S T).edge (Sum.inl (Fin.castAdd _ c, i)) = Sum.inl (Fin.castAdd _ c', i') := by
  have h2 : ∀ x, Sum.map S.edge T.edge (Sum.map S.edge T.edge x) = x := by
    rintro (x | x) <;> simp [S.edge_edge, T.edge_edge]
  refine pull_eq (sumProj_sumIncl _ _) ?_
  refine (congrArg _ (sumIncl_castAdd c i)).trans ((?_ : _ = _).trans (sumIncl_castAdd c' i').symm)
  exact detach_of_pair (detach_detach h2 _ _) (detach_of_pair h2 (congrArg Sum.inl h)
    (by simp) (by simp) (by simp) (by simp)) (by simp) (by simp) (by simp) (by simp)

/-- An arc of the second summand that meets no joined end, in the sum. -/
theorem edge_tangleSum_right {S T : TangleB.PD 2 2} {c : Fin T.numCrossings} {i : ZMod 4}
    {y : (Fin T.numCrossings × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2)}
    {z : (Fin (S.numCrossings + T.numCrossings) × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2)}
    (h : T.edge (Sum.inl (c, i)) = y) (hz : sumIncl _ _ z = Sum.inr y) :
    (tangleSum S T).edge (Sum.inl (Fin.natAdd _ c, i)) = z := by
  have h2 : ∀ x, Sum.map S.edge T.edge (Sum.map S.edge T.edge x) = x := by
    rintro (x | x) <;> simp [S.edge_edge, T.edge_edge]
  refine pull_eq (sumProj_sumIncl _ _) ?_
  have n1 : y ≠ Sum.inr endNW ∧ y ≠ Sum.inr endSW := by
    have := sumIncl_ne _ _ z
    rw [hz] at this
    constructor <;> rintro rfl <;> simp at this
  refine (congrArg _ (sumIncl_natAdd c i)).trans ((?_ : _ = _).trans hz.symm)
  exact detach_of_pair (detach_detach h2 _ _) (detach_of_pair h2 (congrArg Sum.inr h)
    (by simp) (by simp) (by simp) (by simp [n1.1])) (by simp) (by simp) (by simp) (by simp [n1.2])

/-- An arc of the first summand to a left end, in the sum. -/
theorem edge_tangleSum_west' {S T : TangleB.PD 2 2} {c : Fin S.numCrossings} {i : ZMod 4}
    {e : Fin 2 ⊕ Fin 2} (he : e = endNW ∨ e = endSW) (h : S.edge (Sum.inl (c, i)) = Sum.inr e) :
    (tangleSum S T).edge (Sum.inl (Fin.castAdd _ c, i)) = Sum.inr e := by
  have h2 : ∀ x, Sum.map S.edge T.edge (Sum.map S.edge T.edge x) = x := by
    rintro (x | x) <;> simp [S.edge_edge, T.edge_edge]
  have hne : e ≠ endNE ∧ e ≠ endSE := by rcases he with rfl | rfl <;> decide
  refine pull_eq (sumProj_sumIncl _ _) ?_
  have e1 : sumIncl S.numCrossings T.numCrossings (Sum.inr e) = Sum.inl (Sum.inr e) := by
    rcases he with rfl | rfl <;> simp [sumIncl]
  refine (congrArg _ (sumIncl_castAdd c i)).trans ((?_ : _ = _).trans e1.symm)
  exact detach_of_pair (detach_detach h2 _ _) (detach_of_pair h2 (congrArg Sum.inl h)
    (by simp) (by simp [hne.1]) (by simp) (by simp)) (by simp) (by simp [hne.2]) (by simp) (by simp)

/-- An arc of the first summand to a right end continues as the arc of the second summand from
the left end opposite. -/
theorem edge_tangleSum_joined {S T : TangleB.PD 2 2} {c : Fin S.numCrossings} {i : ZMod 4}
    {a b : Fin 2 ⊕ Fin 2} (hab : a = endNE ∧ b = endNW ∨ a = endSE ∧ b = endSW)
    (h : S.edge (Sum.inl (c, i)) = Sum.inr a)
    {z : (Fin (S.numCrossings + T.numCrossings) × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2)}
    (hz : sumIncl _ _ z = Sum.inr (T.edge (Sum.inr b))) :
    (tangleSum S T).edge (Sum.inl (Fin.castAdd _ c, i)) = z := by
  have h2 : ∀ x, Sum.map S.edge T.edge (Sum.map S.edge T.edge x) = x := by
    rintro (x | x) <;> simp [S.edge_edge, T.edge_edge]
  have hne : ∀ x, Sum.map S.edge T.edge x ≠ x := by
    rintro (x | x) <;> simp [S.edge_ne, T.edge_ne]
  have ha : S.edge (Sum.inr a) = Sum.inl (c, i) := by rw [← h, S.edge_edge]
  have nz := sumIncl_ne _ _ z
  rw [hz] at nz
  simp only [not_or] at nz
  refine pull_eq (sumProj_sumIncl _ _) ?_
  refine (congrArg _ (sumIncl_castAdd c i)).trans ((?_ : _ = _).trans hz.symm)
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have p := detach_partner h2 hne (a := Sum.inl (Sum.inr endNE))
      (b := Sum.inr (Sum.inr endNW)) (by simp)
    simp only [Sum.map_inl, Sum.map_inr, ha] at p
    exact detach_of_pair (detach_detach h2 _ _) p (by simp) nz.2.2.1 (by simp) nz.2.2.2
  · have p := detach_partner (detach_detach h2 _ _) (detach_ne hne _ _)
      (a := Sum.inl (Sum.inr endSE)) (b := Sum.inr (Sum.inr endSW)) (by simp)
      (e := detach (Sum.map S.edge T.edge) (Sum.inl (Sum.inr endNE)) (Sum.inr (Sum.inr endNW)))
    rwa [detach_of_pair h2 (show Sum.map S.edge T.edge (Sum.inl (Sum.inr endSE)) =
        Sum.inl (Sum.inl (c, i)) from congrArg Sum.inl ha) (by simp) (by simp) (by simp) (by simp),
      detach_of_pair h2 (show Sum.map S.edge T.edge (Sum.inr (Sum.inr endSW)) =
        Sum.inr (T.edge (Sum.inr endSW)) from rfl) (by simp) nz.1 (by simp) nz.2.1] at p

/-- An arc of a numerator closure between two crossings of the tangle. -/
theorem edge_numerator {T : TangleB.PD 2 2} {d d' : Fin T.numCrossings × ZMod 4}
    (h : T.edge (Sum.inl d) = Sum.inl d') : (numerator T).edge d = d' := by
  show pull (detach (detach T.edge (Sum.inr endNW) (Sum.inr endNE)) (Sum.inr endSW)
    (Sum.inr endSE)) Sum.inl Sum.getLeft? d = d'
  refine pull_eq (ι := Sum.inl) (fun _ => rfl) ?_
  exact detach_of_pair (detach_detach T.edge_edge _ _) (detach_of_pair T.edge_edge h
    (by simp) (by simp) (by simp) (by simp)) (by simp) (by simp) (by simp) (by simp)

/-- The numerator closure joins the arcs to the upper ends, and those to the lower ends. -/
theorem edge_numerator_joined {T : TangleB.PD 2 2} {a b : Fin 2 ⊕ Fin 2}
    (hab : a = endNW ∧ b = endNE ∨ a = endSW ∧ b = endSE) {d d' : Fin T.numCrossings × ZMod 4}
    (h : T.edge (Sum.inl d) = Sum.inr a) (h' : T.edge (Sum.inl d') = Sum.inr b) :
    (numerator T).edge d' = d := by
  have ha : T.edge (Sum.inr a) = Sum.inl d := by rw [← h, T.edge_edge]
  have hb : T.edge (Sum.inr b) = Sum.inl d' := by rw [← h', T.edge_edge]
  show pull (detach (detach T.edge (Sum.inr endNW) (Sum.inr endNE)) (Sum.inr endSW)
    (Sum.inr endSE)) Sum.inl Sum.getLeft? d' = d
  refine pull_eq (ι := Sum.inl) (fun _ => rfl) ?_
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have p := detach_partner T.edge_edge T.edge_ne (a := Sum.inr endNW) (b := Sum.inr endNE)
      (by simp)
    rw [ha, hb] at p
    have p' : detach T.edge (Sum.inr endNW) (Sum.inr endNE) (Sum.inl d') = Sum.inl d := by
      rw [← p, detach_detach T.edge_edge]
    exact detach_of_pair (detach_detach T.edge_edge _ _) p' (by simp) (by simp) (by simp) (by simp)
  · set e := detach T.edge (Sum.inr endNW) (Sum.inr endNE) with he
    have e2 := detach_detach T.edge_edge (Sum.inr endNW) (Sum.inr endNE)
    have e1 := detach_ne T.edge_ne (Sum.inr endNW) (Sum.inr endNE)
    have a' : e (Sum.inr endSW) = Sum.inl d :=
      detach_of_pair T.edge_edge ha (by simp) (by simp) (by simp) (by simp)
    have b' : e (Sum.inr endSE) = Sum.inl d' :=
      detach_of_pair T.edge_edge hb (by simp) (by simp) (by simp) (by simp)
    have p := detach_partner e2 e1 (a := Sum.inr endSW) (b := Sum.inr endSE) (by simp)
    rw [← he, a', b'] at p
    rw [← p, detach_detach e2]

/-- The tangle diagram of three bands in a row. -/
theorem isThreeBands_numerator {S₀ S₁ S₂ : TangleB.PD 2 2} {n : Fin 3 → ℕ} {o : Fin 3 → Bool}
    (h₀ : IsBandTangle S₀ (n 0) (o 0)) (h₁ : IsBandTangle S₁ (n 1) (o 1))
    (h₂ : IsBandTangle S₂ (n 2) (o 2)) (hn : ∀ i, 0 < n i) :
    IsThreeBands (numerator (tangleSum S₀ (tangleSum S₁ (tangleSum S₂ zeroTangle)))) n o := by
  set A₂ := tangleSum S₂ zeroTangle with hA₂
  set A₁ := tangleSum S₁ A₂ with hA₁
  set A₀ := tangleSum S₀ A₁ with hA₀
  have hA₂n : A₂.numCrossings = n 2 := h₂.numCrossings
  have hA₁n : A₁.numCrossings = n 1 + n 2 := by
    show S₁.numCrossings + A₂.numCrossings = _
    rw [h₁.numCrossings, hA₂n]
  have hA₀n : A₀.numCrossings = n 0 + n 1 + n 2 := by
    show S₀.numCrossings + A₁.numCrossings = _
    rw [h₀.numCrossings, hA₁n, add_assoc]
  let ι₀ : Fin S₀.numCrossings → Fin A₀.numCrossings := fun c =>
    Fin.castAdd A₁.numCrossings c
  let ι₁ : Fin S₁.numCrossings → Fin A₀.numCrossings := fun c =>
    Fin.natAdd S₀.numCrossings (Fin.castAdd A₂.numCrossings c)
  let ι₂ : Fin S₂.numCrossings → Fin A₀.numCrossings := fun c =>
    Fin.natAdd S₀.numCrossings (Fin.natAdd S₁.numCrossings (Fin.castAdd 0 c))
  have v₁ : ∀ c, (ι₁ c).val = n 0 + c.val := fun c => by
    show S₀.numCrossings + c.val = _
    rw [h₀.numCrossings]
  have v₂ : ∀ c, (ι₂ c).val = n 0 + n 1 + c.val := fun c => by
    show S₀.numCrossings + (S₁.numCrossings + c.val) = _
    rw [h₀.numCrossings, h₁.numCrossings, add_assoc]
  -- inner arcs
  have e₂ : ∀ c c' i i', S₂.edge (Sum.inl (c, i)) = Sum.inl (c', i') →
      A₀.edge (Sum.inl (ι₂ c, i)) = Sum.inl (ι₂ c', i') := fun c c' i i' h =>
    edge_tangleSum_right (T := A₁) (edge_tangleSum_right (T := A₂)
      (edge_tangleSum_left (T := zeroTangle) h) (sumIncl_natAdd _ _)) (sumIncl_natAdd _ _)
  have e₁ : ∀ c c' i i', S₁.edge (Sum.inl (c, i)) = Sum.inl (c', i') →
      A₀.edge (Sum.inl (ι₁ c, i)) = Sum.inl (ι₁ c', i') := fun c c' i i' h =>
    edge_tangleSum_right (T := A₁) (edge_tangleSum_left (T := A₂) h) (sumIncl_natAdd _ _)
  -- the ends of the inner rows
  have w₂ : ∀ c i e, (e = endNW ∨ e = endSW) → S₂.edge (Sum.inl (c, i)) = Sum.inr e →
      A₂.edge (Sum.inr e) = Sum.inl (Fin.castAdd 0 c, i) := fun c i e he h =>
    (congrArg A₂.edge (edge_tangleSum_west' (T := zeroTangle) he h)).symm.trans (A₂.edge_edge _)
  have w₁ : ∀ c i e, (e = endNW ∨ e = endSW) → S₁.edge (Sum.inl (c, i)) = Sum.inr e →
      A₁.edge (Sum.inr e) = Sum.inl (Fin.castAdd _ c, i) := fun c i e he h =>
    (congrArg A₁.edge (edge_tangleSum_west' (T := A₂) he h)).symm.trans (A₁.edge_edge _)
  have r₂ : ∀ c i a, (a = endNE ∨ a = endSE) → S₂.edge (Sum.inl (c, i)) = Sum.inr a →
      A₀.edge (Sum.inl (ι₂ c, i)) = Sum.inr a := fun c i a ha h => by
    have hs : ∀ m k : ℕ, sumIncl m k (Sum.inr a) = Sum.inr (Sum.inr a) := by
      rcases ha with rfl | rfl <;> intro m k <;> simp [sumIncl]
    have hz : Sum.inr (Sum.inr a) = (Sum.inr (zeroTangle.edge
        (Sum.inr (if a = endNE then endNW else endSW))) :
          ((Fin S₂.numCrossings × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2)) ⊕
            ((Fin zeroTangle.numCrossings × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2))) := by
      rcases ha with rfl | rfl <;> rfl
    exact edge_tangleSum_right (edge_tangleSum_right
      (edge_tangleSum_joined (b := if a = endNE then endNW else endSW)
        (by rcases ha with rfl | rfl <;> simp) h (z := Sum.inr a) ((hs _ _).trans hz))
      (hs _ _)) (hs _ _)
  refine ⟨hA₀n, ?_, fun i c hlo hhi => ?_, fun i c c' hlo hhi hcc => ?_,
    fun i c c' hc hc' => ?_, fun i c c' hc hc' => ?_⟩
  · -- no loops
    obtain ⟨t, ht⟩ : ∃ t : Fin S₀.numCrossings, t.val + 1 = n 0 :=
      ⟨⟨n 0 - 1, by have := h₀.numCrossings; have := hn 0; omega⟩,
        by have := hn 0; simp only; omega⟩
    obtain ⟨b, hb⟩ : ∃ b : Fin S₀.numCrossings, b.val = 0 :=
      ⟨⟨0, by have := h₀.numCrossings; have := hn 0; omega⟩, rfl⟩
    have hnw : A₀.edge (Sum.inr endNW) = Sum.inl (ι₀ t, 0) := by
      rw [← edge_tangleSum_west' (T := A₁) (Or.inl rfl) (h₀.top t ht).1, A₀.edge_edge]
    have hsw : A₀.edge (Sum.inr endSW) = Sum.inl (ι₀ b, 1) := by
      rw [← edge_tangleSum_west' (T := A₁) (Or.inr rfl) (h₀.bottom b hb).1, A₀.edge_edge]
    have hsw' : detach A₀.edge (Sum.inr endNW) (Sum.inr endNE) (Sum.inr endSW) =
        Sum.inl (ι₀ b, 1) :=
      detach_of_pair A₀.edge_edge hsw (by simp) (by simp) (by simp) (by simp)
    have nS : ∀ (S : TangleB.PD 2 2) (m : ℕ) (p : Bool), IsBandTangle S m p → 0 < m →
        ¬ (S.edge (Sum.inr endNE) = Sum.inr endSE) := by
      intro S m p hS hm e
      have := (hS.top ⟨m - 1, by have := hS.numCrossings; omega⟩ (by simp only; omega)).2
      have h' := congrArg S.edge this
      rw [S.edge_edge, e] at h'
      exact Sum.inl_ne_inr h'
    show A₀.loops + (if A₀.edge (Sum.inr endNW) = Sum.inr endNE then 1 else 0) +
      (if detach A₀.edge (Sum.inr endNW) (Sum.inr endNE) (Sum.inr endSW) = Sum.inr endSE
        then 1 else 0) = 0
    rw [hnw, hsw', if_neg (by simp), if_neg (by simp)]
    show S₀.loops + (S₁.loops + (S₂.loops + zeroTangle.loops + _) + _) + _ + 0 + 0 = 0
    rw [if_neg (fun e => nS _ _ _ h₂ (hn 2) e.1), if_neg (fun e => nS _ _ _ h₁ (hn 1) e.1),
      if_neg (fun e => nS _ _ _ h₀ (hn 0) e.1), h₀.loops, h₁.loops, h₂.loops]
    rfl
  · -- the upper strands
    rw [show (numerator A₀).oddOver c = A₀.oddOver c by
      show (decide ((1 : ZMod 4) = 1 ∨ (1 : ZMod 4) = 3) == A₀.oddOver c) = _
      simp]
    fin_cases i <;>
      simp only [bandStart, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val] at hlo hhi
    · obtain ⟨x, rfl⟩ : ∃ x, c = ι₀ x := ⟨⟨c.val, by have := h₀.numCrossings; omega⟩, Fin.ext rfl⟩
      exact (oddOver_tangleSum_castAdd (T := A₁) x).trans (h₀.oddOver x)
    · obtain ⟨x, rfl⟩ : ∃ x, c = ι₁ x := ⟨⟨c.val - n 0, by have := h₁.numCrossings; omega⟩,
        Fin.ext (by rw [v₁]; simp only; omega)⟩
      exact (oddOver_tangleSum_natAdd (T := A₁) _).trans
        ((oddOver_tangleSum_castAdd (T := A₂) x).trans (h₁.oddOver x))
    · obtain ⟨x, rfl⟩ : ∃ x, c = ι₂ x := ⟨⟨c.val - (n 0 + n 1), by have := h₂.numCrossings; omega⟩,
        Fin.ext (by rw [v₂]; simp only; omega)⟩
      exact (oddOver_tangleSum_natAdd (T := A₁) _).trans
        ((oddOver_tangleSum_natAdd (T := A₂) _).trans
        ((oddOver_tangleSum_castAdd (T := zeroTangle) x).trans (h₂.oddOver x)))
  · fin_cases i <;>
      simp only [bandStart, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val] at hlo hhi
    · obtain ⟨x, rfl⟩ : ∃ x, c = ι₀ x := ⟨⟨c.val, by have := h₀.numCrossings; omega⟩, Fin.ext rfl⟩
      obtain ⟨x', rfl⟩ : ∃ x', c' = ι₀ x' :=
        ⟨⟨c'.val, by have := h₀.numCrossings; omega⟩, Fin.ext rfl⟩
      obtain ⟨a, b⟩ := h₀.inner x x' hcc
      exact ⟨edge_numerator (edge_tangleSum_left a), edge_numerator (edge_tangleSum_left b)⟩
    · obtain ⟨x, rfl⟩ : ∃ x, c = ι₁ x := ⟨⟨c.val - n 0, by have := h₁.numCrossings; omega⟩,
        Fin.ext (by rw [v₁]; simp only; omega)⟩
      obtain ⟨x', rfl⟩ : ∃ x', c' = ι₁ x' := ⟨⟨c'.val - n 0, by have := h₁.numCrossings; omega⟩,
        Fin.ext (by rw [v₁]; simp only; omega)⟩
      obtain ⟨a, b⟩ := h₁.inner x x' (by rw [v₁, v₁] at hcc; omega)
      exact ⟨edge_numerator (e₁ _ _ _ _ a), edge_numerator (e₁ _ _ _ _ b)⟩
    · obtain ⟨x, rfl⟩ : ∃ x, c = ι₂ x := ⟨⟨c.val - (n 0 + n 1), by have := h₂.numCrossings; omega⟩,
        Fin.ext (by rw [v₂]; simp only; omega)⟩
      obtain ⟨x', rfl⟩ : ∃ x', c' = ι₂ x' :=
        ⟨⟨c'.val - (n 0 + n 1), by have := h₂.numCrossings; omega⟩,
        Fin.ext (by rw [v₂]; simp only; omega)⟩
      obtain ⟨a, b⟩ := h₂.inner x x' (by rw [v₂, v₂] at hcc; omega)
      exact ⟨edge_numerator (e₂ _ _ _ _ a), edge_numerator (e₂ _ _ _ _ b)⟩
  · fin_cases i <;>
      simp only [bandStart, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, zero_add, Fin.reduceAdd] at hc hc'
    · obtain ⟨x, rfl⟩ : ∃ x, c = ι₀ x := ⟨⟨c.val, by have := h₀.numCrossings; omega⟩, Fin.ext rfl⟩
      obtain ⟨y, rfl⟩ : ∃ y, c' = ι₁ y := ⟨⟨c'.val - n 0, by
          have := h₁.numCrossings; have := hn 1; omega⟩,
        Fin.ext (by rw [v₁]; have := hn 1; simp only; omega)⟩
      refine edge_numerator (edge_tangleSum_joined (Or.inl ⟨rfl, rfl⟩) (h₀.top x hc).2 ?_)
      rw [w₁ y 0 _ (Or.inl rfl) (h₁.top y (by rw [v₁] at hc'; omega)).1]
      exact sumIncl_natAdd _ _
    · obtain ⟨x, rfl⟩ : ∃ x, c = ι₁ x := ⟨⟨c.val - n 0, by
          have := h₁.numCrossings; have := hn 1; omega⟩,
        Fin.ext (by rw [v₁]; have := hn 1; simp only; omega)⟩
      obtain ⟨y, rfl⟩ : ∃ y, c' = ι₂ y := ⟨⟨c'.val - (n 0 + n 1), by
          have := h₂.numCrossings; have := hn 2; omega⟩,
        Fin.ext (by rw [v₂]; have := hn 2; simp only; omega)⟩
      refine edge_numerator (edge_tangleSum_right
        (edge_tangleSum_joined (T := A₂) (Or.inl ⟨rfl, rfl⟩)
        (h₁.top x (by rw [v₁] at hc; omega)).2 (z := Sum.inl (Fin.natAdd _ (Fin.castAdd 0 y), 0))
          ?_) ?_)
      · rw [w₂ y 0 _ (Or.inl rfl) (h₂.top y (by rw [v₂] at hc'; omega)).1]
        exact sumIncl_natAdd _ _
      · exact sumIncl_natAdd _ _
    · obtain ⟨x, rfl⟩ : ∃ x, c = ι₂ x := ⟨⟨c.val - (n 0 + n 1), by
          have := h₂.numCrossings; have := hn 2; omega⟩,
        Fin.ext (by rw [v₂]; have := hn 2; simp only; omega)⟩
      obtain ⟨y, rfl⟩ : ∃ y, c' = ι₀ y := ⟨⟨c'.val, by
          have := h₀.numCrossings; omega⟩, Fin.ext rfl⟩
      exact edge_numerator_joined (Or.inl ⟨rfl, rfl⟩)
        (edge_tangleSum_west' (Or.inl rfl) (h₀.top y hc').1)
        (r₂ x 3 _ (Or.inl rfl) (h₂.top x (by rw [v₂] at hc; omega)).2)
  · fin_cases i <;>
      simp only [bandStart, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, zero_add, Fin.reduceAdd] at hc hc'
    · obtain ⟨x, rfl⟩ : ∃ x, c = ι₀ x :=
        ⟨⟨c.val, by have := h₀.numCrossings; have := hn 0; omega⟩, Fin.ext rfl⟩
      obtain ⟨y, rfl⟩ : ∃ y, c' = ι₁ y := ⟨⟨c'.val - n 0, by
          have := h₁.numCrossings; have := hn 1; omega⟩,
        Fin.ext (by rw [v₁]; simp only; omega)⟩
      refine edge_numerator (edge_tangleSum_joined (Or.inr ⟨rfl, rfl⟩) (h₀.bottom x hc).2 ?_)
      rw [w₁ y 1 _ (Or.inr rfl) (h₁.bottom y (by rw [v₁] at hc'; omega)).1]
      exact sumIncl_natAdd _ _
    · obtain ⟨x, rfl⟩ : ∃ x, c = ι₁ x := ⟨⟨c.val - n 0, by
          have := h₁.numCrossings; have := hn 1; omega⟩,
        Fin.ext (by rw [v₁]; simp only; omega)⟩
      obtain ⟨y, rfl⟩ : ∃ y, c' = ι₂ y := ⟨⟨c'.val - (n 0 + n 1), by
          have := h₂.numCrossings; have := hn 2; omega⟩,
        Fin.ext (by rw [v₂]; simp only; omega)⟩
      refine edge_numerator (edge_tangleSum_right
        (edge_tangleSum_joined (T := A₂) (Or.inr ⟨rfl, rfl⟩)
        (h₁.bottom x (by rw [v₁] at hc; omega)).2 (z := Sum.inl (Fin.natAdd _ (Fin.castAdd 0 y), 1))
          ?_) ?_)
      · rw [w₂ y 1 _ (Or.inr rfl) (h₂.bottom y (by rw [v₂] at hc'; omega)).1]
        exact sumIncl_natAdd _ _
      · exact sumIncl_natAdd _ _
    · obtain ⟨x, rfl⟩ : ∃ x, c = ι₂ x := ⟨⟨c.val - (n 0 + n 1), by
          have := h₂.numCrossings; have := hn 2; omega⟩,
        Fin.ext (by rw [v₂]; simp only; omega)⟩
      obtain ⟨y, rfl⟩ : ∃ y, c' = ι₀ y := ⟨⟨c'.val, by
          have := h₀.numCrossings; have := hn 0; omega⟩, Fin.ext rfl⟩
      exact edge_numerator_joined (Or.inr ⟨rfl, rfl⟩)
        (edge_tangleSum_west' (Or.inr rfl) (h₀.bottom y hc').1)
        (r₂ x 2 _ (Or.inr rfl) (h₂.bottom x (by rw [v₂] at hc; omega)).2)

/-- **The pretzel diagram of three non-zero integers consists of three bands.** -/
theorem isThreeBands_pretzel {k : Fin 3 → ℤ} (hk : ∀ i, k i ≠ 0) :
    IsThreeBands (pretzel [k 0, k 1, k 2]) (fun i => (k i).natAbs) fun i => decide (0 < k i) :=
  isThreeBands_numerator (isBandTangle_rationalTangle (hk 0)) (isBandTangle_rationalTangle (hk 1))
    (isBandTangle_rationalTangle (hk 2)) fun i => Int.natAbs_pos.2 (hk i)

end Diagram
