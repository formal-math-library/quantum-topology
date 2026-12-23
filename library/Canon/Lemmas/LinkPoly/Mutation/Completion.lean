/-
Stackings of a planar diagram that extend a layout of the strands in a disc.
-/
import Canon.Lemmas.LinkPoly.Mutation.Layout
import Canon.Lemmas.LinkPoly.KauffmanLevels

/-!
# Completion of a layout to a stacking

The strands on either side of a circle with four ends have layouts, and the layers of the two
sides can be mixed so that every level cuts at most two arcs of the diagram: the closed curves
get layers of their own below and above the four arcs, and the four arcs are ordered so that
along each of the one or two closed curves that they form the height has one minimum.  Which order
does this is found by looking at all pairings of the four points.

## Main statements

* `Diagram.PD.CutDisc.IsLayout.exists_isStacking`: layouts of the two sides of a planar diagram
  whose arcs fit complete to a stacking.
* `Diagram.PD.CutDisc.IsLayout.exists_completion`: every layout inside has such an outside.
* `Diagram.PD.CutDisc.exists_turn_order`: one order outside fits inner orders before and after a
  turn.
-/

namespace Diagram

namespace PD

namespace CutDisc

/-- The three ways of pairing four points on a circle. -/
def pairing (i : Fin 3) (k : ZMod 4) : ZMod 4 :=
  if i = 0 then k + 2 else if i = 1 then 1 - k else 3 - k

/-- The rank of an end among the eight ends of four stacked arcs, two of which join the four
points by the pairing `m`: the arc from `k₁` in place `a₁`, the one from `k₂` in place `a₂`. -/
def endRank (m : ZMod 4 → ZMod 4) (k₁ k₂ : ZMod 4) (a₁ a₂ : ℕ) (k : ZMod 4) : ℕ :=
  if k = k₁ then 2 * a₁ else if k = m k₁ then 2 * a₁ + 1 else if k = k₂ then 2 * a₂
  else 2 * a₂ + 1

/-- An involution of the four points without a fixed point is one of the three pairings. -/
theorem exists_pairing : ∀ m : ZMod 4 → ZMod 4, (∀ k, m (m k) = k ∧ m k ≠ k) →
    ∃ i, ∀ k, m k = pairing i k := by
  decide +kernel

/-- The inner arcs, in the places `0` and one of `2`, `3`, and the outer arcs, in the place `1`
and the other one, fit together: a level that meets the four arcs and the four arcs through the
circle meets at most two of them. -/
def ArcsFit (m : ZMod 4 → ZMod 4) (k₁ k₂ : ZMod 4) (m' : ZMod 4 → ZMod 4) (l₁ l₂ : ZMod 4)
    (p : Bool) : Prop :=
  ∀ L : Fin 9, (Finset.univ.filter fun k =>
      decide (endRank m k₁ k₂ 0 (if p then 3 else 2) k < L.1) !=
        decide (endRank m' l₁ l₂ 1 (if p then 2 else 3) k < L.1)).card + L.1 % 2 ≤ 2

instance (m : ZMod 4 → ZMod 4) (k₁ k₂ : ZMod 4) (m' : ZMod 4 → ZMod 4) (l₁ l₂ : ZMod 4)
    (p : Bool) : Decidable (ArcsFit m k₁ k₂ m' l₁ l₂ p) := by
  unfold ArcsFit; infer_instance

/-- **The order of the four arcs**: whatever the two pairings, and the low ends of the inner
arcs, the outer arcs can be directed and placed so that the four arcs fit together. -/
theorem exists_arc_order : ∀ i j : Fin 3, ∀ k₁ k₂ : ZMod 4, k₂ ≠ k₁ → k₂ ≠ pairing i k₁ →
    ∃ (p : Bool) (l₁ l₂ : ZMod 4), l₂ ≠ l₁ ∧ l₂ ≠ pairing j l₁ ∧
      ArcsFit (pairing i) k₁ k₂ (pairing j) l₁ l₂ p := by
  decide +kernel

/-- **The order of the four arcs before and after a turn**: whatever the two pairings and the
axis, one order of the outer arcs fits an order of the inner arcs and an order of the turned inner
arcs.  Where the inner arcs join opposite points, the latter is the turned image of the former. -/
theorem exists_turn_order : ∀ i j a : Fin 3, ∃ k₁ k₂ : ZMod 4, k₂ ≠ k₁ ∧ k₂ ≠ pairing i k₁ ∧
    ∃ l₁ l₂ : ZMod 4, l₂ ≠ l₁ ∧ l₂ ≠ pairing j l₁ ∧
      (∃ p, ArcsFit (pairing i) k₁ k₂ (pairing j) l₁ l₂ p) ∧
      ∃ k₁' k₂' : ZMod 4, k₂' ≠ k₁' ∧ k₂' ≠ pairing i k₁' ∧
        (i = 0 → k₁' = pairing a (if a = 0 then k₁ else pairing i k₂) ∧
          k₂' = pairing a (if a = 0 then k₂ else pairing i k₁)) ∧
        ∃ p', ArcsFit (pairing i) k₁' k₂' (pairing j) l₁ l₂ p' := by
  decide +kernel

/-- An end lies at the bottom or at the top of its arc. -/
theorem endRank_eq_or (m : ZMod 4 → ZMod 4) (k₁ k₂ : ZMod 4) (a₁ a₂ : ℕ) (k : ZMod 4) :
    endRank m k₁ k₂ a₁ a₂ k = 2 * (if k = k₁ ∨ k = m k₁ then a₁ else a₂) ∨
      endRank m k₁ k₂ a₁ a₂ k = 2 * (if k = k₁ ∨ k = m k₁ then a₁ else a₂) + 1 := by
  unfold endRank
  by_cases h1 : k = k₁
  · exact Or.inl (by rw [if_pos h1, if_pos (Or.inl h1)])
  by_cases h2 : k = m k₁
  · exact Or.inr (by rw [if_neg h1, if_pos h2, if_pos (Or.inr h2)])
  by_cases h3 : k = k₂
  · exact Or.inl (by rw [if_neg h1, if_neg h2, if_pos h3, if_neg (not_or.2 ⟨h1, h2⟩)])
  · exact Or.inr (by rw [if_neg h1, if_neg h2, if_neg h3, if_neg (not_or.2 ⟨h1, h2⟩)])

/-- The four points of a pairing have four different ranks. -/
theorem endRank_injective : ∀ q : Fin 3, ∀ c₁ c₂ : ZMod 4, c₂ ≠ c₁ → c₂ ≠ pairing q c₁ →
    ∀ k k', endRank (pairing q) c₁ c₂ 0 1 k = endRank (pairing q) c₁ c₂ 0 1 k' → k = k' := by
  decide +kernel

/-- Two arcs in different places have four different ranks. -/
theorem eq_of_endRank_eq {m : ZMod 4 → ZMod 4} {q : Fin 3} (hq : ∀ k, m k = pairing q k)
    {k₁ k₂ : ZMod 4} (h21 : k₂ ≠ k₁) (h2m : k₂ ≠ m k₁) {a₁ a₂ : ℕ} (ha : a₁ ≠ a₂) {k k' : ZMod 4}
    (h : endRank m k₁ k₂ a₁ a₂ k = endRank m k₁ k₂ a₁ a₂ k') : k = k' := by
  refine endRank_injective q k₁ k₂ h21 (by rw [← hq]; exact h2m) k k' ?_
  simp only [endRank, ← hq] at h ⊢
  split_ifs at h ⊢ <;> omega

/-- The pairing by the arcs is an involution without a fixed point. -/
theorem mate_spec {D : PD} {Δ : CutDisc D} {o : D.Orientation} {m : ZMod 4 → ZMod 4}
    (hm : ∀ k, o.out (Δ.innerEnd (m k)) = !o.out (Δ.innerEnd k))
    (hj : ∀ k j, Δ.joinedSetoid (Δ.innerEnd k) (Δ.innerEnd j) ↔ j = k ∨ j = m k) (k : ZMod 4) :
    m (m k) = k ∧ m k ≠ k := by
  have hne : ∀ k, m k ≠ k := fun k e => by
    have := hm k
    rw [e] at this
    simp at this
  exact ⟨((hj (m k) k).1 (Setoid.symm' _ ((hj k (m k)).2 (Or.inr rfl)))).elim
    (fun e => absurd e.symm (hne k)) fun e => e.symm, hne k⟩

/-- The layers of one side among the eight layers of the diagram. -/
def layerPlace (a₀ a₁ a₂ a₃ : ℕ) : Fin 4 → ℕ :=
  ![a₀, a₁ + 2, a₂ + 2, a₃]

variable {D : PD} {Δ : CutDisc D} {m : ZMod 4 → ZMod 4} {k₁ k₂ : ZMod 4} {h : D.Dart → ℕ}
  {zone : D.Dart → Fin 4}

/-- The low end of each arc of a layout is not above its high end. -/
theorem IsLayout.ends (hL : Δ.IsLayout m k₁ k₂ h zone) (h21 : k₂ ≠ k₁) (h2m : k₂ ≠ m k₁) :
    h (Δ.innerEnd k₁) ≤ h (Δ.innerEnd (m k₁)) ∧
      h (Δ.innerEnd k₂) ≤ h (Δ.innerEnd (m k₂)) :=
  ⟨(hL.between₁ _ (Δ.inside_innerEnd _) ((hL.zone_innerEnd k₁).trans (if_pos (Or.inl rfl)))).2,
    (hL.between₂ _ (Δ.inside_innerEnd _)
      ((hL.zone_innerEnd k₂).trans (if_neg (not_or.2 ⟨h21, h2m⟩)))).2⟩

variable (B : ℕ) (s : Fin 4 → ℕ)

/-- **The arcs of one side cut by a level** lie in one layer, and number at most two, at most one
in the layer of an arc, whose ends then lie on either side of the level. -/
theorem IsLayout.card_cut_le (hL : Δ.IsLayout m k₁ k₂ h zone) (h21 : k₂ ≠ k₁) (h2m : k₂ ≠ m k₁)
    (hs : Function.Injective s) (hB : ∀ d, h d < B) (T : ℕ) :
    (Finset.univ.filter fun d : D.Dart => Δ.inside d.1 = true ∧ Δ.inside (D.edge d).1 = true ∧
        s (zone (D.edge d)) * B + h (D.edge d) < T ∧ T ≤ s (zone d) * B + h d) = ∅ ∨
      ∃ z : Fin 4, s z * B < T ∧ T ≤ s z * B + B ∧
        ((z = 0 ∨ z = 3) ∧ (Finset.univ.filter fun d : D.Dart => Δ.inside d.1 = true ∧
            Δ.inside (D.edge d).1 = true ∧ s (zone (D.edge d)) * B + h (D.edge d) < T ∧
            T ≤ s (zone d) * B + h d).card ≤ 2 ∨
          ∃ k, (z = 1 ∧ k = k₁ ∨ z = 2 ∧ k = k₂) ∧ s z * B + h (Δ.innerEnd k) < T ∧
            T ≤ s z * B + h (Δ.innerEnd (m k)) ∧ (Finset.univ.filter fun d : D.Dart =>
              Δ.inside d.1 = true ∧ Δ.inside (D.edge d).1 = true ∧
              s (zone (D.edge d)) * B + h (D.edge d) < T ∧
              T ≤ s (zone d) * B + h d).card ≤ 1) := by
  classical
  set S := Finset.univ.filter fun d : D.Dart => Δ.inside d.1 = true ∧
    Δ.inside (D.edge d).1 = true ∧ s (zone (D.edge d)) * B + h (D.edge d) < T ∧
    T ≤ s (zone d) * B + h d with hS
  have hmem : ∀ d, d ∈ S ↔ Δ.inside d.1 = true ∧ Δ.inside (D.edge d).1 = true ∧
      s (zone d) * B + h (D.edge d) < T ∧ T ≤ s (zone d) * B + h d := fun d => by
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> rintro ⟨a, b, c, e⟩
    · exact ⟨a, b, by rwa [hL.zone_edge d a b] at c, e⟩
    · exact ⟨a, b, by rwa [hL.zone_edge d a b], e⟩
  rcases S.eq_empty_or_nonempty with he | ⟨d, hd⟩
  · exact Or.inl he
  obtain ⟨ha, hb, hlo, hhi⟩ := (hmem d).1 hd
  right
  refine ⟨zone d, by omega, by have := hB d; omega, ?_⟩
  have sub : S ⊆ Finset.univ.filter fun x : D.Dart => Δ.inside x.1 = true ∧
      Δ.inside (D.edge x).1 = true ∧ zone x = zone d ∧
      h (D.edge x) < T - s (zone d) * B ∧ T - s (zone d) * B ≤ h x := by
    intro x hx
    obtain ⟨xa, xb, xlo, xhi⟩ := (hmem x).1 hx
    have hz : zone x = zone d := hs <| by
      have b1 := hB x
      have b2 := hB d
      rcases lt_trichotomy (s (zone x)) (s (zone d)) with g | g | g
      · have := Nat.mul_le_mul_right B (Nat.succ_le_of_lt g)
        rw [Nat.succ_mul] at this
        omega
      · exact g
      · have := Nat.mul_le_mul_right B (Nat.succ_le_of_lt g)
        rw [Nat.succ_mul] at this
        omega
    rw [hz] at xlo xhi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨xa, xb, hz, by omega, by omega⟩
  have hbet : ∀ k, (zone d = 1 ∧ k = k₁ ∨ zone d = 2 ∧ k = k₂) →
      ∀ x, Δ.inside x.1 = true → zone x = zone d →
        h (Δ.innerEnd k) ≤ h x ∧ h x ≤ h (Δ.innerEnd (m k)) := by
    rintro k (⟨hz, rfl⟩ | ⟨hz, rfl⟩) x hx hxz
    · exact hL.between₁ x hx (hxz.trans hz)
    · exact hL.between₂ x hx (hxz.trans hz)
  have hz4 : ∀ z : Fin 4, (z = 0 ∨ z = 3) ∨ (z = 1 ∨ z = 2) := by decide
  rcases hz4 (zone d) with hz | hz
  · exact Or.inl ⟨hz, (Finset.card_le_card sub).trans (hL.circle_cut _ hz _)⟩
  · obtain ⟨k, hk⟩ : ∃ k, zone d = 1 ∧ k = k₁ ∨ zone d = 2 ∧ k = k₂ :=
      hz.elim (fun e => ⟨k₁, Or.inl ⟨e, rfl⟩⟩) fun e => ⟨k₂, Or.inr ⟨e, rfl⟩⟩
    have e1 := hbet k hk _ hb (hL.zone_edge d ha hb)
    have e2 := hbet k hk d ha rfl
    exact Or.inr ⟨k, hk, by omega, by omega, (Finset.card_le_card sub).trans
      (hL.arc_cut _ hz _)⟩

/-- **Layouts of the two sides whose arcs fit complete to a stacking**: on either side it orders
the two passages at every crossing as the layout of that side does. -/
theorem IsLayout.exists_isStacking {m' : ZMod 4 → ZMod 4} {l₁ l₂ : ZMod 4} {h' : D.Dart → ℕ}
    {zone' : D.Dart → Fin 4} (hL : Δ.IsLayout m k₁ k₂ h zone)
    (hL' : Δ.compl.IsLayout m' l₁ l₂ h' zone') (hD : D.IsPlanar)
    (hm : ∀ k, m (m k) = k ∧ m k ≠ k) (h21 : k₂ ≠ k₁) (h2m : k₂ ≠ m k₁)
    (hmm' : ∀ k, m' (m' k) = k ∧ m' k ≠ k) (hl21 : l₂ ≠ l₁) (hl2m : l₂ ≠ m' l₁) {p : Bool}
    (hord : ArcsFit m k₁ k₂ m' l₁ l₂ p) :
    ∃ H, LinkPoly.KauffmanDescent.IsStacking D H ∧ ∀ c, LinkPoly.KauffmanDescent.target D H c =
      if Δ.inside c = true then LinkPoly.KauffmanDescent.target D h c
      else LinkPoly.KauffmanDescent.target D h' c := by
  classical
  have hne' : ∀ k, m' k ≠ k := fun k => (hmm' k).2
  obtain ⟨i, hi⟩ := exists_pairing m hm
  obtain ⟨j, hj⟩ := exists_pairing m' hmm'
  let B : ℕ := Finset.univ.sup h + Finset.univ.sup h' + 1
  have hB : ∀ d, h d < B := fun d => by
    have := Finset.le_sup (f := h) (Finset.mem_univ d)
    omega
  have hB' : ∀ d, h' d < B := fun d => by
    have := Finset.le_sup (f := h') (Finset.mem_univ d)
    omega
  let a : ℕ := if p then 3 else 2
  let b : ℕ := if p then 2 else 3
  let s := layerPlace 0 0 a 6
  let s' := layerPlace 1 1 b 7
  have hs : Function.Injective s := by cases p <;> decide
  have hs' : Function.Injective s' := by cases p <;> decide
  have hmono : ∀ z z' : Fin 4, z < z' → s z < s z' := by cases p <;> decide
  have hmono' : ∀ z z' : Fin 4, z < z' → s' z < s' z' := by cases p <;> decide
  have hss : ∀ z z' : Fin 4, s z ≠ s' z' := by cases p <;> decide
  let H : D.Dart → ℕ := fun d =>
    if Δ.inside d.1 = true then s (zone d) * B + h d else s' (zone' d) * B + h' d
  have hHin : ∀ d, Δ.inside d.1 = true → H d = s (zone d) * B + h d := fun d hd => if_pos hd
  have hHout : ∀ d, Δ.inside d.1 = false → H d = s' (zone' d) * B + h' d := fun d hd =>
    if_neg (by simp [hd])
  have hside : ∀ d : D.Dart, Δ.inside d.1 = false → Δ.compl.inside d.1 = true := fun d hd => by
    show (!Δ.inside d.1) = true
    rw [hd]; rfl
  have hlt : ∀ {u v x y : ℕ}, u < v → x < B → u * B + x < v * B + y := fun huv hx => by
    have := Nat.mul_le_mul_right B (Nat.succ_le_of_lt huv)
    rw [Nat.succ_mul] at this
    omega
  have hsame : ∀ {u v x y : ℕ}, x < B → y < B → u * B + x = v * B + y → u = v := fun hx hy e => by
    rcases Nat.lt_trichotomy _ _ with g | g | g
    · exact absurd e (hlt g hx).ne
    · exact g
    · exact absurd e (hlt g hy).ne'
  have horder : ∀ c, LinkPoly.KauffmanDescent.target D H c =
      if Δ.inside c = true then LinkPoly.KauffmanDescent.target D h c
      else LinkPoly.KauffmanDescent.target D h' c := by
    intro c
    unfold LinkPoly.KauffmanDescent.target
    by_cases hc : Δ.inside c = true
    · rw [if_pos hc, hHin (c, 1) hc, hHin (c, 0) hc, decide_eq_decide]
      rcases lt_trichotomy (zone (c, 1)) (zone (c, 0)) with g | g | g
      · exact iff_of_true (hlt (hmono _ _ g) (hB _)) (hL.lt_of_zone_lt _ _ hc hc g)
      · rw [g]
        omega
      · exact iff_of_false (lt_asymm (hlt (hmono _ _ g) (hB _)))
          (lt_asymm (hL.lt_of_zone_lt _ _ hc hc g))
    · rw [if_neg hc]
      replace hc : Δ.inside c = false := eq_false_of_ne_true hc
      rw [hHout (c, 1) hc, hHout (c, 0) hc, decide_eq_decide]
      rcases lt_trichotomy (zone' (c, 1)) (zone' (c, 0)) with g | g | g
      · exact iff_of_true (hlt (hmono' _ _ g) (hB' _))
          (hL'.lt_of_zone_lt _ _ (hside (c, 1) hc) (hside (c, 0) hc) g)
      · rw [g]
        omega
      · exact iff_of_false (lt_asymm (hlt (hmono' _ _ g) (hB' _)))
          (lt_asymm (hL'.lt_of_zone_lt _ _ (hside (c, 0) hc) (hside (c, 1) hc) g))
  -- the eight ends, by their ranks
  let E : Bool × ZMod 4 → ℕ := fun e => if e.1 then H (Δ.innerEnd e.2) else H (Δ.outerEnd e.2)
  let rk : Bool × ZMod 4 → ℕ := fun e =>
    if e.1 then endRank m k₁ k₂ 0 a e.2 else endRank m' l₁ l₂ 1 b e.2
  have hEnd : ∀ e : Bool × ZMod 4, ∃ u x, x < B ∧ E e = (u + 2) * B + x ∧ u ≤ 3 ∧
      (rk e = 2 * u ∨ rk e = 2 * u + 1) := by
    rintro ⟨_ | _, k⟩
    · refine ⟨if k = l₁ ∨ k = m' l₁ then 1 else b, h' (Δ.outerEnd k), hB' _, ?_,
        by cases p <;> split_ifs <;> simp [b], endRank_eq_or m' l₁ l₂ 1 b k⟩
      show H _ = _
      rw [hHout _ (Δ.inside_outerEnd k), show zone' (Δ.outerEnd k) = _ from hL'.zone_innerEnd k]
      split_ifs <;> rfl
    · refine ⟨if k = k₁ ∨ k = m k₁ then 0 else a, h (Δ.innerEnd k), hB _, ?_,
        by cases p <;> split_ifs <;> simp [a], endRank_eq_or m k₁ k₂ 0 a k⟩
      show H _ = _
      rw [hHin _ (Δ.inside_innerEnd k), hL.zone_innerEnd k]
      split_ifs <;> rfl
  have hinj : ∀ e e', rk e = rk e' → e = e' := by
    have hne : ∀ k k', endRank m k₁ k₂ 0 a k ≠ endRank m' l₁ l₂ 1 b k' := fun k k' => by
      have h0 : a ≠ b ∧ a ≠ 1 ∧ b ≠ 0 ∧ a ≠ 0 := by cases p <;> simp [a, b]
      rcases endRank_eq_or m k₁ k₂ 0 a k with e | e <;>
        rcases endRank_eq_or m' l₁ l₂ 1 b k' with e' | e' <;> rw [e, e'] <;> split_ifs <;> omega
    rintro ⟨_ | _, k⟩ ⟨_ | _, k'⟩ he <;>
      simp only [rk, if_true, Bool.false_eq_true, if_false] at he
    · rw [eq_of_endRank_eq hj hl21 hl2m (by cases p <;> simp [b]) he]
    · exact absurd he.symm (hne k' k)
    · exact absurd he (hne k k')
    · rw [eq_of_endRank_eq hi h21 h2m (by cases p <;> simp [a]) he]
  -- the ends of the four arcs
  have n1 : m k₂ ≠ k₁ := fun g => h2m (by rw [← g, (hm k₂).1])
  have n2 : m k₂ ≠ m k₁ := fun g => h21 (by rw [← (hm k₂).1, g, (hm k₁).1])
  have n1' : m' l₂ ≠ l₁ := fun g => hl2m (by rw [← g, (hmm' l₂).1])
  have n2' : m' l₂ ≠ m' l₁ := fun g => hl21 (by rw [← (hmm' l₂).1, g, (hmm' l₁).1])
  have ends : ∀ u, u ≤ 3 → ∃ e e', rk e = 2 * u ∧ rk e' = 2 * u + 1 ∧ E e ≤ E e' := by
    obtain ⟨h1, h2⟩ := hL.ends h21 h2m
    obtain ⟨h1', h2'⟩ := hL'.ends hl21 hl2m
    intro u hu
    have hu' : u = 0 ∨ u = 1 ∨ u = a ∨ u = b := by cases p <;> simp [a, b] <;> omega
    rcases hu' with rfl | rfl | rfl | rfl
    · refine ⟨(true, k₁), (true, m k₁), by simp [rk, endRank], by simp [rk, endRank, (hm k₁).2],
        ?_⟩
      simp only [E, if_true, hHin _ (Δ.inside_innerEnd _), hL.zone_innerEnd, true_or, or_true]
      omega
    · refine ⟨(false, l₁), (false, m' l₁), by simp [rk, endRank],
        by simp [rk, endRank, hne'], ?_⟩
      simp only [E, Bool.false_eq_true, if_false, hHout _ (Δ.inside_outerEnd _)]
      rw [show zone' (Δ.outerEnd l₁) = _ from hL'.zone_innerEnd l₁,
        show zone' (Δ.outerEnd (m' l₁)) = _ from hL'.zone_innerEnd _]
      simp only [true_or, or_true, if_true]
      exact Nat.add_le_add_left h1' _
    · refine ⟨(true, k₂), (true, m k₂), by simp [rk, endRank, h21, h2m],
        by simp [rk, endRank, n1, n2, (hm k₂).2], ?_⟩
      simp only [E, if_true, hHin _ (Δ.inside_innerEnd _), hL.zone_innerEnd, h21, h2m, n1, n2,
        or_false, if_false]
      omega
    · refine ⟨(false, l₂), (false, m' l₂), by simp [rk, endRank, hl21, hl2m],
        by simp [rk, endRank, n1', n2', hne'], ?_⟩
      simp only [E, Bool.false_eq_true, if_false, hHout _ (Δ.inside_outerEnd _)]
      rw [show zone' (Δ.outerEnd l₂) = _ from hL'.zone_innerEnd l₂,
        show zone' (Δ.outerEnd (m' l₂)) = _ from hL'.zone_innerEnd _]
      simp only [hl21, hl2m, n1', n2', or_false, if_false]
      exact Nat.add_le_add_left h2' _
  have hrank : ∀ e e', rk e ≤ rk e' → E e ≤ E e' := by
    intro e e' hle
    obtain ⟨u, x, hx, hE, hu, hr⟩ := hEnd e
    obtain ⟨v, y, hy, hE', -, hr'⟩ := hEnd e'
    rcases Nat.lt_trichotomy u v with g | g | g
    · rw [hE, hE']
      exact (hlt (Nat.add_lt_add_right g 2) hx).le
    · rcases Nat.eq_or_lt_of_le hle with he | hlt'
      · exact le_of_eq (congrArg E (hinj e e' he))
      · obtain ⟨f, f', rf, rf', hf⟩ := ends u hu
        rwa [hinj e f (by omega), hinj e' f' (by omega)]
    · omega
  -- every level cuts at most two arcs
  refine ⟨H, LinkPoly.KauffmanDescent.isStacking_of_card_cutSet_le hD.edge_ne_opp (fun d => ?_)
    (fun d d' e => ?_) (fun T => ?_), horder⟩
  · cases hd : Δ.inside d.1
    · rw [hHout d hd, hHout (D.opp d) hd, (hL'.opp d).1, (hL'.opp d).2]
    · rw [hHin d hd, hHin (D.opp d) hd, (hL.opp d).1, (hL.opp d).2]
  · cases hd : Δ.inside d.1 <;> cases hd' : Δ.inside d'.1
    · rw [hHout d hd, hHout d' hd'] at e
      have := hsame (hB' d) (hB' d') e
      rw [this] at e
      exact hL'.injective d d' (hside d hd) (hside d' hd') (by omega)
    · rw [hHout d hd, hHin d' hd'] at e
      exact absurd (hsame (hB' d) (hB d') e).symm (hss _ _)
    · rw [hHin d hd, hHout d' hd'] at e
      exact absurd (hsame (hB d) (hB' d') e) (hss _ _)
    · rw [hHin d hd, hHin d' hd'] at e
      have := hsame (hB d) (hB d') e
      rw [this] at e
      exact hL.injective d d' hd hd' (by omega)
  obtain ⟨L, hLlt⟩ : ∃ L : Fin 9, ∀ e, rk e < L.1 ↔ E e < T := by
    let S := Finset.univ.filter fun e => E e < T
    have hrk : ∀ e, rk e < 8 := fun e => by
      obtain ⟨u, x, -, -, hu, hr⟩ := hEnd e
      omega
    refine ⟨⟨S.sup fun e => rk e + 1, Nat.lt_succ_of_le (Finset.sup_le fun e _ => hrk e)⟩,
      fun e => ⟨fun hlt' => ?_, fun he => ?_⟩⟩
    · obtain ⟨e', he', hle⟩ := (Finset.lt_sup_iff).1 (show rk e < S.sup _ from hlt')
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at he'
      exact lt_of_le_of_lt (hrank e e' (by omega)) he'
    · exact Finset.le_sup (f := fun e => rk e + 1)
        (show e ∈ S by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact he)
  set G := Finset.univ.filter fun k => decide (endRank m k₁ k₂ 0 a k < L.1) !=
    decide (endRank m' l₁ l₂ 1 b k < L.1) with hG
  have hGord : G.card + L.1 % 2 ≤ 2 := hord L
  set I := Finset.univ.filter fun d : D.Dart => Δ.inside d.1 = true ∧
    Δ.inside (D.edge d).1 = true ∧ s (zone (D.edge d)) * B + h (D.edge d) < T ∧
    T ≤ s (zone d) * B + h d with hI
  set O := Finset.univ.filter fun d : D.Dart => Δ.compl.inside d.1 = true ∧
    Δ.compl.inside (D.edge d).1 = true ∧ s' (zone' (D.edge d)) * B + h' (D.edge d) < T ∧
    T ≤ s' (zone' d) * B + h' d with hO
  have hsub : LinkPoly.KauffmanDescent.cutSet D H T ⊆ (I ∪ O) ∪ G.image fun k =>
      if H (Δ.innerEnd k) < T then Δ.outerEnd k else Δ.innerEnd k := by
    intro d hd
    obtain ⟨h1, h2⟩ := LinkPoly.KauffmanDescent.mem_cutSet.1 hd
    simp only [Finset.mem_union, hI, hO, hG, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image]
    by_cases hc : Δ.inside (D.edge d).1 = Δ.inside d.1
    · cases hd0 : Δ.inside d.1 <;> rw [hd0] at hc
      · rw [hHout _ hc] at h1
        rw [hHout _ hd0] at h2
        exact Or.inl (Or.inr ⟨rfl, by rw [hc]; rfl, h1, h2⟩)
      · rw [hHin _ hc] at h1
        rw [hHin _ hd0] at h2
        exact Or.inl (Or.inl ⟨rfl, hc, h1, h2⟩)
    · right
      obtain ⟨k, hk'⟩ := Δ.edge_crossing d hc
      have g1 := hLlt (true, k)
      have g2 := hLlt (false, k)
      simp only [E, rk, if_true, Bool.false_eq_true, if_false] at g1 g2
      rcases hk' with rfl | rfl
      · rw [Δ.edge_innerEnd] at h1
        exact ⟨k, by simp only [g1, g2, bne_iff_ne, ne_eq, decide_eq_decide]; omega,
          if_neg (by omega)⟩
      · rw [Δ.edge_outerEnd] at h1
        exact ⟨k, by simp only [g1, g2, bne_iff_ne, ne_eq, decide_eq_decide]; omega, if_pos h1⟩
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  have hgi := (Finset.card_image_le (s := G) (f := fun k =>
    if H (Δ.innerEnd k) < T then Δ.outerEnd k else Δ.innerEnd k))
  have hu := Finset.card_union_le I O
  -- no arc through the circle is cut in a layer of closed curves
  have hcirc : ∀ u, u * B < T → T ≤ u * B + B → u < 2 ∨ 5 < u → G = ∅ := by
    intro u g1 g2 hu
    refine Finset.filter_eq_empty_iff.2 fun k _ => ?_
    have e1 := hLlt (true, k)
    have e2 := hLlt (false, k)
    obtain ⟨u1, x1, hx1, hE1, hu1, -⟩ := hEnd (true, k)
    obtain ⟨u2, x2, hx2, hE2, hu2, -⟩ := hEnd (false, k)
    simp only [rk, if_true, Bool.false_eq_true, if_false] at e1 e2
    simp only [bne_iff_ne, ne_eq, not_not, decide_eq_decide, e1, e2, hE1, hE2]
    rcases hu with hu | hu
    · have : ∀ v x, ¬ (v + 2) * B + x < T := fun v x => by
        have := Nat.mul_le_mul_right B (show u + 1 ≤ v + 2 by omega)
        rw [Nat.succ_mul] at this
        omega
      exact iff_of_false (this _ _) (this _ _)
    · have : ∀ v x, v ≤ 3 → x < B → (v + 2) * B + x < T := fun v x hv hx => by
        have := Nat.mul_le_mul_right B (show v + 3 ≤ u by omega)
        rw [Nat.succ_mul] at this
        omega
      exact iff_of_true (this _ _ hu1 hx1) (this _ _ hu2 hx2)
  -- a level in the layer of an arc separates its two ends
  have hodd : ∀ e e' u, rk e = 2 * u → rk e' = 2 * u + 1 → E e < T → T ≤ E e' → L.1 % 2 = 1 := by
    intro e e' u r r' g g'
    have := (hLlt e).2 g
    have := mt (hLlt e').1 (not_lt.2 g')
    omega
  have one : ∀ {u v : ℕ}, u * B < T → T ≤ u * B + B → v * B < T → T ≤ v * B + B → u = v := by
    intro u v g1 g2 g3 g4
    rcases Nat.lt_trichotomy u v with g | g | g
    · have := Nat.mul_le_mul_right B (Nat.succ_le_of_lt g)
      rw [Nat.succ_mul] at this
      omega
    · exact g
    · have := Nat.mul_le_mul_right B (Nat.succ_le_of_lt g)
      rw [Nat.succ_mul] at this
      omega
  rcases hL.card_cut_le B s h21 h2m hs hB T with hI0 | ⟨z, g1, g2, hz⟩
  · rcases hL'.card_cut_le B s' hl21 hl2m hs' hB' T with hO0 | ⟨z, g1, g2, hz⟩
    · rw [← hI] at hI0
      rw [← hO] at hO0
      have := Finset.card_eq_zero.2 hI0
      have := Finset.card_eq_zero.2 hO0
      omega
    · rw [← hI] at hI0
      rw [← hO] at hz
      have := Finset.card_eq_zero.2 hI0
      rcases hz with ⟨hz, hc⟩ | ⟨k, hk', e1, e2, hc⟩
      · have : G = ∅ := hcirc _ g1 g2 (by rcases hz with rfl | rfl <;> simp [s', layerPlace])
        have := Finset.card_eq_zero.2 this
        omega
      · have : L.1 % 2 = 1 := by
          rcases hk' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · refine hodd (false, k) (false, m' k) 1 (by simp [rk, endRank])
              (by simp [rk, endRank, hne']) ?_ ?_ <;>
              simp only [E, Bool.false_eq_true, if_false, hHout _ (Δ.inside_outerEnd _)] <;>
              rw [show zone' _ = _ from hL'.zone_innerEnd _] <;> simpa using ‹_›
          · have n1 : m' k ≠ l₁ := fun g => hl2m (by rw [← g, (hmm' k).1])
            have n2 : m' k ≠ m' l₁ := fun g => hl21 (by rw [← (hmm' k).1, g, (hmm' l₁).1])
            refine hodd (false, k) (false, m' k) b (by simp [rk, endRank, hl21, hl2m])
              (by simp [rk, endRank, n1, n2, hne']) ?_ ?_ <;>
              simp only [E, Bool.false_eq_true, if_false, hHout _ (Δ.inside_outerEnd _)] <;>
              rw [show zone' _ = _ from hL'.zone_innerEnd _] <;>
              simpa [hl21, hl2m, n1, n2] using ‹_›
        omega
  · rcases hL'.card_cut_le B s' hl21 hl2m hs' hB' T with hO0 | ⟨z', g1', g2', -⟩
    · rw [← hO] at hO0
      rw [← hI] at hz
      have := Finset.card_eq_zero.2 hO0
      rcases hz with ⟨hz, hc⟩ | ⟨k, hk', e1, e2, hc⟩
      · have : G = ∅ := hcirc _ g1 g2 (by rcases hz with rfl | rfl <;> simp [s, layerPlace])
        have := Finset.card_eq_zero.2 this
        omega
      · have : L.1 % 2 = 1 := by
          rcases hk' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · refine hodd (true, k) (true, m k) 0 (by simp [rk, endRank])
              (by simp [rk, endRank, (hm k).2]) ?_ ?_ <;>
              simp only [E, if_true, hHin _ (Δ.inside_innerEnd _)] <;>
              rw [hL.zone_innerEnd] <;> simpa using ‹_›
          · have n1 : m k ≠ k₁ := fun g => h2m (by rw [← g, (hm k).1])
            have n2 : m k ≠ m k₁ := fun g => h21 (by rw [← (hm k).1, g, (hm k₁).1])
            refine hodd (true, k) (true, m k) a (by simp [rk, endRank, h21, h2m])
              (by simp [rk, endRank, n1, n2, (hm k).2]) ?_ ?_ <;>
              simp only [E, if_true, hHin _ (Δ.inside_innerEnd _)] <;>
              rw [hL.zone_innerEnd] <;> simpa [h21, h2m, n1, n2] using ‹_›
        omega
    · exact absurd (one g1 g2 g1' g2') (hss z z')

/-- **A layout completes to a stacking** by some layout outside. -/
theorem IsLayout.exists_completion (hL : Δ.IsLayout m k₁ k₂ h zone) (hD : D.IsPlanar)
    (hm : ∀ k, m (m k) = k ∧ m k ≠ k) (h21 : k₂ ≠ k₁) (h2m : k₂ ≠ m k₁) :
    ∃ H, LinkPoly.KauffmanDescent.IsStacking D H ∧ ∀ c, Δ.inside c = true →
      LinkPoly.KauffmanDescent.target D H c = LinkPoly.KauffmanDescent.target D h c := by
  obtain ⟨o⟩ := D.nonempty_orientation
  obtain ⟨m', hm', hj'⟩ := Δ.compl.exists_mate o
  have hmm' := mate_spec hm' hj'
  obtain ⟨i, hi⟩ := exists_pairing m hm
  obtain ⟨j, hj⟩ := exists_pairing m' hmm'
  obtain ⟨p, l₁, l₂, hl21, hl2m, hord⟩ :=
    exists_arc_order i j k₁ k₂ h21 (by rw [← hi]; exact h2m)
  rw [← hj] at hl2m
  rw [show pairing i = m from funext fun k => (hi k).symm,
    show pairing j = m' from funext fun k => (hj k).symm] at hord
  obtain ⟨h', zone', hL'⟩ := Δ.compl.exists_layout (fun k => (hmm' k).2) hj' hl21 hl2m
  obtain ⟨H, hH, ht⟩ := hL.exists_isStacking hL' hD hm h21 h2m hmm' hl21 hl2m hord
  exact ⟨H, hH, fun c hc => (ht c).trans (if_pos hc)⟩

end CutDisc

end PD

end Diagram
