/-
Region labels of the diagrams of bands.
-/
import Canon.Lemmas.Diagram.Montesinos.Drawing
import Canon.Lemmas.FurtherTheory.Montesinos.Labels

/-!
# Region labels of the diagrams of bands

The diagram of a list of bands grows by crossings at its four sides.  If no crossing is added at the
side opposite the last one, the labels of `FurtherTheory.Montesinos.IsStrung` extend over the whole
diagram.  If only the regions at some of the corners matter, this is needed for the bands between
these regions alone.

## Main definitions

* `FurtherTheory.Montesinos.IsOneSided`: the bands that matter have all crossings on one side.

## Main results

* `FurtherTheory.Montesinos.isReady_bandDrawing`
-/

namespace FurtherTheory.Montesinos

open Diagram Diagram.Montesinos
open Sum (inl inr)

variable {S : Set (ZMod 4)} {T : TangleB.PD 2 2} {s : ZMod 4} {pos : Bool}

/-- The tangle has region labels for which it can be twisted once more at the side `s`. -/
def IsReady (S : Set (ZMod 4)) (T : TangleB.PD 2 2) (s : ZMod 4) : Prop :=
  ∃ γ u, IsStrung S T γ u ∧ IsNear S T γ u s

/-- The tangle has region labels for which no crossing lies between the regions outside the sides
`s` and `s + 2`. -/
def IsSpread (S : Set (ZMod 4)) (T : TangleB.PD 2 2) (s : ZMod 4) : Prop :=
  ∃ γ u, IsStrung S T γ u ∧ IsFar (T := T) γ u s

/-- A tangle without crossings between two opposite sides can be twisted at the two other ones. -/
theorem IsSpread.isReady (h : IsSpread S T s) : IsReady S T (s + 1) ∧ IsReady S T (s - 1) := by
  obtain ⟨γ, u, hγ, hf⟩ := h
  have e : ∀ s : ZMod 4, s + 1 + 1 = s + 2 ∧ s + 1 - 1 = s ∧ s - 1 + 1 = s ∧ s - 1 - 1 = s + 2 ∧
    s + 2 + 2 = s := by decide
  obtain ⟨e₁, e₂, e₃, e₄, -⟩ := e s
  refine ⟨⟨γ, u, hγ, fun c i _ h₁ h₂ => ?_⟩, ⟨γ, u, hγ, fun c i _ h₁ h₂ => ?_⟩⟩
  · rw [e₁] at h₁
    rw [e₂] at h₂
    refine absurd ?_ (hf c (i + 2) h₂)
    rwa [(e i).2.2.2.2]
  · rw [e₃] at h₁
    rw [e₄] at h₂
    exact absurd h₂ (hf c i h₁)

/-- The condition on the opposite side is the same. -/
theorem IsSpread.add_two (h : IsSpread S T s) : IsSpread S T (s + 2) := by
  obtain ⟨γ, u, hγ, hf⟩ := h
  have e : ∀ s : ZMod 4, s + 2 + 2 = s := by decide
  refine ⟨γ, u, hγ, fun c i h₁ h₂ => ?_⟩
  rw [e] at h₂
  refine hf c (i + 2) h₂ ?_
  rwa [e]

/-- A tangle can be twisted at a side where the regions between which the new crossing lies do not
matter. -/
theorem IsSpread.isReady_of_notMem (hS : ∀ i ∈ S, i + 2 ∈ S) {t : ZMod 4} (h : IsSpread S T t)
    (hs : s + 1 ∉ S) : IsReady S T s := by
  obtain ⟨γ, u, hγ, -⟩ := h
  refine ⟨γ, u, hγ, fun c i hi h₁ _ => absurd ?_ hs⟩
  rcases hγ.parity c i _ h₁ with h | h <;> rw [h]
  exacts [hi, hS i hi]

/-- One more crossing at a side where this is possible. -/
theorem IsReady.twist (hS : ∀ i ∈ S, i + 2 ∈ S) (h : IsReady S T s) (pos : Bool) :
    IsReady S (sideTwist pos T s) s ∧ IsSpread S (sideTwist pos T s) s := by
  obtain ⟨γ, u, hγ, hs⟩ := h
  obtain ⟨ι, z, K, hK⟩ := exists_isTwist pos T s
  obtain ⟨γ', u', h₁, h₂, h₃⟩ := hK.exists_isStrung hS hγ hs
  exact ⟨⟨γ', u', h₁, h₂⟩, ⟨γ', u', h₁, h₃⟩⟩

/-- At least one crossing at a side where this is possible. -/
theorem IsReady.iterate (hS : ∀ i ∈ S, i + 2 ∈ S) : ∀ {n : ℕ} {T : TangleB.PD 2 2},
    IsReady S T s → 0 < n → IsSpread S ((fun X => sideTwist pos X s)^[n] T) s
  | 0, _, _, hn => absurd hn (lt_irrefl 0)
  | 1, _, h, _ => (h.twist hS pos).2
  | _ + 2, T, h, _ =>
    IsReady.iterate hS (T := sideTwist pos T s) (h.twist hS pos).1 (Nat.succ_pos _)

/-- The tangle `T` with `j` more crossings at the side `s` and `i` more at the opposite one. -/
def band (pos : Bool) (s : ZMod 4) (i j : ℕ) (T : TangleB.PD 2 2) : TangleB.PD 2 2 :=
  (fun X => sideTwist pos X (s + 2))^[i] ((fun X => sideTwist pos X s)^[j] T)

/-- A band around a tangle that can be twisted at its two sides. -/
theorem IsReady.band (hS : ∀ i ∈ S, i + 2 ∈ S) {i j : ℕ} (h : IsReady S T s)
    (h' : IsReady S T (s + 2)) (hij : s + 1 ∈ S → i = 0 ∨ j = 0) (h0 : 0 < i + j) :
    IsSpread S (band pos s i j T) s := by
  have e : ∀ s : ZMod 4, s + 2 + 2 = s ∧ s + 2 + 1 + 2 = s + 1 := by decide
  have hi : ∀ {X}, IsReady S X (s + 2) → 0 < i →
      IsSpread S ((fun X => sideTwist pos X (s + 2))^[i] X) s := fun hX hi => by
    have := (hX.iterate hS (pos := pos) hi).add_two
    rwa [(e s).1] at this
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact hi h' (by omega)
  have hj' := h.iterate hS (pos := pos) hj
  rcases Nat.eq_zero_or_pos i with rfl | hi'
  · exact hj'
  refine hi (hj'.isReady_of_notMem hS fun hs => ?_) hi'
  have := hij ((e s).2 ▸ hS _ hs)
  omega

/-- A single crossing whose darts are joined to the four ends. -/
theorem isReady_single {z : T.Crossing} (hz : ∀ c, c = z)
    (h : ∀ i, T.edge (inl (z, i)) = inr (corner i)) (s : ZMod 4) : IsReady S T s := by
  refine ⟨fun _ i => i.val, fun i => i.val, ⟨?_, ZMod.val_injective 4,
    fun _ i hi => (by decide : ∀ i : ZMod 4, i ≠ i + 2) i (ZMod.val_injective 4 hi),
    fun c i j hij => .inl (ZMod.val_injective 4 hij).symm, fun c c' _ _ _ _ _ => ?_⟩,
    fun c i _ _ _ => ⟨z, s, h s, h (s - 1), ?_⟩⟩
  · have he : ∀ i, T.edge (inr (corner i)) = inl (z, i) := fun i => by rw [← h, T.edge_edge]
    rintro (⟨c, i⟩ | e)
    · obtain rfl := hz c
      rw [h]
      simp only [sides, Sum.elim_inl, Sum.elim_inr, place_corner, Prod.swap_prod_mk]
    · rw [← corner_place e, he]
      simp only [sides, Sum.elim_inl, Sum.elim_inr, place_corner, Prod.swap_prod_mk]
  · rw [hz c, hz c']
    exact .refl _
  · rw [hz c]
    exact .refl _

/-- The first crossing of a tangle. -/
theorem isReady_twist_of_isEmpty (hT : T.numCrossings = 0)
    (h₁ : T.edge (inr (corner s)) = inr (corner (s + 1)))
    (h₂ : T.edge (inr (corner (s - 1))) = inr (corner (s + 2))) (pos : Bool) (t : ZMod 4) :
    IsReady S (sideTwist pos T s) t := by
  obtain ⟨ι, z, K, hK⟩ := exists_isTwist pos T s
  have hall : ∀ s i : ZMod 4, i = s ∨ i = s + 1 ∨ i = s + 2 ∨ i = s - 1 := by decide
  refine isReady_single (z := z) (fun c => (hK.eq_or c).resolve_right ?_) (fun i => ?_) t
  · rintro ⟨c', -⟩
    exact absurd c'.isLt (by omega)
  · rcases hall s i with rfl | rfl | rfl | rfl
    · exact hK.outer.1
    · rw [← hK.inner.1, hK.edge, h₁, hK.keep _ (.inl rfl)]
    · rw [← hK.inner.2, hK.edge, h₂, hK.keep _ (.inr rfl)]
    · exact hK.outer.2

/-- The side of a band at which its second number of crossings lies: the right for a horizontal
band, the top for a vertical one. -/
def bandSide (h : Bool) : ZMod 4 := if h then 3 else 0

/-- The outermost band of a list. -/
theorem bandDrawing_cons (h : Bool) (b : ℕ × ℕ) (l : List (ℕ × ℕ)) :
    bandDrawing pos h (b :: l) = band pos (bandSide h) b.1 b.2 (bandDrawing pos (!h) l) := by
  cases h <;> rfl

/-- The bands between regions that matter have all crossings on one side. -/
def IsOneSided (S : Set (ZMod 4)) : Bool → List (ℕ × ℕ) → Prop
  | _, [] => True
  | h, b :: l => (bandSide h + 1 ∈ S → b.1 = 0 ∨ b.2 = 0) ∧ IsOneSided S (!h) l

/-- A band on a crossingless tangle. -/
theorem isReady_bandDrawing_singleton (hS : ∀ i ∈ S, i + 2 ∈ S) (h : Bool) {i j : ℕ}
    (hij : bandSide h + 1 ∈ S → i = 0 ∨ j = 0) :
    (i + j = 1 → ∀ t, IsReady S (bandDrawing pos h [(i, j)]) t) ∧
      (1 < i + j → IsSpread S (bandDrawing pos h [(i, j)]) (bandSide h)) := by
  have h₀ : ∀ t, IsReady S (sideTwist pos (bandDrawing pos (!h) []) (bandSide h)) t := by
    cases h <;> exact isReady_twist_of_isEmpty rfl rfl rfl _
  have h₂ : ∀ t, IsReady S (sideTwist pos (bandDrawing pos (!h) []) (bandSide h + 2)) t := by
    cases h <;> exact isReady_twist_of_isEmpty rfl rfl rfl _
  rw [bandDrawing_cons]
  rcases j with - | j
  · obtain ⟨i, rfl⟩ | rfl : (∃ i', i = i' + 1) ∨ i = 0 := by
      rcases i with - | i
      exacts [.inr rfl, .inl ⟨i, rfl⟩]
    · have e : band pos (bandSide h) (i + 1) 0 (bandDrawing pos (!h) []) =
          band pos (bandSide h) i 0 (sideTwist pos (bandDrawing pos (!h) []) (bandSide h + 2)) :=
        Function.iterate_succ_apply ..
      simp only [e]
      refine ⟨fun hi t => ?_, fun hi => (h₂ _).band hS (h₂ _) (fun _ => .inr rfl) (by omega)⟩
      obtain rfl : i = 0 := by omega
      exact h₂ t
    · exact ⟨fun h => absurd h (by simp), fun h => absurd h (by simp)⟩
  · have e : band pos (bandSide h) i (j + 1) (bandDrawing pos (!h) []) =
        band pos (bandSide h) i j (sideTwist pos (bandDrawing pos (!h) []) (bandSide h)) := by
      rw [band, band, Function.iterate_succ_apply]
    simp only [e]
    refine ⟨fun hi t => ?_, fun hi => (h₀ _).band hS (h₀ _) (fun hs => .inl ?_) (by omega)⟩
    · obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
      exact h₀ t
    · have := hij hs
      omega

/-- A tangle whose bands are not empty can be twisted at the sides of the next band; unless it is a
single crossing no crossing lies between the regions outside the sides of its last band. -/
theorem isReady_bandDrawing (hS : ∀ i ∈ S, i + 2 ∈ S) : ∀ {h : Bool} {l : List (ℕ × ℕ)}, l ≠ [] →
    (∀ b ∈ l, 0 < b.1 + b.2) → IsOneSided S h l →
      (IsReady S (bandDrawing pos h l) (bandSide (!h)) ∧
        IsReady S (bandDrawing pos h l) (bandSide (!h) + 2)) ∧
      ((∀ b, l = [b] → 1 < b.1 + b.2) → IsSpread S (bandDrawing pos h l) (bandSide h))
  | _, [], hl, _, _ => absurd rfl hl
  | h, b :: l, _, hb, ⟨hs, hl'⟩ => by
    have hb0 : 0 < b.1 + b.2 := hb b List.mem_cons_self
    have key : IsSpread S (bandDrawing pos h (b :: l)) (bandSide h) →
        IsReady S (bandDrawing pos h (b :: l)) (bandSide (!h)) ∧
          IsReady S (bandDrawing pos h (b :: l)) (bandSide (!h) + 2) := fun hs => by
      cases h
      exacts [hs.isReady.symm, hs.isReady]
    by_cases hl : l = []
    · subst hl
      obtain ⟨h₁, h₂⟩ := isReady_bandDrawing_singleton (pos := pos) hS h hs
      by_cases h1 : b.1 + b.2 = 1
      · exact ⟨⟨h₁ h1 _, h₁ h1 _⟩, fun h2 => absurd (h2 _ rfl) (by omega)⟩
      · exact ⟨key (h₂ (by omega)), fun _ => h₂ (by omega)⟩
    · have ih := (isReady_bandDrawing hS hl
        (fun b hb' => hb b (List.mem_cons_of_mem _ hb')) hl').1
      rw [Bool.not_not] at ih
      have := ih.1.band hS (pos := pos) ih.2 hs hb0
      rw [← bandDrawing_cons] at this
      exact ⟨key this, fun _ => this⟩

end FurtherTheory.Montesinos
