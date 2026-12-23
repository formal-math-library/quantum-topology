/-
Generation of tangles without boxes by the Temperley–Lieb tangles and closed loops.
-/
import Canon.Lemmas.PlanarAlgebra.Generation
import Canon.Lemmas.PlanarAlgebra.Moves
import Canon.PlanarAlgebra.FlatTangleCategory

/-!
# Generation of tangles without boxes

A planar tangle without boxes consists of strings and closed loops. If it has as many end points on
the top edge as on the bottom edge, then, up to isotopy and to closed loops, it is a product of the
Temperley–Lieb tangles `E i`. So a property of such tangles that holds for the tangles `E i`, is
stable under products, and is not changed by a closed loop, holds for all of them.

The proof moves all cups of a list of slices above all caps. A cap above a cup either passes it, or
forms a zigzag or a closed loop with it. A list whose cups are above its caps is a product of
Temperley–Lieb tangles by induction on its length.

## Main results

* `Published.Links.FlatTangles.IsFlatFamily`: the stability properties.
* `Published.Links.FlatTangles.IsFlatFamily.mem`: a stable property holds for every tangle without
  boxes.
-/

namespace Published.Links.FlatTangles

open PlanarAlgebraB PlanarAlgebraB.Generation

/-- A property `C` of tangles without boxes, with as many end points on the top edge as on the
bottom edge, is a flat family when it holds for the identity tangles and the Temperley–Lieb tangles,
is stable under products, and holds for a tangle exactly when it holds for the tangle with a closed
loop added anywhere. -/
structure IsFlatFamily (C : ∀ k, TangleB NoLabel false k k → Prop) : Prop where
  one : ∀ k, C k 1
  mul : ∀ (k : ℕ) (S S' : TangleB NoLabel false k k), C k S → C k S' → C k (S * S')
  jonesE : ∀ k i : ℕ, 1 ≤ i → i + 1 ≤ k → C k (TangleB.jonesE k i)
  loop_iff : ∀ {k c i : ℕ} {u v : List (Slice NoLabel)}, Valid false k u c → Valid false c v k →
    i ≤ c → ∀ (h : Valid false k (u ++ v) k)
      (h' : Valid false k (u ++ [Slice.cap i, Slice.cup i] ++ v) k),
      C k (TangleB.ofWord _ h') ↔ C k (TangleB.ofWord _ h)

/-- A closed loop with `i` strings on its left fits below a row of `c ≥ i` end points. -/
theorem valid_cap_cup {s : Bool} {c i : ℕ} (hi : i ≤ c) :
    Valid s c ([Slice.cap i, Slice.cup i] : List (Slice NoLabel)) c := by
  refine ⟨hi, ?_, ?_⟩
  · show i + 2 ≤ c - 0 + 2
    omega
  · show c - 0 + 2 - 2 + 0 = c
    omega

/-- Every cup of a list removes two end points, and every cap adds two. -/
theorem add_length_of_valid_cups_caps {s : Bool} {c d : ℕ} (p q : List ℕ)
    (h : Valid s c (p.map Slice.cup ++ q.map Slice.cap : List (Slice NoLabel)) d) :
    c + 2 * q.length = d + 2 * p.length := by
  induction p generalizing c with
  | nil =>
    induction q generalizing c with
    | nil => exact h
    | cons j q ih =>
      have h1 : c - 0 + 2 + 2 * q.length = d + 2 * 0 := ih h.2
      simp only [List.length_cons, List.length_nil]
      omega
  | cons i p ih =>
    have h1 : c - 2 + 0 + 2 * q.length = d + 2 * p.length := ih h.2
    have h2 : i + 2 ≤ c := h.1
    rw [List.length_cons]
    omega

/-- In every valid list of slices that contains `w'` between rows of `c` and `d` end points, the
list `w'` may be replaced by `w` without losing the property `C`. -/
def Replaces (C : ∀ k, TangleB NoLabel false k k → Prop) (c d : ℕ) (w w' : List (Slice NoLabel)) :
    Prop :=
  ∀ ⦃k : ℕ⦄ ⦃u v : List (Slice NoLabel)⦄, Valid false k u c → Valid false d v k →
    Holds C k (u ++ w' ++ v) → Holds C k (u ++ w ++ v)

section replaces

variable {C : ∀ k, TangleB NoLabel false k k → Prop} {c d : ℕ}

/-- A list of slices may be replaced by itself. -/
theorem Replaces.refl (C : ∀ k, TangleB NoLabel false k k → Prop) (c d : ℕ)
    (w : List (Slice NoLabel)) : Replaces C c d w w :=
  fun _ _ _ _ _ h => h

/-- Two replacements can be made one after the other. -/
theorem Replaces.trans {w w' w'' : List (Slice NoLabel)} (h : Replaces C c d w w')
    (h' : Replaces C c d w' w'') : Replaces C c d w w'' :=
  fun _ _ _ hu hv hw => h hu hv (h' hu hv hw)

/-- A list of slices may be replaced by an isotopic one. -/
theorem Replaces.of_isotopic {w w' : List (Slice NoLabel)} (h : IsotopicB false c d w' w) :
    Replaces C c d w w' :=
  fun _ _ _ hu hv hw => hw.of_isotopic ((h.append_left hu).append_right hv)

/-- A replacement can be made inside a longer list of slices. -/
theorem Replaces.context {c' d' : ℕ} {w w' u v : List (Slice NoLabel)} (h : Replaces C c d w w')
    (hu : Valid false c' u c) (hv : Valid false d v d') :
    Replaces C c' d' (u ++ w ++ v) (u ++ w' ++ v) := by
  intro k u' v' hu' hv' hw
  have e : ∀ x : List (Slice NoLabel), u' ++ (u ++ x ++ v) ++ v' = (u' ++ u) ++ x ++ (v ++ v') :=
    fun x => by simp
  rw [e] at hw ⊢
  exact h (hu'.append hu) (hv.append hv') hw

end replaces

namespace IsFlatFamily

variable {C : ∀ k, TangleB NoLabel false k k → Prop} (hC : IsFlatFamily C)

include hC

/-- The property holds for a concatenation of two lists of slices. -/
theorem holds_append {k : ℕ} {w w' : List (Slice NoLabel)} (hw : Holds C k w)
    (hw' : Holds C k w') : Holds C k (w ++ w') :=
  ⟨hw.1.append hw'.1, hC.mul k _ _ hw.2 hw'.2⟩

/-- A closed loop may be removed from a list of slices. -/
theorem replaces_nil {c i : ℕ} (hi : i ≤ c) : Replaces C c c [] [Slice.cap i, Slice.cup i] := by
  intro k u v hu hv hw
  have h : Valid false k (u ++ [] ++ v) k := by simpa using hu.append hv
  refine ⟨h, ?_⟩
  have h1 : Valid false k (u ++ v) k := hu.append hv
  have h2 := (hC.loop_iff hu hv hi h1 hw.1).1 hw.2
  have e : TangleB.ofWord (u ++ [] ++ v) h = TangleB.ofWord (u ++ v) h1 :=
    congrArg (Quot.mk _) (Subtype.ext (by simp))
  rwa [e]

/-- A closed loop may be put into a list of slices. -/
theorem replaces_loop {c i : ℕ} (hi : i ≤ c) : Replaces C c c [Slice.cap i, Slice.cup i] [] := by
  intro k u v hu hv hw
  have h' := (hu.append (valid_cap_cup hi)).append hv
  have h1 : Valid false k (u ++ v) k := hu.append hv
  refine ⟨h', (hC.loop_iff hu hv hi h1 h').2 ?_⟩
  have e : TangleB.ofWord (u ++ [] ++ v) hw.1 = TangleB.ofWord (u ++ v) h1 :=
    congrArg (Quot.mk _) (Subtype.ext (by simp))
  rw [← e]
  exact hw.2

/-- A cup above a cap at the same place is a Temperley–Lieb tangle. -/
theorem holds_cup_cap_self {N i : ℕ} (h : i + 2 ≤ N) : Holds C N [Slice.cup i, Slice.cap i] := by
  have h' := hC.jonesE N (i + 1) (by omega) (by omega)
  unfold TangleB.jonesE at h'
  rw [dif_pos ⟨by omega, by omega⟩] at h'
  exact ⟨valid_cup_cap false h, h'⟩

/-- A cup above a cap is a product of Temperley–Lieb tangles. -/
theorem holds_cup_cap {N i j : ℕ} (hi : i + 2 ≤ N) (hj : j + 2 ≤ N) :
    Holds C N [Slice.cup i, Slice.cap j] := by
  rcases Nat.le_total i j with hij | hij
  · induction j, hij using Nat.le_induction with
    | base => exact hC.holds_cup_cap_self hi
    | succ j _ ih =>
      have h := hC.holds_append (ih (by omega)) (hC.holds_cup_cap_self hj)
      exact h.of_isotopic (IsotopicB.of_snake (u := [Slice.cup i]) (v := [Slice.cap (j + 1)])
        (l := [Slice.cap j, Slice.cup (j + 1)]) ⟨j, Or.inl rfl⟩ h.1)
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    induction d generalizing j with
    | zero => exact hC.holds_cup_cap_self hj
    | succ d ih =>
      have e : j + (d + 1) = j + 1 + d := by omega
      rw [e] at hi hij ⊢
      have h := hC.holds_append (ih (j := j + 1) (by omega) hi (by omega))
        (hC.holds_cup_cap_self hj)
      exact h.of_isotopic (IsotopicB.of_snake (u := [Slice.cup (j + 1 + d)]) (v := [Slice.cap j])
        (l := [Slice.cap (j + 1), Slice.cup j]) ⟨j, Or.inr rfl⟩ h.1)

/-- A cap above a list of cups: up to isotopy and closed loops, the cap lies below the cups or has
disappeared. -/
theorem exists_replaces_cap_cups (i : ℕ) (p : List ℕ) {c d : ℕ}
    (h : Valid false c (Slice.cap i :: p.map Slice.cup : List (Slice NoLabel)) d) :
    ∃ p' q' : List ℕ,
      Valid false c (p'.map Slice.cup ++ q'.map Slice.cap : List (Slice NoLabel)) d ∧
        Replaces C c d (Slice.cap i :: p.map Slice.cup)
          (p'.map Slice.cup ++ q'.map Slice.cap) := by
  induction p generalizing i c with
  | nil => exact ⟨[], [i], h, Replaces.refl C c d _⟩
  | cons j p ih =>
    obtain ⟨hi, hj, hp⟩ := h
    have hi' : i ≤ c := hi
    have hj' : j + 2 ≤ c - 0 + 2 := hj
    have hp' : Valid false c (p.map Slice.cup : List (Slice NoLabel)) d := by
      have e : c - 0 + 2 - 2 + 0 = c := by omega
      rw [← e]
      exact hp
    have hv : Valid false c (Slice.cap i :: (j :: p).map Slice.cup : List (Slice NoLabel)) d :=
      ⟨hi, hj, hp⟩
    rcases Nat.lt_trichotomy i j with hij | rfl | hij
    · rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hij) with rfl | hij'
      · -- a zigzag
        refine ⟨p, [], by simpa using hp', Replaces.of_isotopic ?_⟩
        have h1 := (IsotopicB.of_snake (u := []) (v := p.map Slice.cup)
          (l := [Slice.cap i, Slice.cup (i + 1)]) ⟨i, Or.inl rfl⟩ hv).symm
        simpa using h1
      · -- the cup passes the cap on the right
        obtain ⟨e, rfl⟩ : ∃ e, j = i + 2 + e := ⟨j - i - 2, by omega⟩
        have h1 := IsotopicB.of_exchange (u := []) (v := p.map Slice.cup)
          (l := [Slice.cap i, Slice.cup (i + 2 + e)]) (l' := [Slice.cup (i + e), Slice.cap i])
          ⟨Slice.cap i, Sum.inl false, e, rfl, rfl⟩ hv
        have hv1 := (IsotopicB.valid_iff h1).1 hv
        obtain ⟨p', q', hpq, hr⟩ := ih i hv1.2
        refine ⟨(i + e) :: p', q', ⟨hv1.1, hpq⟩, (Replaces.of_isotopic h1.symm).trans ?_⟩
        have h2 := hr.context (u := [Slice.cup (i + e)]) (v := []) (c' := c) ⟨hv1.1, rfl⟩ rfl
        simpa using h2
    · -- a closed loop
      refine ⟨p, [], by simpa using hp', ?_⟩
      have h1 := (hC.replaces_loop hi').context (u := []) (v := p.map Slice.cup) (c' := c) rfl hp'
      simpa using h1
    · rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hij) with rfl | hij'
      · -- a zigzag
        refine ⟨p, [], by simpa using hp', Replaces.of_isotopic ?_⟩
        have h1 := (IsotopicB.of_snake (u := []) (v := p.map Slice.cup)
          (l := [Slice.cap (j + 1), Slice.cup j]) ⟨j, Or.inr rfl⟩ hv).symm
        simpa using h1
      · -- the cup passes the cap on the left
        obtain ⟨e, rfl⟩ : ∃ e, i = j + 2 + e := ⟨i - j - 2, by omega⟩
        have hv1 : Valid false c
            (([] : List (Slice NoLabel)) ++ [Slice.cup j, Slice.cap (j + e)] ++ p.map Slice.cup)
            d := by
          refine ⟨?_, ?_, ?_⟩
          · show j + 2 ≤ c
            omega
          · show j + e ≤ c - 2 + 0
            omega
          · have e1 : c - 2 + 0 - 0 + 2 = c := by omega
            show Valid false (c - 2 + 0 - 0 + 2) (p.map Slice.cup : List (Slice NoLabel)) d
            rw [e1]
            exact hp'
        have h1 := IsotopicB.of_exchange (u := []) (v := p.map Slice.cup)
          (l := [Slice.cup j, Slice.cap (j + e)]) (l' := [Slice.cap (j + 2 + e), Slice.cup j])
          ⟨Slice.cup j, Sum.inl true, e, rfl, rfl⟩ hv1
        obtain ⟨p', q', hpq, hr⟩ := ih (j + e) hv1.2
        refine ⟨j :: p', q', ⟨hv1.1, hpq⟩, (Replaces.of_isotopic h1).trans ?_⟩
        have h2 := hr.context (u := [Slice.cup j]) (v := []) (c' := c) ⟨hv1.1, rfl⟩ rfl
        simpa using h2

/-- Up to isotopy and closed loops, the cups of a list of slices lie above its caps. -/
theorem exists_replaces (w : List (Slice NoLabel)) {c d : ℕ} (h : Valid false c w d) :
    ∃ p q : List ℕ, Valid false c (p.map Slice.cup ++ q.map Slice.cap : List (Slice NoLabel)) d ∧
      Replaces C c d w (p.map Slice.cup ++ q.map Slice.cap) := by
  induction w generalizing c with
  | nil => exact ⟨[], [], h, Replaces.refl C c d _⟩
  | cons g w ih =>
    obtain ⟨hg, hw⟩ := h
    obtain ⟨p, q, hpq, hr⟩ := ih hw
    have h1 : Replaces C c d (g :: w) (g :: (p.map Slice.cup ++ q.map Slice.cap)) := by
      simpa using hr.context (u := [g]) (v := []) (c' := c) ⟨hg, rfl⟩ rfl
    rcases g with ⟨i, (_ | _) | x⟩
    · exact ⟨i :: p, q, ⟨hg, hpq⟩, h1⟩
    · obtain ⟨e, hp, hq⟩ := hpq.of_append
      obtain ⟨p', q', hpq', hr'⟩ := hC.exists_replaces_cap_cups i p (c := c) (d := e) ⟨hg, hp⟩
      refine ⟨p', q' ++ q, ?_, ?_⟩
      · rw [List.map_append, ← List.append_assoc]
        exact hpq'.append hq
      · have h2 : Replaces C c d (Slice.cap i :: (p.map Slice.cup ++ q.map Slice.cap))
            (p'.map Slice.cup ++ (q' ++ q).map Slice.cap) := by
          simpa using hr'.context (u := []) (v := q.map Slice.cap) (c' := c) rfl hq
        exact h1.trans h2
    · exact x.2.elim

/-- The property holds for a list of slices whose cups lie above its caps, with any number of
further strings on its right. -/
theorem holds_cups_caps (p q : List ℕ) {k : ℕ}
    (h : Valid false k (p.map Slice.cup ++ q.map Slice.cap : List (Slice NoLabel)) k) (m : ℕ) :
    Holds C (k + m) (p.map Slice.cup ++ q.map Slice.cap) := by
  have hlen := add_length_of_valid_cups_caps p q h
  induction p generalizing q k m with
  | nil =>
    rw [List.length_nil] at hlen
    obtain rfl : q = [] := List.eq_nil_of_length_eq_zero (by omega)
    exact ⟨rfl, hC.one _⟩
  | cons i p ih =>
    rcases List.eq_nil_or_concat q with rfl | ⟨q, j, rfl⟩
    · simp only [List.length_cons, List.length_nil] at hlen
      omega
    · have e : (i :: p).map Slice.cup ++ (q.concat j).map Slice.cap =
          Slice.cup i :: (p.map Slice.cup ++ q.map Slice.cap ++
            ([Slice.cap j] : List (Slice NoLabel))) := by simp
      rw [e] at h ⊢
      obtain ⟨hi, hM⟩ := h
      obtain ⟨c, hM, hj, hc⟩ := hM.of_append
      have hi' : i + 2 ≤ k := hi
      have hj' : j ≤ c := hj
      have hc' : c - 0 + 2 = k := hc
      obtain rfl : k = c + 2 := by omega
      have hM' : Valid false c (p.map Slice.cup ++ q.map Slice.cap : List (Slice NoLabel)) c := hM
      have h0 := ih q hM' (m + 2) (add_length_of_valid_cups_caps p q hM')
      have e1 : c + (m + 2) = c + 2 + m := by omega
      rw [e1] at h0
      -- put the inner list between two products of Temperley–Lieb tangles
      have h1 := hC.holds_append (hC.holds_append
        (hC.holds_cup_cap (N := c + 2 + m) (i := i) (j := c) (by omega) (by omega)) h0)
        (hC.holds_cup_cap (N := c + 2 + m) (i := c) (j := j) (by omega) (by omega))
      -- the cup on the right of the inner list moves above it and forms a loop with the cap there
      have h2 : Holds C (c + 2 + m) ([Slice.cup i, Slice.cap c] ++
          (p.map Slice.cup ++ q.map Slice.cap ++ [(c + 0, Sum.inl false)]) ++ [Slice.cap j]) :=
        h1.of_eq (by simp [Slice.cup])
      have h3 := (h2.of_isotopic (IsotopicB.block_up_zero hM' 0 _ _ _ h2.1)).of_eq
        (w' := [Slice.cup i] ++ [Slice.cap c, Slice.cup c] ++
          (p.map Slice.cup ++ q.map Slice.cap ++ [Slice.cap j])) (by simp [Slice.cup])
      have hu : Valid false (c + 2 + m) ([Slice.cup i] : List (Slice NoLabel)) (c + m) := by
        refine ⟨?_, ?_⟩
        · show i + 2 ≤ c + 2 + m
          omega
        · show c + 2 + m - 2 + 0 = c + m
          omega
      have hv : Valid false (c + m) (p.map Slice.cup ++ q.map Slice.cap ++ [Slice.cap j] :
          List (Slice NoLabel)) (c + 2 + m) := by
        refine (hM'.add_right m).append ⟨?_, ?_⟩
        · show j ≤ c + m
          omega
        · show c + m - 0 + 2 = c + 2 + m
          omega
      exact (hC.replaces_nil (c := c + m) (i := c) (by omega) hu hv h3).of_eq (by simp)

end IsFlatFamily

/-- **Generation of tangles without boxes.** A property of tangles without boxes that holds for the
identity tangles and the Temperley–Lieb tangles, is stable under products, and is not changed by a
closed loop, holds for every tangle without boxes with as many end points on the top edge as on the
bottom edge. -/
theorem IsFlatFamily.mem {C : ∀ k, TangleB NoLabel false k k → Prop} (hC : IsFlatFamily C) (k : ℕ)
    (S : TangleB NoLabel false k k) : C k S := by
  obtain ⟨w, h, rfl⟩ := S.exists_ofWord
  obtain ⟨p, q, hpq, hr⟩ := hC.exists_replaces w h
  have h1 := hr (u := []) (v := []) rfl rfl (by simpa using hC.holds_cups_caps p q hpq 0)
  rw [List.nil_append, List.append_nil] at h1
  exact h1.2

end Published.Links.FlatTangles
