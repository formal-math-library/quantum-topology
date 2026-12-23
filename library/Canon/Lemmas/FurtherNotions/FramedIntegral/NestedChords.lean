/-
Chord diagrams on a circle whose chords are nested: the powers of the diagram with one chord.
-/
import Canon.ChordDiagram.ExpTheta
import Canon.Lemmas.ChordDiagram.Deframing
import Canon.Lemmas.ChordDiagram.EndpointsOrder

/-!
# Nested chords on a circle

Suppose that the feet of one chord of a configuration on a circle lie outside an interval of
coordinates that holds the feet of all the other chords. Then this chord is isolated, and modulo
the four-term relations the diagram is the product of the diagram `Θ` with one chord and the
diagram of the other chords. By induction a configuration of `m` chords, each outside an interval
that holds the feet of the chords before it, has the class `Θ ^ m`.

## Main results

* `ComparisonTheorems.FramedIntegral.of_ofEndpoints_last`: an outermost last chord is a factor `Θ`.
* `ComparisonTheorems.FramedIntegral.of_ofEndpoints_nested`: `m` nested chords give `Θ ^ m`.
-/

noncomputable section

namespace ComparisonTheorems.FramedIntegral

open ChordDiagram

variable {m : ℕ}

/-- The list of all feet of `m + 1` chords: the feet of the first `m` chords and the two feet of
the last one. -/
theorem allFeet_succ (m : ℕ) :
    ((List.finRange (m + 1)).flatMap fun j => [(j, false), (j, true)]) =
      ((List.finRange m).flatMap fun j => [(j, false), (j, true)]).map (Prod.map Fin.castSucc id) ++
        [(Fin.last m, false), (Fin.last m, true)] := by
  rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_map, List.map_flatMap]
  simp

/-- A list whose members all have the name `c` gives, sorted in any way, the same word. -/
theorem map_insertionSort_const {α : Type*} (r : α → α → Prop) [DecidableRel r] (l : List α)
    (g : α → ℕ) {c : ℕ} (h : ∀ x ∈ l, g x = c) :
    (l.insertionSort r).map g = l.map fun _ => c := by
  rw [List.map_congr_left fun x hx => h x ((List.mem_insertionSort r).1 hx), List.map_const',
    List.map_const', List.length_insertionSort]

/-- The word of a configuration of `m + 1` chords on a circle whose last chord has its feet outside
the interval `(a, b)` that holds the other feet: the letter `m` for every foot of the last chord
before the interval, the word of the other chords, and the letter `m` for every foot behind it. -/
theorem endpointWords_last (e : Fin (m + 1) → Bool → Fin 1 × ℝ) {a b : ℝ} (hab : a < b)
    (hin : ∀ (j : Fin m) s, a < (e j.castSucc s).2 ∧ (e j.castSucc s).2 < b)
    (hout : ∀ s, (e (Fin.last m) s).2 ≤ a ∨ b ≤ (e (Fin.last m) s).2) :
    endpointWords e 0 =
      ([false, true].filter fun s => decide ((e (Fin.last m) s).2 ≤ a)).map (fun _ => m) ++
        endpointWords (fun j : Fin m => e j.castSucc) 0 ++
          ([false, true].filter fun s => decide (b ≤ (e (Fin.last m) s).2)).map (fun _ => m) := by
  set L' := (List.finRange m).flatMap fun j : Fin m => [(j, false), (j, true)]
  set M := L'.map (Prod.map (Fin.castSucc : Fin m → Fin (m + 1)) (id : Bool → Bool)) with hM
  set F := [(Fin.last m, false), (Fin.last m, true)] with hF
  set p : Fin (m + 1) × Bool → Bool := fun x => decide (b ≤ (e x.1 x.2).2) with hp
  set q : Fin (m + 1) × Bool → Bool := fun x => decide (a < (e x.1 x.2).2) with hq
  have hMp : ∀ x ∈ M, p x = false ∧ q x = true := by
    intro x hx
    obtain ⟨⟨j, s⟩, -, rfl⟩ := List.mem_map.1 hx
    exact ⟨by simpa [hp] using (hin j s).2, by simpa [hq] using (hin j s).1⟩
  have hFs : ∀ x ∈ F, ∃ s, x = (Fin.last m, s) := by
    intro x hx
    simp only [hF, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> exact ⟨_, rfl⟩
  have hFp : ∀ x ∈ F, q x = p x := by
    intro x hx
    obtain ⟨s, rfl⟩ := hFs x hx
    refine decide_eq_decide.2 ?_
    rcases hout s with h | h
    · exact ⟨fun h' => absurd h' (not_lt.2 h), fun h' => absurd (h'.trans h) (not_le.2 hab)⟩
    · exact ⟨fun _ => h, fun _ => hab.trans_le h⟩
  have hall : ((List.finRange (m + 1)).flatMap fun j => [(j, false), (j, true)]).filter
      (fun x => decide ((e x.1 x.2).1 = 0)) = M ++ F := by
    rw [List.filter_eq_self.2 fun x _ => decide_eq_true (Subsingleton.elim _ _)]
    exact allFeet_succ m
  have hall' : L'.filter (fun x => decide ((e x.1.castSucc x.2).1 = 0)) = L' :=
    List.filter_eq_self.2 fun x _ => decide_eq_true (Subsingleton.elim _ _)
  have h1 := insertionSort_eq_append
    (fun x y : Fin (m + 1) × Bool => (e x.1 x.2).2 ≤ (e y.1 y.2).2) p (M ++ F)
    fun x _ y _ hx hy => by
      have hx' : (e x.1 x.2).2 < b := by simpa [hp] using hx
      have hy' : b ≤ (e y.1 y.2).2 := by simpa [hp] using hy
      exact ⟨(hx'.trans_le hy').le, not_le.2 (hx'.trans_le hy')⟩
  have h2 := insertionSort_eq_append
    (fun x y : Fin (m + 1) × Bool => (e x.1 x.2).2 ≤ (e y.1 y.2).2) q
    ((M ++ F).filter fun x => !p x) fun x _ y _ hx hy => by
      have hx' : (e x.1 x.2).2 ≤ a := by simpa [hq] using hx
      have hy' : a < (e y.1 y.2).2 := by simpa [hq] using hy
      exact ⟨(hx'.trans_lt hy').le, not_le.2 (hx'.trans_lt hy')⟩
  have e1 : (M ++ F).filter p = F.filter p := by
    rw [List.filter_append, List.filter_eq_nil_iff.2 fun x hx => by rw [(hMp x hx).1]; decide,
      List.nil_append]
  have e2 : ((M ++ F).filter fun x => !p x).filter q = M := by
    rw [List.filter_filter, List.filter_append, List.filter_eq_self.2 fun x hx => by
      rw [(hMp x hx).1, (hMp x hx).2]; rfl, List.filter_eq_nil_iff.2 fun x hx => by
      rw [hFp x hx, Bool.and_not_self]; decide, List.append_nil]
  have e3 : ((M ++ F).filter fun x => !p x).filter (fun x => !q x) = F.filter fun x => !q x := by
    rw [List.filter_filter, List.filter_append, List.filter_eq_nil_iff.2 fun x hx => by
      rw [(hMp x hx).2]; simp, List.nil_append]
    exact List.filter_congr fun x hx => by rw [hFp x hx, Bool.and_self]
  have hname : ∀ x ∈ F, ((x.1 : Fin (m + 1)) : ℕ) = m := by
    intro x hx
    obtain ⟨s, rfl⟩ := hFs x hx
    rfl
  have hMs : (M.insertionSort fun x y => (e x.1 x.2).2 ≤ (e y.1 y.2).2).map
      (fun x => (x.1 : ℕ)) =
      (L'.insertionSort fun x y => (e x.1.castSucc x.2).2 ≤ (e y.1.castSucc y.2).2).map
        fun x => (x.1 : ℕ) := by
    have h := List.map_insertionSort
      (fun x y : Fin m × Bool => (e x.1.castSucc x.2).2 ≤ (e y.1.castSucc y.2).2)
      (fun x y : Fin (m + 1) × Bool => (e x.1 x.2).2 ≤ (e y.1 y.2).2)
      (Prod.map Fin.castSucc id) L' fun _ _ _ _ => Iff.rfl
    rw [hM, ← h, List.map_map]
    rfl
  have hFm : ∀ (u : Fin (m + 1) × Bool → Bool), (F.filter u).map (fun _ => m) =
      ([false, true].filter fun s => u (Fin.last m, s)).map fun _ => m := by
    intro u
    have : F = [false, true].map fun s => (Fin.last m, s) := rfl
    rw [this, List.filter_map, List.map_map]
    rfl
  have hq' : (fun s => !q (Fin.last m, s)) = fun s => decide ((e (Fin.last m) s).2 ≤ a) := by
    funext s
    rw [hq, ← decide_not]
    exact decide_eq_decide.2 not_lt
  unfold endpointWords
  rw [hall, hall', h1, h2, e1, e2, e3, List.map_append, List.map_append, hMs,
    map_insertionSort_const _ _ _ fun x hx => hname x (List.mem_filter.1 hx).1,
    map_insertionSort_const _ _ _ fun x hx => hname x (List.mem_filter.1 hx).1, hFm, hFm,
    hq']

/-- **An outermost chord is a factor.** If the last of `m + 1` chords on a circle has its feet
outside an interval of coordinates that holds all the other feet, then modulo the four-term
relations the diagram is the product of the diagram `Θ` with one chord and the diagram of the other
chords. -/
theorem of_ofEndpoints_last (e : Fin (m + 1) → Bool → Fin 1 × ℝ) {a b : ℝ} (hab : a < b)
    (hin : ∀ (j : Fin m) s, a < (e j.castSucc s).2 ∧ (e j.castSucc s).2 < b)
    (hout : ∀ s, (e (Fin.last m) s).2 ≤ a ∨ b ≤ (e (Fin.last m) s).2) :
    Space.of ℂ (ofEndpoints e) =
      Space.of ℂ theta * Space.of ℂ (ofEndpoints fun j : Fin m => e j.castSucc) := by
  set W := endpointWords (fun j : Fin m => e j.castSucc) 0 with hW
  have hm : m ∉ W := by
    intro h
    rw [hW] at h
    unfold endpointWords at h
    obtain ⟨x, -, hx⟩ := List.mem_map.1 h
    exact absurd hx x.1.2.ne
  have key : ∀ {n : ℕ} (f : Fin n → Bool → Fin 1 × ℝ),
      Space.of ℂ (ofEndpoints f) = Space.ofWords ℂ fun _ : Fin 1 => endpointWords f 0 := by
    intro n f
    have hf : (fun _ : Fin 1 => endpointWords f 0) = endpointWords f :=
      funext fun c => by rw [Subsingleton.elim c 0]
    rw [hf, Space.ofWords_of_isCode ℂ (isCode_endpointWords f)]
    rfl
  rw [key, key, endpointWords_last e hab hin hout, ← hW]
  have hr : (fun s => decide (b ≤ (e (Fin.last m) s).2)) =
      fun s => !decide ((e (Fin.last m) s).2 ≤ a) := by
    funext s
    rw [← decide_not]
    exact decide_eq_decide.2
      ⟨fun h h' => absurd (h.trans h') (not_le.2 hab), fun h => (hout s).resolve_left h⟩
  have hlast : Space.ofWords ℂ (fun _ : Fin 1 => W ++ [m, m]) =
      Space.of ℂ theta * Space.ofWords ℂ fun _ : Fin 1 => W := by
    have h := Space.ofWords_append_cons_cons ℂ W [] hm List.not_mem_nil
    rw [List.append_nil] at h
    exact h
  have hword : Space.ofWords ℂ (fun _ : Fin 1 => [m] ++ W ++ [m]) =
      Space.of ℂ theta * Space.ofWords ℂ fun _ : Fin 1 => W := by
    rw [← hlast]
    refine Space.ofWords_of_isRotated ℂ fun _ => ?_
    have := List.isRotated_append (l := W ++ [m]) (l' := [m])
    simpa using this
  rw [hr]
  by_cases h0 : (e (Fin.last m) false).2 ≤ a <;> by_cases h1 : (e (Fin.last m) true).2 ≤ a <;>
    simp only [List.filter_cons, List.filter_nil, h0, h1, decide_true, decide_false, Bool.not_true,
      Bool.not_false, if_true, if_false, Bool.false_eq_true, List.map_cons, List.map_nil]
  · rw [List.append_nil]
    exact Space.ofWords_append_cons_cons ℂ [] W List.not_mem_nil hm
  · exact hword
  · exact hword
  · rw [List.nil_append]
    exact hlast

/-- **Nested chords.** If both feet of the `j`-th of `m` chords on a circle lie at the distance
`r j` from a point `c`, for an increasing sequence of positive numbers `r j`, then modulo the
four-term relations the diagram is the power `Θ ^ m` of the diagram with one chord. -/
theorem of_ofEndpoints_nested (e : Fin m → Bool → Fin 1 × ℝ) (c : ℝ) (r : Fin m → ℝ)
    (hr : StrictMono r) (h0 : ∀ j, 0 < r j) (h : ∀ j s, |(e j s).2 - c| = r j) :
    Space.of ℂ (ofEndpoints e) = Space.of ℂ theta ^ m := by
  induction m with
  | zero =>
    have hz : ofEndpoints e = OnCircles.mk (fun _ => []) isCode_empty := by
      unfold ofEndpoints
      congr 1
    rw [hz, pow_zero, Space.one_eq_of]
  | succ m ih =>
    rw [of_ofEndpoints_last e (a := c - r (Fin.last m)) (b := c + r (Fin.last m))
      (by linarith [h0 (Fin.last m)]) (fun j s => ?_) (fun s => ?_),
      ih (fun j => e j.castSucc) (fun j => r j.castSucc) (fun i j hij => hr hij)
        (fun j => h0 _) fun j s => h _ s, pow_succ']
    · have h1 := hr (Fin.castSucc_lt_last j)
      rw [← h j.castSucc s, abs_lt] at h1
      constructor <;> linarith [h1.1, h1.2]
    · rcases abs_cases ((e (Fin.last m) s).2 - c) with h1 | h1
      · right
        linarith [h (Fin.last m) s, h1.1]
      · left
        linarith [h (Fin.last m) s, h1.1]

end ComparisonTheorems.FramedIntegral

end
