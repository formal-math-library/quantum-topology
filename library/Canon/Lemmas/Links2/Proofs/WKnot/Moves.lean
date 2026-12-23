import Canon.Lemmas.Links2.Proofs.WKnot.GaussDiagram
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Data.Int.Order.Units

/-!
# The moves of long w-knot diagrams: the two versions agree

The elementary steps `Canon.FiniteType.WKnot.GaussDiagram.Step` between the Gauss diagrams of the
proofs and the official moves `WKnot.WMove` generate the same equivalence, so the long w-knots of
the two versions are the same.

## Main definitions and results

* `Published2.Links.WKnot.mk_toLong_eq_of_step`: a step does not change the official long w-knot.
* `Published2.Links.WKnot.isStep_of_wMove`: every official move comes from a step.
* `Published2.Links.WKnot.longWKnotEquiv`: the long w-knots of the two versions.
-/

namespace Published2.Links.WKnot

open List
open Canon.FiniteType.WKnot (GaussDiagram ArrowEnd EndPoint insertAt)
open _root_.WKnot (LongGaussDiagram Valid Adjacent swapLetters deleteArrow triangleSwap orderSign
  R1sMove R2Move R3Move OCMove WMove)

/-! ### Three places of a word -/

section Fill

variable {α β : Type*}

/-- A word with three marked places filled by given words. -/
def fill (outer : Fin 4 → List α) (order : Equiv.Perm (Fin 3)) (site : Fin 3 → List α) : List α :=
  outer 0 ++ site (order 0) ++ outer 1 ++ site (order 1) ++ outer 2 ++ site (order 2) ++ outer 3

theorem insertAt_eq_fill (outer : Fin 4 → List (EndPoint ℕ)) (order : Equiv.Perm (Fin 3))
    (site : Fin 3 → List (EndPoint ℕ)) : insertAt outer order site = fill outer order site := rfl

theorem map_fill (f : α → β) (outer : Fin 4 → List α) (order : Equiv.Perm (Fin 3))
    (site : Fin 3 → List α) :
    (fill outer order site).map f = fill (fun i => (outer i).map f) order
      fun i => (site i).map f := by
  simp [fill]

theorem filter_fill (p : α → Bool) (outer : Fin 4 → List α) (order : Equiv.Perm (Fin 3))
    (site : Fin 3 → List α) :
    (fill outer order site).filter p = fill (fun i => (outer i).filter p) order
      fun i => (site i).filter p := by
  simp [fill]

theorem site_infix_fill (outer : Fin 4 → List α) (order : Equiv.Perm (Fin 3))
    (site : Fin 3 → List α) (i : Fin 3) : site i <:+: fill outer order site := by
  obtain ⟨j, rfl⟩ := order.surjective i
  fin_cases j
  · exact ⟨outer 0, outer 1 ++ site (order 1) ++ outer 2 ++ site (order 2) ++ outer 3,
      by simp [fill]⟩
  · exact ⟨outer 0 ++ site (order 0) ++ outer 1, outer 2 ++ site (order 2) ++ outer 3,
      by simp [fill]⟩
  · exact ⟨outer 0 ++ site (order 0) ++ outer 1 ++ site (order 1) ++ outer 2, outer 3,
      by simp [fill]⟩

/-- A filled word is a rearrangement of its sites followed by its outer segments. -/
theorem fill_perm (outer : Fin 4 → List α) (order : Equiv.Perm (Fin 3)) (site : Fin 3 → List α) :
    fill outer order site ~
      site 0 ++ site 1 ++ site 2 ++ (outer 0 ++ outer 1 ++ outer 2 ++ outer 3) := by
  have h : ∑ i, (site (order i) : Multiset α) = ∑ i, (site i : Multiset α) :=
    Equiv.sum_comp order fun i => (site i : Multiset α)
  simp only [Fin.sum_univ_three] at h
  refine Multiset.coe_eq_coe.1 ?_
  simp only [fill, ← Multiset.coe_add]
  rw [← h]
  abel

/-- In a filled word without repetitions no letter of an outer segment lies in a site. -/
theorem notMem_site {outer : Fin 4 → List α} {order : Equiv.Perm (Fin 3)} {site : Fin 3 → List α}
    (h : (fill outer order site).Nodup) {i : Fin 4} {x : α} (hx : x ∈ outer i) (j : Fin 3) :
    x ∉ site j := by
  have h' := (nodup_append.1 ((fill_perm outer order site).nodup_iff.1 h)).2.2
  intro hj
  refine h' x ?_ x ?_ rfl
  · fin_cases j <;> simp_all
  · fin_cases i <;> simp_all

end Fill

/-! ### Steps are moves of the official diagrams -/

/-- Exchanging two neighbouring end points exchanges two letters of the signed word. -/
theorem signedWord_eq_swapLetters {D D' : GaussDiagram} {u v : List (EndPoint ℕ)}
    {e e' : EndPoint ℕ} (h : D.ends = u ++ [e, e'] ++ v) (h' : D'.ends = u ++ [e', e] ++ v)
    (hs : D'.sign = D.sign) :
    signedWord D' = swapLetters (letter D.sign e) (letter D.sign e') (signedWord D) := by
  have hw : signedWord D = u.map (letter D.sign) ++ letter D.sign e :: letter D.sign e' ::
      v.map (letter D.sign) := by
    rw [signedWord, h]
    simp
  have hnd := (valid_signedWord D).nodup
  rw [hw] at hnd ⊢
  obtain ⟨h1, h2, h3, h4, -⟩ := _root_.WKnot.nodup_pair hnd
  rw [_root_.WKnot.swapLetters_pair h1 h2 h3 h4, signedWord, h', hs]
  simp

theorem pair_infix_signedWord {D : GaussDiagram} {u v : List (EndPoint ℕ)} {e e' : EndPoint ℕ}
    (h : D.ends = u ++ [e, e'] ++ v) : [letter D.sign e, letter D.sign e'] <:+: signedWord D := by
  rw [signedWord, h]
  exact ⟨u.map (letter D.sign), v.map (letter D.sign), by simp⟩

/-- Commuting overcrossings is an official move. -/
theorem ocMove_toLong {D D' : GaussDiagram} {u v : List (EndPoint ℕ)} {a b : ℕ}
    (h : D.ends = u ++ [(a, .tail), (b, .tail)] ++ v)
    (h' : D'.ends = u ++ [(b, .tail), (a, .tail)] ++ v) (hs : D'.sign = D.sign) :
    OCMove (toLong D) (toLong D') := by
  rw [toLong, toLong, signedWord_eq_swapLetters h h' hs]
  exact _root_.WKnot.ocMove_ofWord (valid_signedWord D) (pair_infix_signedWord h)

/-- Turning a kink over is an official move. -/
theorem r1sMove_toLong {D D' : GaussDiagram} {u v : List (EndPoint ℕ)} {a : ℕ}
    (h : D.ends = u ++ [(a, .tail), (a, .head)] ++ v)
    (h' : D'.ends = u ++ [(a, .head), (a, .tail)] ++ v) (hs : D'.sign = D.sign) :
    R1sMove (toLong D) (toLong D') := by
  rw [toLong, toLong, signedWord_eq_swapLetters h h' hs]
  exact _root_.WKnot.r1sMove_ofWord (valid_signedWord D) (Or.inl (pair_infix_signedWord h))

/-- The signed word of a diagram with three marked places. -/
theorem signedWord_eq_fill {D : GaussDiagram} {outer : Fin 4 → List (EndPoint ℕ)}
    {order : Equiv.Perm (Fin 3)} {site : Fin 3 → List (EndPoint ℕ)}
    (h : D.ends = insertAt outer order site) :
    signedWord D = fill (fun i => (outer i).map (letter D.sign)) order
      fun i => (site i).map (letter D.sign) := by
  rw [signedWord, h]
  exact map_fill _ _ _ _

theorem pair_infix_of_site {D : GaussDiagram} {outer : Fin 4 → List (EndPoint ℕ)}
    {order : Equiv.Perm (Fin 3)} {site : Fin 3 → List (EndPoint ℕ)}
    (h : D.ends = insertAt outer order site) {i : Fin 3} {e e' : EndPoint ℕ}
    (hi : site i = [e, e']) : [letter D.sign e, letter D.sign e'] <:+: signedWord D := by
  rw [signedWord_eq_fill h]
  simpa [hi] using site_infix_fill (fun i => (outer i).map (letter D.sign)) order
    (fun i => (site i).map (letter D.sign)) i

/-- Removing two arrows whose four ends fill two of the sites empties these sites. -/
theorem deleteArrow_fill {ι : Type*} [DecidableEq ι] {outer : Fin 4 → List (ι ⊕ ι)}
    {order : Equiv.Perm (Fin 3)} {site : Fin 3 → List (ι ⊕ ι)} {a b : ι}
    (h : (fill outer order site).Nodup)
    (h0 : site 0 = [.inl a, .inl b] ∨ site 0 = [.inl b, .inl a])
    (h1 : site 1 = [.inr a, .inr b] ∨ site 1 = [.inr b, .inr a]) (h2 : site 2 = []) :
    deleteArrow b (deleteArrow a (fill outer order site)) = fill outer order fun _ => [] := by
  rw [deleteArrow, deleteArrow, filter_fill, filter_fill]
  congr 1
  · funext i
    rw [filter_filter, filter_eq_self]
    intro x hx
    have k0 := notMem_site h hx 0
    have k1 := notMem_site h hx 1
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases x with x | x <;>
      simp_all [_root_.WKnot.arrowOf]
  · funext i
    fin_cases i
    · rcases h0 with h0 | h0 <;> simp [h0]
    · rcases h1 with h1 | h1 <;> simp [h1]
    · simp [h2]

/-- Removing two parallel crossings of opposite signs is an official move. -/
theorem r2Move_toLong {D D' : GaussDiagram} {outer : Fin 4 → List (EndPoint ℕ)}
    {order : Equiv.Perm (Fin 3)} {a b : ℕ} {under : List (EndPoint ℕ)}
    (hu : under = [(a, .head), (b, .head)] ∨ under = [(b, .head), (a, .head)])
    (h : D.ends = insertAt outer order ![[(a, .tail), (b, .tail)], under, []])
    (h' : D'.ends = insertAt outer order ![[], [], []]) (hab : D.sign a = -D.sign b)
    (hs : D'.sign = D.sign) : R2Move (toLong D) (toLong D') := by
  have h₁ : [letter D.sign (a, .tail), letter D.sign (b, .tail)] <:+: signedWord D :=
    pair_infix_of_site h (i := 0) rfl
  have h₂ : Adjacent (signedWord D) (letter D.sign (a, .head)) (letter D.sign (b, .head)) := by
    rcases hu with rfl | rfl
    · exact Or.inl (pair_infix_of_site h (i := 1) rfl)
    · exact Or.inr (pair_infix_of_site h (i := 1) rfl)
  have hw : signedWord D' =
      deleteArrow (b, D.sign b) (deleteArrow (a, D.sign a) (signedWord D)) := by
    have hnd := (valid_signedWord D).nodup
    rw [signedWord_eq_fill h] at hnd
    rw [signedWord_eq_fill h', signedWord_eq_fill h, hs, deleteArrow_fill hnd (Or.inl rfl) ?_ rfl]
    · congr 1
      funext i
      fin_cases i <;> simp
    · exact hu.imp (fun h => by simp [h, letter]) fun h => by simp [h, letter]
  rw [toLong, toLong, hw]
  exact _root_.WKnot.r2Move_ofWord (valid_signedWord D) (by simp [hab]) (Or.inl h₁) h₂

/-- Exchanging the letters within three sites of two letters each reverses these sites. -/
theorem triangleSwap_fill {ι : Type*} [DecidableEq ι] {outer : Fin 4 → List (ι ⊕ ι)}
    {order : Equiv.Perm (Fin 3)} {site : Fin 3 → List (ι ⊕ ι)} {a b c : ι}
    (h : (fill outer order site).Nodup)
    (h0 : site 0 = [.inl a, .inl b] ∨ site 0 = [.inl b, .inl a])
    (h1 : site 1 = [.inr a, .inl c] ∨ site 1 = [.inl c, .inr a])
    (h2 : site 2 = [.inr b, .inr c] ∨ site 2 = [.inr c, .inr b]) :
    triangleSwap a b c (fill outer order site) = fill outer order fun i => (site i).reverse := by
  have hnd := (nodup_append.1 ((fill_perm outer order site).nodup_iff.1 h)).1
  have hne : a ≠ b ∧ b ≠ c ∧ a ≠ c := by
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
      rw [h0, h1, h2] at hnd <;> simp at hnd <;> tauto
  obtain ⟨hab, hbc, hac⟩ := hne
  rw [triangleSwap, swapLetters, swapLetters, swapLetters, map_map, map_map, map_fill]
  congr 1
  · funext i
    conv_rhs => rw [← List.map_id (outer i)]
    refine map_congr_left fun x hx => ?_
    have k0 := notMem_site h hx 0
    have k1 := notMem_site h hx 1
    have k2 := notMem_site h hx 2
    have m0 : x ≠ .inl a ∧ x ≠ .inl b := by rcases h0 with h0 | h0 <;> simp_all
    have m1 : x ≠ .inr a ∧ x ≠ .inl c := by rcases h1 with h1 | h1 <;> simp_all
    have m2 : x ≠ .inr b ∧ x ≠ .inr c := by rcases h2 with h2 | h2 <;> simp_all
    simp [Equiv.swap_apply_of_ne_of_ne, m0, m1, m2]
  · funext i
    fin_cases i
    · rcases h0 with h0 | h0 <;> simp [h0, Equiv.swap_apply_def, hbc, hac]
    · rcases h1 with h1 | h1 <;> simp [h1, Equiv.swap_apply_def, hab, hac, hac.symm, hbc.symm]
    · rcases h2 with h2 | h2 <;> simp [h2, Equiv.swap_apply_def, hab.symm, hac.symm]

/-- The sign that says in which order two letters stand next to each other. -/
theorem orderSign_of_pair {ι : Type*} [DecidableEq ι] {w : List (ι ⊕ ι)} (hw : w.Nodup)
    {x y : ι ⊕ ι} {s : ℤˣ} (h : (if s = 1 then [x, y] else [y, x]) <:+: w) :
    orderSign w x y = s := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · exact if_pos (by simpa using h)
  · exact if_neg (_root_.WKnot.not_pair_infix_symm hw (by simpa using h))

theorem adjacent_of_pair {ι : Type*} [DecidableEq ι] {w : List (ι ⊕ ι)} {x y : ι ⊕ ι} {s : ℤˣ}
    (h : (if s = 1 then [x, y] else [y, x]) <:+: w) : Adjacent w x y := by
  split_ifs at h
  · exact Or.inl h
  · exact Or.inr h

/-- Moving a strand across a crossing is an official move. -/
theorem r3Move_toLong {D D' : GaussDiagram} {outer : Fin 4 → List (EndPoint ℕ)}
    {order : Equiv.Perm (Fin 3)} {a b c : ℕ} {top middle bottom : List (EndPoint ℕ)}
    (ht : top = if D.sign a = D.sign b then [(a, .tail), (b, .tail)] else [(b, .tail), (a, .tail)])
    (hm : middle =
      if D.sign a = D.sign c then [(a, .head), (c, .tail)] else [(c, .tail), (a, .head)])
    (hb : bottom =
      if D.sign b = D.sign c then [(b, .head), (c, .head)] else [(c, .head), (b, .head)])
    (h : D.ends = insertAt outer order ![top, middle, bottom])
    (h' : D'.ends = insertAt outer order ![top.reverse, middle.reverse, bottom.reverse])
    (hs : D'.sign = D.sign) : R3Move (toLong D) (toLong D') := by
  have hnd := (valid_signedWord D).nodup
  have hiff : ∀ x y : ℕ, D.sign x = D.sign y ↔ D.sign x * D.sign y = 1 := fun x y => by
    rcases Int.units_eq_one_or (D.sign x) with hx | hx <;>
      rcases Int.units_eq_one_or (D.sign y) with hy | hy <;> rw [hx, hy] <;> decide
  have hsite := fun i => site_infix_fill (fun i => (outer i).map (letter D.sign)) order
    (fun i => (![top, middle, bottom] i).map (letter D.sign)) i
  rw [← signedWord_eq_fill h] at hsite
  have h0 : (if D.sign a * D.sign b = 1 then [.inl (a, D.sign a), .inl (b, D.sign b)] else
      [.inl (b, D.sign b), .inl (a, D.sign a)]) <:+: signedWord D := by
    have := hsite 0
    simp only [Matrix.cons_val_zero, ht, hiff] at this
    rwa [apply_ite (List.map (letter D.sign))] at this
  have h1 : (if D.sign a * D.sign c = 1 then [.inr (a, D.sign a), .inl (c, D.sign c)] else
      [.inl (c, D.sign c), .inr (a, D.sign a)]) <:+: signedWord D := by
    have := hsite 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, hm, hiff] at this
    rwa [apply_ite (List.map (letter D.sign))] at this
  have h2 : (if D.sign b * D.sign c = 1 then [.inr (b, D.sign b), .inr (c, D.sign c)] else
      [.inr (c, D.sign c), .inr (b, D.sign b)]) <:+: signedWord D := by
    have := hsite 2
    simp only [Matrix.cons_val, hb, hiff] at this
    rwa [apply_ite (List.map (letter D.sign))] at this
  have hw : signedWord D' =
      triangleSwap (a, D.sign a) (b, D.sign b) (c, D.sign c) (signedWord D) := by
    have hnd' := hnd
    rw [signedWord_eq_fill h] at hnd'
    rw [signedWord_eq_fill h', signedWord_eq_fill h, hs, triangleSwap_fill hnd']
    · congr 1
      funext i
      fin_cases i <;> simp
    · simp only [Matrix.cons_val_zero, ht]
      split_ifs <;> simp [letter]
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, hm]
      split_ifs <;> simp [letter]
    · simp only [Matrix.cons_val, hb]
      split_ifs <;> simp [letter]
  have hac : a ≠ c := by
    rintro rfl
    have hd := (fill_perm _ _ _).nodup_iff.1 (signedWord_eq_fill h ▸ hnd)
    refine (nodup_append.1 (nodup_append.1 (nodup_append.1 hd).1).1).2.2
      (letter D.sign (a, .tail)) (mem_map_of_mem ?_) (letter D.sign (a, .tail))
      (mem_map_of_mem ?_) rfl
    · simp only [Matrix.cons_val_zero, ht]
      split_ifs <;> simp
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, hm]
      split_ifs <;> simp
  rw [toLong, toLong, hw]
  refine _root_.WKnot.r3Move_ofWord (valid_signedWord D) (fun e => hac (congrArg Prod.fst e))
    (adjacent_of_pair h0) (adjacent_of_pair h1) (adjacent_of_pair h2) ?_ ?_
  · rw [orderSign_of_pair hnd h1, orderSign_of_pair hnd h2, mul_mul_mul_comm,
      Int.units_mul_self, mul_one]
  · rw [orderSign_of_pair hnd h0, orderSign_of_pair hnd h1, mul_mul_mul_comm,
      Int.units_mul_self, one_mul]

/-- **A step between diagrams does not change the official long w-knot.** -/
theorem mk_toLong_eq_of_step {D D' : GaussDiagram} (h : D.Step D') :
    _root_.WKnot.LongWKnot.mk (toLong D) = _root_.WKnot.LongWKnot.mk (toLong D') := by
  cases h with
  | relabel f inj ends_eq sign_eq =>
    exact congrArg _ (toLong_eq_iff.2 ⟨f, inj, ends_eq, sign_eq⟩)
  | r1s u v a h h' hs => exact Quot.sound (Or.inl (r1sMove_toLong h h' hs))
  | r2 outer order a b under hu h h' hab hs =>
    exact Quot.sound (Or.inr (Or.inl (r2Move_toLong hu h h' hab hs)))
  | r3 outer order a b c top middle bottom ht hm hb h h' hs =>
    exact Quot.sound (Or.inr (Or.inr (Or.inl (r3Move_toLong ht hm hb h h' hs))))
  | oc u v a b h h' hs => exact Quot.sound (Or.inr (Or.inr (Or.inr (ocMove_toLong h h' hs))))

/-! ### Official moves come from steps -/

/-- Diagrams that differ by a renaming of their arrows have the same long w-knot. -/
theorem knot_eq_of_toLong_eq {D D' : GaussDiagram} (h : toLong D = toLong D') :
    D.knot = D'.knot := by
  obtain ⟨f, inj, ends_eq, sign_eq⟩ := toLong_eq_iff.1 h
  exact Quot.sound (.relabel D D' f inj ends_eq sign_eq)

/-- A valid word in the letters of an official diagram is the signed word of a diagram with the
same signs. -/
theorem exists_diagram (G : LongGaussDiagram) {w : List ((ℕ × ℤˣ) ⊕ (ℕ × ℤˣ))} (hv : Valid w)
    (hw : ∀ x ∈ w, x ∈ G.word) : ∃ D : GaussDiagram, D.ends = w.map endPoint ∧
      D.sign = (ofLong G).sign ∧ toLong D = LongGaussDiagram.ofWord w := by
  have hinj : Set.InjOn Prod.fst (_root_.WKnot.arrows w) := (injOn_fst_arrows G).mono fun a ha =>
    ha.imp (hw _) (hw _)
  refine ⟨⟨w.map endPoint, (ofLong G).sign, isArrowWord_map_endPoint hv hinj⟩, rfl, rfl, ?_⟩
  rw [toLong]
  congr 1
  rw [signedWord, map_map]
  conv_rhs => rw [← List.map_id w]
  exact map_congr_left fun x hx => letter_endPoint G (hw x hx)

/-- Two neighbouring letters of a word that avoid two other neighbouring letters lie on one side
of them. -/
theorem pair_infix_of_append {α : Type*} {x y z t : α} {u v : List α}
    (h : [z, t] <:+: u ++ x :: y :: v) (hzx : z ≠ x) (hzy : z ≠ y) (htx : t ≠ x) :
    [z, t] <:+: u ∨ [z, t] <:+: v := by
  obtain ⟨u', v', e⟩ := _root_.WKnot.pair_infix_iff.1 h
  rcases append_eq_append_iff.1 e with ⟨m, rfl, e'⟩ | ⟨m, rfl, e'⟩
  · right
    rcases m with _ | ⟨p, _ | ⟨q, m⟩⟩
    · simp_all
    · simp_all
    · refine _root_.WKnot.pair_infix_iff.2 ⟨m, v', ?_⟩
      simp_all
  · left
    rcases m with _ | ⟨p, _ | ⟨q, m⟩⟩
    · simp_all
    · simp_all
    · refine _root_.WKnot.pair_infix_iff.2 ⟨u', m, ?_⟩
      simp_all

/-- A word that contains three disjoint pairs of neighbouring letters is filled by them. -/
theorem exists_fill {α : Type*} {w : List α} {p q : Fin 3 → α} (h : ∀ i, [p i, q i] <:+: w)
    (hne : ∀ i j, i ≠ j → p i ≠ p j ∧ p i ≠ q j ∧ q i ≠ p j) :
    ∃ outer order, w = fill outer order fun i => [p i, q i] := by
  obtain ⟨u, v, rfl⟩ := _root_.WKnot.pair_infix_iff.1 (h 0)
  have h1 := pair_infix_of_append (h 1) (hne 1 0 (by decide)).1 (hne 1 0 (by decide)).2.1
    (hne 1 0 (by decide)).2.2
  have h2 := pair_infix_of_append (h 2) (hne 2 0 (by decide)).1 (hne 2 0 (by decide)).2.1
    (hne 2 0 (by decide)).2.2
  have h12 := hne 2 1 (by decide)
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · obtain ⟨u₁, u₂, rfl⟩ := _root_.WKnot.pair_infix_iff.1 h1
    rcases pair_infix_of_append h2 h12.1 h12.2.1 h12.2.2 with h2 | h2
    · obtain ⟨u₃, u₄, rfl⟩ := _root_.WKnot.pair_infix_iff.1 h2
      exact ⟨![u₃, u₄, u₂, v], ⟨![2, 1, 0], ![2, 1, 0], by decide, by decide⟩, by simp [fill]⟩
    · obtain ⟨u₃, u₄, rfl⟩ := _root_.WKnot.pair_infix_iff.1 h2
      exact ⟨![u₁, u₃, u₄, v], ⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩, by simp [fill]⟩
  · obtain ⟨u₁, u₂, rfl⟩ := _root_.WKnot.pair_infix_iff.1 h1
    obtain ⟨v₁, v₂, rfl⟩ := _root_.WKnot.pair_infix_iff.1 h2
    exact ⟨![u₁, u₂, v₁, v₂], ⟨![1, 0, 2], ![1, 0, 2], by decide, by decide⟩, by simp [fill]⟩
  · obtain ⟨v₁, v₂, rfl⟩ := _root_.WKnot.pair_infix_iff.1 h1
    obtain ⟨u₁, u₂, rfl⟩ := _root_.WKnot.pair_infix_iff.1 h2
    exact ⟨![u₁, u₂, v₁, v₂], ⟨![2, 0, 1], ![1, 2, 0], by decide, by decide⟩, by simp [fill]⟩
  · obtain ⟨v₁, v₂, rfl⟩ := _root_.WKnot.pair_infix_iff.1 h1
    rcases pair_infix_of_append h2 h12.1 h12.2.1 h12.2.2 with h2 | h2
    · obtain ⟨v₃, v₄, rfl⟩ := _root_.WKnot.pair_infix_iff.1 h2
      exact ⟨![u, v₃, v₄, v₂], ⟨![0, 2, 1], ![0, 2, 1], by decide, by decide⟩, by simp [fill]⟩
    · obtain ⟨v₃, v₄, rfl⟩ := _root_.WKnot.pair_infix_iff.1 h2
      exact ⟨![u, v₁, v₃, v₄], 1, by simp [fill]⟩

/-- A word that contains two disjoint pairs of neighbouring letters is filled by them. -/
theorem exists_fill₂ {α : Type*} {w : List α} {x y z t : α} (h : [x, y] <:+: w)
    (h' : [z, t] <:+: w) (hzx : z ≠ x) (hzy : z ≠ y) (htx : t ≠ x) :
    ∃ outer order, w = fill outer order ![[x, y], [z, t], []] := by
  obtain ⟨u, v, rfl⟩ := _root_.WKnot.pair_infix_iff.1 h
  rcases pair_infix_of_append h' hzx hzy htx with h' | h'
  · obtain ⟨u₁, u₂, rfl⟩ := _root_.WKnot.pair_infix_iff.1 h'
    exact ⟨![u₁, u₂, v, []], ⟨![1, 0, 2], ![1, 0, 2], by decide, by decide⟩, by simp [fill]⟩
  · obtain ⟨v₁, v₂, rfl⟩ := _root_.WKnot.pair_infix_iff.1 h'
    exact ⟨![u, v₁, v₂, []], 1, by simp [fill]⟩

/-- Exchanging two neighbouring letters of an official diagram exchanges two end points. -/
theorem exists_diagram_swapLetters (G : LongGaussDiagram) {x y : (ℕ × ℤˣ) ⊕ (ℕ × ℤˣ)}
    (h : [x, y] <:+: G.word) : ∃ (D : GaussDiagram) (u v : List (EndPoint ℕ)),
      (ofLong G).ends = u ++ [endPoint x, endPoint y] ++ v ∧
        D.ends = u ++ [endPoint y, endPoint x] ++ v ∧ D.sign = (ofLong G).sign ∧
          toLong D = LongGaussDiagram.ofWord (swapLetters x y G.word) := by
  have hp := _root_.WKnot.swapLetters_perm (h.subset (by simp : x ∈ [x, y]))
    (h.subset (by simp : y ∈ [x, y])) G.valid_word.nodup
  obtain ⟨D, h₁, h₂, h₃⟩ := exists_diagram G (G.valid_word.perm hp.symm)
    fun z hz => hp.mem_iff.1 hz
  obtain ⟨u, v, e⟩ := _root_.WKnot.pair_infix_iff.1 h
  have hnd := G.valid_word.nodup
  rw [e] at hnd
  obtain ⟨k1, k2, k3, k4, -⟩ := _root_.WKnot.nodup_pair hnd
  refine ⟨D, u.map endPoint, v.map endPoint, ?_, ?_, h₂, h₃⟩
  · simp [ofLong, e]
  · rw [h₁, e, _root_.WKnot.swapLetters_pair k1 k2 k3 k4]
    simp

/-- The official diagrams `G` and `G'` differ by a step of the proofs, in one of the two
directions. -/
def IsStep (G G' : LongGaussDiagram) : Prop :=
  ∃ D D' : GaussDiagram, toLong D = G ∧ toLong D' = G' ∧ (D.Step D' ∨ D'.Step D)

theorem isStep_of_ocMove {G G' : LongGaussDiagram} (h : OCMove G G') : IsStep G G' := by
  obtain ⟨a, -, b, -, hab, rfl⟩ := h
  obtain ⟨D, u, v, h₁, h₂, h₃, h₄⟩ := exists_diagram_swapLetters G hab
  exact ⟨_, D, toLong_ofLong G, h₄, .inl (.oc _ _ u v a.1 b.1 h₁ h₂ h₃)⟩

theorem isStep_of_r1sMove {G G' : LongGaussDiagram} (h : R1sMove G G') : IsStep G G' := by
  obtain ⟨a, -, ha | ha, rfl⟩ := h
  · obtain ⟨D, u, v, h₁, h₂, h₃, h₄⟩ := exists_diagram_swapLetters G ha
    exact ⟨_, D, toLong_ofLong G, h₄, .inl (.r1s _ _ u v a.1 h₁ h₂ h₃)⟩
  · obtain ⟨D, u, v, h₁, h₂, h₃, h₄⟩ := exists_diagram_swapLetters G ha
    rw [_root_.WKnot.swapLetters_comm]
    exact ⟨_, D, toLong_ofLong G, h₄, .inr (.r1s _ _ u v a.1 h₂ h₁ h₃.symm)⟩

theorem sign_ofLong (G : LongGaussDiagram) {a : ℕ × ℤˣ} (ha : .inl a ∈ G.word) :
    (ofLong G).sign a.1 = a.2 :=
  congrArg Prod.snd (G.arrowAt_fst (_root_.WKnot.mem_tails.2 ha))

/-- Removing two parallel crossings, the over passage of `a` coming first. -/
theorem isStep_of_parallel (G : LongGaussDiagram) {a b : ℕ × ℤˣ} (hab : a.2 = -b.2)
    (h₁ : [.inl a, .inl b] <:+: G.word) (h₂ : Adjacent G.word (.inr a) (.inr b)) :
    IsStep G (LongGaussDiagram.ofWord (deleteArrow b (deleteArrow a G.word))) := by
  have hv := (G.valid_word.deleteArrow a).deleteArrow b
  obtain ⟨D, k₁, k₂, k₃⟩ := exists_diagram G hv
    fun x hx => (mem_filter.1 (mem_filter.1 hx).1).1
  obtain ⟨under, hu, outer, order, hw⟩ : ∃ under : List ((ℕ × ℤˣ) ⊕ (ℕ × ℤˣ)),
      (under = [.inr a, .inr b] ∨ under = [.inr b, .inr a]) ∧
        ∃ outer order, G.word = fill outer order ![[.inl a, .inl b], under, []] := by
    rcases h₂ with h₂ | h₂
    · exact ⟨_, Or.inl rfl, exists_fill₂ h₁ h₂ (by simp) (by simp) (by simp)⟩
    · exact ⟨_, Or.inr rfl, exists_fill₂ h₁ h₂ (by simp) (by simp) (by simp)⟩
  have hnd := G.valid_word.nodup
  rw [hw] at hnd
  refine ⟨_, D, toLong_ofLong G, k₃, .inl (.r2 _ _ (fun i => (outer i).map endPoint) order a.1 b.1
    (under.map endPoint) ?_ ?_ ?_ ?_ k₂)⟩
  · exact hu.imp (fun h => by simp [h, endPoint]) fun h => by simp [h, endPoint]
  · change G.word.map endPoint = _
    rw [hw, map_fill, insertAt_eq_fill]
    congr 1
    funext i
    fin_cases i <;> simp [endPoint]
  · rw [k₁, hw, deleteArrow_fill hnd (Or.inl rfl) hu rfl, map_fill, insertAt_eq_fill]
    congr 1
    funext i
    fin_cases i <;> simp
  · rw [sign_ofLong G (h₁.subset (by simp)), sign_ofLong G (h₁.subset (by simp)), hab]

theorem isStep_of_r2Move {G G' : LongGaussDiagram} (h : R2Move G G') : IsStep G G' := by
  obtain ⟨a, -, b, -, hab, h₁ | h₁, h₂, rfl⟩ := h
  · exact isStep_of_parallel G (by rw [hab, neg_neg]) h₁ h₂
  · have e : deleteArrow b (deleteArrow a G.word) = deleteArrow a (deleteArrow b G.word) := by
      simp only [deleteArrow, filter_filter, Bool.and_comm]
    rw [e]
    exact isStep_of_parallel G hab h₁ h₂.symm

/-- Two letters in the order that a sign says. -/
def ordered {α : Type*} (s : ℤˣ) (x y : α) : List α :=
  if s = 1 then [x, y] else [y, x]

theorem reverse_ordered {α : Type*} (s : ℤˣ) (x y : α) :
    (ordered s x y).reverse = ordered (-s) x y := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp [ordered]

theorem map_ordered {α β : Type*} (f : α → β) (s : ℤˣ) (x y : α) :
    (ordered s x y).map f = ordered s (f x) (f y) := by
  unfold ordered
  split_ifs <;> rfl

theorem ordered_orderSign_infix {ι : Type*} [DecidableEq ι] {w : List (ι ⊕ ι)} {x y : ι ⊕ ι}
    (h : Adjacent w x y) : ordered (orderSign w x y) x y <:+: w := by
  unfold ordered orderSign
  by_cases hxy : [x, y] <:+: w
  · simp [hxy]
  · simpa [hxy] using h.resolve_left hxy

/-- A word that contains three disjoint pairs of neighbouring letters, in given orders, is filled
by them. -/
theorem exists_fill_ordered {α : Type*} {w : List α} {x y : Fin 3 → α} {s : Fin 3 → ℤˣ}
    (h : ∀ i, ordered (s i) (x i) (y i) <:+: w)
    (hne : ∀ i j, i ≠ j → x i ≠ x j ∧ x i ≠ y j ∧ y i ≠ x j ∧ y i ≠ y j) :
    ∃ outer order, w = fill outer order fun i => ordered (s i) (x i) (y i) := by
  have e : ∀ i, ordered (s i) (x i) (y i) =
      [if s i = 1 then x i else y i, if s i = 1 then y i else x i] := fun i => by
    unfold ordered
    split_ifs <;> rfl
  simp only [e] at h ⊢
  refine exists_fill h fun i j hij => ?_
  have := hne i j hij
  split_ifs <;> tauto

/-- The orders in which the passages of three strands in the plane follow each other. -/
theorem orders_of_signs : ∀ a b c t m d : ℤˣ, a * b = m * d → b * c = t * m →
    (t = a * b ∧ m = a * c ∧ d = b * c) ∨ (t = -(a * b) ∧ m = -(a * c) ∧ d = -(b * c)) := by
  decide

theorem ite_sign_eq {α : Type*} (s t : ℤˣ) (x y : α) :
    (if s = t then [x, y] else [y, x]) = ordered (s * t) x y := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or t with rfl | rfl <;>
    simp [ordered]

theorem isStep_of_r3Move {G G' : LongGaussDiagram} (h : R3Move G G') : IsStep G G' := by
  obtain ⟨a, ha, b, hb, c, hc, hac, h₀, h₁, h₂, s₁, s₂, rfl⟩ := h
  have hnd := G.valid_word.nodup
  have hab : a ≠ b := by
    rintro rfl
    rcases h₀ with h | h <;> simpa using h.sublist.nodup hnd
  have hbc : b ≠ c := by
    rintro rfl
    rcases h₂ with h | h <;> simpa using h.sublist.nodup hnd
  have hsite : ∃ outer order, G.word = fill outer order
      ![ordered (orderSign G.word (.inl a) (.inl b)) (.inl a) (.inl b),
        ordered (orderSign G.word (.inr a) (.inl c)) (.inr a) (.inl c),
        ordered (orderSign G.word (.inr b) (.inr c)) (.inr b) (.inr c)] := by
    obtain ⟨outer, order, hw⟩ := exists_fill_ordered (w := G.word)
      (x := ![.inl a, .inr a, .inr b]) (y := ![.inl b, .inl c, .inr c])
      (s := ![orderSign G.word (.inl a) (.inl b), orderSign G.word (.inr a) (.inl c),
        orderSign G.word (.inr b) (.inr c)])
      (fun i => by
        fin_cases i
        · exact ordered_orderSign_infix h₀
        · exact ordered_orderSign_infix h₁
        · exact ordered_orderSign_infix h₂)
      (fun i j hij => by
        fin_cases i <;> fin_cases j <;> simp_all [Ne.symm])
    refine ⟨outer, order, hw.trans ?_⟩
    congr 1
    funext i
    fin_cases i <;> rfl
  have hp := _root_.WKnot.triangleSwap_perm G.valid_word ha hb hc
  obtain ⟨D, k₁, k₂, k₃⟩ := exists_diagram G (G.valid_word.perm hp.symm)
    fun x hx => hp.mem_iff.1 hx
  have sa := sign_ofLong G (_root_.WKnot.mem_tails.1 ha)
  have sb := sign_ofLong G (_root_.WKnot.mem_tails.1 hb)
  have sc := sign_ofLong G (_root_.WKnot.mem_tails.1 hc)
  refine ⟨_, D, toLong_ofLong G, k₃, ?_⟩
  generalize orderSign G.word (.inl a) (.inl b) = t at *
  generalize orderSign G.word (.inr a) (.inl c) = m at *
  generalize orderSign G.word (.inr b) (.inr c) = d at *
  obtain ⟨outer, order, hw⟩ := hsite
  rw [hw] at hnd
  have hD : (ofLong G).ends = insertAt (fun i => (outer i).map endPoint) order
      ![ordered t (a.1, .tail) (b.1, .tail), ordered m (a.1, .head) (c.1, .tail),
        ordered d (b.1, .head) (c.1, .head)] := by
    change G.word.map endPoint = _
    rw [hw, map_fill, insertAt_eq_fill]
    congr 1
    funext i
    fin_cases i <;> exact map_ordered _ _ _ _
  have hD' : D.ends = insertAt (fun i => (outer i).map endPoint) order
      ![ordered (-t) (a.1, .tail) (b.1, .tail), ordered (-m) (a.1, .head) (c.1, .tail),
        ordered (-d) (b.1, .head) (c.1, .head)] := by
    rw [k₁, hw, triangleSwap_fill hnd, map_fill, insertAt_eq_fill]
    · congr 1
      funext i
      fin_cases i <;> exact (congrArg _ (reverse_ordered _ _ _)).trans (map_ordered _ _ _ _)
    all_goals
      simp only [Matrix.cons_val, ordered]
      split_ifs <;> simp
  rcases orders_of_signs _ _ _ _ _ _ s₁ s₂ with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · refine .inl (.r3 _ _ (fun i => (outer i).map endPoint) order a.1 b.1 c.1 _ _ _ rfl rfl rfl
      (hD.trans ?_) (hD'.trans ?_) k₂)
    · rw [ite_sign_eq, ite_sign_eq, ite_sign_eq, sa, sb, sc]
    · rw [ite_sign_eq, ite_sign_eq, ite_sign_eq, reverse_ordered, reverse_ordered,
        reverse_ordered, sa, sb, sc]
  · refine .inr (.r3 _ _ (fun i => (outer i).map endPoint) order a.1 b.1 c.1 _ _ _ rfl rfl rfl
      (hD'.trans ?_) (hD.trans ?_) k₂.symm)
    · rw [ite_sign_eq, ite_sign_eq, ite_sign_eq, k₂, sa, sb, sc, neg_neg, neg_neg, neg_neg]
    · rw [ite_sign_eq, ite_sign_eq, ite_sign_eq, reverse_ordered, reverse_ordered,
        reverse_ordered, k₂, sa, sb, sc]

/-- **Every official move comes from a step of the proofs.** -/
theorem isStep_of_wMove {G G' : LongGaussDiagram} (h : WMove G G') : IsStep G G' := by
  rcases h with h | h | h | h
  · exact isStep_of_r1sMove h
  · exact isStep_of_r2Move h
  · exact isStep_of_r3Move h
  · exact isStep_of_ocMove h

/-- An official move does not change the long w-knot of the proofs. -/
theorem knot_eq_of_wMove {G G' : LongGaussDiagram} (h : WMove G G') :
    (ofLong G).knot = (ofLong G').knot := by
  obtain ⟨D, D', rfl, rfl, hs⟩ := isStep_of_wMove h
  rw [knot_eq_of_toLong_eq (toLong_ofLong (toLong D)),
    knot_eq_of_toLong_eq (toLong_ofLong (toLong D'))]
  exact hs.elim (Quot.sound ·) fun hs => (Quot.sound hs).symm

/-- **The long w-knots of the proofs are the official ones.** -/
def longWKnotEquiv : Canon.FiniteType.WKnot.LongWKnot ≃ _root_.WKnot.LongWKnot where
  toFun := Quot.lift (fun D => _root_.WKnot.LongWKnot.mk (toLong D)) fun _ _ =>
    mk_toLong_eq_of_step
  invFun := Quot.lift (fun G => (ofLong G).knot) fun _ _ => knot_eq_of_wMove
  left_inv := by
    rintro ⟨D⟩
    exact knot_eq_of_toLong_eq (toLong_ofLong (toLong D))
  right_inv := by
    rintro ⟨G⟩
    exact congrArg _root_.WKnot.LongWKnot.mk (toLong_ofLong G)

@[simp]
theorem longWKnotEquiv_knot (D : GaussDiagram) :
    longWKnotEquiv D.knot = _root_.WKnot.LongWKnot.mk (toLong D) := rfl

end Published2.Links.WKnot
