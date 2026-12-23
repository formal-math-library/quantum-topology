/-
The cut vertex lemma of Whitehead.
-/
import Mathlib.Algebra.Group.Conj
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.Data.Fintype.Lattice

/-!
# Whitehead's cut vertex lemma

The Whitehead graph of cyclic words over an alphabet has the letters and their inverses as
vertices, and each two cyclically neighbouring letters `x y` join `x` to the inverse of `y`.  When
the words are a basis up to conjugation, of at least two elements, this graph is disconnected or
has a cut vertex.

The proof colours a reduced word by whether its spelling in the basis begins with a power of one
of the basis elements.  Far out a letter more does not change the colour, and both ends of an axis
of a basis element have the same colour; so, were the graph connected without a cut vertex, all
far words would have one colour.

## Main definitions

* `FreeGroup.whiteheadGraph`: the Whitehead graph of a set of cyclic words.

## Main results

* `FreeGroup.not_connected_or_cut_vertex`: the lemma.
-/

open List

namespace FreeGroup

variable {α β : Type*}

/-- The Whitehead graph of some cyclic words: neighbouring letters `x y` join `x` to `y⁻¹`. -/
def whiteheadGraph (S : Set (List (α × Bool))) : SimpleGraph (α × Bool) :=
  SimpleGraph.fromRel fun u v => ∃ L ∈ S, [u, (v.1, !v.2)] <:+: L ++ L

theorem IsReduced.concat {L : List (α × Bool)} {y : α × Bool} (h : IsReduced L)
    (hy : ∀ a ∈ L.getLast?, a.1 = y.1 → a.2 = y.2) : IsReduced (L ++ [y]) :=
  List.IsChain.append h (isChain_singleton y) fun a ha b hb => by
    obtain rfl : y = b := by simpa using hb
    exact hy a ha

/-- A cyclic neighbour pair begins and ends a rotation of the word. -/
theorem exists_rotate_of_pair_infix {γ : Type*} {L : List γ} {x y : γ}
    (h : [x, y] <:+: L ++ L) :
    ∃ n, (L.rotate n).head? = some y ∧ (L.rotate n).getLast? = some x := by
  obtain ⟨A, B, hAB⟩ := h
  set i := A.length with hi
  have hlen : i + 2 + B.length = L.length + L.length := by
    have := congrArg List.length hAB
    simp only [length_append, length_cons, length_nil] at this
    omega
  have hpos : 0 < L.length := by omega
  have hget : ∀ j (hj : j < (L ++ L).length),
      (L ++ L)[j] = L[j % L.length]'(Nat.mod_lt _ hpos) := by
    intro j hj
    rw [length_append] at hj
    by_cases hjl : j < L.length
    · rw [getElem_append_left hjl]
      simp [Nat.mod_eq_of_lt hjl]
    · rw [getElem_append_right (not_lt.1 hjl)]
      simp [Nat.mod_eq_sub_mod (not_lt.1 hjl), Nat.mod_eq_of_lt (show j - L.length < L.length by
        omega)]
  have hx : (L ++ L)[i]? = some x := by rw [← hAB]; simp [hi]
  have hy : (L ++ L)[i + 1]? = some y := by rw [← hAB]; simp [hi]
  obtain ⟨hix, hx⟩ := List.getElem?_eq_some_iff.1 hx
  obtain ⟨hiy, hy⟩ := List.getElem?_eq_some_iff.1 hy
  rw [hget] at hx hy
  refine ⟨i + 1, ?_, ?_⟩
  · rw [head?_eq_getElem?, List.getElem?_eq_some_iff]
    exact ⟨by simpa using hpos, by simp [getElem_rotate, hy]⟩
  · rw [getLast?_eq_getElem?, List.getElem?_eq_some_iff]
    refine ⟨by simpa using hpos, ?_⟩
    simp only [getElem_rotate, length_rotate]
    rw [← hx]
    congr 1
    rw [show L.length - 1 + (i + 1) = i + L.length by omega, Nat.add_mod_right]

/-- A rotation of a word is conjugate to it. -/
theorem exists_conj_mk_rotate (L : List (α × Bool)) (n : ℕ) :
    ∃ u : FreeGroup α, mk (L.rotate n) = u * mk L * u⁻¹ := by
  rw [rotate_eq_drop_append_take_mod]
  refine ⟨mk (L.drop (n % L.length)), ?_⟩
  have h : mk L = mk (L.take (n % L.length)) * mk (L.drop (n % L.length)) := by
    rw [mul_mk, take_append_drop]
  rw [← mul_mk, h]
  group

/-- Rotations keep a word cyclically reduced. -/
theorem IsCyclicallyReduced.rotate {L : List (α × Bool)} (h : IsCyclicallyReduced L) (n : ℕ) :
    IsCyclicallyReduced (L.rotate n) := by
  rcases eq_or_ne L [] with rfl | hne
  · simp
  set m := n % L.length
  have hm : m < L.length := Nat.mod_lt _ (length_pos_of_ne_nil hne)
  rw [rotate_eq_drop_append_take_mod]
  have h2 : IsReduced (L ++ L) := List.IsChain.append h.1 h.1 h.2
  refine ⟨h2.infix ⟨L.take m, L.drop m, ?_⟩, fun a ha b hb => ?_⟩
  · rw [← append_assoc, take_append_drop, append_assoc, take_append_drop]
  · rcases eq_or_ne (L.take m) [] with ht | ht
    · rw [ht, append_nil] at ha hb
      have hm0 : m = 0 := by
        rcases take_eq_nil_iff.1 ht with h0 | h0
        exacts [h0, absurd h0 hne]
      rw [show n % L.length = 0 from hm0, drop_zero] at ha hb
      exact h.2 a ha b hb
    · have hd : L.drop m ≠ [] := by simp; omega
      rw [getLast?_append_of_ne_nil _ ht] at ha
      rw [head?_append_of_ne_nil _ hd] at hb
      have hL : IsReduced (L.take m ++ L.drop m) := by rw [take_append_drop]; exact h.1
      exact (isChain_append.1 hL).2.2 a ha b hb

variable [DecidableEq α]

/-- A short factor on the right keeps the first letter. -/
theorem head?_toWord_mul {z v : FreeGroup α} (h : v.norm < z.norm) :
    (z * v).toWord.head? = z.toWord.head? := by
  suffices ∀ (B : List (α × Bool)) (z : FreeGroup α), B.length < z.norm →
      (z * mk B).toWord.head? = z.toWord.head? by
    simpa [mk_toWord] using this v.toWord z h
  intro B
  induction B with
  | nil => intro z _; simp [← one_eq_mk]
  | cons y B ih =>
    intro z hz
    simp only [length_cons] at hz
    rw [show z * mk (y :: B) = z * mk [y] * mk B by rw [mul_assoc, mul_mk]; rfl]
    have hA : IsReduced z.toWord := isReduced_toWord
    obtain ⟨A, a, hAa⟩ : ∃ A a, z.toWord = A ++ [a] :=
      ⟨_, _, (dropLast_concat_getLast (l := z.toWord) (length_pos_iff.1 (by
        rw [norm] at hz; omega))).symm⟩
    have hw : (z * mk [y]).toWord = if a = (y.1, !y.2) then A else A ++ [a] ++ [y] := by
      split_ifs with hay
      · have : z * mk [y] = mk A := by
          subst hay
          rw [← mk_toWord (x := z), hAa, mul_mk, append_assoc]
          exact Quot.sound (by
            simpa using Red.Step.not (L₁ := A) (L₂ := []) (x := y.1) (b := !y.2))
        rw [this, toWord_mk, IsReduced.reduce_eq (hA.infix ⟨[], [a], by simp [hAa]⟩)]
      · rw [toWord_mul, hAa, toWord_mk, IsReduced.reduce_eq IsReduced.singleton,
          IsReduced.reduce_eq]
        refine IsReduced.concat (hAa ▸ hA) fun b hb hby => ?_
        obtain rfl : b = a := by simpa using hb.symm
        by_contra hne
        exact hay (Prod.ext hby (Bool.eq_not_iff.2 hne))
    have hnorm : B.length < (z * mk [y]).norm := by
      rw [norm] at hz ⊢
      rw [hAa] at hz
      simp only [length_append, length_cons, length_nil] at hz
      rw [hw]
      split_ifs <;> (try simp only [length_append, length_cons, length_nil]) <;> omega
    rw [ih _ hnorm, hw, hAa]
    split_ifs
    · rcases A with _ | ⟨c, A⟩
      · rw [norm, hAa] at hz
        simp at hz
      · simp
    · simp

/-- A homomorphism multiplies the length by a bounded factor at most. -/
theorem exists_norm_map_le [DecidableEq β] [Fintype β] (f : FreeGroup β →* FreeGroup α) :
    ∃ K, ∀ z, (f z).norm ≤ K * z.norm := by
  refine ⟨Finset.univ.sup fun j => (f (of j)).norm, fun z => ?_⟩
  suffices ∀ B : List (β × Bool),
      (f (mk B)).norm ≤ (Finset.univ.sup fun j => (f (of j)).norm) * B.length by
    simpa [mk_toWord, norm] using this z.toWord
  intro B
  induction B with
  | nil => simp [← one_eq_mk]
  | cons y B ih =>
    rw [show mk (y :: B) = mk [y] * mk B by rw [mul_mk]; rfl, _root_.map_mul, length_cons,
      Nat.mul_succ,
      add_comm]
    refine (norm_mul_le _ _).trans (add_le_add ?_ ih)
    obtain ⟨j, _ | _⟩ := y
    · rw [show mk [(j, false)] = (of j)⁻¹ from rfl, _root_.map_inv, norm_inv_eq]
      exact Finset.le_sup (f := fun j => (f (of j)).norm) (Finset.mem_univ j)
    · exact Finset.le_sup (f := fun j => (f (of j)).norm) (Finset.mem_univ j)

/-- Both ends of a translated axis of a letter begin with the same letter, up to inversion. -/
theorem exists_head?_mul_zpow (h : FreeGroup α) (j : α) :
    ∃ N : ℕ, ∃ i : α, ∀ p : ℤ, N < p.natAbs →
      (h * of j ^ p).toWord.head?.map Prod.fst = some i := by
  suffices ∀ (m : ℕ) (h : FreeGroup α), h.norm = m → ∃ N : ℕ, ∃ i : α, ∀ p : ℤ, N < p.natAbs →
      (h * of j ^ p).toWord.head?.map Prod.fst = some i from this _ h rfl
  intro m
  induction m using Nat.strong_induction_on with | _ m ih =>
  intro h hm
  have hpow : ∀ p : ℤ, ∃ b, (of j ^ p).toWord = replicate p.natAbs (j, b) := fun p => by
    rcases Int.natAbs_eq p with hp | hp <;> generalize p.natAbs = k at hp ⊢ <;> subst hp
    · exact ⟨true, by simp [toWord_of_pow]⟩
    · exact ⟨false, by simp [toWord_inv, toWord_of_pow, invRev]⟩
  rcases eq_nil_or_concat' h.toWord with hnil | ⟨A, a, hAa⟩
  · refine ⟨0, j, fun p hp => ?_⟩
    obtain ⟨b, hb⟩ := hpow p
    rw [toWord_eq_nil_iff.1 hnil, one_mul, hb, head?_replicate, if_neg (by omega)]
    rfl
  have hA : IsReduced (A ++ [a]) := hAa ▸ isReduced_toWord
  by_cases haj : a.1 = j
  · obtain ⟨e, he, hmk⟩ : ∃ e : ℤ, e.natAbs = 1 ∧ mk [a] = of j ^ e := by
      obtain ⟨a₁, _ | _⟩ := a <;> subst haj
      exacts [⟨-1, rfl, (zpow_neg_one (of _)).symm⟩, ⟨1, rfl, (zpow_one _).symm⟩]
    have hh : h = mk A * of j ^ e := by rw [← hmk, mul_mk, ← hAa, mk_toWord]
    obtain ⟨N, i, hN⟩ := ih (mk A).norm (by
      rw [← hm, norm, norm, toWord_mk, (hA.infix ⟨[], [a], by simp⟩).reduce_eq, hAa]
      simp) _ rfl
    refine ⟨N + 1, i, fun p hp => ?_⟩
    rw [hh, mul_assoc, ← zpow_add]
    exact hN _ (by omega)
  · refine ⟨0, ((A ++ [a]).head (by simp)).1, fun p hp => ?_⟩
    obtain ⟨b, hb⟩ := hpow p
    have hred : IsReduced ((A ++ [a]) ++ replicate p.natAbs (j, b)) :=
      List.IsChain.append hA (isChain_replicate_of_rel _ fun _ => rfl) fun x hx y hy hxy => by
        obtain rfl : x = a := by simpa using hx.symm
        rw [Option.mem_def, head?_replicate, if_neg (by omega), Option.some.injEq] at hy
        exact absurd (by rw [← hy] at hxy; exact hxy) haj
    rw [toWord_mul, hAa, hb, hred.reduce_eq, head?_append_of_ne_nil _ (by simp),
      head?_eq_some_head (by simp), Option.map_some]

variable [DecidableEq β]

/-- **The cut vertex lemma.**  The Whitehead graph of cyclically reduced words that are a basis
up to conjugation, of at least two elements, is disconnected or has a cut vertex. -/
theorem not_connected_or_cut_vertex [Fintype α] [Fintype β] [Nontrivial β]
    (e : FreeGroup β ≃* FreeGroup α) (L : β → List (α × Bool))
    (hred : ∀ j, IsCyclicallyReduced (L j))
    (hL : ∀ j, ∃ u, mk (L j) = u * e (of j) * u⁻¹) :
    ¬ (whiteheadGraph (Set.range L)).Connected ∨
      ∃ p, ¬ ((whiteheadGraph (Set.range L)).induce {p}ᶜ).Preconnected := by
  set G := whiteheadGraph (Set.range L)
  by_contra hcon
  simp only [not_or, not_not, not_exists] at hcon
  obtain ⟨hconn, hcut⟩ := hcon
  obtain ⟨j₀, j₁, hne⟩ := exists_pair_ne β
  -- the colour
  let χ : List (α × Bool) → Prop := fun w =>
    (e.symm (mk w)).toWord.head?.map Prod.fst = some j₀
  obtain ⟨K, hK⟩ := exists_norm_map_le (e.symm : FreeGroup α →* FreeGroup β)
  obtain ⟨K', hK'⟩ := exists_norm_map_le (e : FreeGroup β →* FreeGroup α)
  have hge : ∀ x, x.norm ≤ K' * (e.symm x).norm := fun x => by simpa using hK' (e.symm x)
  -- far out the colour is stable
  have hfar : ∀ w y, IsReduced w → K' * K < w.length → (χ (w ++ [y]) ↔ χ w) := by
    intro w y hw hwl
    have h1 : (e.symm (mk [y])).norm ≤ K := (hK (mk [y])).trans
      ((Nat.mul_le_mul_left K norm_mk_le).trans (by simp))
    have h2 : K < (e.symm (mk w)).norm := by
      by_contra hle
      have h3 := (hge (mk w)).trans (Nat.mul_le_mul_left K' (not_lt.1 hle))
      rw [norm, toWord_mk, hw.reduce_eq] at h3
      omega
    show Option.map _ _ = _ ↔ Option.map _ _ = _
    rw [← mul_mk, _root_.map_mul, head?_toWord_mul (h1.trans_lt h2)]
  -- both ends of an axis have one colour
  have hends : ∀ (P : List (α × Bool)) (j : β) (n : ℕ), ∃ N, ∀ m, N < m →
      (χ (P ++ (replicate m ((L j).rotate n)).flatten) ↔
        χ (P ++ (replicate m (invRev ((L j).rotate n))).flatten)) := by
    intro P j n
    obtain ⟨u, hu⟩ := hL j
    obtain ⟨v, hv⟩ := exists_conj_mk_rotate (L j) n
    set c := e.symm (v * u) with hc
    obtain ⟨N, i, hN⟩ := exists_head?_mul_zpow (e.symm (mk P) * c) j
    set h := e.symm (mk P) * c with hh
    refine ⟨N + c.norm + h.norm, fun m hm => ?_⟩
    have hflat : ∀ (B : List (α × Bool)) k, mk (replicate k B).flatten = mk B ^ k := by
      intro B k
      induction k with
      | zero => rfl
      | succ k ih => rw [replicate_succ, flatten_cons, ← mul_mk, ih, pow_succ']
    have key : ∀ p : ℤ, p.natAbs = m → ∀ B, mk B = mk ((L j).rotate n) ^ p →
        (χ (P ++ B) ↔ i = j₀) := by
      intro p hp B hB
      have hz : e.symm (mk (P ++ B)) = h * of j ^ p * c⁻¹ := by
        rw [← mul_mk, hB, hv, hu, show v * (u * e (of j) * u⁻¹) * v⁻¹ =
          (v * u) * e (of j) * (v * u)⁻¹ by group, _root_.conj_zpow, hh, hc]
        simp [mul_assoc]
      show Option.map _ _ = _ ↔ _
      rw [hz, head?_toWord_mul, hN p (by omega), Option.some.injEq]
      have hpn : (of j ^ p).norm = m := by
        rcases Int.natAbs_eq p with h' | h' <;> rw [h', hp] <;> simp
      have := norm_mul_le h⁻¹ (h * of j ^ p)
      rw [inv_mul_cancel_left, hpn, norm_inv_eq] at this
      rw [norm_inv_eq]
      omega
    rw [key m (Int.natAbs_natCast m) _ (by rw [hflat, zpow_natCast]),
      key (-m) (by simp) _ (by rw [hflat, ← inv_mk, inv_pow, zpow_neg, zpow_natCast])]
  -- the colours of the branches, from far out inwards
  have main : ∀ k (P : List (α × Bool)), IsReduced P → K' * K + 1 ≤ P.length + k →
      ∃ col : Prop, ∃ N, ∀ Q, IsReduced (P ++ Q) → N ≤ Q.length → (χ (P ++ Q) ↔ col) := by
    intro k
    induction k with
    | zero =>
      refine fun P hP hPl => ⟨χ P, 0, fun Q hQ _ => ?_⟩
      induction Q using List.reverseRec with
      | nil => simp
      | append_singleton Q y ihQ =>
        have hPQ : IsReduced (P ++ Q) := hQ.infix ⟨[], [y], by simp⟩
        rw [← append_assoc, hfar _ y hPQ (by simp; omega)]
        exact ihQ hPQ (Nat.zero_le _)
    | succ k ih =>
      intro P hP hPl
      -- the branch in the direction opposite to a vertex
      let nx : α × Bool → List (α × Bool) := fun v => P ++ [(v.1, !v.2)]
      have hnx : ∀ v, IsReduced (nx v) ↔ v ∉ P.getLast? := fun v => by
        refine ⟨fun h hv => ?_, fun h => hP.concat fun a ha hav => ?_⟩
        · simpa using (isChain_append.1 h).2.2 v hv (v.1, !v.2) rfl rfl
        · by_contra hne
          refine h ?_
          rwa [show v = a from Prod.ext hav.symm (by revert hne; cases a.2 <;> cases v.2 <;> simp)]
      have hch : ∀ v, ∃ col : Prop, ∃ N, IsReduced (nx v) →
          ∀ Q, IsReduced (nx v ++ Q) → N ≤ Q.length → (χ (nx v ++ Q) ↔ col) := fun v => by
        by_cases hv : IsReduced (nx v)
        · obtain ⟨col, N, h⟩ := ih (nx v) hv (by simp [nx]; omega)
          exact ⟨col, N, fun _ => h⟩
        · exact ⟨True, 0, fun h => absurd h hv⟩
      choose col N hcol using hch
      have hstep : ∀ u v, G.Adj u v → u ∉ P.getLast? → v ∉ P.getLast? → (col u ↔ col v) := by
        suffices ∀ u v, (∃ W ∈ Set.range L, [u, (v.1, !v.2)] <:+: W ++ W) → u ∉ P.getLast? →
            v ∉ P.getLast? → (col u ↔ col v) by
          intro u v h hu hv
          rcases h.2 with h' | h'
          exacts [this u v h' hu hv, (this v u h' hv hu).symm]
        rintro u v ⟨_, ⟨j, rfl⟩, hW⟩ hu hv
        obtain ⟨n, hhead, hlast⟩ := exists_rotate_of_pair_infix hW
        obtain ⟨M, hM⟩ := hends P j n
        set B := (L j).rotate n
        have hB : IsCyclicallyReduced B := (hred j).rotate n
        have hB' : IsCyclicallyReduced (invRev B) := by
          refine ⟨isReduced_toWord (x := (mk B)⁻¹) |> fun h => ?_, fun a ha b hb => ?_⟩
          · rwa [toWord_inv, toWord_mk, hB.1.reduce_eq] at h
          · simp only [invRev, getLast?_reverse, head?_reverse, head?_map, getLast?_map,
              Option.mem_def, Option.map_eq_some_iff] at ha hb
            obtain ⟨a', ha', rfl⟩ := ha
            obtain ⟨b', hb', rfl⟩ := hb
            exact fun h => by rw [hB.2 b' hb' a' ha' h.symm]
        have hBne : B ≠ [] := fun h => by rw [h] at hhead; simp at hhead
        set m := M + N u + N v + 2
        have along : ∀ (B : List (α × Bool)) (w : α × Bool), IsCyclicallyReduced B →
            B.head? = some (w.1, !w.2) → w ∉ P.getLast? → N w + 2 ≤ m →
            (χ (P ++ (replicate m B).flatten) ↔ col w) := by
          intro B w hB hw hwP hwm
          obtain ⟨B', rfl⟩ : ∃ B', B = (w.1, !w.2) :: B' := head?_eq_some_iff.1 hw
          have hsplit : (replicate m ((w.1, !w.2) :: B')).flatten =
              [(w.1, !w.2)] ++ (B' ++ (replicate (m - 1) ((w.1, !w.2) :: B')).flatten) := by
            conv_lhs => rw [show m = m - 1 + 1 by omega, replicate_succ, flatten_cons]
            rfl
          have hfl : IsReduced (replicate m ((w.1, !w.2) :: B')).flatten :=
            (hB.flatten_replicate m).1
          rw [hsplit] at hfl ⊢
          rw [← append_assoc]
          refine hcol w ((hnx w).2 hwP) _
            (IsReduced.append_overlap ((hnx w).2 hwP) hfl (by simp)) ?_
          simp [length_flatten, Nat.mul_succ]
          omega
        rw [← along (invRev B) u hB' (by simp [invRev, head?_reverse, getLast?_map, hlast]) hu
            (by omega),
          ← along B v hB hhead hv (by omega), hM m (by omega)]
      -- all branches have one colour
      have hall : ∀ u v, u ∉ P.getLast? → v ∉ P.getLast? → (col u ↔ col v) := by
        intro u v hu hv
        rcases hp : P.getLast? with _ | p
        · obtain ⟨w⟩ := hconn.preconnected u v
          suffices ∀ {a b}, G.Walk a b → (col a ↔ col b) from this w
          intro a b w
          induction w with
          | nil => rfl
          | cons h _ ih => exact (hstep _ _ h (by simp [hp]) (by simp [hp])).trans ih
        · have hu' : u ∈ ({p}ᶜ : Set (α × Bool)) := fun h =>
            hu (by simp [hp, Set.mem_singleton_iff.1 h])
          have hv' : v ∈ ({p}ᶜ : Set (α × Bool)) := fun h =>
            hv (by simp [hp, Set.mem_singleton_iff.1 h])
          obtain ⟨w⟩ := hcut p ⟨u, hu'⟩ ⟨v, hv'⟩
          suffices ∀ {a b : ({p}ᶜ : Set (α × Bool))},
              (G.induce {p}ᶜ).Walk a b → (col a ↔ col b) from
            this w
          intro a b w
          induction w with
          | nil => rfl
          | @cons a b c h _ ih =>
            exact (hstep a b h (fun ha => a.2 (by simpa [hp, eq_comm] using ha))
              fun hb => b.2 (by simpa [hp, eq_comm] using hb)).trans ih
      refine ⟨∀ u, u ∉ P.getLast? → col u, Finset.univ.sup N + 1, fun Q hQ hQl => ?_⟩
      obtain ⟨y, Q, rfl⟩ := exists_cons_of_length_pos (by omega : 0 < Q.length)
      have hy : P ++ y :: Q = nx (y.1, !y.2) ++ Q := by simp [nx]
      rw [hy] at hQ ⊢
      have hny : IsReduced (nx (y.1, !y.2)) := hQ.infix ⟨[], Q, by simp⟩
      rw [hcol _ hny Q hQ ((Finset.le_sup (Finset.mem_univ _)).trans (by simpa using hQl))]
      exact ⟨fun h u hu => (hall _ u ((hnx _).1 hny) hu).1 h, fun h => h _ ((hnx _).1 hny)⟩
  obtain ⟨col, N, hN⟩ := main (K' * K + 1) [] IsReduced.nil (by omega)
  have hval : ∀ j, col ↔ j = j₀ := fun j => by
    set m := K * N + 1
    have hlong : N ≤ (e (of j ^ m)).toWord.length := by
      have h := hK (e (of j ^ m))
      simp only [MonoidHom.coe_coe, MulEquiv.symm_apply_apply, norm_of_pow] at h
      by_contra hlt
      have := Nat.mul_le_mul_left K (not_le.1 hlt).le
      rw [norm] at h
      omega
    rw [← hN (e (of j ^ m)).toWord (by simpa using isReduced_toWord) hlong]
    show Option.map _ _ = _ ↔ _
    rw [nil_append, mk_toWord, MulEquiv.symm_apply_apply, toWord_of_pow, head?_replicate,
      if_neg (by omega)]
    simp
  exact hne.symm ((hval j₁).1 ((hval j₀).2 rfl))

end FreeGroup
