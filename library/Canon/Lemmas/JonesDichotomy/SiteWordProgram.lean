/-
Site words are programs: they are written in polynomial time.
-/
import Canon.Lemmas.JonesDichotomy.AltPolynomial
import Canon.Lemmas.JonesDichotomy.CodeNetworkProgram
import Canon.Lemmas.JonesDichotomy.SiteWord
import Canon.Lemmas.Complexity.PolyTime.Pi

/-!
# Site words in polynomial time

The site word of a list of code operators (`JonesDichotomy.netSites`) and its braid word at a
point of the grid (`JonesDichotomy.realNat`) are written in polynomial time: the site word from
the number of blocks in unary and the list of operators, the braid word from the site word and
the four numbers of the point in unary.  So is the alternating word of a braid word
(`JonesCounting.altWordNat`), the number of replaced letters being given in unary.  The numbers
that enter the scalars and the degrees of the interpolation (`JonesDichotomy.swapCount`,
`JonesDichotomy.turnCount`, `JonesDichotomy.siteDeg`, `JonesRep.Generic.wrongCount`) are
computed in unary.

## Main results

* `JonesDichotomy.polyTime_netSites`: the site word of a list of code operators.
* `JonesDichotomy.polyTime_realNat`: the braid word of a site word at a point.
* `JonesDichotomy.polyTime_altWordNat_succ`: the alternating word of a braid word.
* `JonesDichotomy.polyTime_swapCount`, `JonesDichotomy.polyTime_turnCount`,
  `JonesDichotomy.polyTime_siteDeg`, `JonesDichotomy.polyTime_wrongCount`: the numbers of swaps,
  of turns and of letters of the wrong sign and the degree bounds, in unary.
* `JonesDichotomy.polyTime_unaryWord_of_le`: a word with bounded letters, its letters in unary.
-/

namespace Complexity

/-- The sum of the values of a function on a list, in unary, is the concatenation of the values
in unary. -/
theorem replicate_sum_map {α : Type*} (l : List α) (f : α → ℕ) :
    List.replicate (l.map f).sum () = l.flatMap fun a => List.replicate (f a) () := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.sum_cons, List.replicate_add, ih, List.flatMap_cons]

variable {α γ : Type} [PCode α] [PCode γ]

/-- The sum over a list of numbers computed in unary is computed in unary in polynomial time. -/
theorem PolyTime.unarySum {f : γ → α → ℕ} {l : γ → List α}
    (hf : PolyTime fun p : γ × α => List.replicate (f p.1 p.2) ()) (hl : PolyTime l) :
    PolyTime fun c => List.replicate ((l c).map (f c)).sum () :=
  (PolyTime.flatMap (g := fun c a => List.replicate (f c a) ()) hf hl).congr fun c =>
    (replicate_sum_map (l c) (f c)).symm

/-- A number computed in unary, chosen among finitely many by an index computed in polynomial
time. -/
theorem PolyTime.unaryApply {n : ℕ} {k : γ → Fin n → ℕ} {v : γ → Fin n}
    (hk : ∀ i, PolyTime fun c => List.replicate (k c i) ()) (hv : PolyTime v) :
    PolyTime fun c => List.replicate (k c (v c)) () :=
  PolyTime.finCases (ι := Fin n) (fun b => b) (fun _ => rfl)
    (f := fun i c => List.replicate (k c i) ()) hv hk

end Complexity

namespace JonesDichotomy

open Complexity JonesApproximation JonesCounting JonesRep.Generic

variable {γ : Type} [PCode γ]

/-- The swaps that bring two blocks to the first two places are written in polynomial time, the
number of blocks being given in unary. -/
theorem polyTime_routeSwaps {B a b : γ → ℕ} (hB : PolyTime fun c => List.replicate (B c) ())
    (ha : PolyTime a) (hb : PolyTime b) : PolyTime fun c => routeSwaps (B c) (a c) (b c) := by
  unfold routeSwaps
  have hr : PolyTime fun c => List.range (B c) := PolyTime.listRange hB
  have h₁ : PolyTime fun c => (List.range (B c)).filter fun t => decide (t < a c) :=
    PolyTime.filter (p := fun c t => decide (t < a c)) (by fun_prop) hr
  have hlim : PolyTime fun c => if b c < a c then b c + 1 else b c :=
    PolyTime.ite (by fun_prop) (by fun_prop) hb
  have h₂ : PolyTime fun c => (List.range (B c)).filter fun t =>
      decide (0 < t ∧ t < if b c < a c then b c + 1 else b c) := by
    refine PolyTime.filter (p := fun c t =>
      decide (0 < t ∧ t < if b c < a c then b c + 1 else b c)) ?_ hr
    have h : PolyTime fun p : γ × ℕ => decide (0 < p.2) &&
        decide (p.2 < if b p.1 < a p.1 then b p.1 + 1 else b p.1) :=
      PolyTime.band (by fun_prop) (PolyTime.natLT PolyTime.snd' (hlim.comp PolyTime.fst'))
    exact h.congr fun p => (Bool.decide_and _ _).symm
  exact h₁.reverse.append h₂.reverse

/-- The site word of a code operator is written in polynomial time, the number of blocks being
given in unary. -/
theorem polyTime_opSites {B : γ → ℕ} {op : γ → CodeOp}
    (hB : PolyTime fun c => List.replicate (B c) ()) (hop : PolyTime op) :
    PolyTime fun c => opSites (B c) (op c) := by
  unfold opSites
  have ha : PolyTime fun c => (op c).2.1 := by fun_prop
  have hb : PolyTime fun c => (op c).2.2 := by fun_prop
  have hroute : PolyTime fun c =>
      (routeSwaps (B c) (op c).2.1 (op c).2.2).map fun t => ((0, t, true, 0) : Site) :=
    PolyTime.map (g := fun (_ : γ) (t : ℕ) => ((0, t, true, 0) : Site)) (by fun_prop)
      (polyTime_routeSwaps hB ha hb)
  have hgadget : ∀ o : Bool, PolyTime fun c =>
      ((routeSwaps (B c) (op c).2.1 (op c).2.2).map fun t => ((0, t, true, 0) : Site)) ++
        gadgetSites o ++
        ((routeSwaps (B c) (op c).2.1 (op c).2.2).map fun t => ((0, t, true, 0) : Site)).reverse :=
    fun o => (hroute.append (polyTime_const _)).append hroute.reverse
  refine PolyTime.finCases (ι := Fin 8) (fun b => b) (fun _ => rfl) (c := fun c => (op c).1)
    (f := fun i c => (![[(1, 4 * (op c).2.1 + 1, false, 0)], [(1, 4 * (op c).2.1 + 1, true, 0)],
      [(1, 4 * (op c).2.1, false, 0)], [(1, 4 * (op c).2.1, true, 1)],
      [(1, 4 * (op c).2.1, true, 2)], [(1, 4 * (op c).2.1 + 1, true, 3)],
      ((routeSwaps (B c) (op c).2.1 (op c).2.2).map fun t => ((0, t, true, 0) : Site)) ++
        gadgetSites false ++
        ((routeSwaps (B c) (op c).2.1 (op c).2.2).map fun t => ((0, t, true, 0) : Site)).reverse,
      ((routeSwaps (B c) (op c).2.1 (op c).2.2).map fun t => ((0, t, true, 0) : Site)) ++
        gadgetSites true ++
        ((routeSwaps (B c) (op c).2.1 (op c).2.2).map fun t => ((0, t, true, 0) : Site)).reverse] :
      Fin 8 → List Site) i) (by fun_prop) fun i => ?_
  fin_cases i
  · change PolyTime fun c => [((1 : Fin 3), 4 * (op c).2.1 + 1, false, (0 : Fin 4))]
    fun_prop
  · change PolyTime fun c => [((1 : Fin 3), 4 * (op c).2.1 + 1, true, (0 : Fin 4))]
    fun_prop
  · change PolyTime fun c => [((1 : Fin 3), 4 * (op c).2.1, false, (0 : Fin 4))]
    fun_prop
  · change PolyTime fun c => [((1 : Fin 3), 4 * (op c).2.1, true, (1 : Fin 4))]
    fun_prop
  · change PolyTime fun c => [((1 : Fin 3), 4 * (op c).2.1, true, (2 : Fin 4))]
    fun_prop
  · change PolyTime fun c => [((1 : Fin 3), 4 * (op c).2.1 + 1, true, (3 : Fin 4))]
    fun_prop
  · exact hgadget false
  · exact hgadget true

/-- The site word of a list of code operators is written in polynomial time, the number of
blocks being given in unary. -/
theorem polyTime_netSites {B : γ → ℕ} {ops : γ → List CodeOp}
    (hB : PolyTime fun c => List.replicate (B c) ()) (hops : PolyTime ops) :
    PolyTime fun c => netSites (B c) (ops c) :=
  PolyTime.flatMap (g := fun c op => opSites (B c) op)
    (polyTime_opSites (hB.comp PolyTime.fst') PolyTime.snd') hops.reverse

/-- The braid word of a site at a point is written in polynomial time, the numbers of the point
being given in unary. -/
theorem polyTime_siteNat {k : γ → Fin 4 → ℕ} {s : γ → Site}
    (hk : ∀ v, PolyTime fun c => List.replicate (k c v) ()) (hs : PolyTime s) :
    PolyTime fun c => siteNat (k c) (s c) := by
  unfold siteNat
  have hpos : PolyTime fun c => (s c).2.1 := by fun_prop
  have hsign : PolyTime fun c => (s c).2.2.1 := by fun_prop
  have hkv : PolyTime fun c => List.replicate (k c (s c).2.2.2) () :=
    PolyTime.unaryApply hk (by fun_prop)
  have hswap : PolyTime fun c => swapNat (s c).2.1 := by
    unfold swapNat
    exact PolyTime.map (g := fun c (i : ℕ) => (4 * (s c).2.1 + i, true)) (by fun_prop)
      (polyTime_const _)
  have htwist : PolyTime fun c =>
      List.replicate (2 * k c (s c).2.2.2) ((s c).2.1, (s c).2.2.1) := by
    refine PolyTime.replicate ((hkv.append hkv).congr fun c => ?_) (hpos.prodMk hsign)
    rw [← List.replicate_add, two_mul]
  have hfull : PolyTime fun c =>
      (List.replicate (k c (s c).2.2.2) fullTwistInvNat).flatten :=
    PolyTime.flatten (PolyTime.replicate hkv (polyTime_const _))
  refine PolyTime.finCases (ι := Fin 3) (fun b => b) (fun _ => rfl) (c := fun c => (s c).1)
    (f := fun i c => (![swapNat (s c).2.1,
      List.replicate (2 * k c (s c).2.2.2) ((s c).2.1, (s c).2.2.1),
      (List.replicate (k c (s c).2.2.2) fullTwistInvNat).flatten] :
      Fin 3 → List (ℕ × Bool)) i) (by fun_prop) fun i => ?_
  fin_cases i
  · exact hswap
  · exact htwist
  · exact hfull

/-- The braid word of a site word at a point is written in polynomial time, the numbers of the
point being given in unary. -/
theorem polyTime_realNat {W : γ → List Site} (hW : PolyTime W) {k : γ → Fin 4 → ℕ}
    (hk : ∀ v, PolyTime fun c => List.replicate (k c v) ()) :
    PolyTime fun c => realNat (k c) (W c) :=
  PolyTime.flatMap (g := fun c s => siteNat (k c) s)
    (polyTime_siteNat (fun v => (hk v).comp PolyTime.fst') PolyTime.snd') hW

/-- The number of block swaps of a site word is computed in unary in polynomial time. -/
theorem polyTime_swapCount {W : γ → List Site} (hW : PolyTime W) :
    PolyTime fun c => List.replicate (swapCount (W c)) () := by
  have h : PolyTime fun c => (W c).filter fun s => decide (s.1 = 0) :=
    PolyTime.filter (p := fun (_ : γ) (s : Site) => decide (s.1 = 0))
      ((PolyTime.of_fin fun i : Fin 3 => decide (i = 0)).comp (by fun_prop)) hW
  exact h.length.congr fun c => by rw [swapCount, List.countP_eq_length_filter]

/-- The number of turns of the full twists of a site word at a point is computed in unary in
polynomial time, the numbers of the point being given in unary. -/
theorem polyTime_turnCount {W : γ → List Site} (hW : PolyTime W) {k : γ → Fin 4 → ℕ}
    (hk : ∀ v, PolyTime fun c => List.replicate (k c v) ()) :
    PolyTime fun c => List.replicate (turnCount (k c) (W c)) () := by
  have h : PolyTime fun c => (W c).filter fun s => decide (s.1 = 2) :=
    PolyTime.filter (p := fun (_ : γ) (s : Site) => decide (s.1 = 2))
      ((PolyTime.of_fin fun i : Fin 3 => decide (i = 2)).comp (by fun_prop)) hW
  exact PolyTime.unarySum (f := fun c (s : Site) => k c s.2.2.2)
    (PolyTime.unaryApply (fun v => (hk v).comp PolyTime.fst') (by fun_prop)) h

/-- The bound of the degree in a variable of the polynomials of a site word is computed in unary
in polynomial time. -/
theorem polyTime_siteDeg (v : Fin 4) {W : γ → List Site} (hW : PolyTime W) :
    PolyTime fun c => List.replicate (siteDeg v (W c)) () := by
  have hf : PolyTime fun p : Fin 3 × Fin 4 =>
      List.replicate (if p.2 = v then (![0, 1, 3] : Fin 3 → ℕ) p.1 else 0) () :=
    PolyTime.of_finite _
  exact PolyTime.unarySum
    (f := fun (_ : γ) (s : Site) => if s.2.2.2 = v then (![0, 1, 3] : Fin 3 → ℕ) s.1 else 0)
    (hf.comp (show PolyTime fun p : γ × Site => (p.2.1, p.2.2.2.2) by fun_prop)) hW

/-- The alternating word of a braid word, in which every letter of the wrong sign is replaced
by `4 j + 3` letters of the other sign, is written in polynomial time, the number `j` being
given in unary. -/
theorem polyTime_altWordNat_succ {W : γ → List (ℕ × Bool)} (hW : PolyTime W) {j : γ → ℕ}
    (hj : PolyTime fun c => List.replicate (j c) ()) :
    PolyTime fun c => altWordNat (j c + 1) (W c) := by
  have hn : PolyTime fun c => List.replicate (4 * (j c + 1) - 1) () := by
    have h : PolyTime fun c => List.replicate (j c) () ++ (List.replicate (j c) () ++
        (List.replicate (j c) () ++ (List.replicate (j c) () ++ List.replicate 3 ()))) :=
      hj.append (hj.append (hj.append (hj.append (polyTime_const _))))
    refine h.congr fun c => ?_
    simp only [List.replicate_append_replicate]
    congr 1
    omega
  have hp : PolyTime fun p : γ × ℕ × Bool => decide (p.2.2 = decide (p.2.1 % 2 = 0)) :=
    PolyTime.bool₃ (fun b c _ => decide (b = c)) (f := fun p : γ × ℕ × Bool => p.2.2)
      (g := fun p => decide (p.2.1 % 2 = 0)) (h := fun _ => true)
      (by fun_prop) (by fun_prop) (by fun_prop)
  have hg : PolyTime fun p : γ × ℕ × Bool =>
      if p.2.2 = decide (p.2.1 % 2 = 0) then [p.2]
        else List.replicate (4 * (j p.1 + 1) - 1) (p.2.1, !p.2.2) :=
    PolyTime.ite hp (by fun_prop) (PolyTime.replicate (hn.comp PolyTime.fst') (by fun_prop))
  exact PolyTime.flatMap (g := fun c (x : ℕ × Bool) =>
    if x.2 = decide (x.1 % 2 = 0) then [x]
      else List.replicate (4 * (j c + 1) - 1) (x.1, !x.2)) hg hW

/-- The number of letters of the wrong sign of a braid word is computed in unary in polynomial
time. -/
theorem polyTime_wrongCount {W : γ → List (ℕ × Bool)} (hW : PolyTime W) :
    PolyTime fun c => List.replicate (wrongCount (W c)) () := by
  have hp : PolyTime fun p : γ × ℕ × Bool => p.2.2 != decide (p.2.1 % 2 = 0) :=
    PolyTime.bool₃ (fun b c _ => b != c) (f := fun p : γ × ℕ × Bool => p.2.2)
      (g := fun p => decide (p.2.1 % 2 = 0)) (h := fun _ => true)
      (by fun_prop) (by fun_prop) (by fun_prop)
  have h : PolyTime fun c => (W c).filter fun x => x.2 != decide (x.1 % 2 = 0) :=
    PolyTime.filter (p := fun (_ : γ) (x : ℕ × Bool) => x.2 != decide (x.1 % 2 = 0)) hp hW
  exact h.length.congr fun c => by rw [wrongCount, List.countP_eq_length_filter]

/-- A word whose letters are bounded by a number given in unary is written with its letters in
unary in polynomial time. -/
theorem polyTime_unaryWord_of_le {W : γ → List (ℕ × Bool)} (hW : PolyTime W) {N : γ → ℕ}
    (hN : PolyTime fun c => List.replicate (N c) ()) (hle : ∀ c, ∀ a ∈ W c, a.1 ≤ N c) :
    PolyTime fun c => unaryWord (W c) := by
  have hmin : PolyTime fun p : γ × ℕ × Bool => List.replicate (min p.2.1 (N p.1)) () :=
    PolyTime.unaryMin (n := fun p : γ × ℕ × Bool => p.2.1) (b := fun p => N p.1) (by fun_prop)
      (hN.comp PolyTime.fst')
  have h : PolyTime fun c => (W c).map fun a => (List.replicate (min a.1 (N c)) (), a.2) :=
    PolyTime.map (g := fun c (a : ℕ × Bool) => (List.replicate (min a.1 (N c)) (), a.2))
      (hmin.prodMk (by fun_prop)) hW
  refine h.congr fun c => List.map_congr_left fun a ha => ?_
  rw [min_eq_left (hle c a ha)]

end JonesDichotomy
