import Canon.Graph.EdgeListCode
import Canon.Lemmas.Complexity.PolyTime.NatSub
import Canon.Lemmas.JonesCounting.ReadWord

/-!
# Reading the edge-list code of a multigraph

The word `Graph.edgeListCode G` writes the number of vertices, the number of edges and the two
ends of every edge as self-delimiting numerals: every binary digit twice, then the two bits
`0`, `1`. This file reads it back on the typed layer `Complexity.PolyTime`. A first pass over
the bits, two at a time, turns a doubled digit into that digit and an end mark into a comma;
the result is the word `Complexity.natListCode` of the numbers written, which
`Complexity.readNatsBits` reads. A second pass puts the numbers after the first two in pairs.

* `Graph.readEdgeList`: the reader, defined on every word of bits.
* `Graph.readEdgeList_edgeListCode`: on the code of a multigraph it returns the number of
  vertices and the pairs of the numbers of the ends of the edges, the smaller end first.
* `Graph.polyTime_readEdgeList`, `Graph.exists_polyTime_readEdgeList`: it is computed in
  polynomial time.
* `Graph.injective_edgeListCode`: the code is injective.
-/

namespace Graph

open Complexity PCode Computability

attribute [local instance] Complexity.instPCodeMachineLetter

/-- What the first pass does with one bit, given the bit kept from the step before, if any.
A first bit of a pair is kept. A second bit closes the pair: two equal bits give that bit as a
letter, two different bits give a comma. -/
def pairEmit : Option Bool × Bool → Option Bool × List Γ'
  | (none, c) => (some c, [])
  | (some p, c) => (none, [bif p == c then Γ'.bit p else Γ'.comma])

/-- One step of the first pass. The state holds the bit kept, if any, and the letters written
so far. -/
def pairStep (s : Option Bool × List Γ') (c : Bool) : Option Bool × List Γ' :=
  ((pairEmit (s.1, c)).1, s.2 ++ (pairEmit (s.1, c)).2)

/-- Reading digits that are written twice adds them to the letters written. -/
theorem foldl_pairStep_doubled (ds : List Bool) (out : List Γ') (w : List Bool) :
    ((ds.flatMap fun b => [b, b]) ++ w).foldl pairStep (none, out) =
      w.foldl pairStep (none, out ++ ds.map Γ'.bit) := by
  induction ds generalizing out with
  | nil => rw [List.flatMap_nil, List.nil_append, List.map_nil, List.append_nil]
  | cons b ds ih =>
    rw [List.flatMap_cons, List.append_assoc, List.cons_append, List.cons_append,
      List.nil_append, List.foldl_cons, List.foldl_cons]
    have e : pairStep (pairStep (none, out) b) b = (none, out ++ [Γ'.bit b]) := by
      cases b <;> simp [pairStep, pairEmit]
    rw [e, ih, List.map_cons, List.append_assoc]
    rfl

/-- Reading a self-delimiting numeral adds the binary numeral of the number and a comma to the
letters written. -/
theorem foldl_pairStep_selfDelimitingNat (k : ℕ) (out : List Γ') (w : List Bool) :
    (selfDelimitingNat k ++ w).foldl pairStep (none, out) =
      w.foldl pairStep (none, out ++ (binaryNat k ++ [Γ'.comma])) := by
  have e : (if k = 0 then [false] else k.bits.reverse).map Γ'.bit = binaryNat k := by
    unfold binaryNat
    split_ifs
    · rfl
    · rw [List.map_reverse]
  have e' : pairStep (pairStep (none, out ++ binaryNat k) false) true =
      (none, out ++ (binaryNat k ++ [Γ'.comma])) := by
    simp [pairStep, pairEmit]
  rw [selfDelimitingNat, List.append_assoc, foldl_pairStep_doubled, e, List.cons_append,
    List.cons_append, List.nil_append, List.foldl_cons, List.foldl_cons, e']

/-- Reading the self-delimiting numerals of a list of numbers adds the word of the list to the
letters written. -/
theorem foldl_pairStep_flatMap (l : List ℕ) (out : List Γ') (w : List Bool) :
    (l.flatMap selfDelimitingNat ++ w).foldl pairStep (none, out) =
      w.foldl pairStep (none, out ++ natListCode l) := by
  induction l generalizing out with
  | nil =>
    rw [List.flatMap_nil, List.nil_append]
    change _ = w.foldl pairStep (none, out ++ [])
    rw [List.append_nil]
  | cons k l ih =>
    rw [List.flatMap_cons, List.append_assoc, foldl_pairStep_selfDelimitingNat, ih,
      List.append_assoc]
    rfl

/-- The code of a multigraph is made of the self-delimiting numerals of the number of vertices,
the number of edges and the numbers, raised by one, of the ends of the edges. -/
theorem edgeListCode_eq_numerals (G : Σ n : ℕ, List (Sym2 (Fin n))) :
    edgeListCode G = (G.1 :: G.2.length ::
      G.2.flatMap fun e => [(e.inf : ℕ) + 1, (e.sup : ℕ) + 1]).flatMap selfDelimitingNat := by
  rw [edgeListCode, List.flatMap_cons, List.flatMap_cons, List.flatMap_assoc, List.append_assoc]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]

/-- One step of the second pass. The state holds the number kept, if any, as a list with at
most one member, and the pairs made so far. A first number is kept; a second number closes the
pair, and both are lowered by one. -/
def endsStep (s : List ℕ × List (ℕ × ℕ)) (x : ℕ) : List ℕ × List (ℕ × ℕ) :=
  bif s.1.isEmpty then ([x], s.2) else ([], s.2 ++ [(s.1.head?.getD 0 - 1, x - 1)])

/-- The second pass on the numbers, raised by one, of a list of pairs gives the pairs. -/
theorem foldl_endsStep (es : List (ℕ × ℕ)) (acc : List (ℕ × ℕ)) :
    (es.flatMap fun e => [e.1 + 1, e.2 + 1]).foldl endsStep ([], acc) = ([], acc ++ es) := by
  induction es generalizing acc with
  | nil => rw [List.flatMap_nil, List.foldl_nil, List.append_nil]
  | cons e es ih =>
    rw [List.flatMap_cons, List.cons_append, List.cons_append, List.nil_append, List.foldl_cons,
      List.foldl_cons]
    have h : endsStep (endsStep ([], acc) (e.1 + 1)) (e.2 + 1) = ([], acc ++ [e]) := rfl
    rw [h, ih, List.append_assoc]
    rfl

/-- The reader of edge-list codes, defined on every word of bits: the first number written and
the pairs made of the numbers after the second, each lowered by one. -/
def readEdgeList (w : List Bool) : ℕ × List (ℕ × ℕ) :=
  ((readNatsBits (w.foldl pairStep (none, [])).2).1.head?.getD 0,
    ((readNatsBits (w.foldl pairStep (none, [])).2).1.tail.tail.foldl endsStep ([], [])).2)

/-- On the code of a multigraph the reader returns the number of vertices and the pairs of the
numbers of the ends of the edges, the smaller end first. -/
theorem readEdgeList_edgeListCode (G : Σ n : ℕ, List (Sym2 (Fin n))) :
    readEdgeList (edgeListCode G) = (G.1, G.2.map fun e => ((e.inf : ℕ), (e.sup : ℕ))) := by
  have h := foldl_pairStep_flatMap (G.1 :: G.2.length ::
    G.2.flatMap fun e => [(e.inf : ℕ) + 1, (e.sup : ℕ) + 1]) [] []
  rw [List.append_nil, ← edgeListCode_eq_numerals, List.foldl_nil, List.nil_append] at h
  have e : (G.2.flatMap fun e => [(e.inf : ℕ) + 1, (e.sup : ℕ) + 1]) =
      (G.2.map fun e => ((e.inf : ℕ), (e.sup : ℕ))).flatMap fun e => [e.1 + 1, e.2 + 1] := by
    rw [List.flatMap_map]
  rw [readEdgeList, h, readNatsBits_natListCode]
  change (G.1, ((G.2.flatMap fun e => [(e.inf : ℕ) + 1, (e.sup : ℕ) + 1]).foldl endsStep
    ([], [])).2) = _
  rw [e, foldl_endsStep, List.nil_append]

/-- A step of the first pass adds at most one letter to the letters written. -/
theorem size_pairStep_le (s : Option Bool × List Γ') (c : Bool) :
    size (pairStep s c) ≤ size s + 4 := by
  obtain ⟨p, out⟩ := s
  have h₁ : size (pairEmit (p, c)).1 ≤ size p + 2 := by
    rcases p with _ | _ | _ <;> cases c <;> decide
  have h₂ : size (pairEmit (p, c)).2 ≤ 2 := by
    rcases p with _ | _ | _ <;> cases c <;> decide
  rw [pairStep, size_prod, size_prod, size_append]
  dsimp only
  omega

/-- The first pass is computed in polynomial time. -/
theorem polyTime_foldl_pairStep :
    PolyTime fun w : List Bool => w.foldl pairStep (none, []) := by
  have hemit : PolyTime fun p : List Bool × (Option Bool × List Γ') × Bool =>
      pairEmit (p.2.1.1, p.2.2) :=
    (PolyTime.of_finite pairEmit).comp
      ((PolyTime.fst'.comp (PolyTime.fst'.comp PolyTime.snd')).prodMk
        (PolyTime.snd'.comp PolyTime.snd'))
  have hstep : PolyTime fun p : List Bool × (Option Bool × List Γ') × Bool =>
      pairStep p.2.1 p.2.2 :=
    hemit.fst.prodMk ((PolyTime.snd'.comp (PolyTime.fst'.comp PolyTime.snd')).append hemit.snd)
  exact PolyTime.foldl_of_size_le_add (f := fun _ : List Bool => pairStep)
    (init := fun _ => (none, [])) (l := fun w => w) hstep (polyTime_const _) polyTime_id
    (Polynomial.C 4) fun c b a _ => by
      rw [Polynomial.eval_C]
      exact size_pairStep_le b a

/-- A step of the second pass adds at most the size of the number read, and three letters, to
the code of the state. -/
theorem size_endsStep_le (s : List ℕ × List (ℕ × ℕ)) (x : ℕ) :
    size (endsStep s x) ≤ size s + (size x + 3) := by
  obtain ⟨keep, acc⟩ := s
  cases keep with
  | nil =>
    change size (([x], acc) : List ℕ × List (ℕ × ℕ)) ≤ _
    rw [size_prod, size_prod, size_cons, size_nil]
    dsimp only
    omega
  | cons u keep =>
    change size (([], acc ++ [(u - 1, x - 1)]) : List ℕ × List (ℕ × ℕ)) ≤ _
    have h₁ : size (u - 1) ≤ size u := by
      rw [size_nat, size_nat]
      exact Nat.size_le_size (Nat.sub_le u 1)
    have h₂ : size (x - 1) ≤ size x := by
      rw [size_nat, size_nat]
      exact Nat.size_le_size (Nat.sub_le x 1)
    rw [size_prod, size_prod, size_append, size_cons, size_cons, size_nil, size_nil, size_prod]
    dsimp only
    omega

/-- The second pass is computed in polynomial time. -/
theorem polyTime_foldl_endsStep :
    PolyTime fun l : List ℕ => l.foldl endsStep ([], []) := by
  have hkeep : PolyTime fun p : List ℕ × (List ℕ × List (ℕ × ℕ)) × ℕ => p.2.1.1 :=
    PolyTime.fst'.comp (PolyTime.fst'.comp PolyTime.snd')
  have hacc : PolyTime fun p : List ℕ × (List ℕ × List (ℕ × ℕ)) × ℕ => p.2.1.2 :=
    PolyTime.snd'.comp (PolyTime.fst'.comp PolyTime.snd')
  have hx : PolyTime fun p : List ℕ × (List ℕ × List (ℕ × ℕ)) × ℕ => p.2.2 :=
    PolyTime.snd'.comp PolyTime.snd'
  have hone : PolyTime fun _ : List ℕ × (List ℕ × List (ℕ × ℕ)) × ℕ => (1 : ℕ) :=
    polyTime_const 1
  have hpair : PolyTime fun p : List ℕ × (List ℕ × List (ℕ × ℕ)) × ℕ =>
      (p.2.1.1.head?.getD 0 - 1, p.2.2 - 1) :=
    ((hkeep.head?.getD (polyTime_const 0)).natSub hone).prodMk (hx.natSub hone)
  have hstep : PolyTime fun p : List ℕ × (List ℕ × List (ℕ × ℕ)) × ℕ =>
      endsStep p.2.1 p.2.2 :=
    PolyTime.bif hkeep.isEmpty ((hx.cons (polyTime_const [])).prodMk hacc)
      ((polyTime_const []).prodMk (hacc.append (hpair.cons (polyTime_const []))))
  exact PolyTime.foldl_of_size_le_add (f := fun _ : List ℕ => endsStep)
    (init := fun _ => ([], [])) (l := fun l => l) hstep (polyTime_const _) polyTime_id
    (Polynomial.X + Polynomial.C 3) fun c b a ha => by
      rw [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      have h₁ := size_endsStep_le b a
      have h₂ : size a ≤ size c := size_le_of_mem ha
      omega

/-- The reader of edge-list codes is computed in polynomial time. -/
theorem polyTime_readEdgeList : PolyTime readEdgeList := by
  have hnums : PolyTime fun w : List Bool => (readNatsBits (w.foldl pairStep (none, [])).2).1 :=
    (polyTime_readNatsBits.comp polyTime_foldl_pairStep.snd).fst
  exact (hnums.head?.getD (polyTime_const 0)).prodMk
    (polyTime_foldl_endsStep.comp hnums.tail.tail).snd

/-- The edge-list code is read in polynomial time: the number of vertices and the pairs of the
numbers of the ends of the edges, the smaller end first. -/
theorem exists_polyTime_readEdgeList :
    ∃ R : List Bool → ℕ × List (ℕ × ℕ), PolyTime R ∧
      ∀ G : Σ n : ℕ, List (Sym2 (Fin n)),
        R (edgeListCode G) = (G.1, G.2.map fun e => ((e.inf : ℕ), (e.sup : ℕ))) :=
  ⟨readEdgeList, polyTime_readEdgeList, readEdgeList_edgeListCode⟩

/-- The edge-list code is injective: the reader recovers the number of vertices and the two
ends of every edge. -/
theorem injective_edgeListCode : Function.Injective edgeListCode := by
  rintro ⟨n, l⟩ ⟨n', l'⟩ h
  have hr := congrArg readEdgeList h
  rw [readEdgeList_edgeListCode, readEdgeList_edgeListCode, Prod.mk.injEq] at hr
  obtain ⟨hn, hl⟩ := hr
  dsimp only at hn hl
  subst hn
  have hinj : Function.Injective fun e : Sym2 (Fin n) => ((e.inf : ℕ), (e.sup : ℕ)) := by
    intro e e' he
    rw [Prod.mk.injEq] at he
    exact Sym2.inf_eq_inf_and_sup_eq_sup.1 ⟨Fin.ext he.1, Fin.ext he.2⟩
  rw [hinj.list_map hl]

end Graph
