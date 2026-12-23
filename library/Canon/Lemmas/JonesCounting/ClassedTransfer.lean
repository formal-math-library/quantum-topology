import Canon.Lemmas.Complexity.NumberField.InterpolationValue
import Canon.Lemmas.Complexity.NumberField.Write
import Canon.Lemmas.Graph.Classed.Read
import Canon.Lemmas.JonesCounting.DartTables
import Canon.Lemmas.JonesCounting.QueryReducible
import Canon.Lemmas.JonesCounting.ReadWord
import Canon.Lemmas.LinkPoly.JonesCoordinateSize

/-!
# Questions about the Jones polynomial as questions about a multigraph with classes

Several reductions replace a question about a value of the Jones polynomial of a diagram by a
question about a sum over the sets of edges of a multigraph with classes of edges built from the
diagram: the checkerboard graph, or a graph built on its darts. This file holds the part that
does not depend on the graph. If the word of the multigraph is read in polynomial time from the
numbers and bits of the word of the diagram, and the value of the Jones polynomial is a factor,
computed in polynomial time from these numbers and bits, times the value of the multigraph, then
a reduction by questions to the Jones polynomial is a reduction by questions to the values of
the multigraphs (`Complexity.QueryReducible.classed_of_jones`).
-/

namespace JonesCounting

open Complexity Computability Diagram Diagram.PD

/-- The parser reads, from the word of an oriented diagram followed by its three rows of bits,
the numbers and the bits of the diagram. -/
theorem isRecordOf_readNatsBits_markedCode (D : PD) (o : D.Orientation) :
    IsRecordOf D o (readNatsBits (D.recordCode o ++
      ((List.ofFn fun c => D.isOver ((c, 0) : Fin D.numCrossings × ZMod 4)) ++
        (List.ofFn fun c => o.out ((c, 0) : Fin D.numCrossings × ZMod 4)) ++
        List.ofFn o.loopDir).map Γ'.bit)) := by
  have h : D.recordCode o = natListCode (D.numCrossings ::
      ((List.finRange D.numCrossings).flatMap (D.recordList o) ++ List.replicate D.loops 0)) :=
    rfl
  rw [h, readNatsBits_natListCode_append]
  exact ⟨rfl, rfl⟩

end JonesCounting

namespace Complexity

open Computability Diagram JonesCounting LinkPoly

attribute [local instance] Complexity.instPCodeMachineLetter

/-- **The questions about the Jones polynomial are carried to multigraphs with classes.** Let
`K` be a field with a finite basis `b` over `ℚ` and `x` a nonzero element of `K`. Let a function
`g` be computed by questions to the problem of writing in the basis `b` the value at
`t ^ (1 / 2) = x` of the Jones polynomial of the oriented diagrams `ι a`, each given by its
record word followed by its three rows of bits. Let `F` be a function of the multigraphs with
`r` classes of edges whose value is written by a word of length at most `B` of the number of
edges. For every `a` let `Γ a` be a multigraph with the property `P` and at most `E (N + l)`
edges, `N` the number of crossings and `l` the number of components without crossings of the
diagram, such that, at the numbers and bits `p` of the word of the diagram, the word of `Γ a`
is the word of the list of numbers `W p` and `c p * F (Γ a)` is the value of the Jones
polynomial, `W` and `c` being computed in polynomial time. Then `g` is computed by questions to
the problem of writing in the basis `b` the value `F` of a multigraph with classes that has the
property `P`, given by its word. -/
theorem QueryReducible.classed_of_jones {n r : ℕ} {K : Type} [Field K] [Algebra ℚ K]
    (b : Module.Basis (Fin n) ℚ K) (x : Kˣ) {α₂ : Type} {ι : α₂ → Σ D : PD, D.Orientation}
    {g : List Bool → ℕ}
    (h : QueryReducible g
      (fun a : α₂ => (ι a).1.recordCode (ι a).2 ++
        ((List.ofFn fun c => (ι a).1.isOver ((c, 0) : Fin (ι a).1.numCrossings × ZMod 4)) ++
          (List.ofFn fun c => (ι a).2.out ((c, 0) : Fin (ι a).1.numCrossings × ZMod 4)) ++
          List.ofFn (ι a).2.loopDir).map Γ'.bit)
      (coordinateCode b)
      (fun a : α₂ => LaurentPolynomial.eval₂ (Int.castRingHom K) x (jones (ι a).1 (ι a).2)))
    {F : Graph.Classed r → K} (B : Polynomial ℕ)
    (hB : ∀ G : Graph.Classed r, (coordinateCode b (F G)).length ≤ B.eval G.2.length)
    {W : List ℕ × List Bool → List ℕ} (hW : PolyTime W)
    {c : List ℕ × List Bool → K} (hc : FieldPolyTime b c)
    (Γ : α₂ → Graph.Classed r) (E : Polynomial ℕ)
    (hE : ∀ a, (Γ a).2.length ≤ E.eval ((ι a).1.numCrossings + (ι a).1.loops))
    (hΓ : ∀ a p, IsRecordOf (ι a).1 (ι a).2 p → natListCode (W p) = (Γ a).code)
    (hval : ∀ a p, IsRecordOf (ι a).1 (ι a).2 p →
      c p * F (Γ a) = LaurentPolynomial.eval₂ (Int.castRingHom K) x (jones (ι a).1 (ι a).2))
    {P : (Σ n : ℕ, List (Sym2 (Fin n))) → Prop} (hP : ∀ a, P (Γ a).toSym) :
    QueryReducible g (fun G : {G : Graph.Classed r // P G.toSym} => G.1.code) (coordinateCode b)
      fun G => F G.1 := by
  obtain ⟨R, hR, hRspec⟩ := exists_fieldPolyTime_read b (RingHom.id K) b
  have hword : PolyTime fun l : List ℕ => l.flatMap fun k =>
      (if k = 0 then [Γ'.bit false] else (k.bits.map Γ'.bit).reverse) ++ [Γ'.comma] := by
    have hbit : PolyTime Γ'.bit := PolyTime.of_bool _
    fun_prop
  have hS : PolyTime fun w : List Γ' => natListCode (W (readNatsBits w)) :=
    hword.comp (hW.comp polyTime_readNatsBits)
  have hC : PolyTime fun q : List Γ' × List Γ' =>
      coordinateCode b (c (readNatsBits q.1) * R q.2) :=
    ((hc.comp (polyTime_readNatsBits.comp PolyTime.fst')).mul
      (hR.comp PolyTime.snd')).coordinateCode
  have hrec := fun a => isRecordOf_readNatsBits_markedCode (ι a).1 (ι a).2
  have hG : ∀ a (G : {G : Graph.Classed r // P G.toSym}),
      G.1.code = natListCode (W (readNatsBits ((ι a).1.recordCode (ι a).2 ++
        ((List.ofFn fun c => (ι a).1.isOver ((c, 0) : Fin (ι a).1.numCrossings × ZMod 4)) ++
          (List.ofFn fun c => (ι a).2.out ((c, 0) : Fin (ι a).1.numCrossings × ZMod 4)) ++
          List.ofFn (ι a).2.loopDir).map Γ'.bit))) → G.1 = Γ a :=
    fun a G hGa => Graph.Classed.code_injective r (hGa.trans (hΓ a _ (hrec a)))
  refine h.transfer hS hC (B.comp E) (fun a => ?_) (fun a G hGa => ?_) (fun a G hGa => ?_)
  · exact ⟨⟨Γ a, hP a⟩, (hΓ a _ (hrec a)).symm⟩
  · rw [hG a G hGa, Polynomial.eval_comp]
    refine (hB _).trans (Polynomial.eval_mono_nat B ((hE a).trans (Polynomial.eval_mono_nat E ?_)))
    have h1 := (ι a).1.numCrossings_add_loops_le_length_recordCode (ι a).2
    rw [List.length_append]
    omega
  · rw [hG a G hGa, hRspec, RingHom.id_apply, hval a _ (hrec a)]

end Complexity
