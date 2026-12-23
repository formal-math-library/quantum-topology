import Canon.Lemmas.Complexity.Window.OfTM2
import Canon.Lemmas.Complexity.Window.VerifierPolyTime
import Canon.Lemmas.Quantum.Wire.Counting

/-!
# The verifier of a counting function as a family of reversible programs

A relation `R x y` on words of bits that is decided in polynomial time is decided, for words
`y` of the length `q(|x|)`, by reversible programs of controlled negations written in
polynomial time from `x`: the program of `x`, started with `y` on the wires `1, …, q(|x|)` and
`false` on every other wire, leaves `R x y` on a wire `out x`
(`JonesCounting.exists_verifierOps_of_inFP`).

The program is that of a run of a window machine (`Complexity.WindowMachine.verifierOps`) that
simulates the machine deciding `R` (`Complexity.exists_windowMachine`): the letters of `x` are
written as constants on the input row of the tableau, the letters of `y` are read from the
wires.
-/

namespace JonesCounting

open Complexity Quantum.Wire

/-- The word that the input row reads from wires that hold a word `y` of bits: the constant
letters, then the letter `a₁` for each `true` of `y` and the letter `a₀` for each `false`. -/
theorem inputWord_loadWord (u : List ℕ) (a₀ a₁ : ℕ) (y : List Bool) :
    WindowMachine.inputWord u a₀ a₁ 1 y.length (loadWord 1 y) =
      u ++ y.map fun b => if b then a₁ else a₀ := by
  unfold WindowMachine.inputWord
  congr 1
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  have hi : i < y.length := by simpa using h2
  rw [List.getElem_map, List.getElem_map, List.getElem_range, loadWord_add,
    List.getD_eq_getElem _ _ hi]

/-- **The verifier as reversible programs.** Let the relation `R` on pairs of words of bits be
decided in polynomial time, and let `q` be a polynomial. There are programs `ops x` of
controlled negations, written in polynomial time from `x`, and wires `out x`, computed in unary
in polynomial time, such that every controlled negation has at least one and at most three
distinct wires among `1, …, out x`, and such that the program of `x`, run on the values of the
wires that show a word `y` of `q(|x|)` bits on the wires from `1` on and `false` elsewhere,
leaves `R x y` on the wire `out x`. -/
theorem exists_verifierOps_of_inFP {R : List Bool → List Bool → Bool}
    (hR : InFP (Computability.encodingProd (Computability.encodingList Bool)
        (Computability.encodingList Bool)).encode
      (fun b : Bool => [b]) (fun xy : List Bool × List Bool => R xy.1 xy.2))
    (q : Polynomial ℕ) :
    ∃ (ops : List Bool → List (List ℕ)) (out : List Bool → ℕ),
      PolyTime ops ∧ PolyTime (fun x => List.replicate (out x) ()) ∧
      ∀ x, 1 ≤ out x ∧
        (∀ op ∈ ops x, op ≠ [] ∧ op.length ≤ 3 ∧ op.Nodup ∧ ∀ a ∈ op, 1 ≤ a ∧ a ≤ out x) ∧
        ∀ y : List Bool, y.length = q.eval x.length →
          runOps (ops x) (loadWord 1 y) (out x) = R x y := by
  obtain ⟨-, -, M, p, hM⟩ := hR
  obtain ⟨W, i₀, i₁, q₀, ι, o, hW, hi₀, hi₁, hq₀, hι, hιinj, ho, hoinj, hrun⟩ :=
    exists_windowMachine M
  have hn : PolyTime fun x : List Bool => List.replicate x.length () := polyTime_length
  have he : PolyTime fun x : List Bool => List.replicate (q.eval x.length) () :=
    ((polyTime_unary_eval q).comp polyTime_length).congr fun x => by rw [List.length_replicate]
  have hT : PolyTime fun x : List Bool =>
      List.replicate (p.eval (x.length + q.eval x.length)) () :=
    ((polyTime_unary_eval p).comp (hn.append he)).congr fun x => by
      rw [List.length_append, List.length_replicate, List.length_replicate]
  have hu : PolyTime fun x : List Bool => x.map fun b => ι (Sum.inl b) :=
    PolyTime.map (g := fun (_ : List Bool) (b : Bool) => ι (Sum.inl b))
      ((PolyTime.of_finite fun b : Bool => ι (Sum.inl b)).comp PolyTime.snd') polyTime_id
  refine ⟨fun x => W.verifierOps q₀ i₀ i₁ (ι (Sum.inr false)) (ι (Sum.inr true)) (o true)
      (x.map fun b => ι (Sum.inl b)) (q.eval x.length) (p.eval (x.length + q.eval x.length)),
    fun x => W.verifierOut x.length (q.eval x.length) (p.eval (x.length + q.eval x.length)),
    W.polyTime_verifierOps _ _ _ _ _ _ hu he hT, W.polyTime_verifierOut hn he hT,
    fun x => ⟨?_, ?_, fun y hy => ?_⟩⟩
  · exact (Nat.le_add_left 1 (q.eval x.length)).trans (Nat.le_add_right _ _)
  · have h := W.forall_mem_verifierOps q₀ i₀ hi₁ (ι (Sum.inr false)) (ι (Sum.inr true))
      (ho true) (x.map fun b => ι (Sum.inl b)) (q.eval x.length)
      (p.eval (x.length + q.eval x.length))
    rwa [List.length_map] at h
  · have hne : ι (Sum.inr false) ≠ ι (Sum.inr true) := fun h => by
      simpa using hιinj h
    have hu' : ∀ a ∈ x.map fun b => ι (Sum.inl b), a < W.numSymbols := by
      intro a ha
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha
      exact hι _
    have h := WindowMachine.runOps_verifierOps hW hq₀ hi₀ hi₁ (hι (Sum.inr false))
      (hι (Sum.inr true)) hne (ho true) hu' (q.eval x.length)
      (p.eval (x.length + q.eval x.length)) (loadWord 1 y) fun j hj => by
        obtain ⟨k, rfl⟩ : ∃ k, j = 1 + k := ⟨j - 1, by omega⟩
        rw [loadWord_add, List.getD_eq_default _ _ (by omega)]
    rw [List.length_map] at h
    rw [h, ← hy, inputWord_loadWord]
    -- the run of the machine
    have hout : OutputsWithin M (x.map Sum.inl ++ y.map Sum.inr) [R x y]
        (p.eval (x.length + y.length)) := by
      have h0 := hM (x, y)
      have hlen : ((Computability.encodingProd (Computability.encodingList Bool)
          (Computability.encodingList Bool)).encode (x, y)).length = x.length + y.length := by
        simp [Computability.encodingProd, Computability.encodingList]
      rw [hlen] at h0
      exact h0
    have hword : ((x.map fun b => ι (Sum.inl b)) ++
        y.map fun b => if b then ι (Sum.inr true) else ι (Sum.inr false)) =
        (x.map Sum.inl ++ y.map Sum.inr).map ι := by
      rw [List.map_append, List.map_map, List.map_map]
      congr 1
      refine List.map_congr_left fun b _ => ?_
      cases b <;> rfl
    rw [hword, hrun _ _ _ hout]
    cases hRxy : R x y
    · simpa using fun h : o false = o true => by simpa using hoinj h
    · simp

end JonesCounting
