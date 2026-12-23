/-
The classical traces of the proofs are the official ones.
-/
import Canon.Other.Proofs.Lemmas.Skein.BasedQuantumTorus.Basis
import Canon.Other.Proofs.Skein.QuantumTrace.ClassicalTrace
import Canon.Published2.ShearMonodromy

/-!
# The classical trace in shear coordinates

In the proofs a closed curve may also turn back in a face, through the side by which it has entered,
and each passage carries the sign of the full turns of the tangent.  The official crossing words are
those without such turns and with positive signs, and the official classical trace is taken for any
units in the place of the square roots of the shear coordinates.

## Main results

* `Published2.Links.ShearMonodromy.turnMatrix_eq`, `shearMatrix_eq`: the matrices agree.
* `Published2.Links.ShearMonodromy.crossingWordEquiv`: the crossing words.
* `Published2.Links.ShearMonodromy.classicalTrace_eq`: the classical traces.
-/

noncomputable section

namespace Published2.Links.ShearMonodromy

open Canon Canon.TriangleGluing

variable {E F : Type*}

/-- The official passage of a passage of the proofs that does not turn back. -/
def toPassage (p : Step F) : F × Fin 3 × Bool := (p.entry.1, p.entry.2, decide (p.turn = .left))

/-- **Turn matrices.** Over a commutative ring the matrix of a turn of the proofs is the official
one. -/
theorem turnMatrix_eq (R : Type*) [CommRing R] :
    Canon.turnMatrix R = Published2.ShearMonodromy.turnMatrix R := by
  funext b
  cases b <;> rfl

/-- A passage leaves its face officially as in the proofs. -/
theorem exit_eq {p : Step F} (h : p.turn ≠ .back) :
    p.exit = ((toPassage p).1, Surface.exitSide (toPassage p).2.1 (toPassage p).2.2) := by
  obtain ⟨e, t, ε⟩ := p
  cases t
  exacts [rfl, rfl, (h rfl).elim]

/-- **Crossing words.** A list of passages that do not turn back is a crossing word in the sense of
the proofs exactly if it is an official one. -/
theorem isCrossingWord_iff {G : TriangleGluing E F} {l : List (Step F)}
    (h : ∀ p ∈ l, p.turn ≠ .back) :
    Published2.ShearMonodromy.IsCrossingWord G.side (l.map toPassage) ↔
      l ≠ [] ∧ ∀ p ∈ l.zip (l.rotate 1), G.side p.1.exit.1 p.1.exit.2 =
        G.side p.2.entry.1 p.2.entry.2 ∧ p.2.entry ≠ p.1.exit := by
  cases l with
  | nil => simp [Published2.ShearMonodromy.IsCrossingWord]
  | cons a l =>
    refine and_congr (by simp) ?_
    rw [← Cycle.map_coe, Cycle.chain_map, Cycle.chain_coe_cons, ← List.cons_append,
      List.isChain_cons_append_singleton_iff_forall₂, List.forall₂_iff_zip, List.rotate_cons_succ,
      List.rotate_zero, and_iff_right (by simp), Prod.forall]
    refine forall₃_congr fun p q hp => ?_
    rw [exit_eq (h p (List.of_mem_zip hp).1), ne_comm]
    rfl

/-- The passage of the proofs with positive sign that belongs to an official passage. -/
def ofPassage (s : F × Fin 3 × Bool) : Step F := ⟨(s.1, s.2.1), bif s.2.2 then .left else .right, 1⟩

theorem toPassage_ofPassage (s : F × Fin 3 × Bool) : toPassage (ofPassage s) = s := by
  obtain ⟨f, a, b⟩ := s
  cases b <;> rfl

theorem ofPassage_toPassage {p : Step F} (h : p.turn ≠ .back) (hp : p.sign = 1) :
    ofPassage (toPassage p) = p := by
  obtain ⟨e, t, ε⟩ := p
  obtain rfl : ε = 1 := hp
  cases t
  exacts [rfl, rfl, (h rfl).elim]

/-- **Crossing words as structures.** The official crossing words are the crossing words of the
proofs without turns back and with positive signs. -/
def crossingWordEquiv (G : TriangleGluing E F) :
    {w : G.CrossingWord // ∀ p ∈ w.steps, p.turn ≠ .back ∧ p.sign = 1} ≃
      {l // Published2.ShearMonodromy.IsCrossingWord G.side l} where
  toFun w := ⟨w.1.steps.map toPassage, (isCrossingWord_iff fun p hp => (w.2 p hp).1).2
    ⟨w.1.steps_ne_nil, w.1.glued⟩⟩
  invFun l :=
    have h : ∀ p ∈ l.1.map ofPassage, p.turn ≠ .back ∧ p.sign = 1 := by
      simp only [List.mem_map]
      rintro _ ⟨⟨f, a, b⟩, -, rfl⟩
      cases b <;> simp [ofPassage]
    have h' := (isCrossingWord_iff (G := G) fun p hp => (h p hp).1).1 (by
      rw [List.map_map, show toPassage ∘ ofPassage = id from funext toPassage_ofPassage,
        List.map_id]
      exact l.2)
    ⟨⟨l.1.map ofPassage, h'.1, h'.2⟩, h⟩
  left_inv w := by
    obtain ⟨⟨l, h1, h2⟩, h⟩ := w
    simp only [Subtype.mk.injEq, CrossingWord.mk.injEq, List.map_map]
    exact (List.map_congr_left fun p hp => ofPassage_toPassage (h p hp).1 (h p hp).2).trans
      (List.map_id l)
  right_inv l := Subtype.ext ((List.map_map ..).trans
    ((congrArg (List.map · l.1) (funext toPassage_ofPassage)).trans (List.map_id _)))

section Trace

variable [Fintype E] [DecidableEq E] (R : Type*) [CommRing R] (G : TriangleGluing E F)

/-- The Chekhov–Fock algebra with parameter one is commutative. -/
abbrev commRing : CommRing (G.ChekhovFockAlgebra (1 : Rˣ)) where
  mul_comm x y := by
    have h : LinearMap.mul R (G.ChekhovFockAlgebra (1 : Rˣ)) = (LinearMap.mul R _).flip :=
      (BasedQuantumTorus.basis 1 G.skewAdjacency).ext fun a =>
        (BasedQuantumTorus.basis 1 G.skewAdjacency).ext fun b => by
          simp [BasedQuantumTorus.monomial_mul_monomial, add_comm]
    exact congr($h x y)

/-- The generator of an edge, the square root of its shear coordinate. -/
def edgeUnit (e : E) : (G.ChekhovFockAlgebra (1 : Rˣ))ˣ where
  val := BasedQuantumTorus.monomial 1 G.skewAdjacency (Pi.single e 1)
  inv := BasedQuantumTorus.monomial 1 G.skewAdjacency (Pi.single e (-1))
  val_inv := by
    rw [BasedQuantumTorus.monomial_mul_monomial, ← Pi.single_add]
    simp
  inv_val := by
    rw [BasedQuantumTorus.monomial_mul_monomial, ← Pi.single_add]
    simp

/-- **Shear matrices.** The matrix of an edge is the official one for the generator of the edge. -/
theorem shearMatrix_eq (e : E) : letI := commRing R G
    G.shearMatrix R e = Published2.ShearMonodromy.shearMatrix (edgeUnit R G e) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The monodromy of a list of passages without turns back is the official product of matrices times
the product of the signs. -/
theorem prod_passages (l : List (Step F)) (h : ∀ p ∈ l, p.turn ≠ .back) : letI := commRing R G
    (l.map fun p => G.shearMatrix R (G.side p.entry.1 p.entry.2) *
      passageMatrix (G.ChekhovFockAlgebra (1 : Rˣ)) p.turn p.sign).prod =
    (((l.map Step.sign).prod : ℤˣ) : ℤ) • ((l.map toPassage).map fun s =>
      Published2.ShearMonodromy.shearMatrix (edgeUnit R G (G.side s.1 s.2.1)) *
        Published2.ShearMonodromy.turnMatrix (G.ChekhovFockAlgebra (1 : Rˣ)) s.2.2).prod := by
  let := commRing R G
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.prod_cons, List.prod_cons,
      List.prod_cons, ih fun q hq => h q (.tail _ hq), shearMatrix_eq]
    have hp : passageMatrix (G.ChekhovFockAlgebra (1 : Rˣ)) p.turn p.sign =
        (p.sign : ℤ) • Published2.ShearMonodromy.turnMatrix (G.ChekhovFockAlgebra (1 : Rˣ))
          (toPassage p).2.2 := by
      obtain ⟨e, t, ε⟩ := p
      cases t
      exacts [rfl, rfl, (h _ (.head _) rfl).elim]
    rw [hp, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_smul, mul_comm, ← Units.val_mul]
    rfl

/-- **Classical traces.** For a crossing word without turns back the classical trace of the proofs
is the official one for the generators of the edges, times the product of the signs of the
passages. -/
theorem classicalTrace_eq (w : G.CrossingWord) (h : ∀ p ∈ w.steps, p.turn ≠ .back) :
    letI := commRing R G
    G.classicalTrace R w = (((w.steps.map Step.sign).prod : ℤˣ) : ℤ) •
      Published2.ShearMonodromy.classicalTrace G.side (edgeUnit R G) (w.steps.map toPassage) := by
  let := commRing R G
  exact (congrArg Matrix.trace (prod_passages R G w.steps h)).trans (Matrix.trace_smul _ _)

end Trace

end Published2.Links.ShearMonodromy
