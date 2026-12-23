/-
The chain of a curve on the boundary of the thickened one-skeleton.
-/
import Canon.FurtherNotions.BoundaryStrings.SurfacePath

/-!
# The chain of a closed path

The edges along which a curve runs are an integral chain. If the curve is closed, this chain is a
cycle.

## Main results

* `FurtherNotions.BoundaryStrings.SurfacePath.sum_edgeChain_eq_zero`: a closed path leaves each vertex
  as often as it enters it.
* `FurtherNotions.BoundaryStrings.SurfacePath.edgeChain_ne_sum`: a path is not the boundary of two-cells
  if some cocycle does not vanish on it.
-/

namespace FurtherNotions.BoundaryStrings

open CombinatorialMapB LatticeConjectures

universe u

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}

section Chain

variable {mid : E → Bool → ℕ} {corner : D → ℕ}

/-- The chain of a curve that is put together from two pieces. -/
theorem edgeChain_append (l l' : List (Γ.SidePoint mid corner)) (d : D) :
    edgeChain (l ++ l') d = edgeChain l d + edgeChain l' d := by
  simp only [edgeChain, List.countP_append]
  push_cast
  ring

/-- In the other direction of an edge the chain has the other sign. -/
theorem edgeChain_flip (l : List (Γ.SidePoint mid corner)) (d : D) :
    edgeChain l (Γ.flip d) = -edgeChain l d := by
  rw [edgeChain, edgeChain, Γ.flip_flip, neg_sub]

/-- The chain of one step. -/
theorem edgeChain_singleton (x : Γ.SidePoint mid corner) (d : D) : edgeChain [x] d =
    if x.2.1 = false then (if x.1 = d then 1 else 0) - if x.1 = Γ.flip d then 1 else 0 else 0 := by
  by_cases h : x.2.1 = false <;> simp [edgeChain, h, List.countP_singleton]

end Chain

variable [DecidableEq V] {Q : Type*} {K : PlaquetteCurves Γ Q}

/-- A step of a curve leaves one vertex and enters another one, or stays at its vertex. -/
theorem sum_edgeChain_next (x : Γ.SidePoint K.mid K.corner) (v : V) :
    ∑ d with Γ.vert d = v, edgeChain [K.next x] d =
      (if Γ.vert (K.next x).1 = v then 1 else 0) - if Γ.vert x.1 = v then 1 else 0 := by
  rw [← K.chord_vert x, PlaquetteCurves.next]
  obtain ⟨d, _ | _, top, i⟩ := K.chord x
  · simp only [edgeChain_singleton, joinPoint, if_true, Finset.sum_sub_distrib,
      EmbeddingLike.apply_eq_iff_eq, Finset.sum_ite_eq, Finset.mem_filter_univ]
    rfl
  · exact (Finset.sum_eq_zero fun _ _ => edgeChain_singleton _ _).trans (sub_self _).symm

/-- A curve enters the vertex at which it ends once more than it leaves it, unless it is closed. -/
theorem sum_edgeChain_iterate (v : V) (n : ℕ) (x : Γ.SidePoint K.mid K.corner) :
    ∑ d with Γ.vert d = v, edgeChain (List.iterate K.next (K.next x) n) d =
      (if Γ.vert (K.next^[n] x).1 = v then 1 else 0) - if Γ.vert x.1 = v then 1 else 0 := by
  induction n generalizing x with
  | zero => exact (Finset.sum_eq_zero fun _ _ => rfl).trans (sub_self _).symm
  | succ n ih =>
    refine (Finset.sum_congr rfl fun d _ => edgeChain_append [K.next x]
      (List.iterate K.next (K.next (K.next x)) n) d).trans ?_
    rw [Finset.sum_add_distrib, ih, sum_edgeChain_next]
    exact (add_comm _ _).trans (sub_add_sub_cancel _ _ _)

namespace SurfacePath

variable {P : Type*} {L : PlaquetteCurves Γ P} {X : Type*} [TopologicalSpace X] {S : LatticeIn L X}
  {i : P → Q} {q : Q} {C : SurfacePath S K i q}

/-- **A closed path leaves each vertex as often as it enters it**: its chain is a cycle. -/
theorem sum_edgeChain_eq_zero (hC : C.stop = C.start) (v : V) :
    ∑ d with Γ.vert d = v, edgeChain (C.start :: C.inner) d = 0 := by
  have h := C.follows
  rw [hC] at h
  have hn : K.next^[C.inner.length + 1] C.start = C.start := by
    have e := congrArg (·[C.inner.length + 1]?) h
    rw [List.getElem?_iterate _ _ _ _ (Nat.lt_succ_self _)] at e
    simpa using e.symm
  refine (Finset.sum_congr rfl fun d _ => ?_).trans
    ((sum_edgeChain_iterate v (C.inner.length + 1) C.start).trans (by rw [hn, sub_self]))
  rw [← (List.cons.inj h).2, edgeChain_append, add_comm]
  exact edgeChain_append [C.start] C.inner d

/-- **A path is not the boundary of two-cells if some cocycle does not vanish on it**: a function on
the directed edges that adds up to zero along each two-cell. -/
theorem edgeChain_ne_sum [Fintype P] {w : D → ℤ} (hw : ∀ p, ∑ d, w d * edgeChain (L.loop p) d = 0)
    (h : ∑ d, w d * edgeChain (C.start :: C.inner) d ≠ 0) (n : P → ℤ) :
    edgeChain (C.start :: C.inner) ≠ ∑ p, n p • edgeChain (L.loop p) := by
  refine fun e => h ?_
  simp_rw [e, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm (w _)]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hw, mul_zero, Finset.sum_const_zero]

/-- A closed path that winds once is not null-homologous. -/
theorem WindsOnce.edgeChain_ne_sum [Fintype P] (hC : C.WindsOnce) (n : P → ℤ) :
    edgeChain (C.start :: C.inner) ≠ ∑ p, n p • edgeChain (L.loop p) := by
  obtain ⟨-, w, hw, h⟩ := hC
  exact SurfacePath.edgeChain_ne_sum hw (h.trans_ne one_ne_zero) n

end SurfacePath

end FurtherNotions.BoundaryStrings
