import Canon.Lemmas.JonesCounting.ReductionRoot
import Canon.Lemmas.JonesDichotomy.ReductionGeneric

/-!
# Counting reduces by questions to the Jones polynomial at a point of any number field

The two reductions from counting to the Jones polynomial, at a root of unity
(`JonesCounting.queryReducible_jones_of_root`) and at a point that is no root of unity
(`JonesDichotomy.queryReducible_jones_of_not_root`), are put together here for a unit `s` of
any field `L` with a finite basis over `ℚ` and an embedding in `ℂ`, the values being written in
that basis: the form in which the evaluations of the Tutte polynomial of planar graphs receive
them, where `L` holds the point of the Tutte plane and `s` besides.

* `JonesDichotomy.queryReducible_jones_of_not_pow_eq_one`: the reduction at every point
  `t = s ^ 2` that is not a root of unity of order `1`, `2`, `3`, `4` or `6`.
-/

namespace JonesDichotomy

attribute [local instance] Complexity.instPCodeMachineLetter

open LinkPoly Diagram Complexity JonesCounting JonesApproximation IntermediateField

/-- **Counting reduces by questions to the Jones polynomial at every point outside the roots of
unity of order `1, 2, 3, 4, 6`, over any number field.** Let `s` be a unit of a field `L` with
a finite basis `b` over `ℚ` and `φ : L →+* ℂ`, such that none of the powers `2, 3, 4, 6` of
`φ s ^ 2` is one. Every function in #P is computed by questions to the problem of writing in
the basis `b` the value at `t ^ (1 / 2) = s` of the Jones polynomial of an oriented diagram
with at least one component, given by its record word followed by its three rows of bits. -/
theorem queryReducible_jones_of_not_pow_eq_one {L : Type} [Field L] [Algebra ℚ L]
    (φ : L →+* ℂ) (s : Lˣ) (hnot : ¬ ∃ k ∈ ({2, 3, 4, 6} : Finset ℕ), (φ s ^ 2) ^ k = 1)
    {n : ℕ} (b : Module.Basis (Fin n) ℚ L) {g : List Bool → ℕ} (hg : SharpP g) :
    QueryReducible g
      (fun x : {x : Σ D : Diagram.PD, D.Orientation // 0 < x.1.numComponentsB} =>
        x.1.1.recordCode x.1.2 ++
          ((List.ofFn fun c => x.1.1.isOver ((c, 0) : Fin x.1.1.numCrossings × ZMod 4)) ++
            (List.ofFn fun c => x.1.2.out ((c, 0) : Fin x.1.1.numCrossings × ZMod 4)) ++
            List.ofFn x.1.2.loopDir).map Computability.Γ'.bit)
      (coordinateCode b)
      (fun x => LaurentPolynomial.eval₂ (Int.castRingHom L) s (jones x.1.1 x.1.2)) := by
  by_cases hroot : ∃ m : ℕ, 0 < m ∧ φ s ^ m = 1
  · obtain ⟨m, hm, h⟩ := hroot
    exact queryReducible_jones_of_root φ s ⟨m, hm, by rw [← pow_mul, mul_comm, pow_mul, h,
      one_pow]⟩ hnot b
      (fun x : {x : Σ D : Diagram.PD, D.Orientation // 0 < x.1.numComponentsB} => x.1)
      (fun w h hm _ => ⟨⟨⟨Braid.platClosure _ w, Braid.platOrientation w h⟩,
        numComponentsB_platClosure_pos hm w⟩, rfl⟩) hg
  · exact queryReducible_jones_of_not_root φ s (fun m hm h => hroot ⟨m, hm, h⟩) b
      (fun x : {x : Σ D : Diagram.PD, D.Orientation // 0 < x.1.numComponentsB} => x.1)
      (fun w h hm _ => ⟨⟨⟨Braid.platClosure _ w, Braid.platOrientation w h⟩,
        numComponentsB_platClosure_pos hm w⟩, rfl⟩) hg

end JonesDichotomy
