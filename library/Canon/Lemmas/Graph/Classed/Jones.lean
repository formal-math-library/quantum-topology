import Canon.Lemmas.Complex.CubeRoot
import Canon.Lemmas.Graph.Classed.JonesPoint
import Canon.Lemmas.Graph.Classed.Reduction
import Canon.Lemmas.JonesCounting.TaitClassed
import Canon.Lemmas.JonesDichotomy.ReductionField

/-!
# The Tutte polynomial of checkerboard graphs off the hyperbolas `q = 0, 1, 2, 3, 4`

On a hyperbola `(a - 1) * (b - 1) = q` of the Tutte plane with `q` none of `0, 1, 2, 3, 4`,
counting reduces by questions to the evaluation at `(a, b)` of the Tutte polynomial of the
multigraphs of any class that holds the checkerboard graphs of link diagrams and is closed
under doubling and cutting edges, such as the planar multigraphs. The Jones polynomial at `t`
with `t + 2 + t⁻¹ = q` is a cluster sum at `q` of the checkerboard graph of a diagram, and such
a `t` is not a root of unity of order `1, 2, 3, 4, 6`:

* a finite extension `L` of the field of the point holds a square root `s` of such a `t`
  (`Graph.exists_numberField_unit_of_not_mem`);
* counting reduces by questions to the Jones polynomial at `t ^ (1 / 2) = s`, written in a basis
  of `L` (`JonesDichotomy.queryReducible_jones_of_not_pow_eq_one`);
* the Jones polynomial of a diagram is, up to a factor computed in polynomial time, the cluster
  sum of its checkerboard graph, a multigraph with two classes of edges, at `q` with the
  weights `-s ^ 2 - 1` and `-s⁻¹ ^ 2 - 1` of the classes
  (`Complexity.QueryReducible.pottsConn_of_jones`);
* thickenings and stretches carry the cluster sum with weights on the classes to the Tutte
  polynomial at the point, over `L` (`Graph.queryReducible_tutte_of_pottsConn`), and the value
  in a basis of `L` is computed from the value in a basis of the field of the point
  (`Graph.queryReducible_tutte_of_ringHom`).

## Main statements

* `Graph.sub_one_mul_sub_one_mem_of_mem_tutteSpecialPoints`: the eight special points lie on
  the hyperbolas `q = 0, 2, 3, 4`.
* `Graph.queryReducible_tutte_of_generic`: the reduction.
-/

namespace Graph

open Complexity Computability MvPolynomial Diagram

attribute [local instance] Complexity.instPCodeMachineLetter

/-- At a special point `(a, b)` of the Tutte plane the product `(a - 1) * (b - 1)` is one of
`0, 2, 3, 4`. -/
theorem sub_one_mul_sub_one_mem_of_mem_tutteSpecialPoints {p : ℂ × ℂ}
    (h : p ∈ tutteSpecialPoints) : (p.1 - 1) * (p.2 - 1) ∈ ({0, 2, 3, 4} : Set ℂ) := by
  have h3 := Complex.exp_two_pi_I_div_three_pow_three
  have hq := Complex.exp_two_pi_I_div_three_sq_add
  simp only [tutteSpecialPoints, Set.mem_insert_iff, Set.mem_singleton_iff] at h ⊢
  generalize Complex.exp (2 * Real.pi * Complex.I / 3) = w at h h3 hq
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (by norm_num)
  · exact Or.inr (Or.inr (Or.inr (by norm_num)))
  · exact Or.inr (Or.inl (by norm_num))
  · exact Or.inr (Or.inl (by norm_num))
  · exact Or.inr (Or.inl (by linear_combination (-1 : ℂ) * Complex.I_sq))
  · exact Or.inr (Or.inl (by linear_combination (-1 : ℂ) * Complex.I_sq))
  · exact Or.inr (Or.inr (Or.inl (by linear_combination h3 - hq)))
  · exact Or.inr (Or.inr (Or.inl (by linear_combination h3 - hq)))

/-- **Counting reduces by questions to the Tutte polynomial off the hyperbolas
`q = 0, 1, 2, 3, 4`, on checkerboard graphs.** Let `(a, b)` be a point of a number field `K`
with `(a - 1) * (b - 1)` none of `0, 1, 2, 3, 4`, and `β` a basis of `K` over `ℚ`. Let `P` be a
property of multigraphs that the checkerboard graphs of link diagrams have and that is kept
when an edge is doubled and when an edge is cut in two by a new vertex. Every function in #P is
computed by questions to the problem of writing in the basis `β` the value at `(a, b)` of the
Tutte polynomial of a multigraph with the property `P`, given by the word of its edge list read
over the machine alphabet. -/
theorem queryReducible_tutte_of_generic {K : Type} [Field K] [NumberField K] {m : ℕ}
    (β : Module.Basis (Fin m) ℚ K) (a b : K)
    (hq : (a - 1) * (b - 1) ∉ ({0, 1, 2, 3, 4} : Set K))
    (P : (Σ n : ℕ, List (Sym2 (Fin n))) → Prop)
    (hP₁ : ∀ (G : Classed 2) (i : ℕ), P G.toSym → P (G.double i).toSym)
    (hP₂ : ∀ (G : Classed 2) (i : ℕ), P G.toSym → P (G.subdivide i).toSym)
    (hP : ∀ D : PD, P (JonesCounting.taitClassed D).toSym) {g : List Bool → ℕ}
    (hg : SharpP g) :
    QueryReducible g
      (fun G : {G : Σ n : ℕ, List (Sym2 (Fin n)) // P G} => (edgeListCode G.1).map Γ'.bit)
      (coordinateCode β)
      fun G => aeval ![a, b] (Code.toGraph (G.1.2.map fun e => (e.inf, e.sup))).tuttePolynomialB := by
  obtain ⟨L, _, _, ψ, s, hs, hnot⟩ := exists_numberField_unit_of_not_mem ((a - 1) * (b - 1)) hq
  obtain ⟨φ⟩ : Nonempty (L →+* ℂ) := inferInstance
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hq
  have hδ : -(s : L) - (s : L)⁻¹ ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at hs
    exact hq.1 (ψ.injective (hs.symm.trans (map_zero ψ).symm))
  have hnot' : ¬ ∃ k ∈ ({2, 3, 4, 6} : Finset ℕ), (φ s ^ 2) ^ k = 1 := by
    rintro ⟨k, hk, h⟩
    refine hnot ⟨k, by simpa using hk, φ.injective ?_⟩
    rw [map_pow, map_pow, h, map_one]
  have hqL : (-(s : L) - (s : L)⁻¹) ^ 2 = (ψ a - 1) * (ψ b - 1) := by
    rw [hs, map_mul, map_sub, map_sub, map_one]
  have hJ := JonesDichotomy.queryReducible_jones_of_not_pow_eq_one φ s hnot'
    (Module.finBasis ℚ L) hg
  have hT := QueryReducible.pottsConn_of_jones (Module.finBasis ℚ L) s hδ (ι := Subtype.val)
    (fun x => x.2) hJ (P := P) (fun x => hP x.1.1)
  rw [hqL] at hT
  have hq1 : (ψ a - 1) * (ψ b - 1) ≠ 1 := by
    rw [← hqL, hs]
    exact fun h => hq.2.1 (ψ.injective (h.trans (map_one ψ).symm))
  have hb1 : ψ b ≠ 1 := by
    intro h
    refine hq.1 (ψ.injective ?_)
    rw [map_mul, map_sub, map_sub, map_one, h, sub_self, mul_zero, map_zero]
  have hsp : (φ (ψ a), φ (ψ b)) ∉ tutteSpecialPoints := by
    intro h
    have h' := sub_one_mul_sub_one_mem_of_mem_tutteSpecialPoints h
    have e : (φ (ψ a) - 1) * (φ (ψ b) - 1) = (φ.comp ψ) ((a - 1) * (b - 1)) := by
      simp only [RingHom.comp_apply, map_mul, map_sub, map_one]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h'
    rw [e] at h'
    rcases h' with h' | h' | h' | h'
    · exact hq.1 ((φ.comp ψ).injective (h'.trans (map_zero _).symm))
    · exact hq.2.2.1 ((φ.comp ψ).injective (h'.trans (map_ofNat _ 2).symm))
    · exact hq.2.2.2.1 ((φ.comp ψ).injective (h'.trans (map_ofNat _ 3).symm))
    · exact hq.2.2.2.2 ((φ.comp ψ).injective (h'.trans (map_ofNat _ 4).symm))
  have hv : ∀ c : Fin 2, (![(-(s : L) - (s : L)⁻¹) * s, (-(s : L) - (s : L)⁻¹) * (s : L)⁻¹] :
      Fin 2 → L) c ≠ 0 :=
    Fin.forall_fin_two.2 ⟨mul_ne_zero hδ s.ne_zero, mul_ne_zero hδ (inv_ne_zero s.ne_zero)⟩
  exact queryReducible_tutte_of_ringHom β (Module.finBasis ℚ L) ψ a b P
    (queryReducible_tutte_of_pottsConn (Module.finBasis ℚ L) φ (ψ a) (ψ b) hq1 hsp hb1 _ hv P
      hP₁ hP₂ hT)

end Graph
