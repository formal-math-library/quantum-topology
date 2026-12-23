/-
Webs whose vertices share no segment.
-/
import Canon.Lemmas.FoamCategories.ColouredKR.KoszulChange
import Canon.Lemmas.FoamCategories.Comparison.MarkedWebRows

/-!
# Webs whose vertices share no segment

A single vertex, or any family of vertices that share no segment, has exact second entries, so
the choice of its first entries does not matter: all homogeneous families with the same potential
give isomorphic factorizations.

## Main results

* `FoamCat.MarkedWeb.isExact_rowRight_of_isEmpty`: exactness.
* `FoamCat.MarkedWeb.exists_iso_of_sum_eq`: the isomorphism, for any web with exact entries.
-/

open MvPolynomial

namespace FoamCat

namespace MarkedWeb

variable {B : Type} {col : B → ℕ} (W : MarkedWeb B col) (K : Type) [Field K] [CharZero K]

/-- A web without inner segments has exact second entries. -/
theorem isExact_rowRight_of_isEmpty [IsEmpty W.Inner] : Koszul.IsExact (W.rowRight K) := by
  classical
  let ρ : B ⊕ W.Inner → ℕ := fun s => if s ∈ (List.ofFn W.outs).flatten then 0 else 1
  have ho : ∀ v, ∀ s ∈ W.outs v, ρ s = 0 := fun v s hs =>
    if_pos (List.mem_flatten.2 ⟨_, List.mem_ofFn.2 ⟨v, rfl⟩, hs⟩)
  have hi : ∀ v, ∀ t ∈ W.ins v, ρ t = 1 := fun v t ht => by
    rcases t with b | i
    · exact if_neg fun h => (W.boundary_mem b).1 h (List.mem_flatten.2 ⟨_, List.mem_ofFn.2 ⟨v, rfl⟩, ht⟩)
    · exact isEmptyElim i
  refine W.isExact_of_rank (RingHom.id _) ρ (fun v s hs t ht => by rw [ho v s hs, ho v t ht])
    (fun v s hs t ht => by rw [ho v s hs, hi v t ht]; exact Nat.one_pos)
    (fun _ _ _ => Polynomial.map_id) fun s => ?_
  rw [Polynomial.map_id]
  exact W.segmentPoly_mem_coeffSub s fun v hv => hv

variable {W} {k : Type} [CommRing k] {N : ℕ}

/-- **The first entries do not matter**: homogeneous first entries with the same potential give
a factorization isomorphic by maps of parity and degree zero. -/
theorem exists_iso_of_sum_eq (hexact : Koszul.IsExact (W.rowRight k))
    (U : Fin W.numRows → MvPolynomial W.Var k)
    (hU : ∀ r, IsWeightedHomogeneous varDegree (U r) (W.leftDegree N r))
    (hsum : ∑ r, U r * W.rowRight k r = ∑ r, W.rowLeft k N r * W.rowRight k r) :
    ∃ φ : W.Space k ≃ₗ[MvPolynomial W.Var k] W.Space k,
      IsHomogeneous N (φ.toLinearMap.restrictScalars k) 0 0 ∧
        IsHomogeneous N (φ.symm.toLinearMap.restrictScalars k) 0 0 ∧
          ∀ x, φ (W.differential k N x) = Koszul.differential U (W.rowRight k) (φ x) := by
  obtain ⟨l, hl, he⟩ := exists_moves hexact (U - W.rowLeft k N)
    (fun r => (hU r).sub (W.isWeightedHomogeneous_rowLeft k N r))
    (by simp [sub_mul, Finset.sum_sub_distrib, hsum])
  obtain ⟨φ, hφ, hφ', h⟩ := exists_iso_of_moves l hl
  exact ⟨φ, hφ, hφ', fun x => by rw [h, he, add_sub_cancel]⟩

end MarkedWeb

end FoamCat
