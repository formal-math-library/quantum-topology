/-
The Killing form computed from a table of structure constants.
-/
import Canon.Algebra.Lie.Killing
import Canon.Lemmas.LieSuper.Ladder.TableForm

/-!
# The Killing form from a table of structure constants

The proofs compute the integer `LieSuperalgebraB.LadderTable.killing` from a table that lists the
brackets of the vectors of a homogeneous basis of a Lie superalgebra.  The official Killing form
`LieAlgebra.killing` is that of a Lie algebra.  When no vector of the basis is odd, the table is one
of a Lie algebra, and the integer is the value of the official Killing form at two vectors of the
basis, over every commutative ring.  For a table with odd vectors it is the supertrace of the
composite of the two adjoint maps, with the official supertrace `LieSuper.supertrace`.

## Main results

* `Published2.Links.TableKilling.killing_eq`: the Killing form of a Lie algebra from its table.
* `Published2.Links.TableKilling.supertrace_eq`: the general case, with the supertrace.
-/

open LieSuperalgebraB LieSuperalgebraB.LadderTable

namespace Published2.Links.TableKilling

variable {k g : Type*} [CommRing k] [LieRing g] [LieAlgebra k g] {n : ℕ}

/-- The coordinates of a combination of the vectors of a basis are the sums of its coefficients. -/
theorem repr_comb (w : Module.Basis (Fin n) k g) (s : List (ℕ × ℤ)) (c : Fin n) :
    w.repr (comb (extend w) s) c = (coeff s c : k) := by
  induction s with
  | nil => simp [coeff]
  | cons e s ih =>
    have h : w.repr (extend w e.1) c = if e.1 = (c : ℕ) then 1 else 0 := by
      by_cases he : e.1 < n
      · rw [show extend w e.1 = w ⟨e.1, he⟩ by simp [extend, he], Module.Basis.repr_self,
          Finsupp.single_apply]
        exact if_congr Fin.ext_iff rfl rfl
      · rw [extend_of_le w (Nat.not_lt.1 he), map_zero, Finsupp.zero_apply,
          if_neg fun h : e.1 = (c : ℕ) => he (by rw [h]; exact c.isLt)]
    rw [comb_cons, map_add, map_zsmul, Finsupp.add_apply, ih, Finsupp.smul_apply, h]
    simp [coeff]

variable (w : Module.Basis (Fin n) k g) (TB : ℕ → ℕ → List (ℕ × ℤ))
  (hB : ∀ a j : Fin n, ⁅w a, w j⁆ = comb (extend w) (TB a j))

include hB

/-- The bracket of a vector of the basis with a combination, from the table. -/
theorem lie_comb (a : Fin n) (s : List (ℕ × ℤ)) :
    ⁅w a, comb (extend w) s⁆ = comb (extend w) (adList (bounded n TB) a s) := by
  have h : ∀ j : ℕ, ⁅w a, extend w j⁆ = comb (extend w) (bounded n TB a j) := fun j => by
    by_cases hj : j < n
    · rw [bounded, if_pos ⟨a.isLt, hj⟩, ← hB a ⟨j, hj⟩]
      simp [extend, hj]
    · rw [bounded, if_neg fun h => hj h.2, extend_of_le w (Nat.not_lt.1 hj), lie_zero, comb_nil]
  induction s with
  | nil => simp [adList]
  | cons e s ih =>
    rw [comb_cons, lie_add, lie_zsmul, ih, h]
    unfold adList
    rw [List.flatMap_cons, comb_append, comb_map_mul]

/-- The official Killing form of a Lie algebra at two vectors of a basis is the integer that the
proofs compute from the table of the brackets, with no vector odd. -/
theorem killing_eq (a b : Fin n) :
    LieAlgebra.killing k g (w a) (w b) =
      (LadderTable.killing n TB (fun _ => false) a b : k) := by
  have hcast : ∀ (l : List ℕ) (F : ℕ → ℤ),
      (((l.map F).sum : ℤ) : k) = (l.map fun c => (F c : k)).sum := fun l F => by
    induction l with
    | nil => simp
    | cons c l ih => simp [ih]
  change LinearMap.trace k g (LieAlgebra.ad k g (w a) ∘ₗ LieAlgebra.ad k g (w b)) = _
  rw [LinearMap.trace_eq_matrix_trace k w, LadderTable.killing, hcast, ← sum_fin_eq_sum_range n
    (fun c => (((if (fun _ => false) c then -1 else 1) *
      coeff (adList (bounded n TB) a (bounded n TB b c)) c : ℤ) : k))]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hbc : ⁅w b, w c⁆ = comb (extend w) (bounded n TB b c) := by
    rw [hB, bounded, if_pos ⟨b.isLt, c.isLt⟩]
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.comp_apply, LieAlgebra.ad_apply,
    LieAlgebra.ad_apply, hbc, lie_comb w TB hB, repr_comb]
  simp

omit hB in
/-- For a Lie superalgebra with a homogeneous basis the integer that the proofs compute from the
table of the brackets is the official supertrace of the composite of the adjoint maps of two vectors
of the basis. -/
theorem supertrace_eq {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
    {s : LieSuperalgebraB K L} (v : s.HomogeneousBasis (Fin n)) (odd : ℕ → Bool)
    (hdeg : ∀ c : Fin n, v.degree c = if odd c then 1 else 0) (TB : ℕ → ℕ → List (ℕ × ℤ))
    (hB : ∀ a j : Fin n, s.bracket (v.basis a) (v.basis j) = comb (extend v.basis) (TB a j))
    (a b : Fin n) :
    LieSuper.supertrace s.part s.isCompl (s.bracket (v.basis a) ∘ₗ s.bracket (v.basis b)) =
      (LadderTable.killing n TB odd a b : K) :=
  supertrace_bracket_comp_bracket_eq v odd hdeg TB hB a b

end Published2.Links.TableKilling
