import Canon.Lemmas.LieSuper.Ladder.Table
import Canon.Lemmas.LieSuper.Ladder.Basic

/-!
# Dual vectors and the Killing form from a table of structure constants

Two complements to `Canon.Lemmas.LieSuper.Ladder.Table`, for a Lie superalgebra with a
homogeneous basis whose brackets are integer combinations listed in a table.

* `LieSuperalgebraB.LadderTable.dualVec_eq_inv_smul_comb`: combinations of the basis that pair
  to a common scalar `μ` or to zero with the vectors of the basis are `μ` times the dual
  vectors.
* `LieSuperalgebraB.LadderTable.supertrace_bracket_comp_bracket_eq`: the Killing form
  `str (ad x ∘ ad y)` of two vectors of the basis is the integer `killing` computed from the
  table.
-/

namespace LieSuperalgebraB

namespace LadderTable

section Dual

variable {R : Type*} [CommRing R] {L : Type*} [AddCommGroup L] [Module R L] {ι : Type*}
  [Fintype ι] [DecidableEq ι] {B : LinearMap.BilinForm R L} {w : Module.Basis ι R L}

/-- Vectors that pair to `1` or `0` with the vectors of a basis are its dual vectors. -/
theorem dualVec_eq_of_form_basis (hG : IsUnit (LinearMap.BilinForm.toMatrix w B).det)
    (d : ι → L) (hd : ∀ j c, B (w j) (d c) = if j = c then 1 else 0) (c : ι) :
    dualVec B w c = d c := by
  rw [← sum_form_smul_dualVec hG (d c)]
  simp [hd]

end Dual

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L] {n : ℕ}
  {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L}

/-- The dual vectors of a basis from lists of integers: if the combinations of the basis given
by the lists `DL c` pair to `μ` or `0` with the vectors of the basis, then the dual vectors are
these combinations divided by `μ`. -/
theorem dualVec_eq_inv_smul_comb {w : Module.Basis (Fin n) K L}
    (hG : IsUnit (LinearMap.BilinForm.toMatrix w B).det) (DL : ℕ → List (ℕ × ℤ)) {μ : K}
    (hμ : μ ≠ 0)
    (hd : ∀ j c : Fin n, B (w j) (comb (extend w) (DL c)) = if j = c then μ else 0)
    (c : Fin n) : dualVec B w c = μ⁻¹ • comb (extend w) (DL c) := by
  refine dualVec_eq_of_form_basis hG (fun c : Fin n => μ⁻¹ • comb (extend w) (DL c))
    (fun j c => ?_) c
  rw [map_smul, hd, smul_eq_mul]
  split_ifs
  · exact inv_mul_cancel₀ hμ
  · exact mul_zero _

/-- A vector whose coordinates in a basis are the sums of the coefficients of a list is the
combination of the basis that the list gives. -/
theorem eq_comb_of_repr (v : Module.Basis (Fin n) K L) (x : L) (s : List (ℕ × ℤ))
    (h : ∀ j, v.repr x j = (coeff s j : K)) : x = comb (extend v) s := by
  refine v.ext_elem fun j => ?_
  rw [h, ← Module.Basis.coord_apply, coord_comb]

/-- The list of the coefficients of the bracket of the `a`-th vector with a combination, from
the table `TB` of the brackets. -/
def adList (TB : ℕ → ℕ → List (ℕ × ℤ)) (a : ℕ) (s : List (ℕ × ℤ)) : List (ℕ × ℤ) :=
  s.flatMap fun e => (TB a e.1).map fun f => (f.1, e.2 * f.2)

/-- The image of a combination of a family under an additive map, when the images of the members
are given by the row `a` of a table. -/
theorem map_comb_adList {N : Type*} [AddCommGroup N] (f : N →+ N) (x : ℕ → N)
    (TB : ℕ → ℕ → List (ℕ × ℤ)) (a : ℕ) (hf : ∀ j, f (x j) = comb x (TB a j)) (s : List (ℕ × ℤ)) :
    f (comb x s) = comb x (adList TB a s) := by
  induction s with
  | nil => simp [adList]
  | cons e s ih =>
    rw [comb_cons, map_add, map_zsmul, ih, hf]
    unfold adList
    rw [List.flatMap_cons, comb_append, comb_map_mul]

/-- The bracket of a member of a family with a combination of the family, when the brackets of
the family are given by the table `TB`. -/
theorem bracket_comb (x : ℕ → L) (TB : ℕ → ℕ → List (ℕ × ℤ))
    (hB : ∀ a j : ℕ, g.bracket (x a) (x j) = comb x (TB a j)) (a : ℕ) (s : List (ℕ × ℤ)) :
    g.bracket (x a) (comb x s) = comb x (adList TB a s) :=
  map_comb_adList (g.bracket (x a)).toAddMonoidHom x TB a (hB a) s

/-- The Killing form of the `a`-th and the `b`-th vector of a basis with `n` vectors, as an
integer computed from the table `TB` of the brackets: the sum of the diagonal coefficients of
`ad a ∘ ad b`, with the sign `-1` at the odd vectors. -/
def killing (n : ℕ) (TB : ℕ → ℕ → List (ℕ × ℤ)) (odd : ℕ → Bool) (a b : ℕ) : ℤ :=
  ((List.range n).map fun c => (if odd c then -1 else 1) *
    coeff (adList (bounded n TB) a (bounded n TB b c)) c).sum

/-- **The Killing form from a table.** Let `w` be a homogeneous basis of a Lie superalgebra,
indexed by `Fin n`, whose brackets are the integer combinations of a table `TB`. Then the
supertrace of `ad (w a) ∘ ad (w b)` is the integer `killing n TB odd a b`. -/
theorem supertrace_bracket_comp_bracket_eq (w : g.HomogeneousBasis (Fin n)) (odd : ℕ → Bool)
    (hdeg : ∀ c : Fin n, w.degree c = if odd c then 1 else 0) (TB : ℕ → ℕ → List (ℕ × ℤ))
    (hB : ∀ a j : Fin n, g.bracket (w.basis a) (w.basis j) = comb (extend w.basis) (TB a j))
    (a b : Fin n) :
    g.supertrace (g.bracket (w.basis a) ∘ₗ g.bracket (w.basis b)) =
      (killing n TB odd a b : K) := by
  have hB' := bracket_extend (g := g) w.basis TB hB
  have hcast : ∀ (l : List ℕ) (F : ℕ → ℤ),
      (((l.map F).sum : ℤ) : K) = (l.map fun c => (F c : K)).sum := fun l F => by
    induction l with
    | nil => simp
    | cons c l ih => simp [ih]
  rw [supertrace_eq_sum_repr w, killing, hcast, ← sum_fin_eq_sum_range n (fun c =>
    (((if odd c then -1 else 1) * coeff (adList (bounded n TB) a (bounded n TB b c)) c : ℤ) : K))]
  refine Finset.sum_congr rfl fun c _ => ?_
  have h1 : (g.bracket (w.basis a) ∘ₗ g.bracket (w.basis b)) (w.basis c) =
      comb (extend w.basis) (adList (bounded n TB) a (bounded n TB b c)) := by
    rw [LinearMap.comp_apply, ← extend_val w.basis a, ← extend_val w.basis b,
      ← extend_val w.basis c, hB', bracket_comb (extend w.basis) (bounded n TB) hB']
  have h2 : Jacobi.Diagram.ksgn K (w.degree c) (w.degree c) =
      ((if odd c then -1 else 1 : ℤ) : K) := by
    rw [hdeg]
    cases odd c <;> simp [Jacobi.Diagram.ksgn]
  rw [h1, h2, ← Module.Basis.coord_apply, coord_comb, Int.cast_mul]

end LadderTable

end LieSuperalgebraB
