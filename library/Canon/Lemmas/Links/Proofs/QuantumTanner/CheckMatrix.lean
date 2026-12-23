import Canon.Lemmas.Quantum.NLTS.Tanner.Code
import Canon.Published.QuantumTanner.CheckMatrix

/-!
# The check matrices of quantum Tanner codes

A quantum Tanner code has a check for each vertex of a square complex and each pair of rows of two
small matrices. `QuantumTanner.corner` is the matrix of the checks at the vertices of one kind,
where permutations say which squares lie around a vertex. `Published.QuantumTanner.vertexChecks` is
this matrix for the squares of the left-right Cayley complex of a group.

## Main definitions

* `Published.Links.QuantumTanner.squareEquiv`: the squares around the vertices of one kind.

## Main results

* `Published.Links.QuantumTanner.corner_eq_submatrix`: the checks at the vertices of one kind agree
  when the squares around each vertex are matched by their labels.
* `Published.Links.QuantumTanner.corner_eq_vertexChecks_iff`: when this matching is the identity.
* `Published.Links.QuantumTanner.evenChecks_eq_reindex`, `oddChecks_eq_reindex`: the checks at all
  vertices of one parity agree.
-/

open Matrix
open Published.QuantumTanner (cornerEquiv vertexChecks checkMatrix)

namespace Published.Links.QuantumTanner

variable {F G ι ρ ρ' : Type*} [Field F]

/-- The squares around the vertices of one kind, given by the permutations `τ`: the square at the
vertex `u` with the labels `p` is `(τ p u, p)`. -/
def squareEquiv (τ : ι × ι → Equiv.Perm G) : G × ι × ι ≃ G × ι × ι where
  toFun u := (τ u.2 u.1, u.2)
  invFun q := ((τ q.2).symm q.1, q.2)
  left_inv u := by simp
  right_inv q := by simp

variable [DecidableEq G] [Group G] (α β : ι → G) (H : Matrix ρ ι F) (K : Matrix ρ' ι F)

/-- **The checks at the vertices of one kind agree.** For all permutations `τ`, the matrix
`QuantumTanner.corner τ H K` is the matrix `Published.QuantumTanner.vertexChecks α β H K s`, when
the squares of the two complexes are matched by their vertices and labels: the square with the
labels `p` at the vertex `u` of the one is matched with the square with the labels `p` at the vertex
`u` in the copy `s` of the group. -/
theorem corner_eq_submatrix (τ : ι × ι → Equiv.Perm G) (s : Bool × Bool) :
    _root_.QuantumTanner.corner τ H K = (vertexChecks α β H K s).submatrix id
      ((squareEquiv τ).symm.trans (cornerEquiv α β s).symm) := by
  ext r q
  have h : Published.QuantumTanner.corner α β
      ((cornerEquiv α β s).symm ((squareEquiv τ).symm q)) s = (τ q.2).symm q.1 :=
    congrArg Prod.fst ((cornerEquiv α β s).apply_symm_apply _)
  rw [submatrix_apply, vertexChecks, of_apply, Equiv.trans_apply, h]
  exact if_congr (eq_comm.trans (Equiv.symm_apply_eq _).symm) rfl rfl

variable {α β}

/-- If the permutations `τ` give the squares of the Cayley complex around the vertices in the copy
`s` of the group, then the two matrices are equal. -/
theorem corner_eq_vertexChecks {τ : ι × ι → Equiv.Perm G} {s : Bool × Bool}
    (h : squareEquiv τ = (cornerEquiv α β s).symm) :
    _root_.QuantumTanner.corner τ H K = vertexChecks α β H K s := by
  rw [corner_eq_submatrix α β H K τ s, h, Equiv.symm_symm, Equiv.self_trans_symm]
  rfl

/-- The matrices `QuantumTanner.corner τ H K` and `Published.QuantumTanner.vertexChecks α β H K s`
are equal for all `H` and `K` exactly when the permutations `τ` give the squares of the left-right
Cayley complex around the vertices in the copy `s` of the group. -/
theorem corner_eq_vertexChecks_iff [Nonempty ρ] [Nonempty ρ'] {τ : ι × ι → Equiv.Perm G}
    {s : Bool × Bool} :
    (∀ (H : Matrix ρ ι F) (K : Matrix ρ' ι F),
      _root_.QuantumTanner.corner τ H K = vertexChecks α β H K s) ↔
      squareEquiv τ = (cornerEquiv α β s).symm := by
  refine ⟨fun h => Equiv.ext fun u => (Equiv.eq_symm_apply _).2 (Prod.ext ?_ rfl),
    fun h H K => corner_eq_vertexChecks H K h⟩
  inhabit ρ
  inhabit ρ'
  have h1 := congrFun₂ (h (.of 1) (.of 1)) (u.1, default, default) (squareEquiv τ u)
  simpa [_root_.QuantumTanner.corner, vertexChecks, squareEquiv, cornerEquiv] using h1

variable (α β)

/-- **The checks at the even vertices agree.** The matrix `QuantumTanner.evenChecks α β H K` is
`Published.QuantumTanner.checkMatrix α β H K false`, with the rows for the two copies of the group
one above the other. -/
theorem evenChecks_eq_reindex :
    _root_.QuantumTanner.evenChecks α β H K =
      (checkMatrix α β H K false).reindex (Equiv.boolProdEquivSum _) (Equiv.refl _) := by
  ext (r | r) q
  · rw [_root_.QuantumTanner.evenChecks, fromRows_apply_inl,
      corner_eq_vertexChecks (α := α) (β := β) (s := (false, false))]
    exacts [rfl, Equiv.ext fun _ => rfl]
  · rw [_root_.QuantumTanner.evenChecks, fromRows_apply_inr,
      corner_eq_vertexChecks (α := α) (β := β) (s := (true, true))]
    exacts [rfl, Equiv.ext fun _ => rfl]

/-- **The checks at the odd vertices agree.** The matrix `QuantumTanner.oddChecks α β H K` is
`Published.QuantumTanner.checkMatrix α β H K true`, with the rows for the two copies of the group
one above the other. -/
theorem oddChecks_eq_reindex :
    _root_.QuantumTanner.oddChecks α β H K = (checkMatrix α β H K true).reindex
      ((Equiv.boolProdEquivSum _).trans (Equiv.sumComm _ _)) (Equiv.refl _) := by
  ext (r | r) q
  · rw [_root_.QuantumTanner.oddChecks, fromRows_apply_inl,
      corner_eq_vertexChecks (α := α) (β := β) (s := (true, false))]
    exacts [rfl, Equiv.ext fun _ => rfl]
  · rw [_root_.QuantumTanner.oddChecks, fromRows_apply_inr,
      corner_eq_vertexChecks (α := α) (β := β) (s := (false, true))]
    exacts [rfl, Equiv.ext fun _ => rfl]

end Published.Links.QuantumTanner
