import Canon.Lemmas.Links2.Proofs.Subfactor.Amplitudes
import Canon.Lemmas.Subfactor.Connection.Transport
import Canon.Published2.Paragroup.ConnectionEmbedding

/-!
# The transfer matrix of a connection and the transport of strings

The proofs write the amplitudes of a connection as one matrix `Subfactor.Connection.ampMat`, indexed
by all pairs of a vertical edge and a path of the lower graph, and by all pairs of a path of the
upper graph and a vertical edge, and transport a matrix `x` on the paths of the upper graph to
`T (x ⊗ 1) T⋆`, where `T` is this matrix.  The official amplitudes and the official embedding of
strings are families of matrices, one for every vertex of the lower graph, indexed by the pairs that
fit together and end at the vertex.  The matrices of the proofs are the official families as block
diagonal matrices, and their other entries are zero.

## Main results

* `Published2.Links.TransferMatrix.submatrix_ampMat`, `exists_of_ampMat_ne_zero`: the amplitudes.
* `Published2.Links.TransferMatrix.submatrix_transportMat`, `exists_of_transportMat_ne_zero`: the
  transport of the strings of one length.
-/

open Matrix
open scoped Kronecker
open Published2.Links.Amplitudes

namespace Published2.Links.TransferMatrix

variable {K L : Subfactor.StringGraph} [Nonempty K.V] {γ : Subfactor.Connection K L} {n : ℕ}

/-- A product of matrices can be computed from those indices in the middle at which it does not
vanish. -/
theorem submatrix_mul_submatrix {l m k l' m' k' : Type*} [Fintype m] [Fintype m']
    (A : Matrix l m ℂ) (B : Matrix m k ℂ) (r : l' → l) {f : m' → m} (hf : f.Injective) (c : k' → k)
    (h : ∀ i j, ∀ x ∉ Set.range f, A (r i) x * B x (c j) = 0) :
    A.submatrix r f * B.submatrix f c = (A * B).submatrix r c :=
  Matrix.ext fun i j => Fintype.sum_of_injective f hf _ _ (h i j) fun _ => rfl

/-- The vertical edge and the path in the lower graph, for the official rows of all vertices. -/
def rows (q : Σ d, (official γ).large.Path n d) : γ.E × L.Path n :=
  row q.2

/-- The path in the upper graph and the vertical edge, for the official columns of all vertices. -/
def cols (x : Σ d, Column γ n d) : K.Path n × γ.E :=
  col x.2

theorem cols_injective : Function.Injective (cols : (Σ d, Column γ n d) → K.Path n × γ.E) := by
  rintro ⟨d, x⟩ ⟨d', x'⟩ h
  obtain rfl : d = d' :=
    x.2.2.2.2.symm.trans ((congrArg (fun z => γ.t z.2) h).trans x'.2.2.2.2)
  exact congrArg (Sigma.mk d) (col_injective h)

/-- **The amplitudes agree.**  The matrix of the proofs, in the rows and columns that fit together,
is the block diagonal matrix of the official amplitudes at the vertices of the lower graph. -/
theorem submatrix_ampMat :
    (γ.ampMat n).submatrix rows cols = blockDiagonal' ((official γ).amp n) := by
  ext ⟨d, q⟩ ⟨d', x⟩
  obtain rfl | h := eq_or_ne d d'
  · rw [blockDiagonal'_apply_eq, amp_official]
    rfl
  · rw [blockDiagonal'_apply_ne _ _ _ h]
    refine γ.amp_eq_zero_of_t_ne (fun h' => h ?_) _ _
    exact (lower q).2.symm.trans (h'.symm.trans x.2.2.2.2)

/-- The other entries of the matrix of the proofs are zero. -/
theorem exists_of_ampMat_ne_zero {q : γ.E × L.Path n} {p : K.Path n × γ.E}
    (h : γ.ampMat n q p ≠ 0) : q ∈ Set.range (rows (γ := γ)) ∧ p ∈ Set.range (cols (γ := γ)) := by
  obtain ⟨d, y, x, hy, hx⟩ := exists_row_col h
  exact ⟨⟨⟨d, y⟩, hy⟩, ⟨⟨d, x⟩, hx⟩⟩

/-- A matrix on the strings of one length of the upper graph, prolonged by equal vertical edges. -/
theorem submatrix_kronecker_one (x : K.Level n) :
    (x.1 ⊗ₖ (1 : Matrix γ.E γ.E ℂ)).submatrix cols cols = blockDiagonal' fun d => blockDiagonal'
      fun b => StringAlgebra.levelEquiv K n x b ⊗ₖ
        (1 : Matrix ((official γ).Edge b d) ((official γ).Edge b d) ℂ) := by
  ext ⟨d, b, p, j⟩ ⟨d', b', p', j'⟩
  change x.1 (StringAlgebra.ofPath p).1 (StringAlgebra.ofPath p').1 *
    (1 : Matrix γ.E γ.E ℂ) j.1 j'.1 = _
  obtain rfl | hd := eq_or_ne d d'
  · rw [blockDiagonal'_apply_eq]
    obtain rfl | hb := eq_or_ne b b'
    · rw [blockDiagonal'_apply_eq, kronecker_apply, StringAlgebra.levelEquiv_apply,
        Matrix.one_apply, Matrix.one_apply]
      exact congrArg _ (if_congr Subtype.val_injective.eq_iff rfl rfl)
    · rw [blockDiagonal'_apply_ne _ _ _ hb, x.2 _ _ fun h => hb ?_, zero_mul]
      exact (StringAlgebra.ofPath p).2.symm.trans (h.trans (StringAlgebra.ofPath p').2)
  · rw [blockDiagonal'_apply_ne _ _ _ hd, Matrix.one_apply_ne, mul_zero]
    exact fun h => hd (j.2.2.symm.trans ((congrArg γ.t h).trans j'.2.2))

/-- **The transport of strings agrees.**  The transport of the proofs takes an element of the
algebra of the strings of length `n` of the upper graph to a matrix which, in the rows that fit
together, is the block diagonal matrix of the official transport of the same element. -/
theorem submatrix_transportMat (x : K.Level n) : (γ.transportMat n x.1).submatrix rows rows =
    blockDiagonal' ((official γ).transport n (StringAlgebra.levelEquiv K n x)) := by
  have h (q : Σ d, (official γ).large.Path n d) (z) (hz : z ∉ Set.range (cols (γ := γ))) :
      γ.ampMat n (rows q) z = 0 :=
    by_contra fun h' => hz (exists_of_ampMat_ne_zero h').2
  rw [Subfactor.Connection.transportMat, ← submatrix_mul_submatrix _ _ _ cols_injective,
    ← submatrix_mul_submatrix _ _ _ cols_injective, ← conjTranspose_submatrix, submatrix_ampMat,
    submatrix_kronecker_one, blockDiagonal'_conjTranspose, ← blockDiagonal'_mul,
    ← blockDiagonal'_mul]
  · rfl
  · intro q q' z hz
    rw [h q z hz, zero_mul]
  · intro q q' z hz
    rw [conjTranspose_apply, h q' z hz, star_zero, mul_zero]

/-- The other entries of the transported matrix of the proofs are zero. -/
theorem exists_of_transportMat_ne_zero {x : Matrix (K.Path n) (K.Path n) ℂ} {q q' : γ.E × L.Path n}
    (h : γ.transportMat n x q q' ≠ 0) :
    q ∈ Set.range (rows (γ := γ)) ∧ q' ∈ Set.range (rows (γ := γ)) := by
  have h0 {q : γ.E × L.Path n} (hq : q ∉ Set.range (rows (γ := γ))) (z) : γ.ampMat n q z = 0 :=
    by_contra fun h' => hq (exists_of_ampMat_ne_zero h').1
  constructor <;> by_contra hq
  · refine h ?_
    rw [Subfactor.Connection.transportMat, Matrix.mul_assoc, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun z _ => by rw [h0 hq, zero_mul]
  · refine h ?_
    rw [Subfactor.Connection.transportMat, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun z _ => by rw [conjTranspose_apply, h0 hq, star_zero, mul_zero]

end Published2.Links.TransferMatrix
