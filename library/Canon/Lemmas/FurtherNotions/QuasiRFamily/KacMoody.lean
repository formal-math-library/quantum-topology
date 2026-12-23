/-
The quasi-R-matrix over a field, for every Cartan datum: existence and uniqueness.
-/
import Canon.Lemmas.FurtherNotions.QuasiRFamily.Radical
import Canon.Lemmas.QuantumGroup.QuasiRFamily.FiniteType

/-!
# The quasi-R-matrix of a quantum group of arbitrary type

For a Cartan datum of finite type and `q` not a root of unity the quasi-R-matrix exists and is
unique (`Canon.Lemmas.QuantumGroup.QuasiRFamily.FiniteType`).  Both hold for every Cartan datum:
by the quantum Gabber–Kac theorem the positive part of `U_q(𝔤)` is the space of words modulo the
radical of Lusztig's form.
-/

open scoped TensorProduct

namespace FurtherNotions.QuasiRFamily

open QuantumGroup QuantumGroup.Uq

variable {I : Type*} [DecidableEq I] {C : CartanDatum I} {k : Type*} [Field k] {q : kˣ}

/-- **Uniqueness of the quasi-R-matrix** over a field, for every Cartan datum and `q` not a root
of unity. -/
theorem isQuasiRMatrix_unique (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    {Θ Θ' : (I →₀ ℤ) →
      Uq k q (RootDatum.rootLattice C) ⊗[k] Uq k q (RootDatum.rootLattice C)}
    (h : IsQuasiRMatrix k q C Θ) (h' : IsQuasiRMatrix k q C Θ') : Θ = Θ' :=
  h.eq_of_wordSpan_E (fun hn _ hu hc => eq_zero_of_mem_wordSpan_E hq hn hu hc) h'

/-- **Existence of the quasi-R-matrix** over a field, for every Cartan datum and `q` not a root of
unity. -/
theorem isQuasiRMatrix_quasiFamily (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) :
    IsQuasiRMatrix k q C (quasiFamily q C) :=
  isQuasiRMatrix_quasiFamily_of_radical hq (fun _ => evalRev_E_eq_zero hq)
    fun _ => evalRev_F_eq_zero hq

/-- The components of the quasi-R-matrix by dual families of the form on words. -/
theorem quasiFamily_eq_sum (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {m : Multiset I} {n : ℕ}
    {b b' : Fin n → List I →₀ k} (hb : Words.IsDualPair q C m b b') :
    quasiFamily q C (multisetRoot C m) = (-1 : k) ^ m.card •
      ∑ s, Words.evalRev (F k q (RootDatum.rootLattice C)) (b' s) ⊗ₜ[k]
        Words.evalRev (E k q (RootDatum.rootLattice C)) (b s) := by
  rw [quasiFamily_multisetRoot, Words.quasiR_eq (fun y hy => by
      rw [Words.evalRev_tmul_one, evalRev_E_eq_zero hq hy, TensorProduct.zero_tmul])
    (fun y hy => by rw [Words.evalRev_one_tmul, evalRev_F_eq_zero hq hy, TensorProduct.tmul_zero])
    hb, map_smul, Words.canonSum, map_sum]
  refine congrArg _ (Finset.sum_congr rfl fun s _ => ?_)
  rw [Words.evalRev_tmul_one, Words.evalRev_one_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    mul_one, one_mul, Algebra.TensorProduct.comm_tmul]

/-- The component of degree `α_i` of the quasi-R-matrix is `-(q_i - q_i⁻¹) • F_i ⊗ E_i`. -/
theorem apply_root (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    {Θ : (I →₀ ℤ) → Uq k q (RootDatum.rootLattice C) ⊗[k] Uq k q (RootDatum.rootLattice C)}
    (h : IsQuasiRMatrix k q C Θ) (i : I) :
    Θ ((RootDatum.rootLattice C).root i) =
      -(((q ^ C.d i : kˣ) : k) - (((q ^ C.d i)⁻¹ : kˣ) : k)) •
        (F k q _ i ⊗ₜ[k] E k q _ i) := by
  refine eq_smul_tmul_of_comul_F_mul hq (h.mem_tensorSpan (height_root C i))
    (by rw [sub_self, h.zero]) (fun j hij => h.eq_zero fun h1 => ?_)
    (h.comul_F_mul ((RootDatum.rootLattice C).root i))
  have h2 := h1 j
  simp [Ne.symm hij] at h2

end FurtherNotions.QuasiRFamily
