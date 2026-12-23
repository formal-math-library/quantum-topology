/-
Models of splitting and of non-splitting Cartan subalgebras: diagonal matrices, and the
rotations in the rational two by two matrices.
-/
import Canon.Lemmas.Lie.RootModels
import Mathlib.Algebra.Lie.Weights.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Triangularisable actions of subalgebras of matrix Lie algebras

A Cartan subalgebra `H` of a Lie algebra `L` is splitting when every member of `H` acts on `L`
by a triangularisable endomorphism, which Mathlib writes `LieModule.IsTriangularizable K H L`.

* Diagonal matrices act on every Lie algebra of matrices by diagonalisable endomorphisms, the
  matrix units being eigenvectors; an abelian Lie algebra acts on itself by zero, and so does
  the zero subalgebra on every Lie algebra.
* In the rational two by two matrices the matrices `a • 1 + b • J`, with `J` the rotation
  through a right angle, are a Cartan subalgebra that is not splitting: the bracket with `J`
  has the eigenvalues `0` and `± 2 i`.  It has no root at all.
-/

namespace LieSubalgebra

attribute [local instance] LieRing.ofAssociativeRing

section Diagonal

variable {n : Type*} [Fintype n] [DecidableEq n] {K : Type*} [Field K]

/-- The bracket with a diagonal matrix `h` is diagonalisable on all matrices: the matrix units
are eigenvectors, with the eigenvalues `h i i - h j j`. -/
theorem iSup_maxGenEigenspace_toEnd_of_diag {h : Matrix n n K}
    (hd : ∀ i j, i ≠ j → h i j = 0) :
    ⨆ φ, (LieModule.toEnd K (Matrix n n K) (Matrix n n K) h).maxGenEigenspace φ = ⊤ := by
  rw [eq_top_iff]
  intro x _
  rw [Matrix.matrix_eq_sum_single x]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
  refine Submodule.mem_iSup_of_mem (h i i - h j j) ?_
  rw [Module.End.mem_maxGenEigenspace]
  refine ⟨1, ?_⟩
  rw [pow_one, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
    LieModule.toEnd_apply_apply, sub_eq_zero]
  ext a b
  rw [lie_apply_of_diag hd, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
  split_ifs with hab
  · rw [hab.1, hab.2]
  · rw [mul_zero, mul_zero]

/-- A Lie subalgebra of diagonal matrices acts on all matrices by triangularisable
endomorphisms. -/
theorem isTriangularizable_of_diag (H : LieSubalgebra K (Matrix n n K))
    (hd : ∀ h ∈ H, ∀ i j, i ≠ j → h i j = 0) :
    LieModule.IsTriangularizable K H (Matrix n n K) :=
  ⟨fun h => iSup_maxGenEigenspace_toEnd_of_diag (hd h.1 h.2)⟩

/-- A Lie subalgebra `H` of diagonal matrices in a Lie algebra `A` of matrices acts on `A` by
triangularisable endomorphisms. -/
theorem isTriangularizable_of_diag_of_le (A : LieSubalgebra K (Matrix n n K))
    (H : LieSubalgebra K A) (hd : ∀ h ∈ H, ∀ i j, i ≠ j → h.1 i j = 0) :
    LieModule.IsTriangularizable K H A := by
  refine ⟨fun h => ?_⟩
  have key := Module.End.genEigenspace_restrict_eq_top (p := A.toSubmodule)
    (f := LieModule.toEnd K (Matrix n n K) (Matrix n n K) h.1.1) (k := ⊤)
    (fun x hx => A.lie_mem h.1.2 hx) (iSup_maxGenEigenspace_toEnd_of_diag (hd h.1 h.2))
  exact key

end Diagonal

/-- A Lie subalgebra whose members have bracket zero with every element acts by the endomorphism
zero, which is triangularisable. -/
theorem isTriangularizable_of_lie_eq_zero {K : Type*} [Field K] {L : Type*} [LieRing L]
    [LieAlgebra K L] (H : LieSubalgebra K L) (h0 : ∀ h ∈ H, ∀ x : L, ⁅h, x⁆ = 0) :
    LieModule.IsTriangularizable K H L := by
  refine ⟨fun h => ?_⟩
  rw [eq_top_iff]
  intro x _
  refine Submodule.mem_iSup_of_mem 0 ?_
  rw [Module.End.mem_maxGenEigenspace]
  refine ⟨1, ?_⟩
  rw [pow_one, zero_smul, sub_zero, LieModule.toEnd_apply_apply]
  exact h0 h.1 h.2 x

/-- An abelian Lie algebra acts on itself by the endomorphism zero, which is triangularisable. -/
theorem isTriangularizable_top_of_isLieAbelian {K : Type*} [Field K] {L : Type*} [LieRing L]
    [LieAlgebra K L] [IsLieAbelian L] :
    LieModule.IsTriangularizable K (⊤ : LieSubalgebra K L) L :=
  isTriangularizable_of_lie_eq_zero ⊤ fun h _ x => trivial_lie_zero L L h x

/-- The zero subalgebra acts by the endomorphism zero, which is triangularisable. -/
theorem isTriangularizable_bot {K : Type*} [Field K] {L : Type*} [LieRing L] [LieAlgebra K L] :
    LieModule.IsTriangularizable K (⊥ : LieSubalgebra K L) L :=
  isTriangularizable_of_lie_eq_zero ⊥ fun h hh x => by
    rw [(LieSubalgebra.mem_bot h).1 hh, zero_lie]

section Rotation

variable {H : LieSubalgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ)}

/-- The bracket of the rotation `!![0, -1; 1, 0]` with a matrix, in coordinates. -/
theorem rot_lie (x : Matrix (Fin 2) (Fin 2) ℚ) :
    ⁅(!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℚ), x⁆ =
      !![-(x 0 1 + x 1 0), x 0 0 - x 1 1; x 0 0 - x 1 1, x 0 1 + x 1 0] := by
  rw [Ring.lie_def]
  ext i j
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- The rotation `!![0, -1; 1, 0]` and the identity matrix lie in the subalgebra of the
matrices `a • 1 + b • J`. -/
theorem rot_mem (hH : ∀ x, x ∈ H ↔ x 0 0 = x 1 1 ∧ x 0 1 = -x 1 0) :
    (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℚ) ∈ H ∧ (1 : Matrix (Fin 2) (Fin 2) ℚ) ∈ H := by
  refine ⟨(hH _).2 ⟨?_, ?_⟩, (hH _).2 ⟨?_, ?_⟩⟩ <;> simp

/-- The matrices `a • 1 + b • J` are a Cartan subalgebra of the rational two by two matrices:
they commute, and a matrix whose bracket with `J` is among them is among them. -/
theorem isCartanSubalgebra_of_rot (hH : ∀ x, x ∈ H ↔ x 0 0 = x 1 1 ∧ x 0 1 = -x 1 0) :
    H.IsCartanSubalgebra := by
  have hab : IsLieAbelian H := ⟨fun h k => by
    apply Subtype.ext
    change ⁅h.1, k.1⁆ = 0
    obtain ⟨h1, h2⟩ := (hH _).1 h.2
    obtain ⟨k1, k2⟩ := (hH _).1 k.2
    rw [Ring.lie_def]
    ext i j
    rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [h1, h2, k1, k2] <;> ring⟩
  refine ⟨inferInstance, le_antisymm (fun x hx => ?_) H.le_normalizer⟩
  rw [LieSubalgebra.mem_normalizer_iff] at hx
  have h1 := hx _ (rot_mem hH).1
  have e : ⁅x, (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℚ)⁆ =
      -⁅(!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℚ), x⁆ := (lie_skew _ _).symm
  rw [e, rot_lie, hH] at h1
  obtain ⟨e1, e2⟩ := h1
  simp at e1 e2
  refine (hH _).2 ⟨by linarith, by linarith⟩

/-- A power of the bracket with `J` minus a rational multiple of the identity kills no nonzero
symmetric matrix of trace zero: on these matrices the square of the bracket with `J` is
`-4`, and `-4` is no rational square. -/
theorem rot_pow_apply_ne_zero (φ : ℚ) (k : ℕ) (p q : ℚ)
    (h : ((LieModule.toEnd ℚ (Matrix (Fin 2) (Fin 2) ℚ) (Matrix (Fin 2) (Fin 2) ℚ)
      (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℚ) -
        φ • (1 : Module.End ℚ (Matrix (Fin 2) (Fin 2) ℚ))) ^ k) !![p, q; q, -p] = 0) :
    p = 0 ∧ q = 0 := by
  induction k generalizing p q with
  | zero =>
    rw [pow_zero, Module.End.one_apply] at h
    have h00 := congrFun (congrFun h 0) 0
    have h01 := congrFun (congrFun h 0) 1
    simp at h00 h01
    exact ⟨h00, h01⟩
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      Module.End.one_apply, LieModule.toEnd_apply_apply, rot_lie] at h
    have e : (!![-((!![p, q; q, -p] : Matrix (Fin 2) (Fin 2) ℚ) 0 1 +
          (!![p, q; q, -p] : Matrix (Fin 2) (Fin 2) ℚ) 1 0),
        (!![p, q; q, -p] : Matrix (Fin 2) (Fin 2) ℚ) 0 0 -
          (!![p, q; q, -p] : Matrix (Fin 2) (Fin 2) ℚ) 1 1;
        (!![p, q; q, -p] : Matrix (Fin 2) (Fin 2) ℚ) 0 0 -
          (!![p, q; q, -p] : Matrix (Fin 2) (Fin 2) ℚ) 1 1,
        (!![p, q; q, -p] : Matrix (Fin 2) (Fin 2) ℚ) 0 1 +
          (!![p, q; q, -p] : Matrix (Fin 2) (Fin 2) ℚ) 1 0] : Matrix (Fin 2) (Fin 2) ℚ) -
        φ • (!![p, q; q, -p] : Matrix (Fin 2) (Fin 2) ℚ) =
        !![-2 * q - φ * p, 2 * p - φ * q; 2 * p - φ * q, -(-2 * q - φ * p)] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> ring
    rw [e] at h
    obtain ⟨e1, e2⟩ := ih _ _ h
    have hq : (4 + φ ^ 2) * q = 0 := by linear_combination (-2 : ℚ) * e1 - φ * e2
    have hq0 : q = 0 := by
      rcases mul_eq_zero.1 hq with h4 | h4
      · nlinarith [sq_nonneg φ]
      · exact h4
    have hp : (4 + φ ^ 2) * p = 0 := by linear_combination (2 : ℚ) * e2 - φ * e1
    have hp0 : p = 0 := by
      rcases mul_eq_zero.1 hp with h4 | h4
      · nlinarith [sq_nonneg φ]
      · exact h4
    exact ⟨hp0, hq0⟩

/-- The matrices `a • 1 + b • J` are not a splitting Cartan subalgebra of the rational two by
two matrices: every generalised eigenvector of the bracket with `J` commutes with `J`, and
not every matrix does. -/
theorem not_isTriangularizable_of_rot (hH : ∀ x, x ∈ H ↔ x 0 0 = x 1 1 ∧ x 0 1 = -x 1 0) :
    ¬ LieModule.IsTriangularizable ℚ H (Matrix (Fin 2) (Fin 2) ℚ) := by
  intro hT
  have htop := hT.maxGenEigenspace_eq_top ⟨_, (rot_mem hH).1⟩
  have hle : ⨆ φ, (LieModule.toEnd ℚ H (Matrix (Fin 2) (Fin 2) ℚ)
      ⟨_, (rot_mem hH).1⟩).maxGenEigenspace φ ≤
      LinearMap.ker (LieModule.toEnd ℚ (Matrix (Fin 2) (Fin 2) ℚ) (Matrix (Fin 2) (Fin 2) ℚ)
        (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℚ)) := by
    refine iSup_le fun φ v hv => ?_
    rw [Module.End.mem_maxGenEigenspace] at hv
    obtain ⟨k, hk⟩ := hv
    rw [LinearMap.mem_ker, LieModule.toEnd_apply_apply]
    have hcomm : Commute (LieModule.toEnd ℚ (Matrix (Fin 2) (Fin 2) ℚ) (Matrix (Fin 2) (Fin 2) ℚ)
        (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℚ))
        ((LieModule.toEnd ℚ (Matrix (Fin 2) (Fin 2) ℚ) (Matrix (Fin 2) (Fin 2) ℚ)
          (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℚ) -
            φ • (1 : Module.End ℚ (Matrix (Fin 2) (Fin 2) ℚ))) ^ k) :=
      ((Commute.refl _).sub_right ((Commute.one_right _).smul_right φ)).pow_right k
    have h2 : ((LieModule.toEnd ℚ (Matrix (Fin 2) (Fin 2) ℚ) (Matrix (Fin 2) (Fin 2) ℚ)
        (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℚ) -
          φ • (1 : Module.End ℚ (Matrix (Fin 2) (Fin 2) ℚ))) ^ k)
        ⁅(!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℚ), v⁆ = 0 := by
      have h3 := congrArg (fun g : Module.End ℚ (Matrix (Fin 2) (Fin 2) ℚ) => g v) hcomm.eq
      simp only [Module.End.mul_apply, LieModule.toEnd_apply_apply] at h3
      rw [← h3]
      have hk' : ((LieModule.toEnd ℚ (Matrix (Fin 2) (Fin 2) ℚ) (Matrix (Fin 2) (Fin 2) ℚ)
          (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℚ) -
            φ • (1 : Module.End ℚ (Matrix (Fin 2) (Fin 2) ℚ))) ^ k) v = 0 := hk
      rw [hk', lie_zero]
    rw [rot_lie] at h2 ⊢
    have e : (!![-(v 0 1 + v 1 0), v 0 0 - v 1 1; v 0 0 - v 1 1, v 0 1 + v 1 0] :
        Matrix (Fin 2) (Fin 2) ℚ) =
        !![-(v 0 1 + v 1 0), v 0 0 - v 1 1; v 0 0 - v 1 1, -(-(v 0 1 + v 1 0))] := by
      rw [neg_neg]
    rw [e] at h2
    obtain ⟨e1, e2⟩ := rot_pow_apply_ne_zero φ k _ _ h2
    have e3 : v 0 1 + v 1 0 = 0 := neg_eq_zero.1 e1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [e2, e3]
  rw [htop, top_le_iff] at hle
  have hmem : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℚ) ∈
      LinearMap.ker (LieModule.toEnd ℚ (Matrix (Fin 2) (Fin 2) ℚ) (Matrix (Fin 2) (Fin 2) ℚ)
        (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℚ)) := by
    rw [hle]
    exact Submodule.mem_top
  rw [LinearMap.mem_ker, LieModule.toEnd_apply_apply, rot_lie] at hmem
  have h01 := congrFun (congrFun hmem 0) 1
  simp at h01

/-- The Cartan subalgebra of the matrices `a • 1 + b • J` of the rational two by two matrices
has no root: an eigenvalue `c` of the bracket with `J` has `c * (c ^ 2 + 4) = 0`. -/
theorem not_isRootOf_of_rot (hH : ∀ x, x ∈ H ↔ x 0 0 = x 1 1 ∧ x 0 1 = -x 1 0)
    (I : LieIdeal ℚ (Matrix (Fin 2) (Fin 2) ℚ)) (β : Module.Dual ℚ H) : ¬ H.IsRootOf I β := by
  rintro ⟨hβ, x, -, hx0, hx⟩
  have h1 := hx ⟨_, (rot_mem hH).2⟩
  have hJ := hx ⟨_, (rot_mem hH).1⟩
  have hb1 : β ⟨_, (rot_mem hH).2⟩ = 0 := by
    have e : ⁅(1 : Matrix (Fin 2) (Fin 2) ℚ), x⁆ = 0 := by
      rw [Ring.lie_def, one_mul, mul_one, sub_self]
    rw [show ((⟨1, (rot_mem hH).2⟩ : H) : Matrix (Fin 2) (Fin 2) ℚ) = 1 from rfl, e] at h1
    exact (smul_eq_zero.1 h1.symm).resolve_right hx0
  have hbJ : β ⟨_, (rot_mem hH).1⟩ = 0 := by
    by_contra hc
    rw [show ((⟨!![0, -1; 1, 0], (rot_mem hH).1⟩ : H) : Matrix (Fin 2) (Fin 2) ℚ) =
      !![0, -1; 1, 0] from rfl, rot_lie] at hJ
    have e00 := congrFun (congrFun hJ 0) 0
    have e01 := congrFun (congrFun hJ 0) 1
    have e10 := congrFun (congrFun hJ 1) 0
    have e11 := congrFun (congrFun hJ 1) 1
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at e00 e01 e10 e11
    set c := β ⟨_, (rot_mem hH).1⟩ with hcdef
    have hsum : c * (x 0 0 + x 1 1) = 0 := by linear_combination (-1 : ℚ) * e00 - e11
    have hdiff : c * (x 0 1 - x 1 0) = 0 := by linear_combination e10 - e01
    have hs : x 1 1 = -x 0 0 := by
      have := (mul_eq_zero.1 hsum).resolve_left hc
      linarith
    have hd : x 1 0 = x 0 1 := by
      have := (mul_eq_zero.1 hdiff).resolve_left hc
      linarith
    have e00' : -2 * x 0 1 = c * x 0 0 := by linarith
    have e01' : 2 * x 0 0 = c * x 0 1 := by linarith
    have hb : (4 + c ^ 2) * x 0 1 = 0 := by linear_combination (-2 : ℚ) * e00' - c * e01'
    have hb0 : x 0 1 = 0 := by
      rcases mul_eq_zero.1 hb with h4 | h4
      · nlinarith [sq_nonneg c]
      · exact h4
    have ha : (4 + c ^ 2) * x 0 0 = 0 := by linear_combination (2 : ℚ) * e01' - c * e00'
    have ha0 : x 0 0 = 0 := by
      rcases mul_eq_zero.1 ha with h4 | h4
      · nlinarith [sq_nonneg c]
      · exact h4
    apply hx0
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ha0, hb0, hs, hd]
  apply hβ
  ext h
  obtain ⟨e1, e2⟩ := (hH _).1 h.2
  have eh : h = h.1 0 0 • (⟨1, (rot_mem hH).2⟩ : H) + h.1 1 0 • ⟨_, (rot_mem hH).1⟩ := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [e1, e2]
  rw [eh, map_add, map_smul, map_smul, hb1, hbJ, smul_zero, smul_zero, add_zero,
    LinearMap.zero_apply]

end Rotation

end LieSubalgebra
