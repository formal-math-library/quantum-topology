/-
The Lie algebra of a reductive group with a maximal torus as a split reductive datum.
-/
import Mathlib.Algebra.Lie.InvariantForm
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Canon.Lemmas.Lie.SplitReductive.Components
import Canon.Lemmas.LinearAlgebraicGroup.CharacterLattice

/-!
# The split reductive datum of a reductive group

The Lie algebra of a reductive subgroup of `GL n ℂ`, the Lie algebra of a maximal torus, an
invariant nondegenerate form and the defining representation form a split reductive datum.  The
diagonal entries are a family of weights for every choice of Chevalley generators, and the roots
lie in the character lattice.

## Main results

* `LinearAlgebraicGroup.IsMaximalTorus.isDatum`: the datum.
* `LinearAlgebraicGroup.isWeightFamily_torusWeight`: the weights of the defining representation.
* `LinearAlgebraicGroup.root_mem_characterLattice`: roots are characters.
-/

open scoped Matrix.Norms.L2Operator Topology

open Lie.SplitReductive

attribute [local instance] LieRing.ofAssociativeRing

noncomputable section

namespace LinearAlgebraicGroup

variable {n : Type*} [Fintype n] [DecidableEq n] {G T : Subgroup (GL n ℂ)}

/-- The defining representation of the Lie algebra of a subgroup of `GL n ℂ`. -/
def definingHom (G : Subgroup (GL n ℂ)) : lieAlgebra G →ₗ⁅ℂ⁆ Module.End ℂ (n → ℂ) :=
  (Matrix.toLinAlgEquiv' (R := ℂ) (n := n)).toAlgHom.toLieHom.comp (lieAlgebra G).incl

/-- The defining representation is multiplication by the matrix. -/
theorem definingHom_apply (G : Subgroup (GL n ℂ)) (X : lieAlgebra G) :
    definingHom G X = Matrix.toLin' (X : Matrix n n ℂ) :=
  rfl

variable {P : GL n ℂ}

/-- Conjugation turns a commutator with a diagonalised matrix into a scaling of the entries. -/
theorem conj_lie_apply {H : Matrix n n ℂ}
    (hH : ((P : Matrix n n ℂ) * H * ((P⁻¹ : GL n ℂ) : Matrix n n ℂ)).IsDiag) (M : Matrix n n ℂ)
    (a b : n) :
    ((P : Matrix n n ℂ) * ⁅H, M⁆ * ((P⁻¹ : GL n ℂ) : Matrix n n ℂ)) a b =
      (diagEntry P a H - diagEntry P b H) *
        ((P : Matrix n n ℂ) * M * ((P⁻¹ : GL n ℂ) : Matrix n n ℂ)) a b := by
  have e : (P : Matrix n n ℂ) * ⁅H, M⁆ * ((P⁻¹ : GL n ℂ) : Matrix n n ℂ) =
      ((P : Matrix n n ℂ) * H * ((P⁻¹ : GL n ℂ) : Matrix n n ℂ)) *
          ((P : Matrix n n ℂ) * M * ((P⁻¹ : GL n ℂ) : Matrix n n ℂ)) -
        ((P : Matrix n n ℂ) * M * ((P⁻¹ : GL n ℂ) : Matrix n n ℂ)) *
          ((P : Matrix n n ℂ) * H * ((P⁻¹ : GL n ℂ) : Matrix n n ℂ)) := by
    simp [Ring.lie_def, mul_assoc, mul_sub, sub_mul]
  rw [e, conj_eq_diagonal hH, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

/-- Conjugation by `P` is injective on matrices. -/
theorem eq_zero_of_conj_eq_zero {M : Matrix n n ℂ}
    (h : (P : Matrix n n ℂ) * M * ((P⁻¹ : GL n ℂ) : Matrix n n ℂ) = 0) : M = 0 := by
  simpa [mul_assoc] using congrArg
    (fun A => ((P⁻¹ : GL n ℂ) : Matrix n n ℂ) * A * (P : Matrix n n ℂ)) h

/-- **The Lie algebra of a reductive group with a maximal torus and an invariant form is a split
reductive datum.** -/
theorem IsMaximalTorus.isDatum (hT : IsMaximalTorus G T) (hG : IsReductive G)
    {κ : LinearMap.BilinForm ℂ (lieAlgebra G)} (hnd : κ.Nondegenerate) (hsym : κ.IsSymm)
    (hinv : κ.lieInvariant (lieAlgebra G)) :
    IsDatum (lieSubalgebra G T) κ (definingHom G) where
  abelian h h' := by
    have := hT.isLieAbelian (G := G)
    exact congrArg Subtype.val (trivial_lie_zero (lieSubalgebra G T) (lieSubalgebra G T) h h')
  centraliser x hx := by
    refine hT.mem_lieAlgebra_of_commute hG x.2 fun Y hY => ?_
    have h := congrArg Subtype.val (hx ⟨⟨Y, lieAlgebra_le_lieAlgebra hT.2.1 hY⟩, hY⟩)
    rw [LieSubalgebra.coe_bracket, Ring.lie_def, ZeroMemClass.coe_zero, sub_eq_zero] at h
    exact h.symm
  span := by
    obtain ⟨P, hP⟩ := hT.1.2.2
    let f : lieSubalgebra G T → Module.End ℂ (lieAlgebra G) := fun h =>
      LieAlgebra.ad ℂ (lieAlgebra G) (h : lieAlgebra G)
    have hc : ∀ h h', Commute (f h) (f h') := fun h h' => by
      have := hT.isLieAbelian (G := G)
      have e : ⁅(h : lieAlgebra G), (h' : lieAlgebra G)⁆ = 0 :=
        congrArg Subtype.val (trivial_lie_zero (lieSubalgebra G T) (lieSubalgebra G T) h h')
      have e' := (LieAlgebra.ad ℂ (lieAlgebra G)).map_lie (h : lieAlgebra G) (h' : lieAlgebra G)
      rw [e, map_zero, eq_comm, Ring.lie_def, sub_eq_zero] at e'
      exact e'
    have hle : ∀ (h : lieSubalgebra G T) (μ : ℂ),
        (f h).maxGenEigenspace μ ≤ (f h).eigenspace μ := by
      intro h μ x hx
      obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1 hx
      rw [Module.End.mem_eigenspace_iff]
      have hdiag := isDiag_conj_of_mem_lieAlgebra hT.1.1 hP (coe_mem_lieAlgebra h)
      have hpow : ∀ (j : ℕ) (a b : n),
          ((P : Matrix n n ℂ) * (((f h - μ • 1) ^ j) x : lieAlgebra G) *
            ((P⁻¹ : GL n ℂ) : Matrix n n ℂ)) a b =
          (diagEntry P a ((h : lieAlgebra G) : Matrix n n ℂ) -
            diagEntry P b ((h : lieAlgebra G) : Matrix n n ℂ) - μ) ^ j *
          ((P : Matrix n n ℂ) * (x : Matrix n n ℂ) * ((P⁻¹ : GL n ℂ) : Matrix n n ℂ)) a b := by
        intro j a b
        induction j with
        | zero => simp
        | succ j ih =>
          rw [pow_succ', pow_succ', Module.End.mul_apply, mul_assoc (_ - μ), ← ih]
          simp only [f, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
            LieAlgebra.ad_apply, AddSubgroupClass.coe_sub, SetLike.val_smul,
            LieSubalgebra.coe_bracket, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.sub_apply, Matrix.smul_apply, conj_lie_apply hdiag, smul_eq_mul]
      refine sub_eq_zero.1 (Subtype.ext (eq_zero_of_conj_eq_zero (P := P) ?_))
      ext a b
      have h1 := hpow 1 a b
      have hk' := hpow k a b
      simp only [pow_one, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply] at h1
      rw [h1, Matrix.zero_apply]
      rw [hk, ZeroMemClass.coe_zero, mul_zero, zero_mul, Matrix.zero_apply, eq_comm,
        mul_eq_zero] at hk'
      rcases hk' with h2 | h2
      · rw [eq_zero_of_pow_eq_zero h2, zero_mul]
      · rw [h2, mul_zero]
    have htop := Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
      f (fun i j _ => hc i j) fun h => Module.End.iSup_maxGenEigenspace_eq_top (f h)
    refine eq_top_iff.2 (htop.ge.trans (iSup_le fun χ => ?_))
    intro x hx
    have hx' : ∀ h, f h x = χ h • x := fun h =>
      Module.End.mem_eigenspace_iff.1 (hle h _ ((Submodule.mem_iInf _).1 hx h))
    rcases eq_or_ne x 0 with rfl | hx0
    · exact zero_mem _
    let l : Module.Dual ℂ (lieSubalgebra G T) :=
      { toFun := χ
        map_add' := fun h h' => smul_left_injective ℂ hx0 (by
          simp only
          rw [add_smul, ← hx', ← hx', ← hx']
          exact LinearMap.congr_fun (map_add (LieAlgebra.ad ℂ (lieAlgebra G)) _ _) x)
        map_smul' := fun c h => smul_left_injective ℂ hx0 (by
          simp only [RingHom.id_apply, smul_eq_mul]
          rw [mul_smul, ← hx', ← hx']
          exact LinearMap.congr_fun (map_smul (LieAlgebra.ad ℂ (lieAlgebra G)) _ _) x) }
    exact Submodule.mem_iSup_of_mem l (mem_rootVectors.2 hx')
  symm := hsym.eq
  invariant x y z := by
    rw [← lie_skew x y, map_neg, LinearMap.neg_apply, hinv y x z, neg_neg]
  nondegenerate := hnd.1
  injective := (Matrix.toLinAlgEquiv' (R := ℂ) (n := n)).injective.comp Subtype.val_injective
  diagonalisable h := by
    obtain ⟨P, hP⟩ := hT.1.2.2
    rw [definingHom_apply]
    exact iSup_eigenspace_of_isDiag_conj
      (isDiag_conj_of_mem_lieAlgebra hT.1.1 hP (coe_mem_lieAlgebra h))

variable (hP : ∀ t ∈ T, ((P * t * P⁻¹ : GL n ℂ) : Matrix n n ℂ).IsDiag)
  (hT : IsClosed[zariskiTopology n ℂ] (T : Set (GL n ℂ)))

include hP hT

/-- **A root is a difference of two diagonal entries, so it lies in the character lattice.** -/
theorem root_mem_characterLattice {β : Module.Dual ℂ (lieSubalgebra G T)} {x : lieAlgebra G}
    (hx : x ∈ rootVectors (lieSubalgebra G T) β) (hx0 : x ≠ 0) :
    β ∈ characterLattice G T := by
  have hne : (P : Matrix n n ℂ) * (x : Matrix n n ℂ) * ((P⁻¹ : GL n ℂ) : Matrix n n ℂ) ≠ 0 :=
    fun h => hx0 (Subtype.ext (eq_zero_of_conj_eq_zero h))
  obtain ⟨a, b, hab⟩ : ∃ a b,
      ((P : Matrix n n ℂ) * (x : Matrix n n ℂ) * ((P⁻¹ : GL n ℂ) : Matrix n n ℂ)) a b ≠ 0 := by
    by_contra! h
    exact hne (Matrix.ext h)
  have e : β = torusWeight G T P a - torusWeight G T P b := by
    refine LinearMap.ext fun H => mul_right_cancel₀ hab ?_
    rw [LinearMap.sub_apply, torusWeight_apply, torusWeight_apply,
      ← conj_lie_apply (isDiag_conj_of_mem_lieAlgebra hT hP (coe_mem_lieAlgebra H))]
    have h := congrArg Subtype.val (mem_rootVectors.1 hx H)
    rw [LieSubalgebra.coe_bracket, SetLike.val_smul] at h
    rw [h, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
  rw [e]
  exact sub_mem (torusWeight_mem_characterLattice G hP hT a)
    (torusWeight_mem_characterLattice G hP hT b)

/-- **The diagonal entries are a family of weights for Chevalley generators.** -/
theorem isWeightFamily_torusWeight {κ : LinearMap.BilinForm ℂ (lieAlgebra G)}
    {ι : Type*} [Fintype ι] {α : ι → Module.Dual ℂ (lieSubalgebra G T)}
    {S : IsDatum (lieSubalgebra G T) κ (definingHom G)} (C : Chevalley S α) :
    C.IsWeightFamily (torusWeight G T P) where
  separating _ h := eq_zero_of_forall_torusWeight hP hT h
  integral a i := by
    have hconj := conj_eq_diagonal
      (isDiag_conj_of_mem_lieAlgebra hT hP (coe_mem_lieAlgebra (C.h i)))
    set v := ((P⁻¹ : GL n ℂ) : Matrix n n ℂ).mulVec (Pi.single a 1) with hv
    have hv0 : v ≠ 0 := fun h => by
      have := congrArg (fun w => (P : Matrix n n ℂ).mulVec w a) h
      rw [hv, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec, Matrix.mulVec_zero] at this
      simp at this
    refine C.exists_int_of_apply_eq i hv0 (μ := torusWeight G T P a (C.h i)) ?_
    rw [definingHom_apply, Matrix.toLin'_apply, torusWeight_apply, hv, Matrix.mulVec_mulVec]
    have e : ((C.h i : lieAlgebra G) : Matrix n n ℂ) * ((P⁻¹ : GL n ℂ) : Matrix n n ℂ) =
        ((P⁻¹ : GL n ℂ) : Matrix n n ℂ) *
          Matrix.diagonal fun b => diagEntry P b ((C.h i : lieAlgebra G) : Matrix n n ℂ) := by
      rw [← hconj]
      simp [mul_assoc]
    rw [e, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_smul]
    congr 1
    funext b
    rcases eq_or_ne b a with rfl | hb <;> simp [Matrix.mulVec_diagonal, *]
  trace_eq i := by
    refine ⟨Matrix.trace ((C.e i : Matrix n n ℂ) * (C.f i : Matrix n n ℂ)), fun x => ?_⟩
    have key : ∑ a, torusWeight G T P a (C.h i) * torusWeight G T P a x =
        Matrix.trace (((C.h i : lieAlgebra G) : Matrix n n ℂ) *
          ((x : lieAlgebra G) : Matrix n n ℂ)) := by
      rw [← Matrix.trace_units_conj P]
      have e : (P : Matrix n n ℂ) * (((C.h i : lieAlgebra G) : Matrix n n ℂ) *
          ((x : lieAlgebra G) : Matrix n n ℂ)) * ((P⁻¹ : GL n ℂ) : Matrix n n ℂ) =
          ((P : Matrix n n ℂ) * ((C.h i : lieAlgebra G) : Matrix n n ℂ) *
              ((P⁻¹ : GL n ℂ) : Matrix n n ℂ)) *
            ((P : Matrix n n ℂ) * ((x : lieAlgebra G) : Matrix n n ℂ) *
              ((P⁻¹ : GL n ℂ) : Matrix n n ℂ)) := by
        simp [mul_assoc]
      rw [e, conj_eq_diagonal (isDiag_conj_of_mem_lieAlgebra hT hP (coe_mem_lieAlgebra (C.h i))),
        conj_eq_diagonal (isDiag_conj_of_mem_lieAlgebra hT hP (coe_mem_lieAlgebra x)),
        Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
      rfl
    rw [key, ← (C.triple i).lie_e_f, LieSubalgebra.coe_bracket, Ring.lie_def, sub_mul,
      Matrix.trace_sub, mul_assoc, mul_assoc (C.f i : Matrix n n ℂ),
      Matrix.trace_mul_comm (C.f i : Matrix n n ℂ), mul_assoc, ← Matrix.trace_sub, ← mul_sub]
    have hf := congrArg Subtype.val (mem_rootVectors.1 (C.f_mem i) x)
    rw [LieSubalgebra.coe_bracket, SetLike.val_smul, Ring.lie_def, LinearMap.neg_apply,
      neg_smul] at hf
    rw [← neg_sub, hf, neg_neg, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_comm]

end LinearAlgebraicGroup
