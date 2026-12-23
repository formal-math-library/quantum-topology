/-
The signature of the form of intersection numbers on spanning relations is minus the Maslov index.
-/
import Canon.Lemmas.LinearAlgebra.MaslovCocycle
import Canon.Lemmas.Goeritz.Signature
import Canon.Lemmas.Inertia.QuadraticForm
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# The signature of the form on relations among three families

Let `φa`, `φb`, `φc` send coefficient vectors into a symplectic space, the ranges being isotropic,
and let the triples `(ja i, jb i, jc i)` be relations `φa ja + φb jb + φc jc = 0` through which
every relation factors.  The matrix `ω (φb (jb i)) (φc (jc j))` is then symmetric and is, up to
sign, the form of the Maslov index on the pairs of the first two ranges with sum in the third, so
its signature is minus the Maslov index of the three ranges.

## Main results

* `FloerTheory.AbsoluteGrading.isSymm_relationMatrix`: the matrix is symmetric.
* `FloerTheory.AbsoluteGrading.signature_relationMatrix`: its signature.
-/

open Matrix Module QuadraticMap LinearMap.BilinForm

noncomputable section

namespace FloerTheory.AbsoluteGrading

variable {V A B C ι : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup A] [Module ℝ A]
  [AddCommGroup B] [Module ℝ B] [AddCommGroup C] [Module ℝ C]
  {ω : LinearMap.BilinForm ℝ V} {φa : A →ₗ[ℝ] V} {φb : B →ₗ[ℝ] V} {φc : C →ₗ[ℝ] V}
  {ja : ι → A} {jb : ι → B} {jc : ι → C}

/-- The form `(x, y) ↦ ω (x_b) (y_c)` is symmetric on the relations among three isotropic
ranges. -/
theorem apply_comm_of_relations (hω : ω.IsAlt) (hA : ∀ u u', ω (φa u) (φa u') = 0)
    (hB : ∀ u u', ω (φb u) (φb u') = 0) (hC : ∀ u u', ω (φc u) (φc u') = 0) {u u' : A} {v v' : B}
    {w w' : C} (h : φa u + φb v + φc w = 0) (h' : φa u' + φb v' + φc w' = 0) :
    ω (φb v) (φc w') = ω (φb v') (φc w) := by
  have e1 : ω (φb v) (φa u') + ω (φb v) (φc w') = 0 := by
    have := congrArg (ω (φb v)) h'
    simp only [map_add, map_zero, hB] at this
    linarith
  have e2 : ω (φb v) (φa u') + ω (φc w) (φa u') = 0 := by
    have := congrArg (fun p => ω p (φa u')) h
    simp only [map_add, map_zero, LinearMap.add_apply, LinearMap.zero_apply, hA] at this
    linarith
  have e3 : ω (φc w) (φa u') + ω (φc w) (φb v') = 0 := by
    have := congrArg (ω (φc w)) h'
    simp only [map_add, map_zero, hC] at this
    linarith
  have e4 := LinearMap.IsAlt.neg hω (φb v') (φc w)
  linarith

variable (ω φb φc jb jc) in
/-- The intersection numbers `ω (φb (jb i)) (φc (jc j))` of the relations. -/
def relationMatrix : Matrix ι ι ℝ :=
  Matrix.of fun i j => ω (φb (jb i)) (φc (jc j))

/-- The matrix of intersection numbers of relations is symmetric. -/
theorem isSymm_relationMatrix (hω : ω.IsAlt) (hA : ∀ u u', ω (φa u) (φa u') = 0)
    (hB : ∀ u u', ω (φb u) (φb u') = 0) (hC : ∀ u u', ω (φc u) (φc u') = 0)
    (hrel : ∀ i, φa (ja i) + φb (jb i) + φc (jc i) = 0) :
    (relationMatrix ω φb φc jb jc).IsSymm :=
  Matrix.IsSymm.ext fun i j => apply_comm_of_relations hω hA hB hC (hrel j) (hrel i)

variable [Fintype ι] [DecidableEq ι]

/-- The quadratic form of a symmetric matrix has its signature. -/
theorem signature_eq_sig_toQuadraticForm' {M : Matrix ι ι ℝ} (hM : M.IsSymm) :
    M.signature = Goeritz.sig (Matrix.toQuadraticForm' M) := by
  have hQ : (Matrix.toQuadraticForm' M).toMatrix (Pi.basisFun ℝ ι) = M := by
    ext i j
    simp [QuadraticForm.toMatrix, Matrix.toQuadraticForm', LinearMap.toMatrix₂_apply,
      QuadraticMap.associated_apply, Matrix.toLinearMap₂'_apply', hM.apply i j, Matrix.mulVec_add,
      dotProduct_add]
    ring
  rw [Matrix.signature, Goeritz.sig, ← QuadraticForm.posInertia_toMatrix _ (Pi.basisFun ℝ ι),
    ← QuadraticForm.negInertia_toMatrix _ (Pi.basisFun ℝ ι), hQ]

/-- **The signature of the intersection numbers of relations.**  When every relation among the
three ranges has its parts in the first two ranges from a combination of the relations
`(ja i, jb i, jc i)`, the matrix of their intersection numbers has minus the Maslov index of the
ranges as its signature. -/
theorem signature_relationMatrix [FiniteDimensional ℝ V] (hω : ω.IsAlt)
    (hA : ∀ u u', ω (φa u) (φa u') = 0)
    (hB : ∀ u u', ω (φb u) (φb u') = 0) (hC : ∀ u u', ω (φc u) (φc u') = 0)
    (hrel : ∀ i, φa (ja i) + φb (jb i) + φc (jc i) = 0)
    (hspan : ∀ u v w, φa u + φb v + φc w = 0 →
      ∃ r : ι → ℝ, φa u = ∑ i, r i • φa (ja i) ∧ φb v = ∑ i, r i • φb (jb i)) :
    (relationMatrix ω φb φc jb jc).signature =
      -maslovIndexB ω (LinearMap.range φa) (LinearMap.range φb) (LinearMap.range φc) := by
  set La := Fintype.linearCombination ℝ fun i => φa (ja i)
  set Lb := Fintype.linearCombination ℝ fun i => φb (jb i)
  set Lc := Fintype.linearCombination ℝ fun i => φc (jc i)
  have hsum : ∀ r, La r + Lb r = -Lc r := fun r => by
    simp only [La, Lb, Lc, Fintype.linearCombination_apply, ← Finset.sum_add_distrib,
      ← Finset.sum_neg_distrib, ← smul_add, ← smul_neg]
    exact Finset.sum_congr rfl fun i _ => by rw [eq_neg_of_add_eq_zero_left (hrel i)]
  have hmem : ∀ r, La r ∈ LinearMap.range φa ∧ Lb r ∈ LinearMap.range φb ∧
      Lc r ∈ LinearMap.range φc := fun r => by
    simp only [La, Lb, Lc, Fintype.linearCombination_apply, ← map_smul, ← map_sum]
    exact ⟨LinearMap.mem_range_self _ _, LinearMap.mem_range_self _ _,
      LinearMap.mem_range_self _ _⟩
  let f : (ι → ℝ) →ₗ[ℝ] maslovDomain (LinearMap.range φa) (LinearMap.range φb)
      (LinearMap.range φc) := (La.prod Lb).codRestrict _ fun r => by
    simp only [maslovDomain, Submodule.mem_inf, Submodule.mem_prod, Submodule.mem_comap,
      LinearMap.prod_apply, LinearMap.add_apply, LinearMap.fst_apply, LinearMap.snd_apply,
      Function.prod]
    exact ⟨⟨(hmem r).1, (hmem r).2.1⟩, hsum r ▸ neg_mem (hmem r).2.2⟩
  have hf : Function.Surjective f := by
    rintro ⟨⟨x₁, x₂⟩, hx⟩
    simp only [maslovDomain, Submodule.mem_inf, Submodule.mem_prod, Submodule.mem_comap,
      LinearMap.add_apply, LinearMap.fst_apply, LinearMap.snd_apply] at hx
    obtain ⟨⟨⟨u, rfl⟩, v, rfl⟩, w, hw⟩ := hx
    obtain ⟨r, hr₁, hr₂⟩ := hspan u v (-w) (by rw [map_neg, hw]; abel)
    refine ⟨r, Subtype.ext (Prod.ext ?_ ?_)⟩
    · simpa [f, La, Fintype.linearCombination_apply] using hr₁.symm
    · simpa [f, Lb, Fintype.linearCombination_apply] using hr₂.symm
  have hform : (maslovForm ω (LinearMap.range φa) (LinearMap.range φb) (LinearMap.range φc)).comp f
      = -Matrix.toQuadraticForm' (relationMatrix ω φb φc jb jc) := by
    ext r
    have h : maslovForm ω (LinearMap.range φa) (LinearMap.range φb) (LinearMap.range φc) (f r) =
        ω (Lb r) (La r + Lb r) := rfl
    rw [QuadraticMap.comp_apply, h, hsum, map_neg]
    simp only [Lb, Lc, Fintype.linearCombination_apply, map_sum, map_smul, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul, Matrix.toQuadraticForm', relationMatrix, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact congrArg Neg.neg
      (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        simp only [Matrix.of_apply, RingHom.id_apply]
        exact rfl)
  rw [signature_eq_sig_toQuadraticForm' (isSymm_relationMatrix hω hA hB hC hrel), ← neg_eq_iff_eq_neg,
    ← Goeritz.sig_neg, ← hform, Goeritz.sig_comp_of_surjective _ _ hf]
  rfl

end FloerTheory.AbsoluteGrading
