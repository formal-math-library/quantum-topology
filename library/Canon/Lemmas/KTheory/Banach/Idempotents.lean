/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.Equivariant.Idempotent
import Mathlib.Algebra.Ring.Idempotent
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup

/-!
# Equivariant idempotents on an arbitrary finite index type, and the relations of `K_0`

Let a group act on a complex algebra `R`.  An idempotent matrix on any finite index type with a
continuous representation that fixes it is an equivariant idempotent after numbering the index
type.  Equivalence of such matrices is an equivalence relation, compatible with block sums, so
that two idempotents have the same class exactly when they become equivalent after adding a
third, and every class is a difference of an idempotent and a free module.

## Main results

* `KTheory.IdemEquiv`: isomorphism of the images of two idempotent matrices with representations.
* `KTheory.idemClass`: the class of an idempotent matrix on a finite index type.
* `KTheory.idemClass_congr`: equivalent idempotents have the same class.
* `KTheory.exists_eq_idemClass_sub_free`: every class is an idempotent minus a free module.
-/

open Matrix

namespace KTheory

section Semiring

variable {G : Type*} [Group G] {R : Type*} [Semiring R] [Algebra ℂ R]
  (σ : G →* (R →ₐ[ℂ] R))
  {ι κ μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ]

/-- A matrix `u` over `R` intertwines the actions on the free modules given by two
representations: `ρ'(g) σ_g(u) = u ρ(g)`. -/
def Intertwines (ρ' : G → Matrix κ κ ℂ) (ρ : G → Matrix ι ι ℂ) (u : Matrix κ ι R) : Prop :=
  ∀ g, (ρ' g).map (algebraMap ℂ R) * u.map (σ g) = u * (ρ g).map (algebraMap ℂ R)

/-- The images of the idempotent matrices `e` and `f` with the representations `ρ` and `π` are
isomorphic: there are intertwiners `u` and `v` with `v u = e` and `u v = f`. -/
def IdemEquiv (ρ : G → Matrix ι ι ℂ) (e : Matrix ι ι R) (π : G → Matrix κ κ ℂ)
    (f : Matrix κ κ R) : Prop :=
  ∃ (u : Matrix κ ι R) (v : Matrix ι κ R),
    v * u = e ∧ u * v = f ∧ Intertwines σ π ρ u ∧ Intertwines σ ρ π v

variable {σ} {ρ : G → Matrix ι ι ℂ} {π : G → Matrix κ κ ℂ} {θ : G → Matrix μ μ ℂ}
  {e : Matrix ι ι R} {f : Matrix κ κ R} {d : Matrix μ μ R}

omit [DecidableEq ι] [DecidableEq κ] [DecidableEq μ] in
/-- The product of intertwiners is an intertwiner. -/
theorem Intertwines.mul {u : Matrix κ ι R} {v : Matrix μ κ R} (hv : Intertwines σ θ π v)
    (hu : Intertwines σ π ρ u) : Intertwines σ θ ρ (v * u) := fun g => by
  rw [Matrix.map_mul, ← Matrix.mul_assoc, hv g, Matrix.mul_assoc, hu g, Matrix.mul_assoc]

omit [DecidableEq ι] [DecidableEq κ] in
/-- The sum of intertwiners is an intertwiner. -/
theorem Intertwines.add {u u' : Matrix κ ι R} (hu : Intertwines σ π ρ u)
    (hu' : Intertwines σ π ρ u') : Intertwines σ π ρ (u + u') := fun g => by
  rw [Matrix.map_add _ (map_add (σ g)), Matrix.mul_add, Matrix.add_mul, hu g, hu' g]

/-- The identity matrix intertwines a representation with itself. -/
theorem intertwines_one : Intertwines σ ρ ρ (1 : Matrix ι ι R) := fun g => by
  rw [Matrix.map_one _ (map_zero _) (map_one _), mul_one, one_mul]

omit [DecidableEq ι] [DecidableEq κ] in
/-- The zero matrix is an intertwiner. -/
theorem intertwines_zero : Intertwines σ π ρ (0 : Matrix κ ι R) := fun g => by
  rw [Matrix.map_zero _ (map_zero _), Matrix.mul_zero, Matrix.zero_mul]

omit [DecidableEq ι] [DecidableEq κ] in
/-- A complex matrix that commutes with two representations is an intertwiner over `R`. -/
theorem intertwines_map_algebraMap {u : Matrix κ ι ℂ} (hu : ∀ g, π g * u = u * ρ g) :
    Intertwines σ π ρ (u.map (algebraMap ℂ R)) := fun g => by
  have h : (u.map (algebraMap ℂ R)).map (σ g) = u.map (algebraMap ℂ R) := by
    ext i j
    simp
  rw [h, ← Matrix.map_mul, hu g, Matrix.map_mul]

omit [DecidableEq ι] in
/-- Equivalence of idempotents is reflexive. -/
theorem IdemEquiv.refl (he : IsIdempotentElem e) (hρ : Intertwines σ ρ ρ e) :
    IdemEquiv σ ρ e ρ e :=
  ⟨e, e, he, he, hρ, hρ⟩

omit [DecidableEq ι] [DecidableEq κ] in
/-- Equivalence of idempotents is symmetric. -/
theorem IdemEquiv.symm (h : IdemEquiv σ ρ e π f) : IdemEquiv σ π f ρ e := by
  obtain ⟨u, v, h₁, h₂, h₃, h₄⟩ := h
  exact ⟨v, u, h₂, h₁, h₄, h₃⟩

omit [DecidableEq ι] [DecidableEq κ] [DecidableEq μ] in
/-- Equivalence of idempotents is transitive. -/
theorem IdemEquiv.trans (he : IsIdempotentElem e) (hd : IsIdempotentElem d)
    (h : IdemEquiv σ ρ e π f) (h' : IdemEquiv σ π f θ d) : IdemEquiv σ ρ e θ d := by
  obtain ⟨u, v, h₁, h₂, h₃, h₄⟩ := h
  obtain ⟨u', v', h₁', h₂', h₃', h₄'⟩ := h'
  refine ⟨u' * u, v * v', ?_, ?_, h₃'.mul h₃, h₄.mul h₄'⟩
  · calc v * v' * (u' * u) = v * (v' * u') * u := by simp only [Matrix.mul_assoc]
      _ = v * u * (v * u) := by rw [h₁', ← h₂]; simp only [Matrix.mul_assoc]
      _ = e := by rw [h₁, he.eq]
  · calc u' * u * (v * v') = u' * (u * v) * v' := by simp only [Matrix.mul_assoc]
      _ = u' * v' * (u' * v') := by rw [h₂, ← h₁']; simp only [Matrix.mul_assoc]
      _ = d := by rw [h₂', hd.eq]

/-- Idempotents conjugate by mutually inverse intertwiners are equivalent. -/
theorem IdemEquiv.of_conj {w : Matrix κ ι R} {w' : Matrix ι κ R} (hw : Intertwines σ π ρ w)
    (hw' : Intertwines σ ρ π w') (h₁ : w' * w = 1) (h₂ : w * w' = 1) (he : IsIdempotentElem e)
    (hρ : Intertwines σ ρ ρ e) (hconj : w * e = f * w) : IdemEquiv σ ρ e π f := by
  refine ⟨w * e, e * w', ?_, ?_, hw.mul hρ, hρ.mul hw'⟩
  · calc e * w' * (w * e) = e * (w' * w) * e := by simp only [Matrix.mul_assoc]
      _ = e := by rw [h₁, Matrix.mul_one, he.eq]
  · calc w * e * (e * w') = w * (e * e) * w' := by simp only [Matrix.mul_assoc]
      _ = f := by rw [he.eq, hconj, Matrix.mul_assoc, h₂, Matrix.mul_one]

omit [DecidableEq ι] [DecidableEq κ] in
/-- Renaming the index type gives an equivalent idempotent. -/
theorem idemEquiv_submatrix (a : κ ≃ ι) (he : IsIdempotentElem e) (hρ : Intertwines σ ρ ρ e) :
    IdemEquiv σ ρ e (fun g => (ρ g).submatrix a a) (e.submatrix a a) := by
  refine ⟨e.submatrix a id, e.submatrix id a, ?_, ?_, fun g => ?_, fun g => ?_⟩
  · rw [← submatrix_mul e e id a id a.bijective, he.eq, submatrix_id_id]
  · rw [← submatrix_mul e e a id a Function.bijective_id, he.eq]
  · rw [← submatrix_map, ← submatrix_map, submatrix_mul_equiv, hρ g,
      submatrix_mul _ _ a id id Function.bijective_id, submatrix_id_id]
  · rw [← submatrix_map, ← submatrix_map, submatrix_mul_equiv, ← hρ g,
      submatrix_mul _ _ id id a Function.bijective_id, submatrix_id_id]

/-- The block diagonal representation of two representations. -/
def blockRep (ρ : G →* Matrix ι ι ℂ) (π : G →* Matrix κ κ ℂ) :
    G →* Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ where
  toFun g := fromBlocks (ρ g) 0 0 (π g)
  map_one' := by simp
  map_mul' g h := by simp [fromBlocks_multiply]

/-- The values of a block diagonal representation. -/
@[simp]
theorem blockRep_apply (ρ : G →* Matrix ι ι ℂ) (π : G →* Matrix κ κ ℂ) (g : G) :
    blockRep ρ π g = fromBlocks (ρ g) 0 0 (π g) := rfl

omit [DecidableEq μ] in
/-- A block diagonal representation of continuous representations is continuous. -/
theorem continuous_blockRep [TopologicalSpace G] {ρ : G →* Matrix ι ι ℂ} {π : G →* Matrix κ κ ℂ} (hρ : Continuous ρ)
    (hπ : Continuous π) : Continuous (blockRep ρ π) :=
  hρ.matrix_fromBlocks continuous_const continuous_const hπ

omit [DecidableEq ι] [DecidableEq κ] in
/-- A block matrix of intertwiners intertwines block diagonal representations. -/
theorem Intertwines.fromBlocks {ι' κ' : Type*} [Fintype ι'] [Fintype κ']
    [DecidableEq ι'] [DecidableEq κ'] [DecidableEq ι] [DecidableEq κ] {ρ : G →* Matrix ι ι ℂ}
    {π : G →* Matrix κ κ ℂ} {ρ' : G →* Matrix ι' ι' ℂ} {π' : G →* Matrix κ' κ' ℂ}
    {a : Matrix ι' ι R} {b : Matrix ι' κ R} {c : Matrix κ' ι R} {d : Matrix κ' κ R}
    (ha : Intertwines σ ρ' ρ a) (hb : Intertwines σ ρ' π b) (hc : Intertwines σ π' ρ c)
    (hd : Intertwines σ π' π d) :
    Intertwines σ (blockRep ρ' π') (blockRep ρ π) (Matrix.fromBlocks a b c d) := fun g => by
  simp only [blockRep_apply, fromBlocks_map, fromBlocks_multiply, Matrix.map_zero _ (map_zero _),
    Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, ha g, hb g, hc g, hd g]

omit [DecidableEq ι] [DecidableEq κ] [Algebra ℂ R] in
/-- A block diagonal matrix of idempotents is idempotent. -/
theorem isIdempotentElem_fromBlocks {e : Matrix ι ι R} {f : Matrix κ κ R}
    (he : IsIdempotentElem e) (hf : IsIdempotentElem f) :
    IsIdempotentElem (fromBlocks e 0 0 f) := by
  simp [IsIdempotentElem, fromBlocks_multiply, he.eq, hf.eq]

omit [DecidableEq ι] [DecidableEq κ] in
/-- Block sums of equivalent idempotents are equivalent. -/
theorem IdemEquiv.fromBlocks {ι' κ' : Type*} [Fintype ι'] [Fintype κ']
    [DecidableEq ι'] [DecidableEq κ'] [DecidableEq ι] [DecidableEq κ] {ρ : G →* Matrix ι ι ℂ}
    {π : G →* Matrix κ κ ℂ} {ρ' : G →* Matrix ι' ι' ℂ} {π' : G →* Matrix κ' κ' ℂ}
    {e : Matrix ι ι R} {f : Matrix κ κ R} {e' : Matrix ι' ι' R} {f' : Matrix κ' κ' R}
    (h : IdemEquiv σ ρ e ρ' e') (h' : IdemEquiv σ π f π' f') :
    IdemEquiv σ (blockRep ρ π) (fromBlocks e 0 0 f) (blockRep ρ' π')
      (Matrix.fromBlocks e' 0 0 f') := by
  obtain ⟨u, v, h₁, h₂, h₃, h₄⟩ := h
  obtain ⟨u', v', h₁', h₂', h₃', h₄'⟩ := h'
  exact ⟨Matrix.fromBlocks u 0 0 u', Matrix.fromBlocks v 0 0 v',
    by simp [fromBlocks_multiply, h₁, h₁'], by simp [fromBlocks_multiply, h₂, h₂'],
    h₃.fromBlocks intertwines_zero intertwines_zero h₃',
    h₄.fromBlocks intertwines_zero intertwines_zero h₄'⟩

/-- The two orders of a block sum are equivalent. -/
theorem idemEquiv_swap {ρ : G →* Matrix ι ι ℂ} {π : G →* Matrix κ κ ℂ} (he : IsIdempotentElem e)
    (hρ : Intertwines σ ρ ρ e) (hf : IsIdempotentElem f) (hπ : Intertwines σ π π f) :
    IdemEquiv σ (blockRep ρ π) (fromBlocks e 0 0 f) (blockRep π ρ) (fromBlocks f 0 0 e) :=
  ⟨Matrix.fromBlocks 0 f e 0, Matrix.fromBlocks 0 e f 0,
    by simp [fromBlocks_multiply, he.eq, hf.eq], by simp [fromBlocks_multiply, he.eq, hf.eq],
    intertwines_zero.fromBlocks hπ hρ intertwines_zero,
    intertwines_zero.fromBlocks hρ hπ intertwines_zero⟩

/-- A zero block can be dropped. -/
theorem idemEquiv_fromBlocks_zero {ρ : G →* Matrix ι ι ℂ} {π : G →* Matrix κ κ ℂ}
    (he : IsIdempotentElem e) (hρ : Intertwines σ ρ ρ e) :
    IdemEquiv σ (blockRep ρ π) (fromBlocks e 0 0 (0 : Matrix κ κ R)) ρ e := by
  refine ⟨fromCols e 0, fromRows e 0, ?_, ?_, fun g => ?_, fun g => ?_⟩
  · rw [fromRows_mul_fromCols, he.eq, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]
  · rw [fromCols_mul_fromRows, he.eq, Matrix.mul_zero, add_zero]
  · have hmap : (fromCols e (0 : Matrix ι κ R)).map (σ g) = fromCols (e.map (σ g)) 0 := by
      ext i (j | j) <;> simp
    rw [hmap, Matrix.mul_fromCols, blockRep_apply, fromBlocks_map, fromCols_mul_fromBlocks,
      hρ g]
    simp [Matrix.map_zero _ (map_zero _)]
  · have hmap : (fromRows e (0 : Matrix κ ι R)).map (σ g) = fromRows (e.map (σ g)) 0 := by
      ext (i | i) j <;> simp
    rw [hmap, Matrix.fromRows_mul, blockRep_apply, fromBlocks_map, fromBlocks_mul_fromRows,
      hρ g]
    simp [Matrix.map_zero _ (map_zero _)]

variable (σ) [TopologicalSpace G]

/-- An idempotent matrix on a finite index type with a continuous representation fixing it, as
an equivariant idempotent, through a numbering of the index type. -/
noncomputable def numbered (ρ : G →* Matrix ι ι ℂ) (hρ : Continuous ρ) (e : Matrix ι ι R)
    (he : IsIdempotentElem e) (heq : Intertwines σ ρ ρ e) : EquivariantIdempotent σ where
  rank := Fintype.card ι
  rep :=
    { toFun := fun g => (ρ g).submatrix (Fintype.equivFin ι).symm (Fintype.equivFin ι).symm
      map_one' := by simp
      map_mul' := fun g h => by rw [map_mul, submatrix_mul_equiv] }
  continuous_rep := hρ.matrix_submatrix _ _
  matrix := e.submatrix (Fintype.equivFin ι).symm (Fintype.equivFin ι).symm
  isIdempotentElem := by rw [IsIdempotentElem, submatrix_mul_equiv, he.eq]
  equivariant g := by
    simp only [MonoidHom.coe_mk, OneHom.coe_mk, ← submatrix_map, submatrix_mul_equiv, heq g]

/-- The numbered idempotent is equivalent to the given one. -/
theorem idemEquiv_numbered {ρ : G →* Matrix ι ι ℂ} (hρ : Continuous ρ) (he : IsIdempotentElem e)
    (heq : Intertwines σ ρ ρ e) :
    IdemEquiv σ ρ e (numbered σ ρ hρ e he heq).rep (numbered σ ρ hρ e he heq).matrix :=
  idemEquiv_submatrix (Fintype.equivFin ι).symm he heq

/-- The class in the equivariant `K_0` of an idempotent matrix on a finite index type. -/
noncomputable def idemClass (ρ : G →* Matrix ι ι ℂ) (hρ : Continuous ρ) (e : Matrix ι ι R)
    (he : IsIdempotentElem e) (heq : Intertwines σ ρ ρ e) : equivariantK0 σ :=
  equivariantK0.of (numbered σ ρ hρ e he heq)

variable {σ}

/-- Equivalent idempotents have the same class. -/
theorem idemClass_congr {ρ : G →* Matrix ι ι ℂ} {π : G →* Matrix κ κ ℂ} (hρ : Continuous ρ)
    (hπ : Continuous π) (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (heq : Intertwines σ ρ ρ e) (hfq : Intertwines σ π π f) (h : IdemEquiv σ ρ e π f) :
    idemClass σ ρ hρ e he heq = idemClass σ π hπ f hf hfq :=
  equivariantK0.of_eq_of_equivalent
    (((idemEquiv_numbered σ hρ he heq).symm.trans
      (numbered σ ρ hρ e he heq).isIdempotentElem hf h).trans
      (numbered σ ρ hρ e he heq).isIdempotentElem
      (numbered σ π hπ f hf hfq).isIdempotentElem (idemEquiv_numbered σ hπ hf hfq))

/-- An equivariant idempotent has the class of its matrix. -/
theorem idemClass_matrix (P : EquivariantIdempotent σ) :
    idemClass σ P.rep P.continuous_rep P.matrix P.isIdempotentElem P.equivariant =
      equivariantK0.of P :=
  equivariantK0.of_eq_of_equivalent
    (idemEquiv_numbered σ P.continuous_rep P.isIdempotentElem P.equivariant).symm

/-- The class of a block sum is the sum of the classes. -/
theorem idemClass_fromBlocks {ρ : G →* Matrix ι ι ℂ} {π : G →* Matrix κ κ ℂ} (hρ : Continuous ρ)
    (hπ : Continuous π) (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (heq : Intertwines σ ρ ρ e) (hfq : Intertwines σ π π f) :
    idemClass σ (blockRep ρ π) (continuous_blockRep hρ hπ) (fromBlocks e 0 0 f)
        (isIdempotentElem_fromBlocks he hf)
        (heq.fromBlocks intertwines_zero intertwines_zero hfq) =
      idemClass σ ρ hρ e he heq + idemClass σ π hπ f hf hfq := by
  set P := numbered σ ρ hρ e he heq
  set Q := numbered σ π hπ f hf hfq
  rw [idemClass, idemClass, idemClass, ← equivariantK0.of_sum]
  refine equivariantK0.of_eq_of_equivalent ?_
  have h₁ : IdemEquiv σ (blockRep ρ π) (fromBlocks e 0 0 f) (blockRep P.rep Q.rep)
      (fromBlocks P.matrix 0 0 Q.matrix) :=
    (idemEquiv_numbered σ hρ he heq).fromBlocks (idemEquiv_numbered σ hπ hf hfq)
  have h₂ : IdemEquiv σ (blockRep P.rep Q.rep) (fromBlocks P.matrix 0 0 Q.matrix)
      (P.sum Q).rep (P.sum Q).matrix :=
    idemEquiv_submatrix finSumFinEquiv.symm
      (isIdempotentElem_fromBlocks P.isIdempotentElem Q.isIdempotentElem)
      (Intertwines.fromBlocks P.equivariant intertwines_zero intertwines_zero Q.equivariant)
  refine ((idemEquiv_numbered σ (continuous_blockRep hρ hπ)
    (isIdempotentElem_fromBlocks he hf) _).symm.trans
      (numbered σ _ _ _ _ _).isIdempotentElem ?_ h₁).trans
      (numbered σ _ _ _ _ _).isIdempotentElem (P.sum Q).isIdempotentElem h₂
  exact isIdempotentElem_fromBlocks P.isIdempotentElem Q.isIdempotentElem

/-- Two equivariant idempotents with the same class become equivalent after adding a third. -/
theorem exists_sum_equivalent_of_eq {P Q : EquivariantIdempotent σ}
    (h : equivariantK0.of P = equivariantK0.of Q) :
    ∃ S : EquivariantIdempotent σ, IdemEquiv σ (blockRep P.rep S.rep)
      (fromBlocks P.matrix 0 0 S.matrix) (blockRep Q.rep S.rep)
      (fromBlocks Q.matrix 0 0 S.matrix) := by
  have hblock : ∀ A B : EquivariantIdempotent σ, IdemEquiv σ (A.sum B).rep (A.sum B).matrix
      (blockRep A.rep B.rep) (fromBlocks A.matrix 0 0 B.matrix) := by
    intro A B
    exact (idemEquiv_submatrix finSumFinEquiv.symm
      (isIdempotentElem_fromBlocks A.isIdempotentElem B.isIdempotentElem)
      (Intertwines.fromBlocks A.equivariant intertwines_zero intertwines_zero B.equivariant)).symm
  have refl' : ∀ A : EquivariantIdempotent σ, A.Equivalent A := fun A =>
    IdemEquiv.refl A.isIdempotentElem A.equivariant
  have trans' : ∀ {A B C : EquivariantIdempotent σ},
      A.Equivalent B → B.Equivalent C → A.Equivalent C := fun {A B C} h h' =>
    IdemEquiv.trans A.isIdempotentElem C.isIdempotentElem h h'
  let s : Setoid (EquivariantIdempotent σ) :=
    ⟨EquivariantIdempotent.Equivalent, ⟨refl', IdemEquiv.symm, trans'⟩⟩
  have hsum : ∀ {A A' B B' : EquivariantIdempotent σ}, A.Equivalent A' → B.Equivalent B' →
      (A.sum B).Equivalent (A'.sum B') := fun {A A' B B'} hA hB =>
    ((hblock A B).trans (A.sum B).isIdempotentElem
      (isIdempotentElem_fromBlocks A'.isIdempotentElem B'.isIdempotentElem)
      (IdemEquiv.fromBlocks hA hB)).trans (A.sum B).isIdempotentElem (A'.sum B').isIdempotentElem
      (hblock A' B').symm
  let add : Quotient s → Quotient s → Quotient s :=
    Quotient.map₂ EquivariantIdempotent.sum fun _ _ hA _ _ hB => hsum hA hB
  let O : EquivariantIdempotent σ :=
    { rank := 0, rep := 1, continuous_rep := continuous_const, matrix := 0,
      isIdempotentElem := IsIdempotentElem.zero,
      equivariant := fun g => Subsingleton.elim _ _ }
  have sum_zero : ∀ A : EquivariantIdempotent σ, (A.sum O).Equivalent A := fun A =>
    (hblock A O).trans (A.sum O).isIdempotentElem A.isIdempotentElem
      (idemEquiv_fromBlocks_zero A.isIdempotentElem A.equivariant)
  have sum_comm : ∀ A B : EquivariantIdempotent σ, (A.sum B).Equivalent (B.sum A) := fun A B =>
    ((hblock A B).trans (A.sum B).isIdempotentElem
      (isIdempotentElem_fromBlocks B.isIdempotentElem A.isIdempotentElem)
      (idemEquiv_swap A.isIdempotentElem A.equivariant B.isIdempotentElem B.equivariant)).trans
      (A.sum B).isIdempotentElem (B.sum A).isIdempotentElem (hblock B A).symm
  have sum_assoc : ∀ A B C : EquivariantIdempotent σ,
      ((A.sum B).sum C).Equivalent (A.sum (B.sum C)) := by
    intro A B C
    have l : IdemEquiv σ ((A.sum B).sum C).rep ((A.sum B).sum C).matrix
        (blockRep (blockRep A.rep B.rep) C.rep)
        (fromBlocks (fromBlocks A.matrix 0 0 B.matrix) 0 0 C.matrix) :=
      (hblock _ _).trans ((A.sum B).sum C).isIdempotentElem
        (isIdempotentElem_fromBlocks
          (isIdempotentElem_fromBlocks A.isIdempotentElem B.isIdempotentElem) C.isIdempotentElem)
        ((hblock A B).fromBlocks (IdemEquiv.refl C.isIdempotentElem C.equivariant))
    have r : IdemEquiv σ (A.sum (B.sum C)).rep (A.sum (B.sum C)).matrix
        (blockRep A.rep (blockRep B.rep C.rep))
        (fromBlocks A.matrix 0 0 (fromBlocks B.matrix 0 0 C.matrix)) :=
      (hblock _ _).trans (A.sum (B.sum C)).isIdempotentElem
        (isIdempotentElem_fromBlocks A.isIdempotentElem
          (isIdempotentElem_fromBlocks B.isIdempotentElem C.isIdempotentElem))
        ((IdemEquiv.refl A.isIdempotentElem A.equivariant).fromBlocks (hblock B C))
    let a := (Equiv.sumAssoc (Fin A.rank) (Fin B.rank) (Fin C.rank)).symm
    let L := fromBlocks (fromBlocks A.matrix 0 0 B.matrix) 0 0 C.matrix
    have hM : fromBlocks A.matrix 0 0 (fromBlocks B.matrix 0 0 C.matrix) = L.submatrix a a := by
      ext (i | i | i) (j | j | j) <;> simp [L, a]
    have hrep : ∀ g, blockRep A.rep (blockRep B.rep C.rep) g =
        (blockRep (blockRep A.rep B.rep) C.rep g).submatrix a a := by
      intro g
      ext (i | i | i) (j | j | j) <;> simp [a]
    have hT : Intertwines σ (blockRep (blockRep A.rep B.rep) C.rep)
        (blockRep (blockRep A.rep B.rep) C.rep) L :=
      (Intertwines.fromBlocks A.equivariant intertwines_zero intertwines_zero
        B.equivariant).fromBlocks intertwines_zero intertwines_zero C.equivariant
    have hI : IsIdempotentElem L :=
      isIdempotentElem_fromBlocks
        (isIdempotentElem_fromBlocks A.isIdempotentElem B.isIdempotentElem) C.isIdempotentElem
    have m : IdemEquiv σ (blockRep (blockRep A.rep B.rep) C.rep) L
        (blockRep A.rep (blockRep B.rep C.rep))
        (fromBlocks A.matrix 0 0 (fromBlocks B.matrix 0 0 C.matrix)) := by
      rw [hM, funext hrep]
      exact idemEquiv_submatrix a hI hT
    exact (l.trans ((A.sum B).sum C).isIdempotentElem
      (isIdempotentElem_fromBlocks A.isIdempotentElem
        (isIdempotentElem_fromBlocks B.isIdempotentElem C.isIdempotentElem)) m).trans
      ((A.sum B).sum C).isIdempotentElem (A.sum (B.sum C)).isIdempotentElem r.symm
  let M : AddCommMonoid (Quotient s) :=
    { add := add
      zero := Quotient.mk s O
      add_assoc := fun x y z => Quotient.inductionOn₃ x y z fun A B C =>
        Quotient.sound (sum_assoc A B C)
      zero_add := fun x => Quotient.inductionOn x fun A =>
        Quotient.sound (trans' (sum_comm O A) (sum_zero A))
      add_zero := fun x => Quotient.inductionOn x fun A => Quotient.sound (sum_zero A)
      add_comm := fun x y => Quotient.inductionOn₂ x y fun A B => Quotient.sound (sum_comm A B)
      nsmul := @nsmulRec _ ⟨Quotient.mk s O⟩ ⟨add⟩
      nsmul_zero := fun _ => rfl
      nsmul_succ := fun _ _ => rfl }
  let Φ : equivariantK0 σ →+ Algebra.GrothendieckAddGroup (Quotient s) :=
    equivariantK0.lift (fun A => Algebra.GrothendieckAddGroup.of (Quotient.mk s A))
      (fun A B hAB => congrArg _ (Quotient.sound hAB))
      (fun A B => map_add Algebra.GrothendieckAddGroup.of (Quotient.mk s A) (Quotient.mk s B))
  have h' := congrArg Φ h
  have h'' : Algebra.GrothendieckAddGroup.of (Quotient.mk s P) =
      Algebra.GrothendieckAddGroup.of (Quotient.mk s Q) :=
    ((equivariantK0.lift_of _ _ _ P).symm.trans h').trans (equivariantK0.lift_of _ _ _ Q)
  obtain ⟨⟨c, hmem⟩, hc⟩ := (AddLocalization.addMonoidOf _).eq_iff_exists.1 h''
  revert hc
  refine Quotient.inductionOn c fun S hc => ⟨S, ?_⟩
  replace hc : Quotient.mk s S + Quotient.mk s P = Quotient.mk s S + Quotient.mk s Q := hc
  rw [add_comm, add_comm (Quotient.mk s S)] at hc
  have hc' : (P.sum S).Equivalent (Q.sum S) := Quotient.exact hc
  exact ((hblock P S).symm.trans
    (isIdempotentElem_fromBlocks P.isIdempotentElem S.isIdempotentElem)
    (Q.sum S).isIdempotentElem hc').trans
    (isIdempotentElem_fromBlocks P.isIdempotentElem S.isIdempotentElem)
    (isIdempotentElem_fromBlocks Q.isIdempotentElem S.isIdempotentElem) (hblock Q S)

/-- Every class is a difference of classes of two idempotents. -/
theorem exists_eq_of_sub_of (x : equivariantK0 σ) :
    ∃ P Q : EquivariantIdempotent σ, x = equivariantK0.of P - equivariantK0.of Q := by
  have hzero : equivariantK0.of (EquivariantIdempotent.ofRep σ
      (1 : G →* Matrix (Fin 0) (Fin 0) ℂ) continuous_const) -
      equivariantK0.of (EquivariantIdempotent.ofRep σ
      (1 : G →* Matrix (Fin 0) (Fin 0) ℂ) continuous_const) = (0 : equivariantK0 σ) := sub_self _
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  induction y using FreeAbelianGroup.induction_on with
  | zero => exact ⟨_, _, hzero.symm⟩
  | of P =>
    refine ⟨P.sum (EquivariantIdempotent.ofRep σ (1 : G →* Matrix (Fin 0) (Fin 0) ℂ)
      continuous_const), EquivariantIdempotent.ofRep σ (1 : G →* Matrix (Fin 0) (Fin 0) ℂ)
      continuous_const, ?_⟩
    rw [equivariantK0.of_sum, add_sub_cancel_right]
    rfl
  | neg P h =>
    obtain ⟨A, B, hAB⟩ := h
    refine ⟨B, A, ?_⟩
    rw [← neg_sub, ← hAB]
    rfl
  | add a b ha hb =>
    obtain ⟨A, B, hAB⟩ := ha
    obtain ⟨C, D, hCD⟩ := hb
    refine ⟨A.sum C, B.sum D, ?_⟩
    rw [equivariantK0.of_sum, equivariantK0.of_sum, add_sub_add_comm, ← hAB, ← hCD]
    rfl

end Semiring

section Ring

variable {G : Type*} [Group G] [TopologicalSpace G] {R : Type*} [Ring R] [Algebra ℂ R]
  {σ : G →* (R →ₐ[ℂ] R)} {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ : G → Matrix ι ι ℂ}
  {e : Matrix ι ι R}

omit [TopologicalSpace G] in
/-- The complement of a fixed idempotent is fixed. -/
theorem Intertwines.one_sub (he : Intertwines σ ρ ρ e) : Intertwines σ ρ ρ (1 - e) := fun g => by
  rw [Matrix.map_sub _ (map_sub (σ g)), Matrix.map_one _ (map_zero _) (map_one _), mul_sub,
    sub_mul, mul_one, one_mul, he g]

omit [TopologicalSpace G] in
/-- An idempotent and its complement add up to the free module. -/
theorem idemEquiv_add_complement {ρ : G →* Matrix ι ι ℂ} (he : IsIdempotentElem e)
    (heq : Intertwines σ ρ ρ e) :
    IdemEquiv σ (blockRep ρ ρ) (fromBlocks e 0 0 (1 - e)) ρ 1 := by
  have h₁ : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he.eq, sub_self]
  have h₂ : (1 - e) * e = 0 := by rw [sub_mul, one_mul, he.eq, sub_self]
  refine ⟨fromCols e (1 - e), fromRows e (1 - e), ?_, ?_, fun g => ?_, fun g => ?_⟩
  · rw [fromRows_mul_fromCols, he.eq, he.one_sub.eq, h₁, h₂]
  · rw [fromCols_mul_fromRows, he.eq, he.one_sub.eq, add_sub_cancel]
  · have hmap : (fromCols e (1 - e)).map (σ g) =
        fromCols (e.map (σ g)) ((1 - e).map (σ g)) := by
      ext i (j | j) <;> simp
    rw [hmap, Matrix.mul_fromCols, blockRep_apply, fromBlocks_map, fromCols_mul_fromBlocks,
      heq g, heq.one_sub g]
    simp [Matrix.map_zero _ (map_zero _)]
  · have hmap : (fromRows e (1 - e)).map (σ g) =
        fromRows (e.map (σ g)) ((1 - e).map (σ g)) := by
      ext (i | i) j <;> simp
    rw [hmap, Matrix.fromRows_mul, blockRep_apply, fromBlocks_map, fromBlocks_mul_fromRows,
      heq g, heq.one_sub g]
    simp [Matrix.map_zero _ (map_zero _)]

/-- Every class is the class of an idempotent minus the class of a free module. -/
theorem exists_eq_idemClass_sub_free (x : equivariantK0 σ) :
    ∃ (n m : ℕ) (ρ : G →* Matrix (Fin n) (Fin n) ℂ) (hρ : Continuous ρ)
      (e : Matrix (Fin n) (Fin n) R) (he : IsIdempotentElem e) (heq : Intertwines σ ρ ρ e)
      (π : G →* Matrix (Fin m) (Fin m) ℂ) (hπ : Continuous π),
      x = idemClass σ ρ hρ e he heq -
        idemClass σ π hπ 1 IsIdempotentElem.one intertwines_one := by
  obtain ⟨P, Q, rfl⟩ := exists_eq_of_sub_of x
  let Q' : EquivariantIdempotent σ :=
    ⟨Q.rank, Q.rep, Q.continuous_rep, 1 - Q.matrix, Q.isIdempotentElem.one_sub,
      (Intertwines.one_sub Q.equivariant)⟩
  refine ⟨_, _, (P.sum Q').rep, (P.sum Q').continuous_rep, (P.sum Q').matrix,
    (P.sum Q').isIdempotentElem, (P.sum Q').equivariant, Q.rep, Q.continuous_rep, ?_⟩
  have h := idemClass_congr (continuous_blockRep Q.continuous_rep Q.continuous_rep)
    Q.continuous_rep (isIdempotentElem_fromBlocks Q.isIdempotentElem Q'.isIdempotentElem)
    IsIdempotentElem.one
    (Intertwines.fromBlocks Q.equivariant intertwines_zero intertwines_zero Q'.equivariant)
    intertwines_one (idemEquiv_add_complement Q.isIdempotentElem Q.equivariant)
  rw [idemClass_fromBlocks Q.continuous_rep Q.continuous_rep Q.isIdempotentElem
    Q'.isIdempotentElem Q.equivariant Q'.equivariant, idemClass_matrix Q] at h
  have h' : idemClass σ Q.rep Q.continuous_rep (1 - Q.matrix) Q'.isIdempotentElem
      Q'.equivariant = equivariantK0.of Q' := idemClass_matrix Q'
  rw [idemClass_matrix, equivariantK0.of_sum, ← h, h']
  abel

end Ring

end KTheory
