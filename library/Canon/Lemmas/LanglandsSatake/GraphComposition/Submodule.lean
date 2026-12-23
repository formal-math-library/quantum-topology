/-
Images and composites of linear relations, in equations.
-/
import Canon.Lemmas.AlgebraicGeometry.Grassmannian.Point
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Linear relations in equations

A subspace of `A^ι` is recorded by the submodule of the linear forms vanishing on it, as the
functor of points of the Grassmannian does.  If `N` records a relation between `A^ι` and `A^κ`
and `V` a subspace of `A^ι`, then `relationImage N V` records the image of the subspace, and
`relationComp N' N` records the composite of two relations.  For relations whose matrices have a
left invertible first and a right invertible second block these are kernels of explicit right
invertible matrices, over every algebra.

## Main results

* `LanglandsSatake.GraphMatrix.relationImage_ker`: the matrix of an image.
* `LanglandsSatake.GraphMatrix.relationComp_ker`: the matrix of a composite.
* `LanglandsSatake.relationComp_assoc`, `LanglandsSatake.relationImage_comp`.
-/

open Grassmannian
open scoped Matrix

universe u v w

namespace LanglandsSatake

variable {A : Type u} [CommRing A] {ι κ ν ξ : Type u}

/-- In equations, the image of a subspace `V ⊆ A^ι` under a relation `N` between `A^ι` and
`A^κ`: the `η` with `(ξ, η) ∈ N` for some `ξ ∈ V`. -/
def relationImage (N : Submodule A (ι ⊕ κ → A)) (V : Submodule A (ι → A)) :
    Submodule A (κ → A) :=
  (N ⊓ V.comap (LinearMap.funLeft A A Sum.inl)).map (LinearMap.funLeft A A Sum.inr)

/-- Membership in the image of a subspace under a relation. -/
theorem mem_relationImage {N : Submodule A (ι ⊕ κ → A)} {V : Submodule A (ι → A)} {η : κ → A} :
    η ∈ relationImage N V ↔ ∃ ζ ∈ V, Sum.elim ζ η ∈ N := by
  constructor
  · rintro ⟨v, ⟨hN, hV⟩, rfl⟩
    refine ⟨LinearMap.funLeft A A Sum.inl v, hV, ?_⟩
    have e : Sum.elim (LinearMap.funLeft A A Sum.inl v) (LinearMap.funLeft A A Sum.inr v) = v :=
      funext fun x => by cases x <;> rfl
    rw [e]
    exact hN
  · rintro ⟨ζ, hζ, h⟩
    exact ⟨Sum.elim ζ η, ⟨h, hζ⟩, funext fun _ => rfl⟩

/-- In equations, the composite of a relation `N` between `A^ι` and `A^κ` with a relation `N'`
between `A^κ` and `A^ν`: the `(α, γ)` with `(α, β) ∈ N` and `(-β, γ) ∈ N'` for some `β`. -/
def relationComp (N' : Submodule A (κ ⊕ ν → A)) (N : Submodule A (ι ⊕ κ → A)) :
    Submodule A (ι ⊕ ν → A) where
  carrier := {x | ∃ β, Sum.elim (x ∘ Sum.inl) β ∈ N ∧ Sum.elim (-β) (x ∘ Sum.inr) ∈ N'}
  zero_mem' := ⟨0, by simp, by simp⟩
  add_mem' := by
    rintro x y ⟨b, hb, hb'⟩ ⟨c, hc, hc'⟩
    refine ⟨b + c, ?_, ?_⟩
    · convert N.add_mem hb hc using 1
      ext (i | i) <;> rfl
    · convert N'.add_mem hb' hc' using 1
      ext (i | i)
      · simp [add_comm]
      · rfl
  smul_mem' := by
    rintro r x ⟨b, hb, hb'⟩
    refine ⟨r • b, ?_, ?_⟩
    · convert N.smul_mem r hb using 1
      ext (i | i) <;> rfl
    · convert N'.smul_mem r hb' using 1
      ext (i | i)
      · simp
      · rfl

/-- Membership in a composite of relations. -/
theorem mem_relationComp {N' : Submodule A (κ ⊕ ν → A)} {N : Submodule A (ι ⊕ κ → A)}
    {α : ι → A} {γ : ν → A} :
    Sum.elim α γ ∈ relationComp N' N ↔
      ∃ β, Sum.elim α β ∈ N ∧ Sum.elim (-β) γ ∈ N' :=
  Iff.rfl

/-- Composition of relations is associative. -/
theorem relationComp_assoc (N'' : Submodule A (ν ⊕ ξ → A)) (N' : Submodule A (κ ⊕ ν → A))
    (N : Submodule A (ι ⊕ κ → A)) :
    relationComp (relationComp N'' N') N = relationComp N'' (relationComp N' N) := by
  ext x
  rw [← Sum.elim_comp_inl_inr x]
  simp only [mem_relationComp]
  constructor
  · rintro ⟨β, hβ, γ, h, h'⟩
    exact ⟨γ, ⟨β, hβ, h⟩, h'⟩
  · rintro ⟨γ, ⟨β, hβ, h⟩, h'⟩
    exact ⟨β, hβ, γ, h, h'⟩

/-- The image under a composite is the image of the image. -/
theorem relationImage_comp (N' : Submodule A (κ ⊕ ν → A)) (N : Submodule A (ι ⊕ κ → A))
    (V : Submodule A (ι → A)) :
    relationImage (relationComp N' N) V = relationImage N' (relationImage N V) := by
  ext δ
  simp only [mem_relationImage, mem_relationComp]
  constructor
  · rintro ⟨α, hα, β, hβ, h⟩
    refine ⟨-β, ⟨-α, V.neg_mem hα, ?_⟩, h⟩
    convert N.neg_mem hβ using 1
    ext (i | i) <;> rfl
  · rintro ⟨β, ⟨α, hα, hβ⟩, h⟩
    refine ⟨-α, V.neg_mem hα, -β, ?_, by rwa [neg_neg]⟩
    convert N.neg_mem hβ using 1
    ext (i | i) <;> rfl

/-- A matrix on `ι ⊕ κ` with a left inverse of its `ι`-block, completed to an inverse of the
`ι`-block completed to a square matrix, and a right inverse of its `κ`-block. -/
structure GraphMatrix (A : Type u) [CommRing A] (ι κ : Type u) [Fintype ι] [Fintype κ]
    [DecidableEq ι] (n : Type v) [Fintype n] [DecidableEq n] (r : Type w) [Fintype r]
    [DecidableEq r] where
  /-- The block of the columns `ι`. -/
  source : Matrix n ι A
  /-- The block of the columns `κ`. -/
  target : Matrix n κ A
  /-- A left inverse of the first block. -/
  leftInv : Matrix ι n A
  /-- The rows completing the left inverse. -/
  rest : Matrix r n A
  /-- The columns completing the first block. -/
  complement : Matrix n r A
  /-- A right inverse of the second block. -/
  rightInv : Matrix κ n A
  leftInv_mul_source : leftInv * source = 1
  rest_mul_source : rest * source = 0
  leftInv_mul_complement : leftInv * complement = 0
  rest_mul_complement : rest * complement = 1
  add_eq_one : source * leftInv + complement * rest = 1
  target_mul_rightInv : target * rightInv = 1

variable [Fintype ι] [Fintype κ] [Fintype ν] [DecidableEq ι] {n : Type v} [Fintype n]
  [DecidableEq n] {r : Type w} [Fintype r] [DecidableEq r]

namespace GraphMatrix

/-- The matrix on `ι ⊕ κ`. -/
def matrix (G : GraphMatrix A ι κ n r) : Matrix n (ι ⊕ κ) A :=
  Matrix.fromCols G.source G.target

/-- The base change of a graph matrix. -/
def map (G : GraphMatrix A ι κ n r) {B : Type u} [CommRing B] (φ : A →+* B) :
    GraphMatrix B ι κ n r where
  source := G.source.map φ
  target := G.target.map φ
  leftInv := G.leftInv.map φ
  rest := G.rest.map φ
  complement := G.complement.map φ
  rightInv := G.rightInv.map φ
  leftInv_mul_source := by
    rw [← Matrix.map_mul, G.leftInv_mul_source, Matrix.map_one _ (map_zero φ) (map_one φ)]
  rest_mul_source := by rw [← Matrix.map_mul, G.rest_mul_source, Matrix.map_zero _ (map_zero φ)]
  leftInv_mul_complement := by
    rw [← Matrix.map_mul, G.leftInv_mul_complement, Matrix.map_zero _ (map_zero φ)]
  rest_mul_complement := by
    rw [← Matrix.map_mul, G.rest_mul_complement, Matrix.map_one _ (map_zero φ) (map_one φ)]
  add_eq_one := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add _ (map_add φ), G.add_eq_one,
      Matrix.map_one _ (map_zero φ) (map_one φ)]
  target_mul_rightInv := by
    rw [← Matrix.map_mul, G.target_mul_rightInv, Matrix.map_one _ (map_zero φ) (map_one φ)]

/-- The matrix of a graph commutes with base change. -/
theorem map_matrix (G : GraphMatrix A ι κ n r) {B : Type u} [CommRing B] (φ : A →+* B) :
    (G.map φ).matrix = G.matrix.map φ := by
  ext a (c | c) <;> rfl

/-- The matrix of a graph has a right inverse. -/
theorem matrix_mul_eq_one (G : GraphMatrix A ι κ n r) :
    G.matrix * Matrix.fromRows (0 : Matrix ι n A) G.rightInv = 1 := by
  rw [matrix, Matrix.fromCols_mul_fromRows, Matrix.mul_zero, zero_add, G.target_mul_rightInv]

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The matrix of the image of the kernel of `L`: the rows `L R M₂` and `Q M₂`. -/
def image (G : GraphMatrix A ι κ n r) (L : Matrix m ι A) : Matrix (m ⊕ r) κ A :=
  Matrix.fromRows (L * (G.leftInv * G.target)) (G.rest * G.target)

omit [Fintype m] [DecidableEq m] in
/-- The image of the kernel of `L` is the kernel of the image matrix. -/
theorem relationImage_ker (G : GraphMatrix A ι κ n r) (L : Matrix m ι A) :
    relationImage (LinearMap.ker G.matrix.mulVecLin) (LinearMap.ker L.mulVecLin) =
      LinearMap.ker (G.image L).mulVecLin := by
  ext η
  rw [mem_relationImage, LinearMap.mem_ker, Matrix.mulVecLin_apply, image,
    Matrix.fromRows_mulVec, ← Sum.elim_zero_zero, Sum.elim_eq_iff]
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, matrix, ← Matrix.mulVec_mulVec,
    Matrix.fromCols_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
  constructor
  · rintro ⟨ζ, hζ, h⟩
    have h1 : G.source *ᵥ ζ = -(G.target *ᵥ η) := eq_neg_of_add_eq_zero_left h
    have hζ' : ζ = -(G.leftInv *ᵥ (G.target *ᵥ η)) := by
      have := congrArg (G.leftInv *ᵥ ·) h1
      simpa [Matrix.mulVec_mulVec, G.leftInv_mul_source, Matrix.mulVec_neg] using this
    refine ⟨by simpa [hζ', Matrix.mulVec_neg] using hζ, ?_⟩
    have := congrArg (G.rest *ᵥ ·) h1
    simpa [Matrix.mulVec_mulVec, G.rest_mul_source, Matrix.mulVec_neg] using this.symm
  · rintro ⟨h1, h2⟩
    refine ⟨-(G.leftInv *ᵥ (G.target *ᵥ η)), by rw [Matrix.mulVec_neg, h1, neg_zero], ?_⟩
    have := congrArg (· *ᵥ (G.target *ᵥ η)) G.add_eq_one
    simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, h2, Matrix.mulVec_zero, add_zero,
      Matrix.one_mulVec] at this
    rw [Matrix.mulVec_neg, this, neg_add_cancel]

omit [Fintype m] in
/-- The image matrix has a right inverse when `L` has one. -/
theorem exists_image_mul_eq_one (G : GraphMatrix A ι κ n r) {L : Matrix m ι A}
    {L' : Matrix ι m A} (hL : L * L' = 1) : ∃ T : Matrix κ (m ⊕ r) A, G.image L * T = 1 := by
  refine ⟨G.rightInv * Matrix.fromCols (G.source * L') G.complement, ?_⟩
  rw [image, ← Matrix.mul_assoc L, ← Matrix.fromRows_mul, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ G.target, G.target_mul_rightInv, Matrix.mul_one,
    Matrix.fromRows_mul_fromCols, ← Matrix.mul_assoc, Matrix.mul_assoc L G.leftInv G.source,
    G.leftInv_mul_source, Matrix.mul_one, hL, Matrix.mul_assoc L G.leftInv G.complement,
    G.leftInv_mul_complement, Matrix.mul_zero, ← Matrix.mul_assoc, G.rest_mul_source,
    Matrix.zero_mul, G.rest_mul_complement, Matrix.fromBlocks_one]

omit [Fintype m] [DecidableEq m] in
/-- The image matrix commutes with base change. -/
theorem map_image (G : GraphMatrix A ι κ n r) (L : Matrix m ι A)
    {B : Type u} [CommRing B] (φ : A →+* B) :
    (G.map φ).image (L.map φ) = (G.image L).map φ := by
  show Matrix.fromRows (L.map φ * (G.leftInv.map φ * G.target.map φ))
    (G.rest.map φ * G.target.map φ) = _
  rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul]
  ext (a | a) c <;> rfl

variable [DecidableEq κ] {n' : Type*} [Fintype n'] [DecidableEq n'] {r' : Type*} [Fintype r']
  [DecidableEq r']

/-- The graph matrix of a composite: the rows `(M₁, M₂ R' M₂')` and `(0, Q' M₂')`. -/
def comp (G' : GraphMatrix A κ ν n' r') (G : GraphMatrix A ι κ n r) :
    GraphMatrix A ι ν (n ⊕ r') (r ⊕ r') where
  source := Matrix.fromRows G.source 0
  target := Matrix.fromRows (G.target * G'.leftInv) G'.rest * G'.target
  leftInv := Matrix.fromCols G.leftInv 0
  rest := Matrix.fromBlocks G.rest 0 0 1
  complement := Matrix.fromBlocks G.complement 0 0 1
  rightInv := G'.rightInv * Matrix.fromCols (G'.source * G.rightInv) G'.complement
  leftInv_mul_source := by
    rw [Matrix.fromCols_mul_fromRows, G.leftInv_mul_source, Matrix.zero_mul, add_zero]
  rest_mul_source := by
    rw [Matrix.fromBlocks_mul_fromRows, G.rest_mul_source]
    simp
  leftInv_mul_complement := by
    rw [Matrix.fromCols_mul_fromBlocks, G.leftInv_mul_complement]
    simp
  rest_mul_complement := by
    rw [Matrix.fromBlocks_multiply, G.rest_mul_complement]
    simp [Matrix.fromBlocks_one]
  add_eq_one := by
    rw [Matrix.fromRows_mul_fromCols, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]
    simp [G.add_eq_one, Matrix.fromBlocks_one]
  target_mul_rightInv := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc _ G'.target, G'.target_mul_rightInv, Matrix.mul_one,
      Matrix.fromRows_mul_fromCols, ← Matrix.mul_assoc (G.target * G'.leftInv),
      Matrix.mul_assoc G.target G'.leftInv G'.source, G'.leftInv_mul_source, Matrix.mul_one,
      G.target_mul_rightInv, Matrix.mul_assoc G.target G'.leftInv G'.complement,
      G'.leftInv_mul_complement, Matrix.mul_zero, ← Matrix.mul_assoc, G'.rest_mul_source,
      Matrix.zero_mul, G'.rest_mul_complement, Matrix.fromBlocks_one]

/-- The composite of the kernels is the kernel of the composite matrix. -/
theorem relationComp_ker (G' : GraphMatrix A κ ν n' r') (G : GraphMatrix A ι κ n r) :
    relationComp (LinearMap.ker G'.matrix.mulVecLin) (LinearMap.ker G.matrix.mulVecLin) =
      LinearMap.ker (G'.comp G).matrix.mulVecLin := by
  ext x
  rw [← Sum.elim_comp_inl_inr x, mem_relationComp]
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, matrix, comp, Matrix.fromCols_mulVec,
    Sum.elim_comp_inl, Sum.elim_comp_inr, ← Matrix.mulVec_mulVec, Matrix.fromRows_mulVec,
    Matrix.zero_mulVec, ← Sum.elim_add_add, zero_add]
  rw [← Sum.elim_zero_zero, Sum.elim_eq_iff]
  constructor
  · rintro ⟨β, h, h'⟩
    rw [Matrix.mulVec_neg, neg_add_eq_zero] at h'
    have hβ : β = G'.leftInv *ᵥ (G'.target *ᵥ (x ∘ Sum.inr)) := by
      have := congrArg (G'.leftInv *ᵥ ·) h'
      simpa [Matrix.mulVec_mulVec, G'.leftInv_mul_source] using this
    refine ⟨hβ ▸ h, ?_⟩
    have := congrArg (G'.rest *ᵥ ·) h'
    simpa [Matrix.mulVec_mulVec, G'.rest_mul_source] using this.symm
  · rintro ⟨h, h'⟩
    refine ⟨G'.leftInv *ᵥ (G'.target *ᵥ (x ∘ Sum.inr)), h, ?_⟩
    have := congrArg (· *ᵥ (G'.target *ᵥ (x ∘ Sum.inr))) G'.add_eq_one
    simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, h', Matrix.mulVec_zero, add_zero,
      Matrix.one_mulVec] at this
    rw [Matrix.mulVec_neg, this, neg_add_cancel]

/-- The composite matrix commutes with base change. -/
theorem map_comp_matrix (G' : GraphMatrix A κ ν n' r') (G : GraphMatrix A ι κ n r)
    {B : Type u} [CommRing B] (φ : A →+* B) :
    ((G'.map φ).comp (G.map φ)).matrix = (G'.comp G).matrix.map φ := by
  show Matrix.fromCols (Matrix.fromRows (G.source.map φ) 0)
      (Matrix.fromRows (G.target.map φ * G'.leftInv.map φ) (G'.rest.map φ) * G'.target.map φ) =
    (Matrix.fromCols (Matrix.fromRows G.source 0)
      (Matrix.fromRows (G.target * G'.leftInv) G'.rest * G'.target)).map φ
  rw [Matrix.fromRows_mul, Matrix.fromRows_mul]
  ext (a | a) (c | c) <;> simp [Matrix.mul_apply, map_sum]

omit [DecidableEq κ] in
/-- A matrix with a unit minor inside `κ` and a unit minor containing all of `ι` is that of a
graph matrix. -/
theorem exists_of_minors {d : ℕ} (M : Matrix (Fin d) (ι ⊕ κ) A) {J₂ : Fin d → κ}
    (h₂ : IsUnit (M.submatrix id fun a => Sum.inr (J₂ a)).det) {J₁ : Fin d → ι ⊕ κ}
    (hJ₁ : ∀ i, ∃ a, J₁ a = Sum.inl i) (h₁ : IsUnit (M.submatrix id J₁).det) :
    ∃ G : GraphMatrix A ι κ (Fin d) (Fin (d - Fintype.card ι)), G.matrix = M := by
  classical
  choose a ha using hJ₁
  have ha' : Function.Injective a := fun i j h => Sum.inl_injective ((ha i).symm.trans (h ▸ ha j))
  have hcard : Fintype.card {x : Fin d // x ∉ Set.range a} = d - Fintype.card ι := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    congr 1
    exact Set.card_range_of_injective ha'
  let c : Fin (d - Fintype.card ι) ≃ {x : Fin d // x ∉ Set.range a} :=
    (finCongr hcard.symm).trans (Fintype.equivFin _).symm
  let σ : ι ⊕ Fin (d - Fintype.card ι) ≃ Fin d :=
    (Equiv.sumCongr (Equiv.ofInjective a ha') c).trans (Equiv.sumCompl fun x => x ∈ Set.range a)
  let D := M.submatrix id J₁
  let D' := D.submatrix id σ
  let E := D⁻¹.submatrix σ id
  have hED : E * D' = 1 := by
    rw [← Matrix.submatrix_mul _ _ σ id σ Function.bijective_id, Matrix.nonsing_inv_mul _ h₁,
      Matrix.submatrix_one_equiv]
  have hDE : D' * E = 1 := by
    rw [← Matrix.submatrix_mul _ _ id σ id σ.bijective, Matrix.mul_nonsing_inv _ h₁,
      Matrix.submatrix_one _ Function.injective_id]
  have hsource : D'.toCols₁ = M.toCols₁ := by
    ext x i
    show M x (J₁ (σ (Sum.inl i))) = M x (Sum.inl i)
    rw [← ha i]
    congr 2
  rw [← Matrix.fromRows_toRows E, ← Matrix.fromCols_toCols D'] at hED hDE
  rw [Matrix.fromRows_mul_fromCols, ← Matrix.fromBlocks_one] at hED
  rw [Matrix.fromCols_mul_fromRows] at hDE
  obtain ⟨e11, e12, e21, e22⟩ := Matrix.fromBlocks_inj.1 hED
  have hT : ∃ T : Matrix κ (Fin d) A, M.toCols₂ * T = 1 :=
    exists_rightInverse (J := J₂) h₂
  exact ⟨{ source := M.toCols₁
           target := M.toCols₂
           leftInv := E.toRows₁
           rest := E.toRows₂
           complement := D'.toCols₂
           rightInv := hT.choose
           leftInv_mul_source := hsource ▸ e11
           rest_mul_source := hsource ▸ e21
           leftInv_mul_complement := e12
           rest_mul_complement := e22
           add_eq_one := hsource ▸ hDE
           target_mul_rightInv := hT.choose_spec }, Matrix.fromCols_toCols M⟩

end GraphMatrix

end LanglandsSatake
