/-
Graphs of matrices over an algebra, acting on lattices in families.
-/
import Canon.Lemmas.LanglandsSatake.GraphComposition.Laws

/-!
# Graphs of matrices in families

Let `G` be a matrix over a `k`-algebra `R` with a right inverse, its rows split in `X` and `Y`.
The span of the rows of `[1 X; 0 Y]` is a family over `Spec R` of graphs from `k^ι` to `k^κ`, and
its action on subspaces takes the span of `L` to that of `L X` and `Y`: grafting in families.  It
is a monomorphism over `Spec R`, as `[X; Y]` has a right inverse.

## Main definitions

* `LanglandsSatake.baseOver`: `Spec R` over `k`.
* `LanglandsSatake.matrixGraph`: the graph matrix `[1 X; 0 Y]`.
* `LanglandsSatake.matrixGraphHom`: the family of graphs.
* `LanglandsSatake.matrixImageHom`: its action, with the parameter.

## Main results

* `LanglandsSatake.isPointOf_matrixImageHom`: the values.
* `LanglandsSatake.mono_matrixImageHom`: it is a monomorphism.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement Grassmannian
open scoped Matrix

namespace LanglandsSatake

variable (k : Type u) [CommRing k]

/-- The spectrum of an algebra over the base. -/
abbrev baseOver (R : Type u) [CommRing R] [Algebra k R] : Over (Spec (CommRingCat.of k)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k R)))

variable {k} {ι κ : Type u} [Fintype ι] [Fintype κ] {r : Type} [Fintype r] [DecidableEq r]

/-- Extending the kernel of a matrix with a right inverse gives the kernel of the extended
matrix. -/
theorem extendSubmodule_ker_of_mul_eq_one {A : Type u} [CommRing A] (B : Type u) [CommRing B]
    [Algebra A B] {n : Type*} [Fintype n] [DecidableEq n] {P : Matrix n ι A} {T : Matrix ι n A}
    (h : P * T = 1) : extendSubmodule B (LinearMap.ker P.mulVecLin) =
      LinearMap.ker (P.map (algebraMap A B)).mulVecLin := by
  let e := (Fintype.equivFin n).symm
  have hker : ∀ {C : Type u} [CommRing C] (Q : Matrix n ι C),
      LinearMap.ker (Q.submatrix e id).mulVecLin = LinearMap.ker Q.mulVecLin := fun Q => by
    ext v
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    refine ⟨fun hv => funext fun x => ?_, fun hv => funext fun x => congrFun hv (e x)⟩
    obtain ⟨x, rfl⟩ := e.surjective x
    exact congrFun hv x
  have he : P.submatrix e id * T.submatrix id e = 1 := by
    rw [← Matrix.submatrix_mul _ _ e id e Function.bijective_id, h, Matrix.submatrix_one_equiv]
  rw [← hker P, extendSubmodule_ker he, ← Matrix.submatrix_map, hker]

variable [DecidableEq ι] {A : Type u} [CommRing A]

/-- The image of a subspace, in equations, under the span of the rows of `[1 X; 0 Y]`, the blocks
being the rows of `G`. -/
def matrixImage (G : Matrix (ι ⊕ r) κ A) (V : Submodule A (ι → A)) : Submodule A (κ → A) :=
  V.comap G.toRows₁.mulVecLin ⊓ LinearMap.ker G.toRows₂.mulVecLin

omit [Fintype ι] [Fintype r] [DecidableEq r] [DecidableEq ι] in
/-- Membership in an image. -/
theorem mem_matrixImage {G : Matrix (ι ⊕ r) κ A} {V : Submodule A (ι → A)} {η : κ → A} :
    η ∈ matrixImage G V ↔ G.toRows₁ *ᵥ η ∈ V ∧ G.toRows₂ *ᵥ η = 0 :=
  Iff.rfl

/-- With a right inverse the image determines the subspace. -/
theorem matrixImage_injective {G : Matrix (ι ⊕ r) κ A} {D : Matrix κ (ι ⊕ r) A} (h : G * D = 1) :
    Function.Injective (matrixImage G) := by
  have key : ∀ V V', matrixImage G V = matrixImage G V' → V ≤ V' := by
    intro V V' e ζ hζ
    have hD : G *ᵥ (D *ᵥ Sum.elim ζ 0) = Sum.elim ζ 0 := by
      rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]
    rw [← Matrix.fromRows_toRows G, Matrix.fromRows_mulVec, Sum.elim_eq_iff] at hD
    have hmem : D *ᵥ Sum.elim ζ 0 ∈ matrixImage G V :=
      mem_matrixImage.2 ⟨by rw [hD.1]; exact hζ, hD.2⟩
    rw [e, mem_matrixImage, hD.1] at hmem
    exact hmem.1
  exact fun V V' e => le_antisymm (key V V' e) (key V' V e.symm)

/-- The graph matrix `[1 X; 0 Y]`. -/
def matrixGraph (G : Matrix (ι ⊕ r) κ A) (D : Matrix κ (ι ⊕ r) A) (h : G * D = 1) :
    GraphMatrix A ι κ (ι ⊕ r) r where
  source := Matrix.fromRows 1 0
  target := G
  leftInv := Matrix.fromCols 1 0
  rest := Matrix.fromCols 0 1
  complement := Matrix.fromRows 0 1
  rightInv := D
  leftInv_mul_source := by simp [Matrix.fromCols_mul_fromRows]
  rest_mul_source := by simp [Matrix.fromCols_mul_fromRows]
  leftInv_mul_complement := by simp [Matrix.fromCols_mul_fromRows]
  rest_mul_complement := by simp [Matrix.fromCols_mul_fromRows]
  add_eq_one := by
    rw [Matrix.fromRows_mul_fromCols, Matrix.fromRows_mul_fromCols, Matrix.fromBlocks_add]
    simp
  target_mul_rightInv := h

/-- The image under `[1 X; 0 Y]` of any subspace. -/
theorem relationImage_matrixGraph (G : Matrix (ι ⊕ r) κ A) (D : Matrix κ (ι ⊕ r) A)
    (h : G * D = 1) (V : Submodule A (ι → A)) :
    relationImage (LinearMap.ker (matrixGraph G D h).matrix.mulVecLin) V = matrixImage G V := by
  ext η
  rw [mem_relationImage, mem_matrixImage]
  have key : ∀ ζ, Sum.elim ζ η ∈ LinearMap.ker (matrixGraph G D h).matrix.mulVecLin ↔
      ζ = -(G.toRows₁ *ᵥ η) ∧ G.toRows₂ *ᵥ η = 0 := fun ζ => by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, GraphMatrix.matrix]
    show Matrix.fromCols (Matrix.fromRows 1 0) G *ᵥ _ = 0 ↔ _
    conv_lhs => rw [← Matrix.fromRows_toRows G, Matrix.fromCols_mulVec, Matrix.fromRows_mulVec,
      Matrix.fromRows_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.one_mulVec,
      Matrix.zero_mulVec]
    simp only [funext_iff, Sum.forall, Pi.add_apply, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
      zero_add, eq_neg_iff_add_eq_zero]
  simp only [key]
  constructor
  · rintro ⟨ζ, hζ, rfl, h2⟩
    exact ⟨by simpa using neg_mem hζ, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨_, neg_mem h1, rfl, h2⟩

variable {R : Type u} [CommRing R] [Algebra k R] (G : Matrix (ι ⊕ r) κ R)
  (hG : ∃ D : Matrix κ (ι ⊕ r) R, G * D = 1)

/-- The family of the graphs `[1 X; 0 Y]` over `Spec R`. -/
def matrixGraphHom : baseOver k R ⟶ graphFactor k ι κ :=
  have hz := exists_isPointOf_ker (k := k) (matrixGraph G hG.choose hG.choose_spec).matrix_mul_eq_one
  liftGraphFactor (Over.homMk hz.choose hz.choose_spec.comp_hom) fun x =>
    hz.choose_spec.mem_graphOpens _ x

/-- The value of the family. -/
theorem isPointOf_matrixGraphHom :
    IsPointOf (matrixGraphHom G hG ≫ graphFactorι k ι κ).left
      (LinearMap.ker (matrixGraph G hG.choose hG.choose_spec).matrix.mulVecLin) := by
  have hz := exists_isPointOf_ker (k := k) (matrixGraph G hG.choose hG.choose_spec).matrix_mul_eq_one
  unfold matrixGraphHom
  erw [liftGraphFactor_comp]
  exact hz.choose_spec

/-- The action of the family on subspaces, with the parameter kept. -/
def matrixImageHom : latticeFactor k ι ⨯ baseOver k R ⟶ latticeFactor k κ ⨯ baseOver k R :=
  prod.lift (prod.lift (prod.snd ≫ matrixGraphHom G hG) prod.fst ≫ imageHom k ι κ) prod.snd

/-- The parameter is kept. -/
theorem matrixImageHom_snd : matrixImageHom (k := k) G hG ≫ prod.snd = prod.snd :=
  prod.lift_snd _ _

variable [Algebra k A] [Algebra R A] [IsScalarTower k R A]

/-- The graph at a point of the parameter. -/
theorem isPointOf_matrixGraphHom_map :
    IsPointOf (Spec.map (CommRingCat.ofHom (algebraMap R A)) ≫
        (matrixGraphHom (k := k) G hG ≫ graphFactorι k ι κ).left)
      (LinearMap.ker (matrixGraph (G.map (algebraMap R A)) (hG.choose.map (algebraMap R A))
        (by rw [← Matrix.map_mul, hG.choose_spec,
          Matrix.map_one _ (map_zero _) (map_one _)])).matrix.mulVecLin) := by
  have h := (isPointOf_matrixGraphHom (k := k) G hG).map A
  rw [extendSubmodule_ker_of_mul_eq_one A
    (matrixGraph G hG.choose hG.choose_spec).matrix_mul_eq_one] at h
  convert h using 4
  rw [GraphMatrix.matrix, GraphMatrix.matrix]
  ext x (y | y)
  · rcases x with x | x
    · simp [matrixGraph, Matrix.one_apply, apply_ite (algebraMap R A)]
    · simp [matrixGraph]
  · simp [matrixGraph]

/-- The value of the action on points. -/
theorem isPointOf_matrixImageHom
    {x : Spec (CommRingCat.of A) ⟶ (latticeFactor k ι ⨯ baseOver k R).left}
    (hx : x ≫ (prod.snd : _ ⟶ baseOver k R).left = Spec.map (CommRingCat.ofHom (algebraMap R A)))
    {V : Submodule A (ι → A)}
    (hV : IsPointOf (x ≫ (prod.fst : _ ⟶ latticeFactor k ι).left) V) :
    IsPointOf (x ≫ (matrixImageHom G hG ≫ prod.fst).left)
      (matrixImage (G.map (algebraMap R A)) V) := by
  rw [matrixImageHom, prod.lift_fst,
    ← relationImage_matrixGraph _ (hG.choose.map (algebraMap R A))
      (by rw [← Matrix.map_mul, hG.choose_spec, Matrix.map_one _ (map_zero _) (map_one _)]) V]
  refine isPointOf_lift_imageHom ?_ hV
  rw [Category.assoc, ← point_comp prod.snd, hx]
  exact isPointOf_matrixGraphHom_map G hG

omit [Algebra k A] [Algebra R A] [IsScalarTower k R A] in
/-- The action is a monomorphism over the parameter. -/
theorem mono_matrixImageHom : Mono (matrixImageHom (k := k) G hG) := by
  constructor
  intro T g g' e
  have es : g ≫ prod.snd = g' ≫ prod.snd := by
    have := congrArg (· ≫ prod.snd) e
    simpa only [Category.assoc, matrixImageHom_snd] using this
  refine Limits.prod.hom_ext ?_ es
  refine over_hom_ext_of_points (fun A x => ∃ (_ : Algebra k A) (V V' : Submodule A (ι → A)),
      IsPointOf (x ≫ (g ≫ prod.fst).left) V ∧ IsPointOf (x ≫ (g' ≫ prod.fst).left) V')
    (fun y => exists_nhd_isPointOf _ _ y) ?_
  rintro A x ⟨i, V, V', hV, hV'⟩
  -- the parameter of the point
  let p : Spec A ⟶ (baseOver k R).left := x ≫ (g ≫ prod.snd).left
  let _ : Algebra R A := (Spec.preimage p).hom.toAlgebra
  have hp : p = Spec.map (CommRingCat.ofHom (algebraMap R A)) := (Spec.map_preimage p).symm
  have : IsScalarTower k R A := IsScalarTower.of_algebraMap_eq' <|
    congrArg CommRingCat.Hom.hom (Spec.map_injective (a₁ := CommRingCat.ofHom (algebraMap k A))
      (a₂ := CommRingCat.ofHom (algebraMap k R) ≫ CommRingCat.ofHom (algebraMap R A)) (by
        rw [Spec.map_comp, ← hp]
        exact hV.comp_hom.symm.trans ((comp_left_comp_hom _ x).trans
          (comp_left_comp_hom (g ≫ prod.snd) x).symm)))
  have hval : ∀ (f : T ⟶ latticeFactor k ι ⨯ baseOver k R) (W : Submodule A (ι → A)),
      x ≫ (f ≫ prod.snd).left = p → IsPointOf (x ≫ (f ≫ prod.fst).left) W →
      IsPointOf (x ≫ (f ≫ matrixImageHom G hG ≫ prod.fst).left)
        (matrixImage (G.map (algebraMap R A)) W) := fun f W hf hW => by
    rw [← point_comp f]
    refine isPointOf_matrixImageHom G hG ?_ ?_
    · rw [point_comp, hf, hp]
    · rwa [point_comp]
  have h1 := hval g V rfl hV
  rw [← Category.assoc g, e, Category.assoc g'] at h1
  have hVV := matrixImage_injective
    (D := hG.choose.map (algebraMap R A))
    (by rw [← Matrix.map_mul, hG.choose_spec, Matrix.map_one _ (map_zero _) (map_one _)])
    (h1.submodule_unique (hval g' V' (by rw [← es]) hV'))
  subst hVV
  exact hV.unique hV'

end LanglandsSatake

end
