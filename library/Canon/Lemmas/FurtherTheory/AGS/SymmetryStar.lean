import Canon.Lemmas.FurtherTheory.AGS.GraphStar
import Canon.Lemmas.FurtherTheory.AGS.NaturalMonodromy
import Canon.Lemmas.FurtherTheory.AGS.SymmetryMatrix

/-!
# The `*` of the semidirect product of the graph algebra and the symmetry

Alekseev and Schomerus define the `*` of the graph algebra `L` of a ribbon Hopf `*`-algebra `H` in
the semidirect product `S` of the two: it extends the `*` of `H`, and the adjoint of the matrix
`M^V ∈ End(V) ⊗ S` of a loop is `κ⁻¹ R^V (M^V)⁻¹ (R^V)⁻¹ κ`.  On the invariant elements this is the
`*` of `AGS.IsGraphStar`, for which the matrices of the loops are unitary in the category of
`*`-representations of `H`.

## Main definitions

* `FurtherTheory.AGS.IsStarFibre`: the objects of a category are `*`-representations of `H`.
* `FurtherTheory.AGS.IsSemidirect`: the algebra `S` contains `H` and `L` with their cross relations.
* `FurtherTheory.AGS.IsSourceStar`: moreover its `*` is the one of Alekseev and Schomerus.

## Main results

* `FurtherTheory.AGS.isAdjointMatrix_of_isGraphStar`: the `*` of the matrices with entries in the
  graph algebra is the adjoint of the source, up to a twist by the R-matrix.
* `FurtherTheory.AGS.star_value_eq`: on the invariant elements the two agree.
-/

universe w v u

open TensorProduct Hopf CategoryTheory MonoidalCategory BraidedCategory TensorCat MonObj
open _root_.AGS
open Functor.LaxMonoidal (ε)

namespace FurtherTheory.AGS

variable {H : Type w} [Ring H] [HopfAlgebra ℂ H] {S : Type*} [Ring S] [Algebra ℂ S] {C : Type u}
  [Category.{v} C] [MonoidalCategory C]

section Fibre

variable (ω : C ⥤ FDRep ℂ H) [ω.Monoidal] {A : C}

/-- The invariant vector that a map out of the unit object picks. -/
noncomputable def value (x : 𝟙_ C ⟶ A) : (ω.obj A).V :=
  (ε ω ≫ ω.map x).1 (1 : ℂ)

/-- The product of an algebra in the category, on the space under it. -/
noncomputable def entryMul (A : C) [MonObj A] :
    (ω.obj A).V ⊗[ℂ] (ω.obj A).V →ₗ[ℂ] (ω.obj A).V :=
  (Functor.LaxMonoidal.μ ω A A ≫ ω.map μ[A]).1

variable {ω}

/-- The image of a product of matrices. -/
theorem mapMatrix_mul_val [MonObj A] {X Y Z : C} (x : X ⟶ Y ⊗ A) (y : Y ⟶ Z ⊗ A) (a : (ω.obj X).V) :
    (mapMatrix ω (matrixMul x y)).1 a =
      mulColumn (entryMul ω A) (mapMatrix ω y).1 ((mapMatrix ω x).1 a) := by
  rw [mapMatrix_mul]
  rfl

/-- The image of a constant matrix. -/
theorem mapMatrix_const_val [MonObj A] {X Y : C} (f : X ⟶ Y) (a : (ω.obj X).V) :
    (mapMatrix ω (constMatrix A f)).1 a = (ω.map f).1 a ⊗ₜ[ℂ] value ω η[A] := by
  rw [mapMatrix_const]
  rfl

/-- The image of the product of a matrix with an object. -/
theorem mapMatrix_whiskerLeft_val (W : C) {X Y : C} (x : X ⟶ Y ⊗ A) (w : (ω.obj W).V)
    (a : (ω.obj X).V) : (mapMatrix ω (W ◁ x ≫ (α_ W Y A).inv)).1
        ((Functor.LaxMonoidal.μ ω W X).1 (w ⊗ₜ[ℂ] a)) =
      (Functor.LaxMonoidal.μ ω W Y).1.rTensor (ω.obj A).V ((TensorProduct.assoc ℂ (ω.obj W).V
        (ω.obj Y).V (ω.obj A).V).symm (w ⊗ₜ[ℂ] (mapMatrix ω x).1 a)) :=
  LinearMap.congr_fun (congrArg Subtype.val (μ_mapMatrix_whiskerLeft ω W x)) (w ⊗ₜ[ℂ] a)

/-- The image of an invariant element, as a matrix with one entry. -/
theorem mapMatrix_invariant_val (x : 𝟙_ C ⟶ A) :
    (mapMatrix ω (x ≫ (λ_ A).inv)).1 ((ε ω).1 (1 : ℂ)) = (ε ω).1 (1 : ℂ) ⊗ₜ[ℂ] value ω x :=
  LinearMap.congr_fun (congrArg Subtype.val (ε_mapMatrix_invariant ω x)) (1 : ℂ)

/-- The symmetry acts by its counit on the image of a map out of the unit object. -/
theorem ρ_apply_one {M : FDRep ℂ H} (f : 𝟙_ (FDRep ℂ H) ⟶ M) (h : H) :
    M.ρ h (f.1 (1 : ℂ)) = Coalgebra.counit (R := ℂ) h • f.1 (1 : ℂ) := by
  refine (LinearMap.congr_fun (f.2 h) (1 : ℂ)).symm.trans ?_
  show f.1 (Coalgebra.counit (R := ℂ) h * 1 : ℂ) = _
  rw [← smul_eq_mul, map_smul]

end Fibre

section Definitions

variable [StarRing H] [StarModule ℂ H] [StarRing S] [StarModule ℂ S] (ω : C ⥤ FDRep ℂ H)
  [ω.Monoidal]

/-- The monoidal functor `ω` makes the objects of a category with adjoints `*`-representations of
the quasi-triangular Hopf `*`-algebra `H`, as in the source: the `*` of `H ⊗ H` exchanges the
factors, and `R^* = R⁻¹`; the central unitary element `κ` acts as `θ`.  The spaces have Hermitian
forms `B` that turn the adjoints of the category into adjoint maps.  On a tensor product the form is
the one for which the Clebsch–Gordan maps of the source, with `C R' C^* = κ_I κ_J / κ_K`, have
orthonormal rows: the product of the two forms, twisted by `(κ ⊗ κ) R'⁻¹ Δ(κ⁻¹)`, where `R'` is the
flip of `R`. -/
structure IsStarFibre [BraidedCategory C] [Preadditive C] [Linear ℂ C] [DaggerCategory C]
    (R : H ⊗[ℂ] H) (κ : H) (θ : 𝟭 C ≅ 𝟭 C)
    (B : ∀ X : C, (ω.obj X).V →ₗ⋆[ℂ] (ω.obj X).V →ₗ[ℂ] ℂ) : Prop where
  /-- `R` is a universal R-matrix. -/
  isUniversalRMatrix : IsUniversalRMatrix ℂ R
  /-- `R` is unitary for the `*` of `H ⊗ H` that exchanges the factors. -/
  star_mul_self : star (TensorProduct.comm ℂ H H R) * R = 1
  /-- `κ` is central. -/
  central : ∀ h, κ * h = h * κ
  /-- `κ` is unitary. -/
  root_star : star κ * κ = 1
  /-- `κ` acts as `θ`. -/
  map_root : ∀ X, (ω.map (θ.hom.app X)).1 = (ω.obj X).ρ κ
  /-- The braiding is the action of `R`, followed by the flip. -/
  map_braiding : ∀ X Y (t : (ω.obj X).V ⊗[ℂ] (ω.obj Y).V),
    (ω.map (β_ X Y).hom).1 ((Functor.LaxMonoidal.μ ω X Y).1 t) =
      (Functor.LaxMonoidal.μ ω Y X).1 (TensorProduct.comm ℂ _ _
        (Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ)
          (Algebra.TensorProduct.map (ω.obj X).ρ (ω.obj Y).ρ R) t))
  /-- The forms are Hermitian. -/
  symm : ∀ X a b, star (B X a b) = B X b a
  /-- `H` acts by `*`-representations. -/
  act : ∀ X (h : H) a b, B X ((ω.obj X).ρ h a) b = B X a ((ω.obj X).ρ (star h) b)
  /-- The adjoint of a morphism is its adjoint map. -/
  dagger : ∀ {X Y : C} (f : X ⟶ Y) a b,
    B Y b ((ω.map f).1 a) = B X ((ω.map (DaggerCategory.dagger f)).1 b) a
  /-- The form of the unit object is the standard one. -/
  unit : B (𝟙_ C) ((ε ω).1 (1 : ℂ)) ((ε ω).1 (1 : ℂ)) = 1
  /-- The form of a tensor product is twisted by `(κ ⊗ κ) R'⁻¹ Δ(κ⁻¹)`. -/
  tensor : ∀ X Y a b (t : (ω.obj X).V ⊗[ℂ] (ω.obj Y).V),
    B (X ⊗ Y) ((Functor.LaxMonoidal.μ ω X Y).1 (a ⊗ₜ[ℂ] b)) ((Functor.LaxMonoidal.μ ω X Y).1 t) =
      LinearMap.mul' ℂ ℂ (TensorProduct.map (B X a) (B Y b)
        (Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ) (Algebra.TensorProduct.map (ω.obj X).ρ
          (ω.obj Y).ρ ((κ ⊗ₜ[ℂ] κ) * star R * Coalgebra.comul (R := ℂ) (star κ))) t))

/-- The `*`-algebra `S` contains the symmetry `H` by `i` and an algebra `A` on which it acts by `j`,
with the relations of their semidirect product: `h a = ∑ (h₁ a) h₂`. -/
structure IsSemidirect (A : C) [MonObj A] (i : H →ₐ[ℂ] S) (j : (ω.obj A).V →ₗ[ℂ] S) : Prop where
  /-- `S` extends the `*` of the symmetry. -/
  map_star : ∀ h, i (star h) = star (i h)
  /-- The unit of `A` is that of `S`. -/
  map_one : j (value ω η[A]) = 1
  /-- The product of `A` is that of `S`. -/
  map_mul : ∀ l l', j (entryMul ω A (l ⊗ₜ l')) = j l * j l'
  /-- The cross relations `h a = ∑ (h₁ a) h₂`. -/
  cross : ∀ q l, i q * j l = LinearMap.mul' ℂ S (TensorProduct.map
    (j ∘ₗ (ω.obj A).ρ.toLinearMap.flip l) i.toLinearMap (Coalgebra.comul (R := ℂ) q))

end Definitions

section Adjoint

variable [StarRing H] [StarModule ℂ H] [StarRing S] [StarModule ℂ S] (ω : C ⥤ FDRep ℂ H)
  [ω.Monoidal] {A : C} (B : ∀ X : C, (ω.obj X).V →ₗ⋆[ℂ] (ω.obj X).V →ₗ[ℂ] ℂ) (i : H →ₐ[ℂ] S)
  (j : (ω.obj A).V →ₗ[ℂ] S) (τ : H ⊗[ℂ] H)

/-- The matrix `x'` is the adjoint of the matrix `x` for the forms `B`, twisted by `τ ∈ H ⊗ H`. -/
def IsAdjointMatrix {X Y : C} (x : X ⟶ Y ⊗ A) (x' : Y ⟶ X ⊗ A) : Prop :=
  ∀ a b, rowMul j (legEntry i (ω.obj Y).ρ (B Y b) τ) ((mapMatrix ω x).1 a) =
    adjMul (B X) i j (ω.obj X).ρ τ a ((mapMatrix ω x').1 b)

variable {ω B i j τ} [MonObj A]

omit [StarModule ℂ H] in
/-- The adjoint of a product. -/
theorem IsAdjointMatrix.mul (hA : IsSemidirect ω A i j)
    {X Y Z : C} {x : X ⟶ Y ⊗ A} {x' : Y ⟶ X ⊗ A} {y : Y ⟶ Z ⊗ A} {y' : Z ⟶ Y ⊗ A}
    (hx : IsAdjointMatrix ω B i j τ x x') (hy : IsAdjointMatrix ω B i j τ y y') :
    IsAdjointMatrix ω B i j τ (matrixMul x y) (matrixMul y' x') := by
  intro a c
  rw [mapMatrix_mul_val, mapMatrix_mul_val, rowMul_mulColumn hA.map_mul]
  refine rowMul_eq_adjMul (B Y) (τ := τ) (i := i) (ρ := (ω.obj Y).ρ)
    (G := fun w => adjMul (B X) i j (ω.obj X).ρ τ a ((mapMatrix ω x').1 w))
    (G' := (adjMul (B X) i j (ω.obj X).ρ τ a).comp
      (mulColumn (entryMul ω A) (mapMatrix ω x').1).toAddMonoidHom)
    (fun w l => adjMul_mulColumn hA.map_mul _ _ _ _ _ _ _) (fun b => hy b c) fun w => (hx a w).symm

variable [BraidedCategory C] [Preadditive C] [Linear ℂ C] [DaggerCategory C] {R : H ⊗[ℂ] H} {κ : H}
  {θ : 𝟭 C ≅ 𝟭 C}

/-- The inverse of the flip of `R` is a universal R-matrix. -/
theorem IsStarFibre.isUniversalRMatrix_star (hB : IsStarFibre ω R κ θ B) :
    IsUniversalRMatrix ℂ (star R) := by
  have h₁ : R * star (TensorProduct.comm ℂ H H R) = 1 := by
    obtain ⟨u, rfl⟩ := hB.isUniversalRMatrix.isUnit
    rw [left_inv_eq_right_inv hB.star_mul_self u.mul_inv, u.mul_inv]
  have h₂ : ∀ σ : H ⊗[ℂ] H, TensorProduct.comm ℂ H H (star (TensorProduct.comm ℂ H H σ)) = star σ :=
    fun σ => by
      induction σ using TensorProduct.induction_on with
      | zero => simp
      | add σ σ' hσ hσ' => simp only [map_add, star_add, hσ, hσ']
      | tmul a b => simp [TensorProduct.star_tmul]
  exact h₂ R ▸ hB.isUniversalRMatrix.comm_inv h₁ hB.star_mul_self

/-- The adjoint of a constant matrix. -/
theorem IsAdjointMatrix.const (hB : IsStarFibre ω R κ θ B) (hA : IsSemidirect ω A i j)
    {X Y : C} (f : X ⟶ Y) :
    IsAdjointMatrix ω B i j τ (constMatrix A f) (constMatrix A (DaggerCategory.dagger f)) := by
  intro a b
  rw [mapMatrix_const_val, mapMatrix_const_val, rowMul_tmul, adjMul_tmul, hA.map_one, star_one,
    _root_.mul_one, _root_.one_mul, legEntry_comp (ω.map f).2]
  congr 3
  exact LinearMap.ext fun a => hB.dagger f a b

/-- The adjoint of the product of a matrix with an object, on pure tensors. -/
theorem IsAdjointMatrix.whiskerLeft_tmul (hB : IsStarFibre ω R κ θ B) (hA : IsSemidirect ω A i j)
    (W : C) {X Y : C} {x : X ⟶ Y ⊗ A} {x' : Y ⟶ X ⊗ A}
    (hx : IsAdjointMatrix ω B i j ((κ ⊗ₜ[ℂ] κ) * star R) x x') (w w' : (ω.obj W).V)
    (a : (ω.obj X).V) (b : (ω.obj Y).V) :
    rowMul j (legEntry i (ω.obj (W ⊗ Y)).ρ
        (B (W ⊗ Y) ((Functor.LaxMonoidal.μ ω W Y).1 (w' ⊗ₜ[ℂ] b))) ((κ ⊗ₜ[ℂ] κ) * star R))
          ((mapMatrix ω (W ◁ x ≫ (α_ W Y A).inv)).1
            ((Functor.LaxMonoidal.μ ω W X).1 (w ⊗ₜ[ℂ] a))) =
      adjMul (B (W ⊗ X)) i j (ω.obj (W ⊗ X)).ρ ((κ ⊗ₜ[ℂ] κ) * star R)
        ((Functor.LaxMonoidal.μ ω W X).1 (w ⊗ₜ[ℂ] a)) ((mapMatrix ω (W ◁ x' ≫ (α_ W X A).inv)).1
          ((Functor.LaxMonoidal.μ ω W Y).1 (w' ⊗ₜ[ℂ] b))) := by
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset ((mapMatrix ω x).1 a)
  obtain ⟨s', hs'⟩ := TensorProduct.exists_finset ((mapMatrix ω x').1 b)
  have key : ∀ {Z : C} (c z : (ω.obj Z).V), legEntry i (ω.obj (W ⊗ Z)).ρ
      (B (W ⊗ Z) ((Functor.LaxMonoidal.μ ω W Z).1 (w' ⊗ₜ[ℂ] c))) ((κ ⊗ₜ[ℂ] κ) * star R)
        ((Functor.LaxMonoidal.μ ω W Z).1 (w ⊗ₜ[ℂ] z)) = _ := fun {Z} c z =>
    (legEntry_comp (Functor.LaxMonoidal.μ ω W Z).2 _ _ _).trans <| Eq.trans
      (congrArg (fun f => legEntry i (tensorRep (ω.obj W).ρ (ω.obj Z).ρ) f _ (w ⊗ₜ[ℂ] z))
        (LinearMap.ext fun t => hB.tensor W Z w' c t))
      (legEntry_tensor hB.isUniversalRMatrix_star hB.root_star i (ω.obj W).ρ (ω.obj Z).ρ (B W w')
        (B Z c) w z)
  rw [mapMatrix_whiskerLeft_val, mapMatrix_whiskerLeft_val, hs, hs']
  simp only [TensorProduct.tmul_sum, map_sum, TensorProduct.assoc_symm_tmul,
    LinearMap.rTensor_tmul, rowMul_tmul, adjMul_tmul, key]
  have hsum := sum_comul_mul (B X) hA.cross (x := (mapMatrix ω x).1) (ρ' := (ω.obj Y).ρ)
    (fun q a => LinearMap.congr_fun ((mapMatrix ω x).2 q) a) (fun a => hx a b) hs hs'
  suffices h : ∀ z : H ⊗[ℂ] H, ∑ p ∈ s, TensorProduct.lid ℂ S (TensorProduct.map
      (B W w' ∘ₗ (ω.obj W).ρ.toLinearMap.flip w ∘ₗ LinearMap.mulLeft ℂ κ) (LinearMap.mul' ℂ S ∘ₗ
        TensorProduct.map (legEntry i (ω.obj Y).ρ (B Y b) ((κ ⊗ₜ[ℂ] κ) * star R) ∘ₗ
          (ω.obj Y).ρ.toLinearMap.flip p.1) i.toLinearMap ∘ₗ Coalgebra.comul (R := ℂ)) z) * j p.2 =
      ∑ p ∈ s', star (j p.2) * TensorProduct.lid ℂ S (TensorProduct.map
        (B W w' ∘ₗ (ω.obj W).ρ.toLinearMap.flip w ∘ₗ LinearMap.mulLeft ℂ κ) (LinearMap.mul' ℂ S ∘ₗ
          TensorProduct.map (legEntry i (ω.obj X).ρ (B X p.1) ((κ ⊗ₜ[ℂ] κ) * star R) ∘ₗ
            (ω.obj X).ρ.toLinearMap.flip a) i.toLinearMap ∘ₗ Coalgebra.comul (R := ℂ)) z) from
    h (star R)
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z z' hz hz' =>
    simp only [map_add, _root_.add_mul, _root_.mul_add, Finset.sum_add_distrib, hz, hz']
  | tmul r q =>
    simp only [TensorProduct.map_tmul, TensorProduct.lid_tmul, smul_mul_assoc, mul_smul_comm,
      ← Finset.smul_sum]
    exact congrArg _ (hsum q)

/-- The adjoint of the product of a matrix with an object. -/
theorem IsAdjointMatrix.whiskerLeft (hB : IsStarFibre ω R κ θ B) (hA : IsSemidirect ω A i j)
    (W : C) {X Y : C} {x : X ⟶ Y ⊗ A} {x' : Y ⟶ X ⊗ A}
    (hx : IsAdjointMatrix ω B i j ((κ ⊗ₜ[ℂ] κ) * star R) x x') :
    IsAdjointMatrix ω B i j ((κ ⊗ₜ[ℂ] κ) * star R) (W ◁ x ≫ (α_ W Y A).inv)
      (W ◁ x' ≫ (α_ W X A).inv) := by
  intro a b
  have hμ : ∀ Z (c : (ω.obj (W ⊗ Z)).V),
      ∃ t : (ω.obj W).V ⊗[ℂ] (ω.obj Z).V, (Functor.LaxMonoidal.μ ω W Z).1 t = c := fun Z c =>
    ⟨(Functor.OplaxMonoidal.δ ω W Z).1 c,
      LinearMap.congr_fun (congrArg Subtype.val (Functor.Monoidal.δ_μ ω W Z)) c⟩
  obtain ⟨p, rfl⟩ := hμ _ a
  obtain ⟨q, rfl⟩ := hμ _ b
  induction p using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero, adjMul_zero]
  | add p p' hp hp' => rw [map_add, map_add, map_add, adjMul_add, hp, hp']
  | tmul w a =>
    induction q using TensorProduct.induction_on with
    | zero =>
      have h := legEntry_smul i (ω.obj (W ⊗ Y)).ρ 0 0 ((κ ⊗ₜ[ℂ] κ) * star R)
      rw [zero_smul, zero_smul] at h
      rw [map_zero, map_zero, map_zero, map_zero, h, rowMul, TensorProduct.map_zero_left,
        LinearMap.comp_zero, LinearMap.zero_apply]
    | add q q' hq hq' =>
      rw [map_add, map_add, map_add, map_add, legEntry_add, rowMul_add, hq, hq']
    | tmul w' b => exact whiskerLeft_tmul hB hA W hx w w' a b

omit [MonObj A] in
/-- A matrix after a constant one. -/
theorem IsAdjointMatrix.of_comp (hB : IsStarFibre ω R κ θ B) {X Y Z : C} {f : Z ⟶ X} {x : X ⟶ Y ⊗ A}
    {x' : Y ⟶ X ⊗ A} (h : IsAdjointMatrix ω B i j τ (f ≫ x) (x' ≫ DaggerCategory.dagger f ▷ A))
    (a : (ω.obj Z).V) (b : (ω.obj Y).V) :
    rowMul j (legEntry i (ω.obj Y).ρ (B Y b) τ) ((mapMatrix ω x).1 ((ω.map f).1 a)) =
      adjMul (B X) i j (ω.obj X).ρ τ ((ω.map f).1 a) ((mapMatrix ω x').1 b) := by
  have h₁ : mapMatrix ω (f ≫ x) = ω.map f ≫ mapMatrix ω x := by
    rw [mapMatrix, Functor.map_comp, Category.assoc, mapMatrix]
  have h₂ : mapMatrix ω (x' ≫ DaggerCategory.dagger f ▷ A) =
      mapMatrix ω x' ≫ ω.map (DaggerCategory.dagger f) ▷ ω.obj A := by
    rw [mapMatrix, Functor.map_comp, Category.assoc, mapMatrix, Category.assoc,
      Functor.OplaxMonoidal.δ_natural_left]
  have h₃ := h a b
  rw [h₁, h₂] at h₃
  refine h₃.trans ?_
  show adjMul (B Z) i j (ω.obj Z).ρ τ a ((ω.map (DaggerCategory.dagger f)).1.rTensor (ω.obj A).V
    ((mapMatrix ω x').1 b)) = _
  induction (mapMatrix ω x').1 b using TensorProduct.induction_on with
  | zero => simp
  | add t t' ht ht' => simp only [map_add, ht, ht']
  | tmul c l =>
    rw [LinearMap.rTensor_tmul, adjMul_tmul, adjMul_tmul, legEntry_comp (ω.map f).2]
    exact congrArg (fun g => star (j l) * legEntry i (ω.obj Z).ρ g τ a)
      (LinearMap.ext fun z => (hB.dagger f z c).symm)

end Adjoint

section Coend

variable [BraidedCategory C] [RightRigidCategory C]

/-- The matrix units of all objects span the coend. -/
theorem iSup_range_ι (ω : C ⥤ FDRep ℂ H) [ω.IsEquivalence] (F : CoendAlgebra C) :
    ⨆ V : C, LinearMap.range (ω.map (F.ι V)).1 = ⊤ := by
  let N : Submodule ℂ (ω.obj F.X).V := ⨆ V : C, LinearMap.range (ω.map (F.ι V)).1
  have hN : ∀ h : H, N ≤ N.comap ((ω.obj F.X).ρ h) := fun h => iSup_le fun V => by
    rintro _ ⟨a, rfl⟩
    have h₁ := LinearMap.congr_fun ((ω.map (F.ι V)).2 h) a
    exact (le_iSup (fun V : C => LinearMap.range (ω.map (F.ι V)).1) V) ⟨_, h₁⟩
  let Q : FDRep ℂ H :=
    { V := (ω.obj F.X).V ⧸ N
      ρ := AlgHom.ofLinearMap
        { toFun := fun h => N.mapQ N ((ω.obj F.X).ρ h) (hN h)
          map_add' := fun h h' => by ext; simp
          map_smul' := fun c h => by ext; simp } (by ext; simp) fun h h' => by ext; simp }
  let π : ω.obj F.X ⟶ Q := ⟨N.mkQ, fun h => by ext; simp [Q]⟩
  let e := ω.objObjPreimageIso Q
  have h₁ : ω.preimage (π ≫ e.inv) = ω.preimage 0 := coend_hom_ext F fun V => ω.map_injective <| by
    rw [ω.map_comp, ω.map_comp, ω.map_preimage, ω.map_preimage]
    refine FDRep.hom_ext (LinearMap.ext fun a => ?_)
    have h₂ : N.mkQ ((ω.map (F.ι V)).1 a) = 0 := (Submodule.Quotient.mk_eq_zero N).2
      ((le_iSup (fun V : C => LinearMap.range (ω.map (F.ι V)).1) V) ⟨a, rfl⟩)
    show e.inv.1 (N.mkQ ((ω.map (F.ι V)).1 a)) = 0
    rw [h₂, map_zero]
  have h₂ : π ≫ e.inv = 0 := by rw [← ω.map_preimage (π ≫ e.inv), h₁, ω.map_preimage]
  have h₃ : π = 0 := by rw [← Category.comp_id π, ← e.inv_hom_id, reassoc_of% h₂, Limits.zero_comp]
  have h₄ : N.mkQ = 0 := congrArg Subtype.val h₃
  show N = ⊤
  rw [← N.ker_mkQ, h₄, LinearMap.ker_zero]

/-- The matrix of a loop is natural. -/
theorem loopMatrix_natural (κ : 𝟭 C ≅ 𝟭 C) {n : ℕ} (P : GluingPattern n) (F : CoendAlgebra C)
    [∀ X : C, (tensorLeft X).IsLeftAdjoint] (p : Fin n) {V : C} (f : V ⟶ V) :
    f ≫ tensorLeftHomEquiv V V (Vᘁ : C) _ (loopMonodromy κ P F p V) =
      tensorLeftHomEquiv V V (Vᘁ : C) _ (loopMonodromy κ P F p V) ≫
        f ▷ (GluingPattern.algebra P F).X := by
  have h : fᘁ ▷ V ≫ matrixAt (loopMonodromy κ P F p) V =
      (Vᘁ : C) ◁ f ≫ matrixAt (loopMonodromy κ P F p) V := isNatural_loopMonodromy F κ P p f
  show f ≫ (λ_ V).inv ≫ η_ V (Vᘁ : C) ▷ V ≫ (α_ _ _ _).hom ≫ V ◁ matrixAt (loopMonodromy κ P F p) V
    = ((λ_ V).inv ≫ η_ V (Vᘁ : C) ▷ V ≫ (α_ _ _ _).hom ≫
      V ◁ matrixAt (loopMonodromy κ P F p) V) ≫ f ▷ _
  calc _ = (λ_ V).inv ≫ η_ V (Vᘁ : C) ▷ V ≫ (α_ _ _ _).hom ≫
        V ◁ ((Vᘁ : C) ◁ f ≫ matrixAt (loopMonodromy κ P F p) V) := by
        rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc]
        simp
    _ = (λ_ V).inv ≫ (η_ V (Vᘁ : C) ≫ V ◁ fᘁ) ▷ V ≫ (α_ _ _ _).hom ≫
        V ◁ matrixAt (loopMonodromy κ P F p) V := by
        rw [← h]
        simp
    _ = _ := by
        rw [coevaluation_comp_rightAdjointMate]
        simp [whisker_exchange]

end Coend

section Main

variable [StarRing H] [StarModule ℂ H] [StarRing S] [StarModule ℂ S] [BraidedCategory C]
  [RightRigidCategory C] [Preadditive C] [Linear ℂ C] [DaggerCategory C]
  [∀ X : C, (tensorLeft X).IsLeftAdjoint] (ω : C ⥤ FDRep ℂ H) [ω.Monoidal] (R : H ⊗[ℂ] H) (κ : H)
  (θ : 𝟭 C ≅ 𝟭 C) (B : ∀ X : C, (ω.obj X).V →ₗ⋆[ℂ] (ω.obj X).V →ₗ[ℂ] ℂ) (F : CoendAlgebra C)
  (g m : ℕ) (i : H →ₐ[ℂ] S) (j : (ω.obj (graphAlgebra F g m).X).V →ₗ[ℂ] S)

/-- The matrix `M^V ∈ End(V) ⊗ S` of the `p`-th loop, which acts on `V ⊗ S` from the left. -/
noncomputable def loopOp (p : Fin (2 * g + m)) (V : C) : Module.End ℂ ((ω.obj V).V ⊗[ℂ] S) :=
  matrixOp j (mapMatrix ω (tensorLeftHomEquiv V V (Vᘁ : C) _
    (loopMonodromy θ (graphPattern g m) F p V))).1

/-- The `*`-algebra `S` contains the symmetry `H` by `i` and the graph algebra `L_{g,m}` by `j`,
with the relations of their semidirect product, and its `*` is that of Alekseev and Schomerus: for
the matrix `M = M^V` of every loop, `M^* = κ⁻¹ R M⁻¹ R⁻¹ κ`.  Here `R` has its first leg in `End(V)`
and its second in `S`, and `M^*` is the adjoint for the form of `V` and the `*` of `S`. -/
structure IsSourceStar : Prop extends IsSemidirect ω (graphAlgebra F g m).X i j where
  /-- The adjoint of the matrix of a loop, by its entries. -/
  star_loop : ∀ p V a b, star (formOp (B V b) (loopOp ω θ F g m j p V (a ⊗ₜ 1))) =
    formOp (B V a) ((legOp i (ω.obj V).ρ (1 ⊗ₜ star κ) * legOp i (ω.obj V).ρ R *
      Ring.inverse (loopOp ω θ F g m j p V) * legOp i (ω.obj V).ρ (Ring.inverse R) *
        legOp i (ω.obj V).ρ (1 ⊗ₜ κ)) (b ⊗ₜ 1))

variable {ω R κ θ B F g m i j} [ω.IsEquivalence]

/-- **The `*` of the matrices with entries in the graph algebra is the adjoint of the source**, up
to the twist by the R-matrix that relates the scalar products. -/
theorem isAdjointMatrix_of_isGraphStar (hB : IsStarFibre ω R κ θ B)
    (hS : IsSourceStar ω R κ θ B F g m i j)
    {s : ∀ X Y : C, (X ⟶ Y ⊗ (graphAlgebra F g m).X) → (Y ⟶ X ⊗ (graphAlgebra F g m).X)}
    (hs : IsGraphStar θ F g m s) {X Y : C} (x : X ⟶ Y ⊗ (graphAlgebra F g m).X) :
    IsAdjointMatrix ω B i j ((κ ⊗ₜ[ℂ] κ) * star R) x (s X Y x) := by
  obtain ⟨-, -, hmul, hten, hc, hloop⟩ := hs
  refine matrix_induction (κ := θ) (P := fun {X Y} x => IsAdjointMatrix ω B i j
    ((κ ⊗ₜ[ℂ] κ) * star R) x (s X Y x)) ?_ ?_ ?_ ?_ ?_ x
  · intro X Y Z x y hx hy
    rw [hmul]
    exact hx.mul hS.toIsSemidirect hy
  · intro W X Y x hx
    rw [hten]
    exact hx.whiskerLeft hB hS.toIsSemidirect W
  · intro X Y f
    rw [hc]
    exact .const hB hS.toIsSemidirect f
  · intro Y x hx a b
    have ha : a ∈ ⨆ V : C, LinearMap.range (ω.map (F.ι V)).1 := iSup_range_ι ω F ▸ trivial
    refine Submodule.iSup_induction _ (motive := fun a => rowMul j (legEntry i (ω.obj Y).ρ (B Y b)
      ((κ ⊗ₜ[ℂ] κ) * star R)) ((mapMatrix ω x).1 a) = adjMul (B F.X) i j (ω.obj F.X).ρ
        ((κ ⊗ₜ[ℂ] κ) * star R) a ((mapMatrix ω (s F.X Y x)).1 b)) ha ?_ ?_ ?_
    · rintro V _ ⟨a, rfl⟩
      have h : s _ _ (F.ι V ≫ x) = s F.X Y x ≫ DaggerCategory.dagger (F.ι V) ▷ _ := by
        rw [← constMatrix_mul, hmul, hc, mul_constMatrix]
      exact IsAdjointMatrix.of_comp hB (h ▸ hx V) a b
    · rw [map_zero, map_zero, adjMul_zero]
    · intro a a' h h'
      rw [map_add, map_add, adjMul_add, h, h']
  · intro p V
    obtain ⟨h₁, h₂⟩ := hloop p V
    let M := tensorLeftHomEquiv V V (Vᘁ : C) _ (loopMonodromy θ (graphPattern g m) F p V)
    have hop : ∀ {x y : V ⟶ V ⊗ (graphAlgebra F g m).X}, matrixMul x y = constMatrix _ (𝟙 V) →
        matrixOp j (mapMatrix ω y).1 * matrixOp j (mapMatrix ω x).1 = 1 := fun {x y} h =>
      (matrixOp_mulColumn hS.map_mul fun a => mapMatrix_mul_val x y a).symm.trans <|
        matrixOp_one hS.map_one fun a => by
          rw [h, mapMatrix_const_val, ω.map_id]
          rfl
    let f : V ⟶ V := θ.hom.app V
    have hk : ω.map f ≫ mapMatrix ω M =
        mapMatrix ω M ≫ ω.map f ▷ ω.obj (graphAlgebra F g m).X := by
      have h := congrArg (fun x => mapMatrix ω x) (loopMatrix_natural θ (graphPattern g m) F p f)
      simp only [mapMatrix, Functor.map_comp, Category.assoc] at h
      rw [← Functor.OplaxMonoidal.δ_natural_left] at h
      simpa only [mapMatrix, Category.assoc] using h
    exact rowMul_eq_adjMul_of_star hS.map_star (hB.symm V) (hB.act V) hB.isUniversalRMatrix.isUnit
      hB.central hB.root_star (hop h₂) (hop h₁) (fun a => by
        rw [← hB.map_root]
        exact LinearMap.congr_fun (congrArg Subtype.val hk) a) (hS.star_loop p V)

/-- **The `*` of Alekseev and Schomerus.**  On the invariant elements of the graph algebra the `*`
of its semidirect product with the symmetry is the one for which the matrices of the loops are
unitary in the category of `*`-representations. -/
theorem star_value_eq (hB : IsStarFibre ω R κ θ B) (hS : IsSourceStar ω R κ θ B F g m i j)
    {s : ∀ X Y : C, (X ⟶ Y ⊗ (graphAlgebra F g m).X) → (Y ⟶ X ⊗ (graphAlgebra F g m).X)}
    (hs : IsGraphStar θ F g m s) (x : 𝟙_ C ⟶ (graphAlgebra F g m).X) :
    star (j (value ω x)) = j (value ω (invariantStar s x)) := by
  have h := isAdjointMatrix_of_isGraphStar hB hS hs (x ≫ (λ_ _).inv)
    ((ε ω).1 (1 : ℂ)) ((ε ω).1 (1 : ℂ))
  have hs' : s _ _ (x ≫ (λ_ _).inv) = invariantStar s x ≫ (λ_ _).inv := by
    rw [invariantStar, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [hs', mapMatrix_invariant_val, mapMatrix_invariant_val, rowMul_tmul, adjMul_tmul] at h
  have h₁ : ∀ τ : H ⊗[ℂ] H, legEntry i (ω.obj (𝟙_ C)).ρ (B (𝟙_ C) ((ε ω).1 (1 : ℂ))) τ
      ((ε ω).1 (1 : ℂ)) = i (counitLeft ℂ H τ) := fun τ => by
    induction τ using TensorProduct.induction_on with
    | zero => simp
    | add τ τ' hτ hτ' => simp only [map_add, LinearMap.add_apply, hτ, hτ']
    | tmul c d =>
      rw [legEntry_tmul, ρ_apply_one, map_smul, hB.unit, counitLeft_tmul, map_smul, smul_eq_mul,
        _root_.mul_one]
  have h₂ : ∀ q, i q * j (value ω x) = j (value ω x) * i q := fun q => by
    have h₃ : ∀ τ : H ⊗[ℂ] H, LinearMap.mul' ℂ S (TensorProduct.map (j ∘ₗ
        (ω.obj (graphAlgebra F g m).X).ρ.toLinearMap.flip (value ω x)) i.toLinearMap τ) =
          j (value ω x) * i (counitLeft ℂ H τ) := fun τ => by
      induction τ using TensorProduct.induction_on with
      | zero => simp
      | add τ τ' hτ hτ' => simp only [map_add, _root_.mul_add, hτ, hτ']
      | tmul c d =>
        have h₄ : (ω.obj (graphAlgebra F g m).X).ρ c (value ω x) = _ :=
          ρ_apply_one (ε ω ≫ ω.map x) c
        simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearMap.flip_apply,
          AlgHom.toLinearMap_apply, h₄, map_smul, LinearMap.mul'_apply, counitLeft_tmul,
          smul_mul_assoc, mul_smul_comm]
        rfl
    rw [hS.cross, h₃, counitLeft_comul]
  have h₅ : counitLeft ℂ H ((κ ⊗ₜ[ℂ] κ) * star R) * counitLeft ℂ H (star κ ⊗ₜ star κ) = 1 := by
    rw [map_mul, hB.isUniversalRMatrix_star.counitLeft_eq_one, _root_.mul_one, ← map_mul,
      Algebra.TensorProduct.tmul_mul_tmul, hB.central, hB.root_star,
      ← Algebra.TensorProduct.one_def, map_one]
  rw [h₁, h₂] at h
  have h₆ := congrArg (· * i (counitLeft ℂ H (star κ ⊗ₜ star κ))) h
  simp only [_root_.mul_assoc, ← map_mul i, h₅, map_one, _root_.mul_one] at h₆
  rw [h₆, star_star]

end Main

end FurtherTheory.AGS
