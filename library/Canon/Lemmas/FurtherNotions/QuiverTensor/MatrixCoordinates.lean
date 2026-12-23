/-
Matrices over an algebra in Rep_q(G), in coordinates.
-/
import Canon.Lemmas.FurtherNotions.ModuliAlgebra.Underlying
import Canon.Lemmas.FurtherNotions.QuiverTensor.MatrixExchange
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.BraidingQuiver

/-!
# The exchange relation of two arrows in `Rep_q(G)`

In `Rep_q(G)` a map `X ⟶ A ⊗ Y` is a matrix with entries in the algebra `A`, once bases are chosen.
If the braiding is given by the R-matrices of the vertices of a quiver, then the exchange relation
of `D_q(Mat(Q, d))` between the matrices of two arrows is that of matrices in a braided category.

## Main definitions

* `FurtherNotions.QuiverTensor.HasEntryMatrix`: the matrix of a map into a product with an algebra.
* `FurtherNotions.QuiverTensor.IsVertexBraiding`: bases in which the braiding is that of the vertices.

## Main results

* `FurtherNotions.QuiverTensor.IsVertexBraiding.isBraidPair_iff`: the exchange relation.
-/

open CategoryTheory MonoidalCategory BraidedCategory MonObj TensorProduct QuantumGroup
open QuantumGroup.QuiverFrobenius
open scoped Kronecker

noncomputable section

namespace FurtherNotions.QuiverTensor

open ModuliAlgebra

universe u

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [Field k] {q : kˣ}
  {A X Y Z X' Y' : LocallyFiniteLusztigRep G k q} [MonObj A]
  {ι κ ν ι' κ' : Type*} [Fintype κ] [Fintype ν] [Fintype κ']

/-- The matrix over `A` of a map into `A ⊗ Y`. -/
def HasEntryMatrix (b : ι → X.obj.V) (c : κ → Y.obj.V) (P : Matrix ι κ (Carrier A))
    (T : X ⟶ A ⊗ Y) : Prop :=
  ∀ i, lin T (b i) = ∑ j, (P i j ⊗ₜ[k] c j : A.obj.V ⊗[k] Y.obj.V)

variable {b : ι → X.obj.V} {c : κ → Y.obj.V} {e : ν → Z.obj.V} {b' : ι' → X'.obj.V}
  {P : Matrix ι κ (Carrier A)} {T : X ⟶ A ⊗ Y}

/-- The family of the products of two families of vectors. -/
abbrev tmulFamily (b : ι → X.obj.V) (c : κ → Y.obj.V) (x : ι × κ) : (X ⊗ Y).obj.V :=
  (b x.1 ⊗ₜ[k] c x.2 : X.obj.V ⊗[k] Y.obj.V)

/-- A product with a fixed first factor, as a linear map. -/
theorem lin_whiskerLeft_comp_mul (S : Y ⟶ A ⊗ Z) (a : Carrier A) (y : Y.obj.V) :
    lin (A ◁ S ≫ (α_ A A Z).inv ≫ μ ▷ Z) (a ⊗ₜ[k] y : A.obj.V ⊗[k] Y.obj.V) =
      TensorProduct.map (LinearMap.mulLeft k a) LinearMap.id (lin S y) := by
  change lin ((α_ A A Z).inv ≫ μ ▷ Z)
    (a ⊗ₜ[k] lin S y : A.obj.V ⊗[k] (A.obj.V ⊗[k] Z.obj.V)) = _
  generalize lin S y = t
  have : (lin ((α_ A A Z).inv ≫ μ ▷ Z) : A.obj.V ⊗[k] (A.obj.V ⊗[k] Z.obj.V) →ₗ[k] _) ∘ₗ
      TensorProduct.mk k A.obj.V (A.obj.V ⊗[k] Z.obj.V) a =
        TensorProduct.map (LinearMap.mulLeft k a) LinearMap.id :=
    TensorProduct.ext' fun a' z => rfl
  exact LinearMap.congr_fun this t

/-- The composite of two maps has the product of the matrices. -/
theorem HasEntryMatrix.comp (hT : HasEntryMatrix b c P T) {S : Y ⟶ A ⊗ Z}
    {Q : Matrix κ ν (Carrier A)} (hS : HasEntryMatrix c e Q S) :
    HasEntryMatrix b e (P * Q) (T ≫ A ◁ S ≫ (α_ A A Z).inv ≫ μ ▷ Z) := fun i => by
  refine (congrArg (lin (A ◁ S ≫ (α_ A A Z).inv ≫ μ ▷ Z)) (hT i)).trans ?_
  refine (map_sum (lin (A ◁ S ≫ (α_ A A Z).inv ≫ μ ▷ Z)) _ _).trans ?_
  simp only [lin_whiskerLeft_comp_mul, hS _, map_sum, TensorProduct.map_tmul, Matrix.mul_apply,
    LinearMap.mulLeft_apply, LinearMap.id_apply, TensorProduct.sum_tmul]
  exact Finset.sum_comm

/-- A matrix on the first of two factors. -/
theorem HasEntryMatrix.whiskerRight [DecidableEq ν] (hT : HasEntryMatrix b c P T)
    (e : ν → Z.obj.V) :
    HasEntryMatrix (tmulFamily b e) (tmulFamily c e) (P ⊗ₖ (1 : Matrix ν ν (Carrier A)))
      (T ▷ Z ≫ (α_ A Y Z).hom) := fun i => by
  have h : lin (T ▷ Z ≫ (α_ A Y Z).hom) (tmulFamily b e i) =
      lin (α_ A Y Z).hom (lin T (b i.1) ⊗ₜ[k] e i.2 : (A.obj.V ⊗[k] Y.obj.V) ⊗[k] Z.obj.V) := rfl
  rw [h, hT, TensorProduct.sum_tmul]
  refine (map_sum (lin (α_ A Y Z).hom) _ _).trans ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single i.2]
  · simp
    rfl
  · intro l _ hl
    simp [Matrix.one_apply_ne hl.symm]
  · simp

/-- A matrix of scalars in front. -/
theorem HasEntryMatrix.precomp (hT : HasEntryMatrix b c P T) {L : X' ⟶ X} [Fintype ι]
    {M : Matrix ι' ι k} (hL : ∀ i, lin L (b' i) = ∑ j, M i j • b j) :
    HasEntryMatrix b' c (M.map (algebraMap k (Carrier A)) * P) (L ≫ T) := fun i => by
  refine (congrArg (lin T) (hL i)).trans ((map_sum (lin T) _ _).trans ?_)
  have h : ∀ j, lin T (M i j • b j) = ∑ l, (M i j • P j l) ⊗ₜ[k] c l := fun j =>
    (map_smul (lin T) _ _).trans ((congrArg (M i j • ·) (hT j)).trans
      (Finset.smul_sum (N := A.obj.V ⊗[k] Y.obj.V)))
  simp only [h, Matrix.mul_apply, Matrix.map_apply, TensorProduct.sum_tmul, ← Algebra.smul_def]
  exact Finset.sum_comm

/-- A matrix of scalars behind. -/
theorem HasEntryMatrix.postcomp (hT : HasEntryMatrix b c P T) {L : Y ⟶ Z} {M : Matrix κ ν k}
    (hL : ∀ i, lin L (c i) = ∑ j, M i j • e j) :
    HasEntryMatrix b e (P * M.map (algebraMap k (Carrier A))) (T ≫ A ◁ L) := fun i => by
  refine (congrArg (lin (A ◁ L)) (hT i)).trans ((map_sum (lin (A ◁ L)) _ _).trans ?_)
  have h : ∀ a y, lin (A ◁ L) (a ⊗ₜ[k] y : A.obj.V ⊗[k] Y.obj.V) =
      (a ⊗ₜ[k] lin L y : A.obj.V ⊗[k] Z.obj.V) := fun a y => rfl
  simp only [h, hL, Matrix.mul_apply, Matrix.map_apply, TensorProduct.sum_tmul,
    TensorProduct.tmul_sum, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
    ← Algebra.commutes, ← Algebra.smul_def]
  exact Finset.sum_comm

/-- A map is determined by its matrix in two bases, and the matrix by the map. -/
theorem HasEntryMatrix.eq_iff {B : Module.Basis ι k X.obj.V} {D : Module.Basis κ k Y.obj.V}
    (hB : ⇑B = b) (hD : ⇑D = c) (hT : HasEntryMatrix b c P T) {P' : Matrix ι κ (Carrier A)}
    {T' : X ⟶ A ⊗ Y} (hT' : HasEntryMatrix b c P' T') : T = T' ↔ P = P' := by
  subst hB hD
  refine ⟨fun h => Matrix.ext fun i j => ?_, fun h => lin_ext (B.ext fun i => ?_)⟩
  · have e : ∑ j, (P i j ⊗ₜ[k] D j : A.obj.V ⊗[k] Y.obj.V) = ∑ j, P' i j ⊗ₜ[k] D j := by
      rw [← hT i, ← hT' i, h]
    have key : ∀ R : Matrix ι κ (Carrier A), TensorProduct.rid k A.obj.V
        ((D.coord j).lTensor A.obj.V (∑ j, (R i j ⊗ₜ[k] D j : A.obj.V ⊗[k] Y.obj.V))) = R i j :=
      fun R => by
        classical
        simp [Finsupp.single_apply]
    rw [← key P, e, key P']
  · rw [hT i, hT' i, h]

section Scalars

variable {R : Type*} [CommRing R] (p : Rˣ) (B : Type*) [Ring B] [Algebra R B] {V : Type*}
  [DecidableEq V] (d : V → ℕ) (v w : V)

/-- The entries of the standard braiding are scalars. -/
theorem stdBraiding_hom_map :
    ((stdBraiding R p d).hom v w).map (algebraMap R B) = (stdBraiding B p d).hom v w :=
  (Matrix.map_mul (f := algebraMap R B)).trans (congrArg₂ (· * ·)
    (map_vertexRMatrix (Algebra.ofId R B) d v w) (map_flipMat (Algebra.ofId R B) _ _))

/-- The entries of the inverse of the standard braiding are scalars. -/
theorem stdBraiding_inv_map :
    ((stdBraiding R p d).inv v w).map (algebraMap R B) = (stdBraiding B p d).inv v w :=
  (Matrix.map_mul (f := algebraMap R B)).trans (congrArg₂ (· * ·)
    (map_flipMat (Algebra.ofId R B) _ _) (map_vertexRMatrix (Algebra.ofId R B) d w v))

end Scalars

section Vertices

variable [BraidedCategory (LocallyFiniteLusztigRep G k q)] {V : Type*} [DecidableEq V] {d : V → ℕ}
  {E : V → LocallyFiniteLusztigRep G k q} {b : ∀ v, Module.Basis (Fin (d v)) k (E v).obj.V}

/-- The objects have bases in which the braiding is the standard one. -/
def IsVertexBraiding (b : ∀ v, Module.Basis (Fin (d v)) k (E v).obj.V) : Prop :=
  ∀ v w i, lin (β_ (E v) (E w)).hom (tmulFamily (b v) (b w) i) =
    ∑ j, (stdBraiding k q d).inv v w i j • tmulFamily (b w) (b v) j

/-- The inverse of the braiding in the same bases. -/
theorem IsVertexBraiding.inv (hb : IsVertexBraiding b) (v w : V) (i) :
    lin (β_ (E w) (E v)).inv (tmulFamily (b v) (b w) i) =
      ∑ j, (stdBraiding k q d).hom v w i j • tmulFamily (b w) (b v) j := by
  have h : lin (β_ (E w) (E v)).hom (∑ j, (stdBraiding k q d).hom v w i j •
      tmulFamily (b w) (b v) j) = tmulFamily (b v) (b w) i := by
    refine (map_sum (lin (β_ (E w) (E v)).hom) _ _).trans ?_
    have h1 := congrFun ((stdBraiding k q d).hom_inv v w) i
    have h2 : ∀ j, lin (β_ (E w) (E v)).hom ((stdBraiding k q d).hom v w i j •
        tmulFamily (b w) (b v) j) = ∑ l, ((stdBraiding k q d).hom v w i j *
          (stdBraiding k q d).inv w v j l) • tmulFamily (b v) (b w) l := fun j => by
      refine (map_smul (lin (β_ (E w) (E v)).hom) _ _).trans ?_
      rw [hb, Finset.smul_sum]
      simp only [smul_smul]
    simp only [h2]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul]
    have h3 : ∀ l, ∑ j, (stdBraiding k q d).hom v w i j * (stdBraiding k q d).inv w v j l =
        (1 : Matrix (Fin (d v) × Fin (d w)) (Fin (d v) × Fin (d w)) k) i l := fun l => congrFun h1 l
    simp [h3, Matrix.one_apply]
  rw [← h]
  exact LinearMap.congr_fun (congrArg lin (β_ (E w) (E v)).hom_inv_id) _

variable {A : LocallyFiniteLusztigRep G k q} [MonObj A] {r c r' c' : V}
  {P : Matrix (Fin (d r)) (Fin (d c)) (Carrier A)}
  {P' : Matrix (Fin (d r')) (Fin (d c')) (Carrier A)} {T : E r ⟶ A ⊗ E c} {T' : E r' ⟶ A ⊗ E c'}

/-- **The exchange relation of two arrows** says that the matrices exchange. -/
theorem IsVertexBraiding.isBraidPair_iff (hb : IsVertexBraiding b)
    (hT : HasEntryMatrix (b r) (b c) P T) (hT' : HasEntryMatrix (b r') (b c') P' T') :
    IsBraidPair q d P P' ↔ successionMap μ T' T = successionMap ((β_ A A).hom ≫ μ) T' T := by
  have h1 := (hT'.whiskerRight (b r)).comp ((hT.whiskerRight (b c')).precomp (hb c' r))
  have h2 := ((hT.whiskerRight (b r')).comp
    (((hT'.whiskerRight (b c)).postcomp (hb c' c)).precomp (hb.inv c r'))).precomp (hb r' r)
  simp only [stdBraiding_hom_map, stdBraiding_inv_map] at h1 h2
  rw [isBraidPair_iff_passes, successionMap_eq, successionMap_braiding_eq]
  have e : ∀ v w, ⇑((b v).tensorProduct (b w)) = tmulFamily (b v) (b w) := fun v w =>
    funext fun i => Module.Basis.tensorProduct_apply' _ _ i
  refine Iff.trans ?_ (h1.eq_iff (e r' r) (e c c') h2).symm
  let S := stdBraiding (Carrier A) q d
  constructor
  · intro h
    have h' := congrArg (S.inv r' r * ·) h
    simp only [Braiding.conj, Matrix.mul_assoc] at h'
    rwa [S.inv_hom_cancel] at h'
  · intro h
    have h' := congrArg (S.hom r r' * ·) h
    rw [S.hom_inv_cancel] at h'
    simpa only [Braiding.Passes, Braiding.conj, Matrix.mul_assoc] using h'

end Vertices

end FurtherNotions.QuiverTensor
