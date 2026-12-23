/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.ConstantFrames
import Canon.Lemmas.KTheory.FHT.PairingTransport
import Canon.Lemmas.KTheory.FHT.PushforwardUnique
import Canon.Lemmas.KTheory.FHT.Trivialisation.Square
import Canon.Lemmas.KTheory.ScalarTwisting
import Canon.Lemmas.FurtherNotions.RepresentationClass.Splitting
import Canon.Lemmas.FurtherNotions.TwistedPairing.RankZero
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Products of the classes of representations at a point

For a pairing of twistings of points the exterior product of classes of two representations is a
class of their tensor product: the Kronecker product of the idempotents has as image the tensor
product of the images, with the tensor product of the actions.  So the product of two classes at
the unit, brought back to the unit, is a class of the tensor product.

## Main definitions

* `KTheory.CompactOperatorBundle.Pairing.tensorSplitting`: the representation `π ⊗ π'`.
* `KTheory.CompactOperatorBundle.Pairing.productIdempotent`: the product idempotent over the
  target.

## Main results

* `KTheory.CompactOperatorBundle.Pairing.exists_isProduct_isClassFor`: the product, for given
  splittings.
* `KTheory.CompactOperatorBundle.Pairing.exists_isProduct_isSplitRepresentationClass`: the product.
* `KTheory.ConjugationTwisting.exists_isProduct_constSquare`: the product at the unit.
-/

open Matrix Topology FurtherNotions.RepresentationClass FurtherNotions.TwistedPairing
open scoped Kronecker

noncomputable section

namespace KTheory

namespace CompactOperatorBundle.Pairing

variable {G X₁ X₂ X H₁ H₂ H P₁ P₂ P : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X₁] [MulAction G X₁] [ContinuousSMul G X₁]
  [TopologicalSpace X₂] [MulAction G X₂] [ContinuousSMul G X₂]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  [TopologicalSpace P] [MulAction G P]
  {τ₁ : CompactOperatorBundle G X₁ H₁ P₁} {τ₂ : CompactOperatorBundle G X₂ H₂ P₂}
  {τ : CompactOperatorBundle G X H P} {f : EquivariantMap G (X₁ × X₂) X}
  (μ : Pairing τ₁ τ₂ τ f)

/-- The operators `π g ⊗ π' g`, as a homomorphism. -/
def tensorSplitting (π : G →* unitary (H₁ →L[ℂ] H₁)) (π' : G →* unitary (H₂ →L[ℂ] H₂)) :
    G →* unitary (H →L[ℂ] H) where
  toFun g := ⟨μ.left (π g : H₁ →L[ℂ] H₁) * μ.right (π' g : H₂ →L[ℂ] H₂),
    mul_mem (μ.left_mem_unitary _) (μ.right_mem_unitary _)⟩
  map_one' := Subtype.ext (by simp)
  map_mul' g h := Subtype.ext (by
    simp only [map_mul, Submonoid.coe_mul]
    exact (μ.commute_left_right _ _).mul_mul_mul_comm _ _)

/-- The value of `π g ⊗ π' g` on a tensor. -/
theorem tensorSplitting_tensor (π : G →* unitary (H₁ →L[ℂ] H₁))
    (π' : G →* unitary (H₂ →L[ℂ] H₂)) (g : G) (v : H₁) (w : H₂) :
    (μ.tensorSplitting π π' g : H →L[ℂ] H) (μ.tensor v w) =
      μ.tensor ((π g : H₁ →L[ℂ] H₁) v) ((π' g : H₂ →L[ℂ] H₂) w) := by
  simp [tensorSplitting, mul_apply_eq_comp, μ.left_tensor, μ.right_tensor]

/-- `π ⊗ π'` moves the product of the frames that `π` and `π'` move. -/
theorem smul_frame_eq {π : G →* unitary (H₁ →L[ℂ] H₁)} {π' : G →* unitary (H₂ →L[ℂ] H₂)}
    {p : P₁} {q : P₂} (hπ : ∀ g, g • p = τ₁.act p (π g)) (hπ' : ∀ g, g • q = τ₂.act q (π' g))
    (g : G) : g • μ.frame p q = τ.act (μ.frame p q) (μ.tensorSplitting π π' g) := by
  obtain ⟨w, hw, e⟩ := μ.frame_act_left p (τ₂.act q (π' g)) (π g)
  obtain ⟨w', hw', e'⟩ := μ.frame_act_right p q (π' g)
  rw [← μ.frame_smul, hπ, hπ', e, e', τ.act_mul]
  refine congrArg _ (Subtype.ext ?_)
  show (w' : H →L[ℂ] H) * (w : H →L[ℂ] H) = _
  rw [hw, hw']
  exact (μ.commute_left_right _ _).eq.symm

/-- `π ⊗ π'` is strongly continuous with `π` and `π'`. -/
theorem continuous_tensorSplitting {π : G →* unitary (H₁ →L[ℂ] H₁)}
    {π' : G →* unitary (H₂ →L[ℂ] H₂)} (hπ : ∀ v, Continuous fun g => (π g : H₁ →L[ℂ] H₁) v)
    (hπ' : ∀ v, Continuous fun g => (π' g : H₂ →L[ℂ] H₂) v) (x : H) :
    Continuous fun g => (μ.tensorSplitting π π' g : H →L[ℂ] H) x := by
  let B : H₁ →L[ℂ] H₂ →L[ℂ] H := μ.tensor.mkContinuous₂ 1 fun v w => by
    rw [one_mul]
    refine le_of_sq_le_sq ?_ (by positivity)
    have h := μ.inner_tensor v v w w
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
    norm_cast at h
    rw [mul_pow]
    linarith
  exact continuous_apply_of_dense (fun g => μ.tensorSplitting π π' g) μ.dense_tensor
    (fun z => ((B.continuous₂.comp ((hπ z.1).prodMk (hπ' z.2)))).congr fun g =>
      (μ.tensorSplitting_tensor π π' g z.1 z.2).symm) x

/-- Matrices without scalar part have a matrix over the target whose image in the algebra of
products is their Kronecker product. -/
theorem exists_map_targetMap_eq_kron (hf : IsHomeomorph f.1) {k l : ℕ}
    {A : Matrix (Fin k) (Fin k) (Unitization ℂ τ₁.sectionAlgebra)}
    {B : Matrix (Fin l) (Fin l) (Unitization ℂ τ₂.sectionAlgebra)}
    (hA : ∀ i j, (A i j).fst = 0) (hB : ∀ i j, (B i j).fst = 0) :
    ∃ M : Matrix (Fin (k * l)) (Fin (k * l)) (Unitization ℂ τ.sectionAlgebra),
      (∀ a b, (M a b).fst = 0) ∧
      (∀ i j i' j' p q, τ.operatorAt (μ.frame p q)
          (M (finProdFinEquiv (i, i')) (finProdFinEquiv (j, j'))) =
        μ.left (τ₁.operatorAt p (A i j)) * μ.right (τ₂.operatorAt q (B i' j'))) ∧
      M.map μ.targetMap = μ.commutingMaps.kron A B := by
  choose s hs using fun a b => μ.exists_section_left_mul_right hf
    (A (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm b).1).snd
    (B (finProdFinEquiv.symm a).2 (finProdFinEquiv.symm b).2).snd
  refine ⟨of fun a b => (s a b : Unitization ℂ τ.sectionAlgebra),
    fun _ _ => Unitization.fst_inr ℂ _, fun i j i' j' p q => ?_,
    Matrix.ext fun a b => Subtype.ext ?_⟩
  · rw [of_apply, operatorAt_inr, hs, operatorAt_apply, operatorAt_apply, hA, hB]
    simp only [map_zero, zero_add, Equiv.symm_apply_apply]
  · show Unitization.lift μ.ofTarget (s a b : Unitization ℂ τ.sectionAlgebra) =
      Unitization.lift μ.ofLeft (A _ _) * Unitization.lift μ.ofRight (B _ _)
    simp only [Unitization.lift_apply, NonUnitalAlgHom.toAlgHom_apply, Unitization.fst_inr,
      Unitization.snd_inr, hA, hB, map_zero, zero_add]
    exact Prod.ext (mul_zero _).symm (Prod.ext (zero_mul _).symm
      (funext fun p => funext fun q => hs a b p q))

/-- The idempotent over the target whose image in the algebra of products is the product of two
idempotents. -/
def productIdempotent (hf : IsHomeomorph f.1) (e : EquivariantIdempotent τ₁.action)
    (e' : EquivariantIdempotent τ₂.action)
    (M : Matrix (Fin (e.rank * e'.rank)) (Fin (e.rank * e'.rank))
      (Unitization ℂ τ.sectionAlgebra))
    (hM : M.map μ.targetMap = μ.commutingMaps.kron e.matrix e'.matrix) :
    EquivariantIdempotent τ.action where
  rank := e.rank * e'.rank
  rep := (μ.commutingMaps.prod e e').rep
  continuous_rep := (μ.commutingMaps.prod e e').continuous_rep
  matrix := M
  isIdempotentElem := by
    refine Matrix.map_injective (μ.injective_targetMap hf.surjective) ?_
    dsimp only
    rw [Matrix.map_mul, hM]
    exact (μ.commutingMaps.prod e e').isIdempotentElem
  equivariant g := by
    refine Matrix.map_injective (μ.injective_targetMap hf.surjective) ?_
    dsimp only
    have hρ : ∀ A : Matrix (Fin (e.rank * e'.rank)) (Fin (e.rank * e'.rank)) ℂ,
        (A.map (algebraMap ℂ (Unitization ℂ τ.sectionAlgebra))).map μ.targetMap =
          A.map (algebraMap ℂ μ.productAlgebra) := fun A =>
      Matrix.ext fun _ _ => μ.targetMap.commutes _
    have hg : (M.map (τ.action g)).map μ.targetMap =
        (M.map μ.targetMap).map (μ.productAction g) :=
      Matrix.ext fun _ _ => μ.targetMap_action g _
    rw [Matrix.map_mul, Matrix.map_mul, hρ, hg, hM]
    exact (μ.commutingMaps.prod e e').equivariant g

/-- The class of the product idempotent is the exterior product of the classes of idempotents
without scalar part. -/
theorem isProduct_of_productIdempotent (hf : IsHomeomorph f.1)
    (e : EquivariantIdempotent τ₁.action) (e' : EquivariantIdempotent τ₂.action)
    (he : ∀ i j, (e.matrix i j).fst = 0) (he' : ∀ i j, (e'.matrix i j).fst = 0)
    {M : Matrix (Fin (e.rank * e'.rank)) (Fin (e.rank * e'.rank))
      (Unitization ℂ τ.sectionAlgebra)}
    (hM : M.map μ.targetMap = μ.commutingMaps.kron e.matrix e'.matrix) :
    μ.IsProduct (equivariantK0.of e) (equivariantK0.of e')
      (equivariantK0.of (μ.productIdempotent hf e e' M hM)) := by
  have h : (μ.productIdempotent hf e e' M hM).map μ.targetMap μ.targetMap_action =
      μ.commutingMaps.prod e e' := by
    simp only [EquivariantIdempotent.map, productIdempotent, CommutingMaps.prod, hM]
  refine μ.isProduct_of_map_eq hf (augmentation_of_eq_zero e he) (augmentation_of_eq_zero e' he') ?_
  rw [equivariantK0.map_of, h]
  exact (equivariantK0.cross_of μ.commutingMaps e e').symm

/-- The tensor products of the components of two vectors, indexed by pairs. -/
def componentTensor (k l : ℕ) : (Fin k → H₁) →ₗ[ℂ] (Fin l → H₂) →ₗ[ℂ] (Fin (k * l) → H) :=
  LinearMap.mk₂ ℂ
    (fun x y z => μ.tensor (x (finProdFinEquiv.symm z).1) (y (finProdFinEquiv.symm z).2))
    (fun x x' y => by ext; simp) (fun c x y => by ext; simp) (fun x y y' => by ext; simp)
    (fun c x y => by ext; simp)

/-- The values of the tensor products of components. -/
theorem componentTensor_apply {k l : ℕ} (x : Fin k → H₁) (y : Fin l → H₂) (i : Fin k)
    (j : Fin l) :
    μ.componentTensor k l x y (finProdFinEquiv (i, j)) = μ.tensor (x i) (y j) := by
  simp only [componentTensor, LinearMap.mk₂_apply, Equiv.symm_apply_apply]

/-- The operator of the product matrix on tensor products of components. -/
theorem matrixOperator_componentTensor {k l : ℕ} {p : P₁} {q : P₂}
    {A : Matrix (Fin k) (Fin k) (Unitization ℂ τ₁.sectionAlgebra)}
    {B : Matrix (Fin l) (Fin l) (Unitization ℂ τ₂.sectionAlgebra)}
    {M : Matrix (Fin (k * l)) (Fin (k * l)) (Unitization ℂ τ.sectionAlgebra)}
    (hM : ∀ i j i' j', τ.operatorAt (μ.frame p q)
        (M (finProdFinEquiv (i, i')) (finProdFinEquiv (j, j'))) =
      μ.left (τ₁.operatorAt p (A i j)) * μ.right (τ₂.operatorAt q (B i' j')))
    (x : Fin k → H₁) (y : Fin l → H₂) :
    matrixOperator (μ.frame p q) M (μ.componentTensor k l x y) =
      μ.componentTensor k l (matrixOperator p A x) (matrixOperator q B y) := by
  funext z
  obtain ⟨⟨i, i'⟩, rfl⟩ := finProdFinEquiv.surjective z
  rw [matrixOperator_apply, componentTensor_apply, matrixOperator_apply, matrixOperator_apply,
    ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, LinearMap.map_sum₂]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j' _ => ?_
  rw [componentTensor_apply, hM, mul_apply_eq_comp, μ.right_tensor, μ.left_tensor]

/-- The tensor product of two actions on tensor products of components. -/
theorem tensorAction_componentTensor {k l : ℕ} {ρ : G →* Matrix (Fin k) (Fin k) ℂ}
    {σ : G →* Matrix (Fin l) (Fin l) ℂ} {π : G →* unitary (H₁ →L[ℂ] H₁)}
    {π' : G →* unitary (H₂ →L[ℂ] H₂)} (g : G) (x : Fin k → H₁) (y : Fin l → H₂) :
    tensorAction (CommutingMaps.prodRep ρ σ) (μ.tensorSplitting π π') g
        (μ.componentTensor k l x y) =
      μ.componentTensor k l (tensorAction ρ π g x) (tensorAction σ π' g y) := by
  funext z
  obtain ⟨⟨i, i'⟩, rfl⟩ := finProdFinEquiv.surjective z
  rw [tensorAction_apply, componentTensor_apply, tensorAction_apply, tensorAction_apply,
    ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, LinearMap.map_sum₂]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j' _ => ?_
  simp [CommutingMaps.prodRep, componentTensor_apply, tensorSplitting_tensor, smul_smul,
    mul_comm]

/-- A linear map onto the image of an idempotent has coordinates given by functionals of the
components. -/
theorem exists_leftInverse_inner {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {N k : ℕ} {E : (Fin N → K) →L[ℂ] (Fin N → K)}
    (hE : ∀ x, E (E x) = E x) {T : (Fin k → ℂ) →ₗ[ℂ] (Fin N → K)} (hT : Function.Injective T)
    (hr : Set.range T = Set.range E) :
    ∃ u : Fin k → Fin N → K, ∀ v i, ∑ a, inner ℂ (u i a) (T v a) = v i := by
  obtain ⟨S, hS⟩ := exists_coordinates E T hT hr
  refine ⟨fun i a => (InnerProductSpace.toDual ℂ K).symm
    (((ContinuousLinearMap.proj i).comp S).comp
      (ContinuousLinearMap.single ℂ (fun _ : Fin N => K) a)), fun v i => ?_⟩
  have h : S (T v) = v := hT (by
    obtain ⟨x, hx⟩ : T v ∈ Set.range E := hr ▸ ⟨v, rfl⟩
    rw [hS, ← hx, hE])
  simp only [InnerProductSpace.toDual_symm_apply]
  calc ∑ a, S (Pi.single a (T v a)) i = S (∑ a, Pi.single a (T v a)) i := by
        simp only [map_sum, Finset.sum_apply]
    _ = v i := by rw [Finset.univ_sum_single, h]

/-- The images of the tensor products of components span the image of the product matrix. -/
theorem matrixOperator_mem_of_componentTensor {k l : ℕ}
    (E : (Fin (k * l) → H) →L[ℂ] (Fin (k * l) → H))
    {V : Submodule ℂ (Fin (k * l) → H)} (hV : IsClosed (V : Set (Fin (k * l) → H)))
    (h : ∀ x y, E (μ.componentTensor k l x y) ∈ V) (z : Fin (k * l) → H) : E z ∈ V := by
  rw [← Finset.univ_sum_single z, map_sum]
  refine Submodule.sum_mem _ fun a _ => ?_
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective a
  generalize z (finProdFinEquiv (i, j)) = w
  let S : Submodule ℂ H :=
    V.comap (E.comp (ContinuousLinearMap.single ℂ (fun _ => H) (finProdFinEquiv (i, j))) :
      H →ₗ[ℂ] Fin (k * l) → H)
  have hS : IsClosed (S : Set H) := hV.preimage
    (E.comp (ContinuousLinearMap.single ℂ (fun _ => H) (finProdFinEquiv (i, j)))).continuous
  refine Submodule.topologicalClosure_minimal (t := S) _ (Submodule.span_le.2 ?_) hS
    (by rw [μ.dense_tensor]; trivial)
  rintro _ ⟨⟨v, v'⟩, rfl⟩
  show E (Pi.single (finProdFinEquiv (i, j)) (μ.tensor v v')) ∈ V
  convert h (Pi.single i v) (Pi.single j v') using 2
  funext c
  obtain ⟨⟨c, c'⟩, rfl⟩ := finProdFinEquiv.surjective c
  rw [componentTensor_apply]
  simp only [Pi.single_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
  split_ifs <;> simp_all

/-- **The product of classes of representations is a class of their tensor product**, for the
product of the frames and of the splittings. -/
theorem exists_isProduct_isClassFor [Unique X₁] [Unique X₂] [Unique X]
    (hf : IsHomeomorph f.1) {k l : ℕ} {V : G →* Matrix (Fin k) (Fin k) ℂ}
    {W : G →* Matrix (Fin l) (Fin l) ℂ} {U : G →* Matrix (Fin (k * l)) (Fin (k * l)) ℂ}
    (hU : ∀ g, U g = (V g ⊗ₖ W g).reindex finProdFinEquiv finProdFinEquiv)
    {c : equivariantK0 τ₁.action} {c' : equivariantK0 τ₂.action}
    {p : P₁} {q : P₂} {π : G →* unitary (H₁ →L[ℂ] H₁)} {π' : G →* unitary (H₂ →L[ℂ] H₂)}
    (hc : IsClassFor τ₁ p π V c) (hc' : IsClassFor τ₂ q π' W c') :
    ∃ z, μ.IsProduct c c' z ∧ IsClassFor τ (μ.frame p q) (μ.tensorSplitting π π') U z := by
  obtain ⟨e, T, he, rfl, hT, hr, hV⟩ := hc
  obtain ⟨e', T', he', rfl, hT', hr', hW⟩ := hc'
  rw [matrixOperator_idempotent e p he] at hr
  rw [matrixOperator_idempotent e' q he'] at hr'
  obtain ⟨M, hM₀, hMv, hMt⟩ := μ.exists_map_targetMap_eq_kron hf he he'
  let basis : Fin (k * l) → Fin (e.rank * e'.rank) → H := fun z =>
    μ.componentTensor _ _ (T (Pi.single (finProdFinEquiv.symm z).1 1))
      (T' (Pi.single (finProdFinEquiv.symm z).2 1))
  let T'' : (Fin (k * l) → ℂ) →ₗ[ℂ] Fin (e.rank * e'.rank) → H :=
    Fintype.linearCombination ℂ basis
  have hkey : ∀ v w, T'' (fun z => v (finProdFinEquiv.symm z).1 * w (finProdFinEquiv.symm z).2) =
      μ.componentTensor _ _ (T v) (T' w) := fun v w => by
    conv_rhs => rw [pi_eq_sum_univ' v, pi_eq_sum_univ' w]
    simp only [T'', Fintype.linearCombination_apply, map_sum, LinearMap.sum_apply, map_smul,
      LinearMap.smul_apply, Finset.smul_sum, smul_smul]
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [basis, Equiv.symm_apply_apply, mul_comm]
  have hM : ∀ x y, matrixOperator (μ.frame p q) M (μ.componentTensor _ _ x y) =
      μ.componentTensor _ _ (matrixOperator p e.matrix x) (matrixOperator q e'.matrix y) :=
    μ.matrixOperator_componentTensor fun i j i' j' => hMv i j i' j' p q
  have hsplit : ∀ g z, T'' ((U g).mulVec (Pi.single z 1)) =
      tensorAction (CommutingMaps.prodRep e.rep e'.rep) (μ.tensorSplitting π π') g (basis z) :=
      fun g z => by
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective z
    have h₁ : ∀ g v, tensorAction e.rep π g (T v) = T ((V g).mulVec v) := fun g v =>
      funext fun a => (tensorAction_apply _ _ _ _ _).trans (hV g v a).symm
    have h₂ : ∀ g v, tensorAction e'.rep π' g (T' v) = T' ((W g).mulVec v) := fun g v =>
      funext fun a => (tensorAction_apply _ _ _ _ _).trans (hW g v a).symm
    simp only [basis, Equiv.symm_apply_apply]
    rw [tensorAction_componentTensor, h₁, h₂, ← hkey]
    refine congrArg _ (funext fun z => ?_)
    simp [hU, Matrix.mulVec_single]
  -- the functionals of the two factors give those of the product
  have hinj : Function.Injective T'' := by
    obtain ⟨u, hu⟩ := exists_leftInverse_inner (fun x => by
      rw [← matrixOperator_mul, e.isIdempotentElem.eq]) hT hr
    obtain ⟨u', hu'⟩ := exists_leftInverse_inner (fun x => by
      rw [← matrixOperator_mul, e'.isIdempotentElem.eq]) hT' hr'
    refine Function.HasLeftInverse.injective ⟨fun x z => ∑ a, inner ℂ
      (μ.componentTensor _ _ (u (finProdFinEquiv.symm z).1) (u' (finProdFinEquiv.symm z).2) a)
      (x a), fun v => funext fun z => ?_⟩
    have hpair : ∀ z z', ∑ a, inner ℂ
        (μ.componentTensor _ _ (u (finProdFinEquiv.symm z).1) (u' (finProdFinEquiv.symm z).2) a)
        (basis z' a) = if z' = z then 1 else 0 := fun z z' => by
      obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective z
      obtain ⟨⟨i', j'⟩, rfl⟩ := finProdFinEquiv.surjective z'
      rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
      simp only [basis, componentTensor_apply, μ.inner_tensor, Equiv.symm_apply_apply,
        ← Finset.mul_sum, ← Finset.sum_mul, hu, hu', Pi.single_apply,
        EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
      split_ifs <;> simp_all
    simp only [T'', Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply, inner_sum,
      inner_smul_right]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hpair]
    simp
  have hrange : Set.range T'' = Set.range (matrixOperator (μ.frame p q) M) := by
    have hcl : IsClosed (LinearMap.range T'' : Set (Fin (e.rank * e'.rank) → H)) :=
      Submodule.closed_of_finiteDimensional _
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨v, rfl⟩
      have hb : ∀ z, basis z ∈ LinearMap.range (ContinuousLinearMap.toLinearMap
          (matrixOperator (μ.frame p q) M)) := fun z => by
        obtain ⟨x, hx⟩ : T (Pi.single (finProdFinEquiv.symm z).1 1) ∈
            Set.range (matrixOperator p e.matrix) := hr ▸ ⟨_, rfl⟩
        obtain ⟨y, hy⟩ : T' (Pi.single (finProdFinEquiv.symm z).2 1) ∈
            Set.range (matrixOperator q e'.matrix) := hr' ▸ ⟨_, rfl⟩
        exact ⟨μ.componentTensor _ _ x y, (hM x y).trans (by rw [hx, hy])⟩
      have hm : T'' v ∈ LinearMap.range (ContinuousLinearMap.toLinearMap
          (matrixOperator (μ.frame p q) M)) := by
        rw [Fintype.linearCombination_apply]
        exact Submodule.sum_mem _ fun z _ => Submodule.smul_mem _ _ (hb z)
      exact hm
    · rintro _ ⟨x, rfl⟩
      refine μ.matrixOperator_mem_of_componentTensor _ hcl (fun x y => ?_) x
      obtain ⟨v, hv⟩ : matrixOperator p e.matrix x ∈ Set.range T := hr ▸ ⟨x, rfl⟩
      obtain ⟨w, hw⟩ : matrixOperator q e'.matrix y ∈ Set.range T' := hr' ▸ ⟨y, rfl⟩
      exact ⟨_, (hkey v w).trans (by rw [hv, hw, hM])⟩
  have hact : ∀ g w, T'' ((U g).mulVec w) = tensorAction (CommutingMaps.prodRep e.rep e'.rep)
      (μ.tensorSplitting π π') g (T'' w) := fun g w => by
    have h : T'' ∘ₗ (U g).mulVecLin = ContinuousLinearMap.toLinearMap
        (tensorAction (CommutingMaps.prodRep e.rep e'.rep) (μ.tensorSplitting π π') g) ∘ₗ T'' := by
      refine LinearMap.pi_ext' fun i => LinearMap.ext_ring ?_
      simp only [LinearMap.comp_apply, LinearMap.coe_single, Matrix.mulVecLin_apply, hsplit]
      simp [T'']
    exact LinearMap.congr_fun h w
  refine ⟨_, μ.isProduct_of_productIdempotent hf e e' he he' hMt,
    μ.productIdempotent hf e e' M hMt, T'', hM₀, rfl, hinj, ?_, fun g w z => ?_⟩
  · exact hrange.trans (congrArg Set.range
      (matrixOperator_idempotent (μ.productIdempotent hf e e' M hMt) (μ.frame p q) hM₀)).symm
  · exact (congrFun (hact g w) z).trans (tensorAction_apply _ _ _ _ _)

/-- **The product of classes of representations is a class of their tensor product.** -/
theorem exists_isProduct_isSplitRepresentationClass [Unique X₁] [Unique X₂] [Unique X]
    (hf : IsHomeomorph f.1) {k l : ℕ} {V : G →* Matrix (Fin k) (Fin k) ℂ}
    {W : G →* Matrix (Fin l) (Fin l) ℂ} {U : G →* Matrix (Fin (k * l)) (Fin (k * l)) ℂ}
    (hU : ∀ g, U g = (V g ⊗ₖ W g).reindex finProdFinEquiv finProdFinEquiv)
    {c : equivariantK0 τ₁.action} {c' : equivariantK0 τ₂.action}
    (hc : τ₁.IsSplitRepresentationClass V c) (hc' : τ₂.IsSplitRepresentationClass W c') :
    ∃ z, μ.IsProduct c c' z ∧ τ.IsSplitRepresentationClass U z := by
  obtain ⟨p, π, e, T, hπc, hπ, h⟩ := hc
  obtain ⟨q, π', e', T', hπc', hπ', h'⟩ := hc'
  obtain ⟨z, hz, e'', T'', hz'⟩ := μ.exists_isProduct_isClassFor hf hU ⟨e, T, h⟩ ⟨e', T', h'⟩
  exact ⟨z, hz, _, _, e'', T'', μ.continuous_tensorSplitting hπc hπc', μ.smul_frame_eq hπ hπ', hz'⟩

end CompactOperatorBundle.Pairing

namespace ConjugationTwisting

open CompactOperatorBundle

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

variable {G H P Y Y' Z : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G (Conjugation G) H P}
  [TopologicalSpace Y] [Unique Y] [MulAction G Y] [ContinuousSMul G Y] [T2Space Y]
  [TopologicalSpace Y'] [Unique Y'] [MulAction G Y'] [ContinuousSMul G Y'] [T2Space Y']
  [TopologicalSpace Z] [Unique Z] [MulAction G Z] [ContinuousSMul G Z] [T2Space Z]

/-- **The product of two classes at the unit, brought back to the unit, is a class of the tensor
product of the representations.** -/
theorem exists_isProduct_constSquare (μ : MultiplicationIso τ) {k l : ℕ}
    {V : G →* Matrix (Fin k) (Fin k) ℂ} {W : G →* Matrix (Fin l) (Fin l) ℂ}
    {U : G →* Matrix (Fin (k * l)) (Fin (k * l)) ℂ}
    (hU : ∀ g, U g = (V g ⊗ₖ W g).reindex finProdFinEquiv finProdFinEquiv)
    {cV : equivariantK0 (τ.pullback (Conjugation.oneMap Y)).action}
    {cW : equivariantK0 (τ.pullback (Conjugation.oneMap Y')).action}
    (hV : (τ.pullback (Conjugation.oneMap Y)).IsSplitRepresentationClass V cV)
    (hW : (τ.pullback (Conjugation.oneMap Y')).IsSplitRepresentationClass W cW)
    (e : EquivariantMap G (Y × Y') Z) (he : IsOpenEmbedding e.1) :
    ∃ cP, (constSquare Y Y' μ).IsProduct cV cW cP ∧
      (τ.pullback (Conjugation.oneMap Z)).IsSplitRepresentationClass U
        (τ.pushOpen _ (Conjugation.oneMap Z) e (fun _ => rfl) he cP) := by
  have hV₀ := hV.augmentation_eq_zero
  have hW₀ := hW.augmentation_eq_zero
  have hb := τ.isBundleMap_frameMap (Conjugation.oneMap (Y × Y')) (Conjugation.oneMap Z) e
    fun _ => rfl
  have hh : IsHomeomorph e.1 := ⟨e.1.continuous, he.isOpenMap, he.injective,
    fun z => ⟨default, Subsingleton.elim _ _⟩⟩
  obtain ⟨cP, hcP⟩ := ((constSquare Y Y' μ).existsUnique_isProduct IsHomeomorph.id hV₀ hW₀).exists
  obtain ⟨z, hz, hzU⟩ := ((constSquare Y Y' μ).mapTarget hb (f' := e) fun _ => rfl
    ).exists_isProduct_isSplitRepresentationClass hh hU hV hW
  have hm := hcP.mapTarget hb (f' := e) (fun _ => rfl) he hh
  refine ⟨cP, hcP, ?_⟩
  rw [τ.pushOpen_eq_push _ _ e (fun _ => rfl) he cP, hm.unique hz]
  exact hzU

end ConjugationTwisting

end KTheory

end
