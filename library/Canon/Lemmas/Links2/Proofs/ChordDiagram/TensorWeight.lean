/-
The weight system of a structure tensor on chord diagrams and the official one of a Lie algebra.
-/
import Canon.ChordDiagram.LieWeightSystem
import Canon.Lemmas.Jacobi.TensorColours.Basic

/-!
# Weight systems of structure tensors and of Lie algebras

`Jacobi.tensorChordWeight` is the weight system, on chord diagrams on circles, of an alternating
tensor with the Jacobi identity and of one family of matrices for every circle.  The official
`ChordDiagram.lieWeightSystem` starts from a Lie algebra with an invariant form, an orthonormal
basis and one representation for all circles.  It is the case of equal families of matrices on all
circles: the tensor consists of the structure constants.  With different families on the circles the
weights of the proofs add up to the official weight of the sum of the representations.

## Main definitions

* `Published2.Links.TensorWeight.lieTensor`: the structure constants of a Lie algebra.

## Main statements

* `Published2.Links.TensorWeight.lieWeightSystem_eq`: every official weight system is one of the
  proofs.
* `Published2.Links.TensorWeight.exists_lieWeightSystem_eq`: every one of the proofs, with equal
  matrices on all circles, is official.
* `Published2.Links.TensorWeight.tensorChordWeight_blockDiagonal`: different matrices.
-/

noncomputable section

open Finset ChordDiagram Jacobi

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Published2.Links.TensorWeight

universe u v

variable {K : Type u} [CommRing K] {ι : Type v} [Fintype ι]

section OfLie

variable {L : Type*} [LieRing L] [LieAlgebra K L] {B : LinearMap.BilinForm K L}
  (hB : B.lieInvariant L) {b : Module.Basis ι K L}

variable (B b) in
/-- The structure constants of a Lie algebra with a form in a basis, all three indices below. -/
def lieTensor (i j k : ι) : K := B ⁅b k, b j⁆ (b i)

variable [DecidableEq ι] (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0)

include hb

/-- The coordinates in an orthonormal basis. -/
theorem repr_eq (x : L) (i : ι) : b.repr x i = B x (b i) := by
  conv_rhs => rw [← b.sum_repr x]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hb,
    mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true]

omit [Fintype ι] in
/-- A form with an orthonormal basis is symmetric. -/
theorem form_symm (x y : L) : B x y = B y x := by
  have h : B = B.flip := LinearMap.BilinForm.ext_basis b fun i j => by
    rw [LinearMap.BilinForm.flip_apply, hb, hb]
    exact if_congr eq_comm rfl rfl
  exact congrArg (fun C : LinearMap.BilinForm K L => C x y) h

/-- The form in coordinates. -/
theorem sum_form_mul (x y : L) : ∑ i, B x (b i) * B y (b i) = B x y := by
  conv_rhs => rw [← b.sum_repr y]
  simp only [map_sum, map_smul, smul_eq_mul, repr_eq hb, mul_comm]

/-- The brackets of the basis in terms of the structure constants. -/
theorem sum_lieTensor_smul (i j : ι) : ∑ e, lieTensor B b e j i • b e = ⁅b i, b j⁆ := by
  conv_rhs => rw [← b.sum_repr ⁅b i, b j⁆]
  exact sum_congr rfl fun e _ => by rw [repr_eq hb, lieTensor]

include hB in
/-- The structure constants in an orthonormal basis for an invariant form are alternating and
satisfy the Jacobi identity. -/
theorem isStructureTensor_lieTensor : IsStructureTensor (lieTensor B b) where
  swap12 i j k := by
    have h := hB (b k) (b i) (b j)
    rw [lieTensor, lieTensor, h, form_symm hb]
  swap23 i j k := by
    rw [lieTensor, lieTensor, ← lie_skew, map_neg, LinearMap.neg_apply]
  jacobi i j k l := by
    have h (x y z w : L) : B ⁅x, y⁆ ⁅z, w⁆ = -B y ⁅x, ⁅z, w⁆⁆ := hB x y _
    simp only [lieTensor, sum_form_mul hb, h, ← neg_add, ← map_add]
    congr 2
    rw [← lie_skew (b l) (b j), lie_neg, leibniz_lie (b j) (b l) (b k),
      ← lie_skew (b k) ⁅b j, b l⁆]
    abel

variable {V N : Type*} [AddCommGroup V] [Module K V] [Fintype N] [DecidableEq N]
  (v : Module.Basis N K V) (ρ : L →ₗ⁅K⁆ Module.End K V)

/-- The matrices of a representation, the same for every site, have the commutators given by the
structure constants. -/
theorem isTensorFamily_toMatrix {S : Type} [Fintype S] :
    IsTensorFamily (lieTensor B b) fun (_ : S) i => LinearMap.toMatrixAlgEquiv v (ρ (b i)) := by
  intro _ i j
  simp only [← map_smul, ← map_sum, sum_lieTensor_smul hb, LieHom.map_lie, ← map_mul, ← map_sub,
    Ring.lie_def]

/-- The official weight system of a Lie algebra with an invariant form, an orthonormal basis and a
representation on a module with a finite basis is the weight system of the proofs for the structure
constants and the matrices of the representation, the same on every circle. -/
theorem lieWeightSystem_eq (p : ℕ) :
    lieWeightSystem B hB b hb ρ p = tensorChordWeight (isStructureTensor_lieTensor hB hb)
      (isTensorFamily_toMatrix hb v ρ) := by
  refine Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun D => LinearMap.ext_ring ?_)
  obtain ⟨w, hw, rfl⟩ := D.exists_mk
  refine Eq.trans ?_ (tensorChordWeight_of _ _ hw rfl).symm
  refine (Finsupp.linearCombination_single K 1 (OnCircles.mk w hw)).trans ?_
  rw [one_smul]
  refine (OnCircles.lift_mk _ (fun u r _ => lieStateSum_rotate _ _ u r)
    (fun u f _ hf => lieStateSum_map _ _ u f hf) hw).trans ?_
  rw [lieStateSum_eq _ _ w rfl]
  refine sum_congr rfl fun σ _ => prod_congr rfl fun c _ => ?_
  rw [LinearMap.trace_eq_matrix_trace K v]
  refine congrArg Matrix.trace ((map_list_prod (LinearMap.toMatrixAlgEquiv v) _).trans ?_)
  rw [stateOps, stateFamily, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun a _ => ?_)
  simp only [Function.comp_apply]
  split_ifs
  · rfl
  · exact map_one _

end OfLie

section OfTensor

variable (f : ι → ι → ι → K)

/-- The bracket with the structure constants `f` on the vectors with coordinates in `ι`. -/
def tensorBracket : (ι → K) →ₗ[K] (ι → K) →ₗ[K] (ι → K) :=
  LinearMap.mk₂ K (fun x y e => ∑ i, ∑ j, f e j i * (x i * y j))
    (fun x x' y => funext fun e => by simp [add_mul, mul_add, sum_add_distrib])
    (fun c x y => funext fun e => by
      simp only [Pi.smul_apply, smul_eq_mul, mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring)
    (fun x y y' => funext fun e => by simp [mul_add, sum_add_distrib])
    (fun c x y => funext fun e => by
      simp only [Pi.smul_apply, smul_eq_mul, mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring)

/-- The coordinates of a bracket. -/
theorem tensorBracket_apply (x y : ι → K) (e : ι) :
    tensorBracket f x y e = ∑ i, ∑ j, f e j i * (x i * y j) :=
  rfl

variable {f}

/-- The bracket of a vector with itself is zero. -/
theorem tensorBracket_self (hf : IsStructureTensor f) (h0 : ∀ i j, f i j j = 0) (x : ι → K) :
    tensorBracket f x x = 0 := by
  classical
  ext e
  rw [tensorBracket_apply, ← sum_product', Pi.zero_apply]
  refine sum_involution (fun q _ => q.swap) (fun q _ => ?_) (fun q _ h => ?_)
    (fun _ _ => mem_univ _) fun q _ => q.swap_swap
  · rw [Prod.fst_swap, Prod.snd_swap, hf.swap23 e q.1 q.2]
    ring
  · intro h'
    refine h ?_
    have : q.2 = q.1 := congrArg Prod.fst h'
    rw [this, h0, zero_mul]

variable [DecidableEq ι]

/-- The bracket with a coordinate vector on the left. -/
theorem tensorBracket_single_left (i : ι) (w : ι → K) (g : ι) :
    tensorBracket f (Pi.single i 1) w g = ∑ e, f g e i * w e := by
  rw [tensorBracket_apply, sum_eq_single i (fun j _ h => by simp [h]) (by simp)]
  simp

/-- The bracket with a coordinate vector on the right. -/
theorem tensorBracket_single_right (w : ι → K) (i : ι) (g : ι) :
    tensorBracket f w (Pi.single i 1) g = ∑ e, f g i e * w e := by
  rw [tensorBracket_apply]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_eq_single i (fun j _ h => by simp [h]) (by simp)]
  simp

/-- The bracket of two coordinate vectors. -/
theorem tensorBracket_single_single (i j : ι) :
    tensorBracket f (Pi.single i 1) (Pi.single j 1) = fun g => f g j i := by
  ext g
  rw [tensorBracket_single_left, sum_eq_single j (fun j _ h => by simp [h]) (by simp)]
  simp

/-- The Jacobi identity. -/
theorem tensorBracket_leibniz (hf : IsStructureTensor f) (x y z : ι → K) :
    tensorBracket f x (tensorBracket f y z) =
      tensorBracket f (tensorBracket f x y) z + tensorBracket f y (tensorBracket f x z) := by
  set b := Pi.basisFun K ι
  refine LinearMap.congr_fun (f := (tensorBracket f).flip (tensorBracket f y z))
    (g := (tensorBracket f).flip z ∘ₗ (tensorBracket f).flip y +
      tensorBracket f y ∘ₗ (tensorBracket f).flip z) (b.ext fun i => ?_) x
  refine LinearMap.congr_fun (f := tensorBracket f (b i) ∘ₗ (tensorBracket f).flip z)
    (g := (tensorBracket f).flip z ∘ₗ tensorBracket f (b i) +
      (tensorBracket f).flip (tensorBracket f (b i) z)) (b.ext fun j => ?_) y
  refine LinearMap.congr_fun (f := tensorBracket f (b i) ∘ₗ tensorBracket f (b j))
    (g := tensorBracket f (tensorBracket f (b i) (b j)) +
      tensorBracket f (b j) ∘ₗ tensorBracket f (b i)) (b.ext fun k => ?_) z
  ext g
  simp only [LinearMap.comp_apply, LinearMap.add_apply, Pi.add_apply, b, Pi.basisFun_apply,
    tensorBracket_single_single]
  simp only [tensorBracket_single_left, tensorBracket_single_right]
  have h := congrArg Neg.neg (hf.jacobi k j g i)
  rw [← sum_add_distrib, ← sum_neg_distrib, ← sum_neg_distrib] at h
  rw [← sum_add_distrib]
  refine (sum_congr rfl fun e _ => ?_).trans (h.trans (sum_congr rfl fun e _ => ?_))
  · rw [hf.swap12 e g i]
    ring
  · rw [hf.swap23 g e k, hf.swap12 e g k, hf.swap23 e g k, hf.swap12 e g j]
    ring

omit [DecidableEq ι] in
/-- The vectors with coordinates in `ι` are a Lie ring. -/
@[instance_reducible]
def tensorLieRing (hf : IsStructureTensor f) (h0 : ∀ i j, f i j j = 0) : LieRing (ι → K) where
  bracket x y := tensorBracket f x y
  add_lie x y z := LinearMap.map_add₂ _ x y z
  lie_add x := map_add (tensorBracket f x)
  lie_self := tensorBracket_self hf h0
  leibniz_lie x y z := by
    classical
    exact tensorBracket_leibniz hf x y z

omit [DecidableEq ι] in
/-- The vectors with coordinates in `ι` are a Lie algebra. -/
@[instance_reducible]
def tensorLieAlgebra (hf : IsStructureTensor f) (h0 : ∀ i j, f i j j = 0) :
    @LieAlgebra K (ι → K) _ (tensorLieRing hf h0) :=
  letI := tensorLieRing hf h0
  { lie_smul := fun c x => map_smul (tensorBracket f x) c }

omit [DecidableEq ι] in
/-- Matrices with the commutators given by the tensor represent the brackets. -/
theorem sum_tensorBracket_smul {N : Type*} [Fintype N] [DecidableEq N] {Y : ι → Matrix N N K}
    (hY : IsTensorFamily f fun _ : Unit => Y) (x y : ι → K) :
    ∑ e, tensorBracket f x y e • Y e =
      (∑ i, x i • Y i) * (∑ j, y j • Y j) - (∑ j, y j • Y j) * ∑ i, x i • Y i := by
  simp only [tensorBracket_apply, sum_smul, sum_mul_sum, smul_mul_smul_comm]
  rw [sum_comm (f := fun j i => (y j * x i) • (Y j * Y i)), ← sum_sub_distrib, sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_sub_distrib, sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_comm (y j), ← smul_sub, ← hY () i j, smul_sum]
  exact sum_congr rfl fun e _ => by rw [smul_smul, mul_comm]

/-- The weight system of a structure tensor depends on the tensor and the matrices only. -/
theorem tensorChordWeight_congr {f' : ι → ι → ι → K} {p : ℕ} {J : Fin p → Type*}
    [∀ s, Fintype (J s)] [∀ s, DecidableEq (J s)] {X X' : ∀ s, ι → Matrix (J s) (J s) K}
    (hf : IsStructureTensor f) (hf' : IsStructureTensor f') (hX : IsTensorFamily f X)
    (hX' : IsTensorFamily f' X') (h : f' = f) (h' : X' = X) :
    tensorChordWeight hf' hX' = tensorChordWeight hf hX := by
  subst h h'
  rfl

/-- The weight system of the proofs for a tensor `f` with `f i j j = 0` and one family `Y` of
matrices, the same on every circle, is the official weight system of a Lie algebra with an
orthonormal basis whose structure constants are `f` and of the representation with the matrices `Y`.
The condition on `f` follows from the skew symmetry if `2` is no zero divisor. -/
theorem exists_lieWeightSystem_eq (hf : IsStructureTensor f) (h0 : ∀ i j, f i j j = 0)
    {N : Type*} [Fintype N] [DecidableEq N] {Y : ι → Matrix N N K}
    (hY : IsTensorFamily f fun _ : Unit => Y) (p : ℕ) :
    ∃ (L : Type max v u) (_ : LieRing L) (_ : LieAlgebra K L) (B : LinearMap.BilinForm K L)
      (hB : B.lieInvariant L) (b : Module.Basis ι K L)
      (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0)
      (ρ : L →ₗ⁅K⁆ Module.End K (N → K)),
      (∀ i j k, B ⁅b k, b j⁆ (b i) = f i j k) ∧ (∀ i, ρ (b i) = Matrix.toLinAlgEquiv' (Y i)) ∧
        lieWeightSystem B hB b hb ρ p = tensorChordWeight hf fun _ : Fin p => hY () := by
  let := tensorLieRing hf h0
  let := tensorLieAlgebra hf h0
  let B : LinearMap.BilinForm K (ι → K) := dotProductBilin K K
  have hBa : ∀ x y, B x y = x ⬝ᵥ y := fun _ _ => rfl
  have hbr : ∀ x y : ι → K, ⁅x, y⁆ = tensorBracket f x y := fun _ _ => rfl
  have hb : ∀ i j, B (Pi.basisFun K ι i) (Pi.basisFun K ι j) = if i = j then 1 else 0 :=
    fun i j => by simp [hBa, Pi.single_apply, eq_comm]
  have hB : B.lieInvariant (ι → K) := by
    intro x y z
    simp only [hBa, hbr, dotProduct, tensorBracket_apply, sum_mul, mul_sum]
    refine sum_comm.trans (Eq.trans ?_ (congrArg Neg.neg sum_comm))
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i _ => sum_comm.trans ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun e _ => ?_
    rw [hf.swap12 e j i]
    ring
  let ρ : (ι → K) →ₗ⁅K⁆ Module.End K (N → K) :=
    { toFun := fun x => Matrix.toLinAlgEquiv' (∑ i, x i • Y i)
      map_add' := fun x y => by simp [add_smul, sum_add_distrib]
      map_smul' := fun c x => by simp [mul_smul, smul_sum]
      map_lie' := fun {x y} => by
        rw [hbr, sum_tensorBracket_smul hY, map_sub, map_mul, map_mul, Ring.lie_def] }
  have hρ : ∀ i, ρ (Pi.basisFun K ι i) = Matrix.toLinAlgEquiv' (Y i) := fun i =>
    congrArg Matrix.toLinAlgEquiv' (by simp [Pi.single_apply])
  have hst : ∀ i j k, B ⁅Pi.basisFun K ι k, Pi.basisFun K ι j⁆ (Pi.basisFun K ι i) = f i j k :=
    fun i j k => by simp [hBa, hbr, tensorBracket_single_single]
  refine ⟨ι → K, inferInstance, inferInstance, B, hB, Pi.basisFun K ι, hb, ρ, hst, hρ, ?_⟩
  rw [lieWeightSystem_eq hB hb (Pi.basisFun K N) ρ]
  refine tensorChordWeight_congr _ _ _ _ ?_ ?_
  · funext i j k
    exact hst i j k
  · funext s i
    rw [hρ]
    exact LinearMap.toMatrixAlgEquiv_toLinAlgEquiv (Pi.basisFun K N) (Y i)

end OfTensor

section Colours

variable {f : ι → ι → ι → K} (hf : IsStructureTensor f) {J : Type} [Fintype J] [DecidableEq J]
  {N : J → Type*} [∀ j, Fintype (N j)] [∀ j, DecidableEq (N j)]
  {X : ∀ j, ι → Matrix (N j) (N j) K} (hX : IsTensorFamily f X)

include hX in
omit [∀ j, DecidableEq (N j)] in
/-- The matrices of the sum of representations have the commutators given by the tensor. -/
theorem isTensorFamily_blockDiagonal :
    IsTensorFamily f fun (_ : Unit) i => Matrix.blockDiagonal' fun j => X j i := by
  intro _ a b
  rw [← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_sub]
  simp only [← Matrix.blockDiagonal'_smul]
  refine (map_sum (Matrix.blockDiagonal'AddMonoidHom N N K) _ _).symm.trans
    (congrArg Matrix.blockDiagonal' (funext fun j => ?_))
  rw [Finset.sum_apply]
  exact hX j a b

/-- The trace of a product of block diagonal matrices is the sum of the traces in the blocks. -/
theorem trace_prod_blockDiagonal (l : List (∀ j, Matrix (N j) (N j) K)) :
    Matrix.trace (l.map Matrix.blockDiagonal').prod =
      ∑ j, Matrix.trace (l.map fun A => A j).prod := by
  have h := map_list_prod (Matrix.blockDiagonal'RingHom N K) l
  refine (congrArg Matrix.trace h.symm).trans ((Matrix.trace_blockDiagonal' _).trans ?_)
  exact sum_congr rfl fun j _ => congrArg Matrix.trace (Pi.list_prod_apply j l)

/-- With different matrices on the circles the weights of the proofs are the parts of the weight of
the sum of the representations: this weight, the same representation being on every circle, is the
sum over all ways to give one of the representations to every circle. -/
theorem tensorChordWeight_blockDiagonal [DecidableEq ι] (p : ℕ) :
    (tensorChordWeight hf fun _ : Fin p => isTensorFamily_blockDiagonal hX ()) =
      ∑ κ : Fin p → J, tensorChordWeight hf fun s => hX (κ s) := by
  refine Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun D => LinearMap.ext_ring ?_)
  obtain ⟨w, hw, rfl⟩ := D.exists_mk
  refine (tensorChordWeight_of _ _ hw rfl).trans (Eq.trans ?_ (LinearMap.sum_apply _ _ _).symm)
  refine Eq.trans ?_ (sum_congr rfl fun κ _ => (tensorChordWeight_of _ _ hw rfl).symm)
  rw [sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  refine Eq.trans (prod_congr rfl fun c _ => ?_) (Fintype.prod_sum fun c j => Matrix.trace
    ((w c).map fun a => if h : a ∈ (flat w).toFinset then X j (σ ⟨a, h⟩) else 1).prod)
  refine Eq.trans (congrArg (fun l => Matrix.trace (List.prod l)) ?_)
    ((trace_prod_blockDiagonal ((w c).map fun a j =>
      if h : a ∈ (flat w).toFinset then X j (σ ⟨a, h⟩) else 1)).trans
        (sum_congr rfl fun j _ => by rw [List.map_map]; rfl))
  rw [List.map_map]
  refine List.map_congr_left fun a _ => ?_
  simp only [Function.comp_apply]
  split_ifs
  · rfl
  · exact Matrix.blockDiagonal'_one.symm

end Colours

end Published2.Links.TensorWeight

end
