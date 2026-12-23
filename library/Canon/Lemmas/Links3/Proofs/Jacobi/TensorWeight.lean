/-
The weight system of a structure tensor and the weight system of a Lie algebra on Jacobi diagrams.
-/
import Canon.Lemmas.Jacobi.TensorColours.Basic
import Canon.Published3.Jacobi.LieWeight

/-!
# The weight system of a structure tensor on Jacobi diagrams

The proofs form a weight system from an alternating tensor with the Jacobi identity and from
matrices whose commutators are given by the tensor.  These are the structure constants of a Lie
algebra in an orthonormal basis for an invariant form, and the matrices of representations.  The
value of the official weight system is a matrix; the weight system of the proofs is its trace.

## Main results

* `Published3.Links.TensorWeight.tensorWeight_eq_trace`: the weight system of the proofs for the
  structure tensor of a Lie algebra and the matrices of representations.
* `Published3.Links.TensorWeight.exists_lieAlgebra`: all alternating tensors and all matrices of the
  proofs are of this form.
* `Published3.Links.TensorWeight.exists_tensorWeight_eq_trace`: so each weight system of the proofs
  is the trace of an official one.
-/

noncomputable section

universe u v

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Published3.Links.TensorWeight

open Jacobi

variable {K : Type u} [CommRing K] {ι : Type v} [Fintype ι] {S : Type} {κ : S → SiteKind}
  {n : S → Type*} [∀ s, Fintype (n s)]

section Bracket

/-- The bracket whose structure tensor `-⟨[e_x, e_y], e_z⟩`, with the sign of `lieWeight`, is `f` if
`f` alternates: the component of `[e_x, e_y]` at `e_z` is `f z y x`, which is then `-f x y z`. -/
def bracket (f : ι → ι → ι → K) : (ι → K) →ₗ[K] (ι → K) →ₗ[K] ι → K :=
  (Pi.basisFun K ι).constr K fun x => (Pi.basisFun K ι).constr K fun y z => f z y x

/-- The bracket of two elements of the standard basis. -/
theorem bracket_basisFun (f : ι → ι → ι → K) (x y : ι) :
    bracket f (Pi.basisFun K ι x) (Pi.basisFun K ι y) = ∑ z, f z y x • Pi.basisFun K ι z := by
  rw [bracket, Module.Basis.constr_basis, Module.Basis.constr_basis]
  exact ((Pi.basisFun K ι).sum_repr fun z => f z y x).symm

variable {f : ι → ι → ι → K} (hf : IsStructureTensor f)
include hf

/-- The bracket of an element with itself. -/
theorem bracket_self (h : ∀ x y, f x y y = 0) (x : ι → K) : bracket f x x = 0 := by
  have h1 : bracket f x x = ∑ p : ι × ι, (x p.1 * x p.2) • fun z => f z p.2 p.1 := by
    rw [bracket, Module.Basis.constr_apply_fintype, LinearMap.sum_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [LinearMap.smul_apply, Module.Basis.constr_apply_fintype, Finset.smul_sum]
    exact Finset.sum_congr rfl fun c _ => smul_smul _ _ _
  rw [h1]
  refine Finset.sum_involution (fun p _ => p.swap) (fun p _ => ?_) (fun p _ hp h2 => hp ?_)
    (fun p _ => Finset.mem_univ _) fun p _ => p.swap_swap
  · rw [Prod.fst_swap, Prod.snd_swap, mul_comm (x p.2), ← smul_add]
    refine smul_eq_zero_of_right _ (funext fun z => ?_)
    exact (congrArg (_ + ·) (hf.swap23 z p.2 p.1)).trans (add_neg_cancel _)
  · rw [show p.1 = p.2 from (congrArg Prod.snd h2 :)]
    exact smul_eq_zero_of_right _ (funext fun z => h z _)

/-- The Leibniz rule for the bracket. -/
theorem bracket_leibniz (x y z : ι → K) :
    bracket f x (bracket f y z) = bracket f (bracket f x y) z + bracket f y (bracket f x z) := by
  suffices h : (bracket f).flip (bracket f y z) =
      (bracket f).flip z ∘ₗ (bracket f).flip y + bracket f y ∘ₗ (bracket f).flip z from
    LinearMap.congr_fun h x
  refine (Pi.basisFun K ι).ext fun a => ?_
  suffices h : bracket f (Pi.basisFun K ι a) ∘ₗ (bracket f).flip z =
      (bracket f).flip z ∘ₗ bracket f (Pi.basisFun K ι a) +
        (bracket f).flip (bracket f (Pi.basisFun K ι a) z) from LinearMap.congr_fun h y
  refine (Pi.basisFun K ι).ext fun c => ?_
  suffices h : bracket f (Pi.basisFun K ι a) ∘ₗ bracket f (Pi.basisFun K ι c) =
      bracket f (bracket f (Pi.basisFun K ι a) (Pi.basisFun K ι c)) +
        bracket f (Pi.basisFun K ι c) ∘ₗ bracket f (Pi.basisFun K ι a) from LinearMap.congr_fun h z
  refine (Pi.basisFun K ι).ext fun d => ?_
  simp only [LinearMap.comp_apply, LinearMap.add_apply, bracket_basisFun, map_sum, map_smul,
    LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun e h => (f e c a * f h d e) • Pi.basisFun K ι h),
    Finset.sum_comm (f := fun e h => (f e d a * f h e c) • Pi.basisFun K ι h)]
  simp only [← Finset.sum_smul, ← Finset.sum_add_distrib, ← add_smul]
  refine Finset.sum_congr rfl fun h _ => congrArg (· • _) ?_
  have h1 (x y z : ι) : f x y z = f y z x := by rw [hf.swap12 y x z, hf.swap23 y x z]
  have h2 (e : ι) : f e c a * f h d e = f e d h * f e a c := by
    rw [h1 h d e, h1 d e h, hf.swap23 e a c, hf.swap23 e d h]
    ring
  simp only [h2, h1 h _ a, h1 h _ c]
  rw [hf.jacobi d c a h, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun e _ => add_comm _ _

end Bracket

variable [DecidableEq ι] [∀ s, DecidableEq (n s)]

/-- **Structure constants.** An alternating tensor with the Jacobi identity is the structure tensor
of a Lie algebra with an invariant form and an orthonormal basis, and matrices whose commutators are
given by the tensor are those of representations.  The last two indices are required to alternate,
which follows from the change of sign unless `2` is a divisor of zero. -/
theorem exists_lieAlgebra {f : ι → ι → ι → K} (hf : IsStructureTensor f) (h : ∀ x y, f x y y = 0)
    {X : ∀ s, ι → Matrix (n s) (n s) K} (hX : IsTensorFamily f X) :
    ∃ (L : Type (max u v)) (_ : LieRing L) (_ : LieAlgebra K L) (B : LinearMap.BilinForm K L)
      (b : Module.Basis ι K L) (ρ : ∀ s, L →ₗ⁅K⁆ Matrix (n s) (n s) K), B.lieInvariant L ∧
      (∀ i j, B (b i) (b j) = if i = j then 1 else 0) ∧
      (∀ x y z, -B ⁅b x, b y⁆ (b z) = f x y z) ∧ ∀ s a, ρ s (b a) = X s a := by
  let i₁ : LieRing (ι → K) :=
    { (inferInstance : AddCommGroup (ι → K)) with
      bracket := fun x y => bracket f x y
      add_lie := fun x y z => LinearMap.congr_fun (map_add (bracket f) x y) z
      lie_add := fun x y z => map_add _ _ _
      lie_self := bracket_self hf h
      leibniz_lie := bracket_leibniz hf }
  let i₂ : LieAlgebra K (ι → K) :=
    { (inferInstance : Module K (ι → K)) with
      lie_smul := fun t x y => map_smul _ _ _ }
  have hB (x y z : ι) : (Pi.basisFun K ι).toDual ⁅Pi.basisFun K ι x, Pi.basisFun K ι y⁆
      (Pi.basisFun K ι z) = f z y x := by
    rw [show ⁅Pi.basisFun K ι x, Pi.basisFun K ι y⁆ = ∑ z, f z y x • Pi.basisFun K ι z from
      bracket_basisFun f x y, map_sum, LinearMap.sum_apply]
    simp only [map_smul, LinearMap.smul_apply, Module.Basis.toDual_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  refine ⟨ι → K, i₁, i₂, (Pi.basisFun K ι).toDual, Pi.basisFun K ι, fun s =>
    { (Pi.basisFun K ι).constr K (X s) with
      map_lie' := fun {x y} => ?_ }, fun x y z => ?_, Module.Basis.toDual_apply _, fun x y z => ?_,
    fun s a => (Pi.basisFun K ι).constr_basis K (X s) a⟩
  · let φ := (Pi.basisFun K ι).constr K (X s)
    suffices h : (bracket f).compr₂ φ = (LinearMap.mul K (Matrix (n s) (n s) K)).compl₁₂ φ φ -
        (LinearMap.mul K (Matrix (n s) (n s) K)).flip.compl₁₂ φ φ from LinearMap.congr_fun₂ h x y
    refine LinearMap.ext_basis (Pi.basisFun K ι) (Pi.basisFun K ι) fun a c => ?_
    refine (congrArg φ (bracket_basisFun f a c)).trans ?_
    rw [map_sum]
    simp only [map_smul, LinearMap.sub_apply, LinearMap.compl₁₂_apply, LinearMap.flip_apply,
      LinearMap.mul_apply', φ, Module.Basis.constr_basis]
    exact hX s a c
  · let β := (Pi.basisFun K ι).toDual
    suffices h : β.flip z ∘ₗ (bracket f).flip y = -(β y ∘ₗ (bracket f).flip z) from
      LinearMap.congr_fun h x
    refine (Pi.basisFun K ι).ext fun a => ?_
    suffices h : β ∘ₗ bracket f (Pi.basisFun K ι a) = -β.compl₂ (bracket f (Pi.basisFun K ι a)) from
      LinearMap.congr_fun₂ h y z
    refine LinearMap.ext_basis (Pi.basisFun K ι) (Pi.basisFun K ι) fun c d => ?_
    refine ((hB a c d).trans (hf.swap12 c d a)).trans (congrArg (-·) ?_)
    rw [LinearMap.compl₂_apply, bracket_basisFun, map_sum]
    simp only [map_smul, β, Module.Basis.toDual_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
  · rw [hB, hf.swap12 y z x, hf.swap23 y x z, hf.swap12 x y z, neg_neg, neg_neg]

variable {L : Type*} [LieRing L] [LieAlgebra K L] (B : LinearMap.BilinForm K L)
  (hB : B.lieInvariant L) (b : Module.Basis ι K L)
  (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0)

include hB hb in
/-- The commutators of the matrices of representations are given by the structure tensor. -/
theorem isTensorFamily (ρ : ∀ s, L →ₗ⁅K⁆ Matrix (n s) (n s) K) :
    IsTensorFamily (fun x y z => -B ⁅b x, b y⁆ (b z)) fun s a => ρ s (b a) :=
  fun s x y => LieWeight.sum_smul_map b hB hb (ρ s) x y

variable [Fintype S] [DecidableEq {s // κ s = .interval}]

omit [∀ s, DecidableEq (n s)] in
/-- The product of the traces of the matrices at all components, as a sum over the entries on the
diagonals at the intervals. -/
theorem sum_prod_skeletonValue (M : ∀ s, Matrix (n s) (n s) K) :
    ∑ i : ∀ s : {s // κ s = .interval}, n s, ∏ s, skeletonValue K i i s (M s) =
      ∏ s, (M s).trace := by
  simp only [← Fintype.prod_subtype_mul_prod_subtype fun s => κ s = .interval]
  have h1 (i : ∀ s : {s // κ s = .interval}, n s) (s : {s // κ s = .interval}) :
      skeletonValue K i i s.1 (M s.1) = M s.1 (i s) (i s) := by
    rw [skeletonValue, dif_pos s.2]
    rfl
  have h2 (i : ∀ s : {s // κ s = .interval}, n s) (s : {s // κ s ≠ .interval}) :
      skeletonValue K i i s.1 (M s.1) = (M s.1).trace := by
    rw [skeletonValue, dif_neg s.2]
    rfl
  simp only [h1, h2, ← Finset.sum_mul]
  exact congrArg (· * _) (Fintype.prod_sum fun (s : {s // κ s = .interval}) j => M s.1 j j).symm

variable (hκ : ∀ s, κ s = .interval ∨ κ s = .circle)

/-- **The weight system on Jacobi diagrams.** For the structure tensor of a Lie algebra and the
matrices of representations the weight system of the proofs is the trace of the official one. -/
theorem tensorWeight_eq_trace (ρ : ∀ s, L →ₗ⁅K⁆ Matrix (n s) (n s) K) (D : TangleSpace K κ) :
    tensorWeight (LieWeight.isStructureTensor b hB hb) (isTensorFamily B hB b hb ρ) κ hκ D =
      (lieWeight B hB b hb hκ ρ D).trace := by
  suffices h : tensorWeight (LieWeight.isStructureTensor b hB hb) (isTensorFamily B hB b hb ρ) κ
      hκ = Matrix.traceLinearMap _ K K ∘ₗ lieWeight B hB b hb hκ ρ from LinearMap.congr_fun h D
  refine TangleSpace.hom_ext fun D => ?_
  rw [tensorWeight_of, LinearMap.comp_apply, Matrix.traceLinearMap_apply, Matrix.trace]
  simp only [lieWeight, LinearMap.comp_apply, LinearEquiv.coe_coe, Matrix.coe_ofLinearEquiv,
    Matrix.diag_apply, Matrix.of_apply, LinearMap.pi_apply, TangleSpace.tensorLift_of,
    TangleDiagram.tensorSum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.mul_sum, sum_prod_skeletonValue]
  rfl

/-- **All weight systems of the proofs** for alternating tensors are traces of official ones. -/
theorem exists_tensorWeight_eq_trace {f : ι → ι → ι → K} (hf : IsStructureTensor f)
    (h : ∀ x y, f x y y = 0) {X : ∀ s, ι → Matrix (n s) (n s) K} (hX : IsTensorFamily f X) :
    ∃ (L : Type (max u v)) (_ : LieRing L) (_ : LieAlgebra K L) (B : LinearMap.BilinForm K L)
      (hB : B.lieInvariant L) (b : Module.Basis ι K L)
      (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0)
      (ρ : ∀ s, L →ₗ⁅K⁆ Matrix (n s) (n s) K),
      ∀ D, tensorWeight hf hX κ hκ D = (lieWeight B hB b hb hκ ρ D).trace := by
  obtain ⟨L, _, _, B, b, ρ, hB, hb, h1, h2⟩ := exists_lieAlgebra hf h hX
  obtain rfl : (fun x y z => -B ⁅b x, b y⁆ (b z)) = f :=
    funext fun x => funext fun y => funext fun z => h1 x y z
  obtain rfl : (fun s a => ρ s (b a)) = X := funext fun s => funext fun a => h2 s a
  exact ⟨L, _, _, B, hB, b, hb, ρ, tensorWeight_eq_trace B hB b hb hκ ρ⟩

end Published3.Links.TensorWeight

end
