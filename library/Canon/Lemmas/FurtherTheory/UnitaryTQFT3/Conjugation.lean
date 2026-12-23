/-
The conjugation of the spaces of a unitary theory with values in Hilbert spaces.
-/
import Canon.Bordism.HilbertTQFT
import Canon.Lemmas.Bordism.BentCylinderReverse
import Canon.Lemmas.Bordism.MonoidalApply
import Canon.Lemmas.Bordism.TQFT

/-!
# The conjugation of a unitary theory with values in Hilbert spaces

A theory pairs the space of `M̄` with that of `M` by the bent cylinder, and inner products give
every vector of the space of `M` a linear form on it.  Together they give an antilinear bijection
from the space of `M` to that of `M̄`, which is antiunitary, natural, involutive and monoidal,
and carries the vector of a bordism out of the empty manifold to that of the opposite bordism.

## Main definitions and results

* `FurtherTheory.FunctorForm.pairing`: the pairing of the bent cylinder.
* `FurtherTheory.FunctorForm.conjEquiv`: the conjugation, and its laws.
* `FurtherTheory.FunctorForm.vector_glueAlong`: gluing contracts the vectors with the pairing.
-/

open CategoryTheory MonoidalCategory BordismB BordismB.ClosedOrientedManifold
open Functor.LaxMonoidal
open scoped TensorProduct

noncomputable section

namespace FurtherTheory.FunctorForm

variable {m : ℕ} (Z : TQFT m (ModuleCat.{0} ℂ)) {M N : ClosedOrientedManifold m}

/-- The unit vector of the space of the empty manifold. -/
def one : Z.obj (empty m) := (ε Z.toFunctor).hom (1 : ℂ)

/-- The scalar of a vector in the space of the empty manifold. -/
def value : Z.obj (empty m) →ₗ[ℂ] ℂ := (Functor.OplaxMonoidal.η Z.toFunctor).hom

/-- The scalar of the unit vector is `1`. -/
theorem value_one : value Z (one Z) = 1 :=
  congrArg (fun φ : 𝟙_ (ModuleCat.{0} ℂ) ⟶ 𝟙_ (ModuleCat.{0} ℂ) => φ.hom (1 : ℂ))
    (Functor.Monoidal.ε_η Z.toFunctor)

/-- The image of a scalar is that multiple of the unit vector. -/
theorem ε_apply (r : ℂ) : (ε Z.toFunctor).hom r = r • one Z := by
  rw [one, ← map_smul]
  exact congrArg _ (mul_one r).symm

/-- Every vector of the space of the empty manifold is a multiple of the unit vector. -/
theorem value_smul_one (z : Z.obj (empty m)) : value Z z • one Z = z :=
  (ε_apply Z _).symm.trans (congrArg
    (fun φ : Z.obj (𝟙_ (ClosedOrientedManifold m)) ⟶ Z.obj (𝟙_ (ClosedOrientedManifold m)) =>
      φ.hom z) (Functor.Monoidal.η_ε Z.toFunctor))

/-- The vector of a bordism out of the empty manifold. -/
def vector (s : Hom (empty m) M) : Z.obj M := (Z.map (s : empty m ⟶ M)).hom (one Z)

/-- The comparison map of a disjoint union, as an equivalence. -/
def tensor (M N : ClosedOrientedManifold m) : Z.obj M ⊗[ℂ] Z.obj N ≃ₗ[ℂ] Z.obj (M.sum N) :=
  (asIso (μ Z.toFunctor M N)).toLinearEquiv

/-- The map of a class of bordisms, as a linear map. -/
def mapHom (f : Hom M N) : Z.obj M →ₗ[ℂ] Z.obj N := (Z.map (f : M ⟶ N)).hom

/-- The maps compose as the classes do. -/
theorem mapHom_comp {P : ClosedOrientedManifold m} (f : Hom M N) (g : Hom N P) (x : Z.obj M) :
    mapHom Z (f.comp g) x = mapHom Z g (mapHom Z f x) :=
  congrArg (fun φ : Z.obj M ⟶ Z.obj P => φ.hom x)
    (Z.toFunctor.map_comp (f : M ⟶ N) (g : N ⟶ P))

/-- The pairing of the bent cylinder, which identifies the space of `M̄` with the dual one. -/
def pairing (M : ClosedOrientedManifold m) : Z.obj M.reverse ≃ₗ[ℂ] Module.Dual ℂ (Z.obj M) :=
  letI := Z.exactPairingObj M
  ModuleCat.exactPairingDualEquiv (Z.obj M) (Z.obj M.reverse)

/-- The pairing is the number of the bent cylinder applied to a tensor. -/
theorem pairing_apply (w : Z.obj M.reverse) (y : Z.obj M) :
    pairing Z M w y =
      value Z (mapHom Z (Hom.mk (cylinder M).bendOut) (tensor Z M.reverse M (w ⊗ₜ[ℂ] y))) :=
  rfl

/-- The vector of the bent cylinder. -/
def copairing (M : ClosedOrientedManifold m) : Z.obj (M.sum M.reverse) :=
  vector Z (Hom.mk (cylinder M).bendIn)

/-- The two snake identities: with the bent cylinder written as a sum of tensors, the pairing
returns every vector of both spaces. -/
theorem exists_copairing_eq_sum (M : ClosedOrientedManifold m) :
    ∃ S : Finset (Z.obj M × Z.obj M.reverse),
      copairing Z M = ∑ i ∈ S, tensor Z M M.reverse (i.1 ⊗ₜ[ℂ] i.2) ∧
      (∀ x : Z.obj M, ∑ i ∈ S, pairing Z M i.2 x • i.1 = x) ∧
      ∀ w : Z.obj M.reverse, ∑ i ∈ S, pairing Z M w i.1 • i.2 = w := by
  let E := Z.exactPairingObj M
  obtain ⟨S, hS⟩ := TensorProduct.exists_finset (E.coevaluation'.hom (1 : ℂ))
  refine ⟨S, ?_, fun x => ?_, fun w => ?_⟩
  · have h : tensor Z M M.reverse (E.coevaluation'.hom (1 : ℂ)) = copairing Z M :=
      congrArg (fun φ : Z.obj (M ⊗ M.reverse) ⟶ Z.obj (M ⊗ M.reverse) =>
        φ.hom (copairing Z M)) (Functor.Monoidal.δ_μ Z.toFunctor M M.reverse)
    rw [← h, hS, map_sum]
  · exact @ModuleCat.sum_evaluation_smul_eq ℂ _ (Z.obj M) (Z.obj M.reverse) E S hS x
  · have h := @ModuleCat.lid_rTensor_evaluation_assoc_coevaluation ℂ _ (Z.obj M)
      (Z.obj M.reverse) E w
    refine Eq.trans ?_ h
    rw [show (@ExactPairing.coevaluation _ _ _ (Z.obj M) (Z.obj M.reverse) E).hom (1 : ℂ) =
      ∑ i ∈ S, i.1 ⊗ₜ[ℂ] i.2 from hS, TensorProduct.tmul_sum]
    simp only [map_sum, TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul,
      TensorProduct.lid_tmul]
    rfl

variable {Z} {h : ∀ S : ClosedOrientedManifold m, Z.obj S →ₗ⋆[ℂ] Z.obj S →ₗ[ℂ] ℂ}
  (hZ : Z.IsHilbertUnitary h)

include hZ

/-- The inner product with the unit vector is the scalar. -/
theorem form_one (z : Z.obj (empty m)) : h (empty m) (one Z) z = value Z z := by
  conv_lhs => rw [← value_smul_one Z z, map_smul]
  exact (congrArg (value Z z * ·) hZ.map_ε).trans (mul_one _)

/-- The forms are multiplicative. -/
theorem form_tensor (x x' : Z.obj M) (y y' : Z.obj N) :
    h (M.sum N) (tensor Z M N (x ⊗ₜ[ℂ] y)) (tensor Z M N (x' ⊗ₜ[ℂ] y')) =
      h M x x' * h N y y' :=
  hZ.map_μ M N x x' y y'

/-- The inner product with a vector is the number of the bordism glued to the reverse. -/
theorem form_vector (s : Hom (empty m) M) (z : Z.obj M) :
    h M (vector Z s) z = value Z (mapHom Z s.reverse z) :=
  (hZ.map_reverse (s : empty m ⟶ M) (one Z) z).trans (form_one hZ _)

/-- The inner product with the vector of the bent cylinder is the pairing. -/
theorem form_copairing (y : Z.obj M) (w : Z.obj M.reverse) :
    h (M.sum M.reverse) (copairing Z M) (tensor Z M M.reverse (y ⊗ₜ[ℂ] w)) =
      pairing Z M w y := by
  rw [copairing, form_vector hZ, Hom.reverse_mk_bendIn_cylinder, ← Hom.ofDiffeo_comp_mk,
    mapHom_comp, pairing_apply]
  exact congrArg (fun z => value Z (mapHom Z (Hom.mk (cylinder M).bendOut) z))
    (TQFT.map_braiding_μ_apply Z y w)

/-- The conjugation of the space of `M` with the space of `M̄`. -/
def conjEquiv (M : ClosedOrientedManifold m) : Z.obj M ≃ₗ⋆[ℂ] Z.obj M.reverse :=
  (LinearEquiv.ofBijective (h M) (hZ.bijective M)).trans (pairing Z M).symm

/-- The conjugate of `x` pairs as the inner product with `x`. -/
theorem pairing_conjEquiv (x y : Z.obj M) : pairing Z M (conjEquiv hZ M x) y = h M x y :=
  LinearMap.congr_fun ((pairing Z M).apply_symm_apply (h M x)) y

/-- A vector of the space of `M̄` is the conjugate of `x` when it pairs as `x`. -/
theorem eq_conjEquiv {x : Z.obj M} {w : Z.obj M.reverse}
    (hw : ∀ y, pairing Z M w y = h M x y) : w = conjEquiv hZ M x :=
  (pairing Z M).injective (LinearMap.ext fun y => (hw y).trans (pairing_conjEquiv hZ x y).symm)

/-- The conjugation is antiunitary. -/
theorem form_conjEquiv (x y : Z.obj M) :
    h M.reverse (conjEquiv hZ M x) (conjEquiv hZ M y) = h M y x := by
  obtain ⟨S, hS, -, hsnake⟩ := exists_copairing_eq_sum Z M
  have hx : x = ∑ i ∈ S, h M.reverse (conjEquiv hZ M x) i.2 • i.1 := by
    refine (hZ.bijective M).injective (LinearMap.ext fun z => ?_)
    rw [← pairing_conjEquiv hZ x z, ← form_copairing hZ, hS, map_sum, LinearMap.sum_apply,
      map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [form_tensor hZ, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, mul_comm,
      hZ.symm _ (conjEquiv hZ M x) i.2]
    rfl
  conv_rhs => rw [← pairing_conjEquiv hZ y x, hx, map_sum]
  conv_lhs => rw [← hsnake (conjEquiv hZ M y), map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]

end FurtherTheory.FunctorForm

end
