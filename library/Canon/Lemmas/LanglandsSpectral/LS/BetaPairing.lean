import Canon.Lemmas.LanglandsSpectral.LS.DeformationPairing
import Canon.Lemmas.LanglandsSpectral.LS.ResidueClasses

/-!
# Pairings from classes of deformations

Let the deformations of a point over `K ⊕ V[1]` have classes in `Q ⊗ V`, natural in `V` and
classifying for `V = K`, and let a finite space of sections over the field `K` be the dual of `Q`.
Then the values of the sections on the classes are a pairing of sections with deformations.

## Main definitions

* `LanglandsSpectral.classCoordinate`: a coordinate of a class with coefficients.
* `LanglandsSpectral.IsShiftClass`: the hypotheses on the classes.
* `LanglandsSpectral.deformationPairing`: the pairing.

## Main results

* `LanglandsSpectral.IsShiftClass.isDeformationPairing`.
* `LanglandsSpectral.deformationPairing_apply_map`: values along semilinear maps of classes.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat CommDGAlgCat DerivedGeometry
  DerivedGeometry.Prestack TensorProduct
open SSet (hoObj edgeClass)

noncomputable section

namespace LanglandsSpectral

section Coordinates

variable {K : Type u} [CommRing K] {Q S : Type u} [AddCommGroup Q] [Module K Q] [AddCommGroup S]
  [Module K S]

/-- A coordinate of a class with coefficients in `Kᵐ`. -/
def classCoordinate {m : ℕ} (i : Fin m) : Q ⊗[K] (Fin m → K) →ₗ[K] Q :=
  (TensorProduct.rid K Q).toLinearMap ∘ₗ (LinearMap.proj i).lTensor Q

/-- The coordinate of a pure tensor. -/
@[simp]
theorem classCoordinate_tmul {m : ℕ} (i : Fin m) (q : Q) (v : Fin m → K) :
    classCoordinate i (q ⊗ₜ[K] v) = v i • q := by
  simp [classCoordinate]

/-- A coordinate of the pairing is the value at that coordinate of the class. -/
theorem classPairing_apply_coordinate (Ψ : S ≃ₗ[K] Module.Dual K Q) {m : ℕ}
    (t : Q ⊗[K] (Fin m → K)) (s : S) (i : Fin m) :
    classPairing Ψ (Fin m → K) t s i = Ψ s (classCoordinate i t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul q v => simp [mul_comm]
  | add x y hx hy => simp [hx, hy]

end Coordinates

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k} {K : CommAlgCat.{u} k}
  {σ : Y.points _⦋0⦌} {Q S : Type u} [AddCommGroup Q] [Module K Q] [AddCommGroup S] [Module K S]

/-- Classes in `Q ⊗ Kᵐ` of the deformations over `K ⊕ Kᵐ[1]`: invariant under isomorphism,
natural in the coefficients and classifying for `m = 1`. -/
structure IsShiftClass
    (cls : ∀ m : ℕ, ShiftDeformation K (Fin m → K) σ → Q ⊗[K] (Fin m → K)) : Prop where
  /-- Invariance. -/
  apply_eq_of_rel : ∀ {m : ℕ} {d d' : ShiftDeformation K (Fin m → K) σ},
    d.Rel d' → cls m d = cls m d'
  /-- Naturality in the coefficients. -/
  apply_pushforward : ∀ {m n : ℕ} (ψ : (Fin m → K) →ₗ[K] (Fin n → K))
    {d : ShiftDeformation K (Fin m → K) σ} {d' : ShiftDeformation K (Fin n → K) σ},
    d'.IsPushforward (x := resolvedDGPoint d.point) d.map
      (resolutionProj _ ≫ coefficientMap ψ) → cls n d' = ψ.lTensor Q (cls m d)
  /-- Every class is that of a deformation. -/
  surjective : Function.Surjective (cls 1)
  /-- Deformations with one class are isomorphic. -/
  rel_of_apply_eq : ∀ {d d' : ShiftDeformation K (Fin 1 → K) σ}, cls 1 d = cls 1 d' → d.Rel d'

/-- The values of the sections on the classes of deformations. -/
def deformationPairing (Ψ : S ≃ₗ[K] Module.Dual K Q)
    (cls : ∀ m : ℕ, ShiftDeformation K (Fin m → K) σ → Q ⊗[K] (Fin m → K)) (m : ℕ)
    (d : ShiftDeformation K (Fin m → K) σ) : S →ₗ[K] (Fin m → K) :=
  classPairing Ψ (Fin m → K) (cls m d)

/-- A value of the pairing. -/
theorem deformationPairing_apply (Ψ : S ≃ₗ[K] Module.Dual K Q)
    (cls : ∀ m : ℕ, ShiftDeformation K (Fin m → K) σ → Q ⊗[K] (Fin m → K)) (m : ℕ)
    (d : ShiftDeformation K (Fin m → K) σ) (s : S) (i : Fin m) :
    deformationPairing Ψ cls m d s i = Ψ s (classCoordinate i (cls m d)) :=
  classPairing_apply_coordinate Ψ _ s i

variable {cls : ∀ m : ℕ, ShiftDeformation K (Fin m → K) σ → Q ⊗[K] (Fin m → K)}

/-- **Classifying classes and a duality give a pairing of sections with deformations.** -/
theorem IsShiftClass.isDeformationPairing (h : IsShiftClass cls) (hK : IsField K)
    [Module.Finite K S] (Ψ : S ≃ₗ[K] Module.Dual K Q) :
    IsDeformationPairing (deformationPairing Ψ cls) where
  apply_eq_of_rel {m d d'} hd := congrArg (classPairing Ψ (Fin m → K)) (h.apply_eq_of_rel hd)
  apply_pushforward {m n} ψ {d d'} hd :=
    (congrArg (classPairing Ψ (Fin n → K)) (h.apply_pushforward ψ hd)).trans
      (classPairing_lTensor Ψ (Fin m → K) ψ (cls m d))
  exists_apply_eq l := by
    obtain ⟨t, ht⟩ := (bijective_classPairing Ψ (Fin 1 → K) hK).2 (LinearMap.pi fun _ => l)
    obtain ⟨d, rfl⟩ := h.surjective t
    exact ⟨d, fun s => congrFun (LinearMap.congr_fun ht s) 0⟩
  rel_of_apply_eq hd := h.rel_of_apply_eq ((bijective_classPairing Ψ _ hK).1 hd)

/-- **A semilinear map of classes that respects two dualities respects the pairings.** -/
theorem deformationPairing_apply_map {Y' : Prestack k} {K' : CommAlgCat.{u} k}
    {σ' : Y'.points _⦋0⦌} {Q' S' : Type u} [AddCommGroup Q'] [Module K' Q'] [AddCommGroup S']
    [Module K' S'] {Ψ : S ≃ₗ[K] Module.Dual K Q} {Ψ' : S' ≃ₗ[K'] Module.Dual K' Q'}
    {cls' : ∀ m : ℕ, ShiftDeformation K' (Fin m → K') σ' → Q' ⊗[K'] (Fin m → K')} {γ : K → K'}
    {d : ShiftDeformation K (Fin 1 → K) σ} {d' : ShiftDeformation K' (Fin 1 → K') σ'} {s : S}
    {s' : S'}
    (h : Ψ' s' (classCoordinate 0 (cls' 1 d')) = γ (Ψ s (classCoordinate 0 (cls 1 d)))) :
    deformationPairing Ψ' cls' 1 d' s' 0 = γ (deformationPairing Ψ cls 1 d s 0) := by
  rw [deformationPairing_apply, deformationPairing_apply, h]

end LanglandsSpectral

end
