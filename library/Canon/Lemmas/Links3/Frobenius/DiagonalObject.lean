import Canon.BarNatan.ElementaryCobordism
import Canon.BraidRep.Basic
import Canon.Lemmas.Frobenius.Diagonal
import Canon.Lemmas.Frobenius.Handle
import Canon.Published3.Frobenius.Handle
import Canon.Published3.Frobenius.ModuleObject
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

/-!
# The Frobenius object of the functions on a finite set

The functions on a finite set `ι` with values in a commutative ring `k` form a commutative Frobenius
algebra with the counit `f ↦ ∑ i, u i * f i`, for units `u i` of `k`.

* `Published3.Frobenius.diagonalObj u`: this algebra, as a commutative Frobenius object.
* `Published3.Frobenius.diagonalCoeff u m ℓ`: the coefficient of a tensor of `m` functions at a
  labelling `ℓ` of the factors by points.
* `Published3.Frobenius.diagonalBasis u l a`: the tensor of the indicator functions of `l` points.
* `Published3.Frobenius.labelling a ℓ`: the labelling of the boundary circles of a cobordism.
* `Published3.Frobenius.genusState_diagonalObj`: the states of genus `g`.
* `Published3.Frobenius.diagonalCoeff_comul`: the coefficients after a comultiplication.
* `Published3.Frobenius.diagonalCoeff_pairing`: the coefficients after the pairing with an indicator
  function.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj BraidRep TensorProduct

noncomputable section

namespace Published3.Frobenius

variable {ι k : Type} [Fintype ι] [DecidableEq ι] [CommRing k] (u : ι → kˣ)

/-- The commutative Frobenius object of the functions on a finite set `ι` with values in `k`, whose
counit is the sum `f ↦ ∑ i, u i * f i`. -/
def diagonalObj : CommFrob.Obj (ModuleCat k) :=
  letI := Frobenius.Diagonal.coalgebra u
  haveI := Frobenius.Diagonal.frobeniusAlgebra u
  letI := FrobeniusAlgebra.toFrobeniusObj k (ι → k)
  { X := ModuleCat.of k (ι → k)
    comm := ⟨ModuleCat.hom_ext (TensorProduct.ext' fun x y => mul_comm y x)⟩ }

/-- The coefficient of a tensor of functions at a labelling `ℓ` of the factors by points: the
product of the values of the factors, for a pure tensor. -/
def diagonalCoeff :
    (m : ℕ) → (Fin m → ι) → ((tensorPow (diagonalObj u).X m : ModuleCat k) →ₗ[k] k)
  | 0, _ => LinearMap.id
  | m + 1, ℓ => LinearMap.mul' k k ∘ₗ
      TensorProduct.map (LinearMap.proj (R := k) (φ := fun _ : ι => k) (ℓ 0))
        (diagonalCoeff m (Fin.tail ℓ))

/-- The tensor of the indicator functions of the points `a 0`, …, `a (l - 1)`. -/
def diagonalBasis : (l : ℕ) → (Fin l → ι) → (tensorPow (diagonalObj u).X l : ModuleCat k)
  | 0, _ => (1 : k)
  | l + 1, a => (Pi.single (a 0) 1 : ι → k) ⊗ₜ[k] diagonalBasis l (Fin.tail a)

/-- The labelling of the boundary circles of a cobordism by the labels `a` of the ingoing and the
labels `ℓ` of the outgoing circles. -/
def labelling {l m : ℕ} (a : Fin l → ι) (ℓ : Fin m → ι) :
    BarNatan.Port (BarNatan.Smoothing.circles l) (BarNatan.Smoothing.circles m) → ι :=
  Sum.elim Fin.elim0 (Sum.elim a ℓ)

/-- The state of genus `g` is the function `i ↦ (u i)⁻¹ ^ g`. -/
theorem genusState_diagonalObj (g : ℕ) :
    (genusState (diagonalObj u).X g).hom (1 : k) = fun i => (((u i)⁻¹ : kˣ) : k) ^ g := by
  let := Frobenius.Diagonal.coalgebra u
  have := Frobenius.Diagonal.frobeniusAlgebra u
  induction g with
  | zero => exact (map_one (algebraMap k (ι → k))).trans (funext fun i => (pow_zero _).symm)
  | succ g ih =>
    have h (f : ι → k) : LinearMap.mul' k (ι → k) (Frobenius.Diagonal.comul u f) =
        f * fun i => (((u i)⁻¹ : kˣ) : k) :=
      (FrobeniusAlgebra.mul'_comul_eq_mul_left f).trans
        (congrArg (f * ·) (Frobenius.Diagonal.mul'_comul_one u))
    refine (h ((genusState (diagonalObj u).X g).hom (1 : k))).trans ?_
    rw [ih]
    exact funext fun i => (pow_succ _ g).symm

/-- The value of a closed surface of genus `g` is `∑ i, u i * (u i)⁻¹ ^ g`. -/
theorem closed_diagonalObj (g : ℕ) :
    (genusState (diagonalObj u).X g ≫ ε[(diagonalObj u).X]).hom (1 : k) =
      ∑ i, (u i : k) * (((u i)⁻¹ : kˣ) : k) ^ g :=
  (congrArg (Frobenius.Diagonal.counit u) (genusState_diagonalObj u g)).trans
    (Frobenius.Diagonal.counit_apply _ _)

/-- The coefficients of the comultiplication of the functions on a finite set. -/
theorem proj_comul (x : ι → k) (a b : ι) :
    LinearMap.mul' k k (TensorProduct.map (LinearMap.proj (R := k) (φ := fun _ : ι => k) a)
      (LinearMap.proj (R := k) (φ := fun _ : ι => k) b) (Frobenius.Diagonal.comul u x)) =
      if a = b then (((u a)⁻¹ : kˣ) : k) * x b else 0 := by
  rw [Frobenius.Diagonal.comul_apply]
  simp only [map_sum, map_smul, TensorProduct.map_tmul, LinearMap.proj_apply, LinearMap.mul'_apply,
    Pi.single_apply, smul_eq_mul, mul_ite, mul_zero, ite_mul, zero_mul]
  split_ifs with h
  · subst h
    simp [mul_comm]
  · refine Finset.sum_eq_zero fun i _ => ?_
    split_ifs with h1 h2
    · exact absurd (h2.trans h1.symm) h
    · rfl
    · rfl

/-- The coefficients after the comultiplication of the first factor. -/
theorem diagonalCoeff_comul (m : ℕ) (ℓ : Fin (m + 2) → ι) :
    diagonalCoeff u (m + 2) ℓ ∘ₗ (Δ[(diagonalObj u).X] ▷ tensorPow (diagonalObj u).X m ≫
      (α_ (diagonalObj u).X (diagonalObj u).X (tensorPow (diagonalObj u).X m)).hom).hom =
      (if ℓ 0 = ℓ 1 then (((u (ℓ 0))⁻¹ : kˣ) : k) else 0) •
        diagonalCoeff u (m + 1) (Fin.tail ℓ) := by
  refine TensorProduct.ext' fun (x : ι → k)
    (y : (tensorPow (diagonalObj u).X m : ModuleCat k)) => ?_
  have h : diagonalCoeff u (m + 2) ℓ ∘ₗ (TensorProduct.assoc k (ι → k) (ι → k)
      (tensorPow (diagonalObj u).X m : ModuleCat k)).toLinearMap ∘ₗ
        (TensorProduct.mk k ((ι → k) ⊗[k] (ι → k)) _).flip y =
      diagonalCoeff u m (Fin.tail (Fin.tail ℓ)) y • LinearMap.mul' k k ∘ₗ TensorProduct.map
        (LinearMap.proj (R := k) (φ := fun _ : ι => k) (ℓ 0))
        (LinearMap.proj (R := k) (φ := fun _ : ι => k) (ℓ 1)) :=
    TensorProduct.ext' fun a b => (mul_assoc _ _ _).symm.trans (mul_comm _ _)
  refine (LinearMap.congr_fun h (Frobenius.Diagonal.comul u x)).trans ?_
  refine (congrArg (diagonalCoeff u m (Fin.tail (Fin.tail ℓ)) y * ·)
    (proj_comul u x _ _)).trans ?_
  change _ = (if ℓ 0 = ℓ 1 then (((u (ℓ 0))⁻¹ : kˣ) : k) else 0) *
    (x (ℓ 1) * diagonalCoeff u m (Fin.tail (Fin.tail ℓ)) y)
  split_ifs <;> ring

/-- The coefficients after the pairing of the first factor with the indicator function of a point.
-/
theorem diagonalCoeff_pairing (m : ℕ) (ℓ : Fin m → ι) (a : ι) :
    diagonalCoeff u m ℓ ∘ₗ ((α_ (diagonalObj u).X (diagonalObj u).X
      (tensorPow (diagonalObj u).X m)).inv ≫ (μ[(diagonalObj u).X] ≫ ε[(diagonalObj u).X]) ▷
        tensorPow (diagonalObj u).X m ≫ (λ_ (tensorPow (diagonalObj u).X m)).hom).hom ∘ₗ
          TensorProduct.mk k (ι → k) ((ι → k) ⊗[k] (tensorPow (diagonalObj u).X m : ModuleCat k))
            (Pi.single a 1) =
      (u a : k) • diagonalCoeff u (m + 1) (Fin.cons a ℓ) := by
  refine TensorProduct.ext' fun (x : ι → k)
    (y : (tensorPow (diagonalObj u).X m : ModuleCat k)) => ?_
  have h : Frobenius.Diagonal.counit u (Pi.single a 1 * x) = u a * x a := by
    rw [Frobenius.Diagonal.counit_apply, Finset.sum_eq_single a] <;> simp +contextual
  refine (map_smul (diagonalCoeff u m ℓ) (Frobenius.Diagonal.counit u (Pi.single a 1 * x))
    y).trans ?_
  rw [h, smul_eq_mul]
  exact mul_assoc _ _ _

end Published3.Frobenius

end
