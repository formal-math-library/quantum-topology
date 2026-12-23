/-
The product of vector valued forms paired by a bilinear form.
-/
import Canon.Lemmas.Manifold.WedgeAlgebra.Leibniz
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# The product of vector valued forms paired by a bilinear form

For a bilinear form `B` on the values, two alternating forms `a` and `c` on three-space give the
scalar form `B (a ∧ c)`: the combination over a basis of the values of the wedge products of the
components.  It is natural in linear maps of the arguments, invariant under the isometries of `B`
and satisfies the Leibniz rule.

## Main definitions

* `Gauge.AxelrodSinger.pairAt`: the product.

## Main results

* `Gauge.AxelrodSinger.pairAt_apply`: its values.
* `Gauge.AxelrodSinger.extDeriv_pairAt`: the Leibniz rule.
* `Gauge.AxelrodSinger.pairAt_one_two`, `Gauge.AxelrodSinger.pairAt_two_one`: values in degree
  three.

This file contains lemmas and auxiliary definitions only.
-/

open Module Manifold Manifold.WedgeAlgebra
open scoped ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.AxelrodSinger

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (B : LinearMap.BilinForm ℝ E) {j l : ℕ}

/-- The components of the values in the standard choice of basis. -/
def valueCoord (i : Fin (finrank ℝ E)) : E →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ((finBasis ℝ E).coord i)

/-- A component of a vector valued form. -/
def componentForm {k : ℕ} (i : Fin (finrank ℝ E)) :
    (EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E) →L[ℝ]
      EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] ℝ :=
  ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ (EuclideanSpace ℝ (Fin 3)) E ℝ (Fin k)
    (valueCoord i)

/-- **The product of two vector valued forms paired by `B`.** -/
def pairAt (a : EuclideanSpace ℝ (Fin 3) [⋀^Fin j]→L[ℝ] E)
    (c : EuclideanSpace ℝ (Fin 3) [⋀^Fin l]→L[ℝ] E) :
    EuclideanSpace ℝ (Fin 3) [⋀^Fin (j + l)]→L[ℝ] ℝ :=
  ∑ i, ∑ i', B (finBasis ℝ E i) (finBasis ℝ E i') •
    wedgeAt (componentForm i a) (componentForm i' c)

/-- The values of the product. -/
theorem pairAt_apply (a : EuclideanSpace ℝ (Fin 3) [⋀^Fin j]→L[ℝ] E)
    (c : EuclideanSpace ℝ (Fin 3) [⋀^Fin l]→L[ℝ] E)
    (v : Fin (j + l) → EuclideanSpace ℝ (Fin 3)) :
    pairAt B a c v = ((j.factorial : ℝ) * l.factorial)⁻¹ *
      altSum (fun u => B (a (u ∘ Fin.castAdd l)) (c (u ∘ Fin.natAdd j))) v := by
  have hB : ∀ x y : E, B x y = ∑ i, ∑ i', B (finBasis ℝ E i) (finBasis ℝ E i') *
      (valueCoord i x * valueCoord i' y) := by
    intro x y
    conv_lhs => rw [← (finBasis ℝ E).sum_repr x, ← (finBasis ℝ E).sum_repr y]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
    simp [valueCoord]
    ring
  simp only [pairAt, ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
    wedgeAt_apply, smul_eq_mul, altSum, Finset.mul_sum]
  conv_rhs => enter [2, σ]; rw [hB]
  simp only [Finset.mul_sum]
  refine Eq.trans ?_ Finset.sum_comm
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Eq.trans ?_ Finset.sum_comm
  refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun σ _ => ?_
  simp [componentForm]
  ring

/-- The product is natural in linear maps of the arguments. -/
theorem pairAt_compContinuousLinearMap (a : EuclideanSpace ℝ (Fin 3) [⋀^Fin j]→L[ℝ] E)
    (c : EuclideanSpace ℝ (Fin 3) [⋀^Fin l]→L[ℝ] E)
    (T : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
    pairAt B (a.compContinuousLinearMap T) (c.compContinuousLinearMap T) =
      (pairAt B a c).compContinuousLinearMap T := by
  ext v
  simp [pairAt_apply, altSum, Function.comp_def]

/-- The product is invariant under the linear maps preserving `B`. -/
theorem pairAt_comp_values {A : E →L[ℝ] E} (hA : ∀ x y, B (A x) (A y) = B x y)
    (a : EuclideanSpace ℝ (Fin 3) [⋀^Fin j]→L[ℝ] E)
    (c : EuclideanSpace ℝ (Fin 3) [⋀^Fin l]→L[ℝ] E) :
    pairAt B (A.compContinuousAlternatingMap a) (A.compContinuousAlternatingMap c) =
      pairAt B a c := by
  ext v
  simp [pairAt_apply, altSum, hA]

/-- The product is additive in the first form. -/
theorem pairAt_add_left (a a' : EuclideanSpace ℝ (Fin 3) [⋀^Fin j]→L[ℝ] E)
    (c : EuclideanSpace ℝ (Fin 3) [⋀^Fin l]→L[ℝ] E) :
    pairAt B (a + a') c = pairAt B a c + pairAt B a' c := by
  simp [pairAt, wedgeAt_add_left, smul_add, Finset.sum_add_distrib]

/-- The product is additive in the second form. -/
theorem pairAt_add_right (a : EuclideanSpace ℝ (Fin 3) [⋀^Fin j]→L[ℝ] E)
    (c c' : EuclideanSpace ℝ (Fin 3) [⋀^Fin l]→L[ℝ] E) :
    pairAt B a (c + c') = pairAt B a c + pairAt B a c' := by
  simp [pairAt, wedgeAt_add_right, smul_add, Finset.sum_add_distrib]

/-- The product is homogeneous. -/
theorem pairAt_smul_smul (r r' : ℝ) (a : EuclideanSpace ℝ (Fin 3) [⋀^Fin j]→L[ℝ] E)
    (c : EuclideanSpace ℝ (Fin 3) [⋀^Fin l]→L[ℝ] E) :
    pairAt B (r • a) (r' • c) = (r * r') • pairAt B a c := by
  ext v
  simp [pairAt_apply, altSum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ _ => by ring

/-- The product with zero on the right is zero. -/
theorem pairAt_zero_right (a : EuclideanSpace ℝ (Fin 3) [⋀^Fin j]→L[ℝ] E) :
    pairAt B a (0 : EuclideanSpace ℝ (Fin 3) [⋀^Fin l]→L[ℝ] E) = 0 := by
  ext v
  simp [pairAt_apply, altSum]

/-- The product with zero on the left is zero. -/
theorem pairAt_zero_left (c : EuclideanSpace ℝ (Fin 3) [⋀^Fin l]→L[ℝ] E) :
    pairAt B (0 : EuclideanSpace ℝ (Fin 3) [⋀^Fin j]→L[ℝ] E) c = 0 := by
  ext v
  simp [pairAt_apply, altSum]

/-- The product of two smooth families is smooth. -/
theorem contDiff_pairAt :
    ContDiff ℝ ∞ fun p : (EuclideanSpace ℝ (Fin 3) [⋀^Fin j]→L[ℝ] E) ×
      (EuclideanSpace ℝ (Fin 3) [⋀^Fin l]→L[ℝ] E) => pairAt B p.1 p.2 := by
  obtain ⟨W, hW⟩ := exists_continuousBilinear_wedgeAt (E := EuclideanSpace ℝ (Fin 3)) (A := ℝ)
    (p := j) (q := l)
  simp only [pairAt, ← hW]
  fun_prop

/-- **The Leibniz rule.** -/
theorem extDeriv_pairAt {a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) [⋀^Fin j]→L[ℝ] E}
    {c : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) [⋀^Fin l]→L[ℝ] E}
    {z : EuclideanSpace ℝ (Fin 3)} (ha : DifferentiableAt ℝ a z) (hc : DifferentiableAt ℝ c z)
    (v : Fin (j + l + 1) → EuclideanSpace ℝ (Fin 3)) :
    _root_.extDeriv (fun y => pairAt B (a y) (c y)) z v =
      pairAt B (_root_.extDeriv a z) (c z) (v ∘ ⇑(finCongr (Nat.add_right_comm j 1 l))) +
        (-1 : ℝ) ^ j * pairAt B (a z) (_root_.extDeriv c z) v := by
  obtain ⟨W, hW⟩ := exists_continuousBilinear_wedgeAt (E := EuclideanSpace ℝ (Fin 3)) (A := ℝ)
    (p := j) (q := l)
  have hterm : ∀ i i' : Fin (finrank ℝ E),
      HasFDerivAt (fun y => B (finBasis ℝ E i) (finBasis ℝ E i') •
          W (componentForm i (a y)) (componentForm i' (c y)))
        (B (finBasis ℝ E i) (finBasis ℝ E i') •
          (W.precompR (EuclideanSpace ℝ (Fin 3)) (componentForm i (a z))
              ((componentForm i').comp (fderiv ℝ c z)) +
            W.precompL (EuclideanSpace ℝ (Fin 3)) ((componentForm i).comp (fderiv ℝ a z))
              (componentForm i' (c z)))) z := fun i i' =>
    (W.hasFDerivAt_of_bilinear ((componentForm i).hasFDerivAt.comp z ha.hasFDerivAt)
      ((componentForm i').hasFDerivAt.comp z hc.hasFDerivAt)).fun_const_smul _
  have hF : HasFDerivAt (fun y => pairAt B (a y) (c y))
      (∑ i, ∑ i', B (finBasis ℝ E i) (finBasis ℝ E i') •
        (W.precompR (EuclideanSpace ℝ (Fin 3)) (componentForm i (a z))
            ((componentForm i').comp (fderiv ℝ c z)) +
          W.precompL (EuclideanSpace ℝ (Fin 3)) ((componentForm i).comp (fderiv ℝ a z))
            (componentForm i' (c z)))) z := by
    simp only [pairAt, ← hW]
    exact HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun i' _ => hterm i i'
  have hcomp : ∀ {k : ℕ} (i : Fin (finrank ℝ E))
      (f : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E),
      ContinuousAlternatingMap.alternatizeUncurryFin ((componentForm i).comp f) =
        componentForm i (ContinuousAlternatingMap.alternatizeUncurryFin f) := fun i f => by
    ext w
    simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply, componentForm, map_sum]
  show ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ (fun y => pairAt B (a y) (c y)) z)
    v = _
  rw [hF.fderiv]
  simp only [← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply, map_sum, map_smul, map_add]
  simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply,
    pairAt, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
  rw [alternatizeUncurryFin_wedgeAt_right (a := componentForm i (a z))
      (D := (componentForm i').comp (fderiv ℝ c z)) (fun w => by simp [hW]) v,
    alternatizeUncurryFin_wedgeAt_left (b := componentForm i' (c z))
      (D := (componentForm i).comp (fderiv ℝ a z)) (fun w => by simp [hW]) v, hcomp, hcomp]
  simp only [smul_eq_mul, _root_.extDeriv]
  ring

/-- The product of a function and a three-form. -/
theorem pairAt_zero_three (a : EuclideanSpace ℝ (Fin 3) [⋀^Fin 0]→L[ℝ] E)
    (c : EuclideanSpace ℝ (Fin 3) [⋀^Fin 3]→L[ℝ] E) (v : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    pairAt B a c v = B (a ![]) (c v) := by
  rw [pairAt_apply, altSum]
  have h : ∀ σ : Equiv.Perm (Fin (0 + 3)), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      B (a ((v ∘ σ) ∘ Fin.castAdd 3)) (c ((v ∘ σ) ∘ Fin.natAdd 0)) = B (a ![]) (c v) := by
    intro σ
    have hc : c ((v ∘ σ) ∘ Fin.natAdd 0) = Equiv.Perm.sign σ • c v := by
      refine Eq.trans ?_ (c.toAlternatingMap.map_perm v σ)
      show c _ = c (v ∘ σ)
      congr 1
      funext m
      fin_cases m <;> rfl
    rw [Subsingleton.elim ((v ∘ σ) ∘ Fin.castAdd 3) ![], hc]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
  rw [Finset.sum_congr rfl fun σ _ => h σ]
  simp [Fintype.card_perm, Nat.factorial]

/-- The permutations of three letters. -/
theorem sum_perm_three {R : Type*} [AddCommMonoid R] (f : Equiv.Perm (Fin 3) → R) :
    ∑ σ, f σ = f 1 + f (finRotate 3) + f (finRotate 3 * finRotate 3) + f (Equiv.swap 0 1) +
      f (Equiv.swap 0 2) + f (Equiv.swap 1 2) := by
  rw [show (Finset.univ : Finset (Equiv.Perm (Fin 3))) = {1, finRotate 3,
    finRotate 3 * finRotate 3, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2} by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  abel

/-- The product of a one-form and a two-form. -/
theorem pairAt_one_two (a : EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] E)
    (c : EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] E) (v : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    pairAt B a c v = B (a ![v 0]) (c ![v 1, v 2]) + B (a ![v 1]) (c ![v 2, v 0]) +
      B (a ![v 2]) (c ![v 0, v 1]) := by
  have hc : ∀ x y, c ![y, x] = -c ![x, y] := fun x y => by
    have h := c.toAlternatingMap.map_swap ![x, y] (show (0 : Fin 2) ≠ 1 by decide)
    rwa [show ![x, y] ∘ Equiv.swap (0 : Fin 2) 1 = ![y, x] from
      funext fun m => by fin_cases m <;> rfl] at h
  rw [pairAt_apply, altSum, sum_perm_three]
  have e1 : ∀ σ : Equiv.Perm (Fin 3), (v ∘ σ) ∘ Fin.castAdd 2 = ![v (σ 0)] := fun σ =>
    funext fun m => by fin_cases m; rfl
  have e2 : ∀ σ : Equiv.Perm (Fin 3), (v ∘ σ) ∘ Fin.natAdd 1 = ![v (σ 1), v (σ 2)] := fun σ =>
    funext fun m => by fin_cases m <;> rfl
  simp only [e1, e2]
  simp [Equiv.swap_apply_def, hc (v 1) (v 2), hc (v 2) (v 0), hc (v 0) (v 1)]
  ring

/-- The product of a two-form and a one-form. -/
theorem pairAt_two_one (a : EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] E)
    (c : EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] E) (v : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    pairAt B a c v = B (a ![v 1, v 2]) (c ![v 0]) + B (a ![v 2, v 0]) (c ![v 1]) +
      B (a ![v 0, v 1]) (c ![v 2]) := by
  have ha : ∀ x y, a ![y, x] = -a ![x, y] := fun x y => by
    have h := a.toAlternatingMap.map_swap ![x, y] (show (0 : Fin 2) ≠ 1 by decide)
    rwa [show ![x, y] ∘ Equiv.swap (0 : Fin 2) 1 = ![y, x] from
      funext fun m => by fin_cases m <;> rfl] at h
  rw [pairAt_apply, altSum, sum_perm_three]
  have e1 : ∀ σ : Equiv.Perm (Fin 3), (v ∘ σ) ∘ Fin.castAdd 1 = ![v (σ 0), v (σ 1)] := fun σ =>
    funext fun m => by fin_cases m <;> rfl
  have e2 : ∀ σ : Equiv.Perm (Fin 3), (v ∘ σ) ∘ Fin.natAdd 2 = ![v (σ 2)] := fun σ =>
    funext fun m => by fin_cases m; rfl
  simp only [e1, e2]
  simp [Equiv.swap_apply_def, ha (v 1) (v 2), ha (v 2) (v 0), ha (v 0) (v 1)]
  ring

/-- For symmetric `B` the product of a two-form and a one-form does not see the order. -/
theorem pairAt_comm (hB : LinearMap.IsSymm B) (a : EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] E)
    (c : EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] E) : pairAt B a c = pairAt B c a := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  have h : ∀ x y, B x y = B y x := fun x y => hB.eq x y
  rw [pairAt_two_one, pairAt_one_two, h (a _), h (a _), h (a _)]

end Gauge.AxelrodSinger

end
