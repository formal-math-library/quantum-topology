/-
Polydifferential operators on Euclidean space as linear functions of derivatives.
-/
import Canon.Lemmas.FieldTheory.BV.Euclidean.PartialForm
import Canon.Lemmas.FieldTheory.BV.Quantum.Convergence.SmoothlyMaps
import Canon.Lemmas.FurtherNotions.BV.PolyDifferential
import Mathlib.Analysis.InnerProductSpace.EuclideanDist

/-!
# Polydifferential operators on Euclidean space

On `ℝⁿ` an operator with at least one argument is polydifferential exactly when its value at `x`
is a linear function of the derivatives up to some order of the array at `x` repeated, with
coefficients that depend smoothly on `x`.

## Main results

* `FurtherNotions.PolyDifferential.isDiffOpOfOrder_iteratedFDeriv`: derivatives have finite order.
* `FurtherNotions.PolyDifferential.hasFiniteOrder_iff_exists_form`: the equivalence.
-/

open scoped Manifold ContDiff
open Set EllipticTorus DifferentialOperator BVTheory

noncomputable section

namespace FurtherNotions.PolyDifferential

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A V W : Type*} [NormedAddCommGroup A]
  [NormedSpace ℝ A] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- Iterated partial derivatives are values of the iterated derivative. -/
theorem partialList_eq_iteratedFDeriv {f : (ι → ℝ) → V} (hf : ContDiff ℝ ∞ f) :
    ∀ (l : List ι) (x : ι → ℝ), partialList l f x =
      iteratedFDeriv ℝ l.length f x fun i => (l.map fun j => Pi.single j (1 : ℝ)).getD i 0
  | [], x => by simp [partialList]
  | j :: l, x => by
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ l.length f) x :=
      (hf.iteratedFDeriv_right (m := ∞) (by exact_mod_cast le_top)).differentiable (by simp) x
    rw [List.length_cons, iteratedFDeriv_succ_apply_left]
    rw [← fderiv_continuousMultilinear_apply_const_apply hd]
    show fderiv ℝ (partialList l f) x (Pi.single j 1) = _
    rw [funext (partialList_eq_iteratedFDeriv hf l)]
    rfl

/-- The derivative is an operator of order one. -/
theorem isDiffOpOfOrder_fderiv :
    IsDiffOpOfOrder 𝓘(ℝ, A) 1 fun u : A → V => fderiv ℝ u := by
  have hc : ∀ {f : A → ℝ} {u : A → V}, ContMDiff 𝓘(ℝ, A) 𝓘(ℝ, ℝ) ∞ f →
      ContMDiff 𝓘(ℝ, A) 𝓘(ℝ, V) ∞ u → ∀ x, fderiv ℝ (f • u) x - f x • fderiv ℝ u x =
        (fderiv ℝ f x).smulRight (u x) := fun {f u} hf hu x => by
    rw [fderiv_smul ((contMDiff_iff_contDiff.1 hf).differentiable (by simp) x)
      ((contMDiff_iff_contDiff.1 hu).differentiable (by simp) x), add_sub_cancel_left]
  refine ⟨fun u hu => ((contMDiff_iff_contDiff.1 hu).fderiv_right (m := ∞) (by simp)).contMDiff,
    fun u w hu hw => funext fun x => ?_, fun c u hu => funext fun x => ?_,
    fun fs hlen hf u hu => funext fun x => ?_⟩
  · exact fderiv_add ((contMDiff_iff_contDiff.1 hu).differentiable (by simp) x)
      ((contMDiff_iff_contDiff.1 hw).differentiable (by simp) x)
  · exact fderiv_const_smul ((contMDiff_iff_contDiff.1 hu).differentiable (by simp) x) c
  · obtain ⟨f, g, rfl⟩ := List.length_eq_two.1 hlen
    have hfu : ContMDiff 𝓘(ℝ, A) 𝓘(ℝ, V) ∞ (f • u) := (hf f (by simp)).smul hu
    show fderiv ℝ (g • f • u) x - g x • fderiv ℝ (f • u) x -
      f x • (fderiv ℝ (g • u) x - g x • fderiv ℝ u x) = 0
    rw [hc (hf g (by simp)) hfu, hc (hf g (by simp)) hu, sub_eq_zero]
    exact ContinuousLinearMap.ext fun v => smul_comm (fderiv ℝ g x v) (f x) (u x)

/-- The iterated derivative is an operator of its order. -/
theorem isDiffOpOfOrder_iteratedFDeriv :
    ∀ l : ℕ, IsDiffOpOfOrder 𝓘(ℝ, A) l fun u : A → V => iteratedFDeriv ℝ l u
  | 0 => isDiffOpOfOrder_congr (isDiffOpOfOrder_clm
      ((continuousMultilinearCurryFin0 ℝ A V).symm.toContinuousLinearEquiv :
        V →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin 0 => A) V))
      fun u _ => iteratedFDeriv_zero_eq_comp
  | l + 1 => (isDiffOpOfOrder_congr ((isDiffOpOfOrder_clm
      ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (l + 1) => A)
        V).symm.toContinuousLinearEquiv :
          (A →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin l => A) V) →L[ℝ] _)).comp
      (isDiffOpOfOrder_fderiv.comp (isDiffOpOfOrder_iteratedFDeriv l)))
      fun u _ => iteratedFDeriv_succ_eq_comp_left).mono (by omega)

/-- Smooth coefficients have order zero. -/
theorem isDiffOpOfOrder_coefficient {c : A → V →L[ℝ] W} (hc : ContDiff ℝ ∞ c) :
    IsDiffOpOfOrder 𝓘(ℝ, A) 0 fun (u : A → V) x => c x (u x) := by
  refine ⟨fun u hu => (hc.clm_apply (contMDiff_iff_contDiff.1 hu)).contMDiff,
    fun u w _ _ => funext fun x => map_add (c x) _ _,
    fun a u _ => funext fun x => map_smul (c x) _ _, fun fs hlen _ u _ => funext fun x => ?_⟩
  obtain ⟨f, rfl⟩ := List.length_eq_one_iff.1 hlen
  show c x (f x • u x) - f x • c x (u x) = 0
  rw [map_smul, sub_self]

end

section Euclidean

variable {n k : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A differential operator on the powers of Euclidean space is a linear function of the
derivatives with smooth coefficients. -/
theorem exists_derivative_form {r : ℕ}
    {D : ((Fin k → EuclideanSpace ℝ (Fin n)) → V) → (Fin k → EuclideanSpace ℝ (Fin n)) → W}
    (hD : IsDiffOpOfOrder (powModel n k) r D) :
    ∃ a : ∀ m, (Fin k → EuclideanSpace ℝ (Fin n)) →
        ((Fin k → EuclideanSpace ℝ (Fin n)) [×m]→L[ℝ] V) →L[ℝ] W,
      (∀ m, ContDiff ℝ ∞ (a m)) ∧ ∀ s, ContDiff ℝ ∞ s → ∀ y,
        D s y = ∑ m ∈ Finset.range (r + 1), a m y (iteratedFDeriv ℝ m s y) := by
  let L := toEuclidean (E := Fin k → EuclideanSpace ℝ (Fin n))
  let Φ := L.trans (EuclideanSpace.equiv _ ℝ)
  obtain ⟨a, ha, h⟩ := IsDiffOpOfOrder.exists_global_form (hD.pullback (IY := 𝓡 _)
    (LinearMap.funLeft ℝ V L) (LinearMap.funLeft ℝ W L.symm) (fun f => f ∘ L)
    (fun g hg => contMDiff_pow_iff_contDiff.2 ((contMDiff_iff_contDiff.1 hg).comp L.contDiff))
    (fun w hw => ((contMDiff_pow_iff_contDiff.1 hw).comp L.symm.contDiff).contMDiff)
    (fun f hf => contMDiff_pow_iff_contDiff.2 ((contMDiff_iff_contDiff.1 hf).comp L.contDiff))
    (fun _ _ => rfl) fun f w => funext fun x => by simp [LinearMap.funLeft_apply])
  let e : ∀ (m : ℕ) (α : Fin _ → ℕ), Fin m → Fin k → EuclideanSpace ℝ (Fin n) := fun m α i =>
    Φ.symm (((indexList α).map fun j => Pi.single j (1 : ℝ)).getD i 0)
  refine ⟨fun m y => ∑ α ∈ multiIndices _ r with (indexList α).length = m,
    a α (Φ y) ∘L ContinuousMultilinearMap.apply ℝ _ V (e m α), fun m => ?_, fun s hs y => ?_⟩
  · exact ContDiff.sum fun α hα => ((ha α (Finset.mem_filter.1 hα).1).comp Φ.contDiff).clm_comp
      contDiff_const
  have hα : ∀ α, a α (Φ y) (multiPartial α (s ∘ Φ.symm) (Φ y)) =
      a α (Φ y) (iteratedFDeriv ℝ (indexList α).length s y (e _ α)) := fun α => by
    rw [multiPartial, partialList_eq_iteratedFDeriv (hs.comp Φ.symm.contDiff)]
    have h := (Φ.symm : _ →L[ℝ] _).iteratedFDeriv_comp_right hs (Φ y)
      (i := (indexList α).length) (by exact_mod_cast le_top)
    rw [ContinuousLinearEquiv.coe_coe, Φ.symm_apply_apply] at h
    exact congrArg (a α (Φ y)) (congrFun (congrArg _ h) _)
  have key := h (s ∘ L.symm) (hs.comp L.symm.contDiff) (L y)
  rw [LinearMap.funLeft_apply, L.symm_apply_apply, show LinearMap.funLeft ℝ V L (s ∘ L.symm) = s
    from funext fun z => congrArg s (L.symm_apply_apply z)] at key
  refine key.trans ?_
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun α => (indexList α).length)
    (t := Finset.range (r + 1)) fun α hα => ?_]
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [sum_apply]
    refine Finset.sum_congr rfl fun α hm => ?_
    obtain rfl := (Finset.mem_filter.1 hm).2
    exact hα α
  · rw [Finset.mem_range, length_indexList]
    exact Nat.lt_succ_of_le (mem_multiIndices.1 hα)

/-- **Polydifferential operators of finite order on Euclidean space**: the value at `x` is a linear
function of the derivatives, up to some order, of the array at `x` repeated, and this function
depends smoothly on `x`. -/
theorem hasFiniteOrder_iff_exists_form
    {E : FieldBundle n (EuclideanSpace ℝ (Fin n))} {B : MultiOp E (k + 1)} :
    HasFiniteOrder B ↔ ∃ (r : ℕ) (a : ∀ m, EuclideanSpace ℝ (Fin n) →
        ((Fin (k + 1) → EuclideanSpace ℝ (Fin n)) [×m]→L[ℝ] ((Fin (k + 1) → Fin E.size) → ℝ)) →L[ℝ]
          Fin E.size → ℝ), (∀ m, ContDiff ℝ ∞ (a m)) ∧ ∀ s, ContDiff ℝ ∞ s → ∀ x,
      B s x = ∑ m ∈ Finset.range (r + 1), a m x (iteratedFDeriv ℝ m s fun _ => x) := by
  constructor
  · rintro ⟨D, ⟨r, hD⟩, hB⟩
    obtain ⟨a, ha, h⟩ := exists_derivative_form hD
    exact ⟨r, fun m x => a m fun _ => x, fun m => (ha m).comp (contDiff_pi.2 fun _ => contDiff_id),
      fun s hs x => (hB s (contMDiff_pow_iff_contDiff.2 hs) x).trans (h s hs _)⟩
  · rintro ⟨r, a, ha, h⟩
    obtain ⟨D, hD, hs⟩ := HasFiniteOrder.sum (Finset.range (r + 1))
      (B := fun m s x => a m x (iteratedFDeriv ℝ m s fun _ => x)) fun m _ =>
        ⟨fun s y => a m (y 0) (iteratedFDeriv ℝ m s y), ⟨0 + m,
          (((isDiffOpOfOrder_coefficient ((ha m).comp (contDiff_apply ℝ _ 0))).comp
            (isDiffOpOfOrder_iteratedFDeriv m)).pullback LinearMap.id LinearMap.id id
            (fun _ hg => (contMDiff_pow_iff_contDiff.1 hg).contMDiff)
            (fun _ hw => contMDiff_pow_iff_contDiff.2 (contMDiff_iff_contDiff.1 hw))
            (fun _ hf => (contMDiff_pow_iff_contDiff.1 hf).contMDiff) (fun _ _ => rfl)
            fun _ _ => rfl)⟩, fun _ _ _ => rfl⟩
    refine ⟨D, hD, fun s hs' x => ?_⟩
    rw [h s (contMDiff_pow_iff_contDiff.1 hs') x, ← hs s hs' x]
    exact (Finset.sum_apply x (Finset.range (r + 1)) fun m x =>
      a m x (iteratedFDeriv ℝ m s fun _ => x)).symm

end Euclidean

end FurtherNotions.PolyDifferential
