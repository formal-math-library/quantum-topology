/-
Automorphisms of a slice and the perturbed Hessian.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Hessian.Automorphism
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.CarriedTerms
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.LimitTerm
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Basic

/-!
# Automorphisms of a slice and the perturbed Hessian

An automorphism of the bundle of a slice which commutes with a perturbation carries the perturbed
Hessian at a connection to that at the image of this connection.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.IsTurn.exists_carriesTerm`: **the terms of order zero**
  are carried along.
-/

open scoped Manifold Quaternion
open Set UniformSpace
open FarTopology.InstantonClosed.Cylinder (completionCongr_coe)
open FurtherProofs.InstantonKnot (CarriesTerm formMap formMap_one_apply hessianBracket
  hessianBracket_fst hessianBracket_snd)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.IsTurn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {N : Type*}
  [TopologicalSpace N] [OrbifoldSpace I N] {T : MetricFrame I N 3} {F : QuaternionBundle T}
  {V : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b A a : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (h : F.IsTurn F V b)
include h

/-- The image of a one-form. -/
private theorem isConnection_formMap (ha : F.IsConnection a) :
    F.IsConnection fun x => formMap 1 ((V x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (a x) := by
  have h1 := (h.isConnection_carry.2 ha).sub (h.isConnection_carry.2 isConnection_zero)
  refine (congrArg F.IsConnection (funext fun x => ?_)).mp h1
  rw [Pi.sub_apply, carry_apply, carry_apply, add_sub_add_right_eq_sub, Pi.zero_apply, map_zero,
    sub_zero]

variable [MeasurableSpace E] [BorelSpace E] [CompactSpace N]

/-- The extended Hessian at the image of a connection. -/
private theorem hessian_carry (hA : F.IsConnection A)
    {Φ : SmoothSection F.imaginaryPairs → SmoothSection F.imaginaryPairs}
    (hΦ : ∀ u x, (Φ u x).1.fst = (V x).symm (u x).1.fst ∧
      ∀ i, (Φ u x).1.snd i = (V x).symm ((u x).1.snd i))
    (hb : F.IsConnection b) {p : SmoothSection F.imaginaryPairs}
    (hp : Φ (F.hessian isConnection_zero.1 p) = F.hessian hb.1 (Φ p)) (x : N) :
    (F.hessian (h.isConnection_carry.2 hA).1 (Φ p) x).1.fst =
        (V x).symm (F.hessian hA.1 p x).1.fst ∧
      ∀ i, (F.hessian (h.isConnection_carry.2 hA).1 (Φ p) x).1.snd i =
        (V x).symm ((F.hessian hA.1 p x).1.snd i) := by
  have h1 : (F.hessian (h.isConnection_carry.2 hA).1 (Φ p) x).1 =
      (Φ (F.hessian isConnection_zero.1 p) x).1 +
        hessianBracket (formMap 1 ((V x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (A x)) (Φ p x).1 := by
    rw [hp, coe_hessian, coe_hessian, carry_apply, map_add, LinearMap.add_apply]
    abel
  have h2 : (F.hessian hA.1 p x).1 = (F.hessian isConnection_zero.1 p x).1 +
      hessianBracket (A x) (p x).1 := by
    rw [coe_hessian, coe_hessian, Pi.zero_apply, map_zero, LinearMap.zero_apply, add_zero]
  have h3 (p q : ℍ[ℝ]) : (V x).symm ⁅p, q⁆ = ⁅(V x).symm p, (V x).symm q⁆ := by
    rw [Ring.lie_def, Ring.lie_def, map_sub, h.symm_mul, h.symm_mul]
  refine ⟨?_, fun i => ?_⟩
  · rw [h1, h2, WithLp.add_fst, WithLp.add_fst, (hΦ _ x).1, hessianBracket_fst, hessianBracket_fst]
    refine Eq.trans ?_ (map_add (V x).symm _ _).symm
    rw [map_sum]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => by rw [h3, (hΦ _ x).2, formMap_one_apply])
  · rw [h1, h2, WithLp.add_snd, WithLp.add_snd, PiLp.add_apply, PiLp.add_apply, (hΦ _ x).2,
      hessianBracket_snd, hessianBracket_snd, (hΦ _ x).1, (hΦ _ x).2, (hΦ _ x).2, map_add, map_sub,
      map_sub, h3, h3, h3, formMap_one_apply, formMap_one_apply, formMap_one_apply]

variable [MeasurableSpace N] [BorelSpace N] {S : SliceTerm F}

omit [CompactSpace N] in
/-- **The derivative of the gradient** at the image of a connection. -/
private theorem deriv_carry (hS : h.Keeps S.toFun) (hA : F.IsConnection A) (ha : F.IsConnection a)
    (x : N) : S.deriv (h.carry A) (fun y => formMap 1 ((V y).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (a y)) x =
      formMap 1 ((V x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (S.deriv A a x) := by
  refine (S.hasDerivAt_line (h.isConnection_carry.2 hA) (h.isConnection_formMap ha) x).unique ?_
  refine ((formMap 1 ((V x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ])).hasFDerivAt.comp_hasDerivAt 0
    (S.hasDerivAt_line hA ha x)).congr_of_eventuallyEq (.of_forall fun s => ?_)
  refine Eq.trans ?_ (hS (A + s • a) ((hA.line ha).isConnection s) x)
  refine congrArg (S.toFun · x) (funext fun y => ?_)
  simp only [Pi.add_apply, Pi.smul_apply, carry_apply, map_add, map_smul]
  abel

/-- **The perturbed Hessian** at the image of a connection. -/
private theorem perturbedHessian_carry (hS : h.Keeps S.toFun) (hA : F.IsConnection A)
    {Φ : SmoothSection F.imaginaryPairs → SmoothSection F.imaginaryPairs}
    (hΦ : ∀ u x, (Φ u x).1.fst = (V x).symm (u x).1.fst ∧
      ∀ i, (Φ u x).1.snd i = (V x).symm ((u x).1.snd i))
    (hb : F.IsConnection b) {p : SmoothSection F.imaginaryPairs}
    (hp : Φ (F.hessian isConnection_zero.1 p) = F.hessian hb.1 (Φ p)) :
    S.hessian (h.isConnection_carry.2 hA) (Φ p) = Φ (S.hessian hA p) := by
  refine DFunLike.ext _ _ fun x => Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext ?_ ?_))
  · exact (add_zero _).trans ((h.hessian_carry hA hΦ hb hp x).1.trans
      ((congrArg (V x).symm (add_zero _).symm).trans (hΦ (S.hessian hA p) x).1.symm))
  · refine PiLp.ext fun i => Eq.trans ?_ ((hΦ (S.hessian hA p) x).2 i).symm
    have h6 : (fun y => (Φ p y).1.snd) =
        fun y => formMap 1 ((V y).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (p y).1.snd :=
      funext fun y => PiLp.ext fun i => ((hΦ p y).2 i).trans (formMap_one_apply _ _ i).symm
    have h7 : (S.hessianTerm (h.isConnection_carry.2 hA) (Φ p) x).1.snd i =
        (V x).symm ((S.hessianTerm hA p x).1.snd i) := by
      rw [SliceTerm.hessianTerm_snd, SliceTerm.hessianTerm_snd, h6,
        h.deriv_carry hS hA (isConnection_snd p), formMap_one_apply]
    exact (congrArg₂ (· + ·) ((h.hessian_carry hA hΦ hb hp x).2 i) h7).trans
      (map_add (V x).symm _ _).symm

/-- **The terms of order zero** of the perturbed Hessian are carried along. -/
theorem exists_carriesTerm [T2Space N] (hS : h.Keeps S.toFun) :
    ∃ Φ : SmoothSection F.imaginaryPairs ≃ₗᵢ[ℝ] SmoothSection F.imaginaryPairs,
      (∀ u x, (Φ u x).1.fst = (V x).symm (u x).1.fst ∧
        ∀ i, (Φ u x).1.snd i = (V x).symm ((u x).1.snd i)) ∧
      ∀ {A} (hA : F.IsConnection A), CarriesTerm F.isParallelSymbol_imaginaryPairs.operator Φ
        (S.limitTerm hA) (S.limitTerm (h.isConnection_carry.2 hA)) := by
  obtain ⟨Φ, hΦ, hΦ'⟩ := h.isBundleMap.exists_isometry
  have h0 : h.carry 0 = b := funext fun x => by
    rw [carry_apply, Pi.zero_apply, map_zero, zero_add]
  have hb : F.IsConnection b := h0 ▸ h.isConnection_carry.2 isConnection_zero
  have h1 {A : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hA : F.IsConnection A)
      (p : SmoothSection F.imaginaryPairs) : S.limitTerm hA p +
        (F.isParallelSymbol_imaginaryPairs.operator p : Completion (SmoothSection F.imaginaryPairs))
          = (S.hessian hA p : Completion (SmoothSection F.imaginaryPairs)) := by
    rw [SliceTerm.limitTerm_coe, ← Completion.coe_add, sub_add_cancel]
  refine ⟨Φ, hΦ, fun {A} hA p => ?_⟩
  rw [h1, h1, completionCongr_coe, h.perturbedHessian_carry hS hA hΦ hb (hΦ' hb p)]

end FurtherProofs.Orbifold.QuaternionBundle.IsTurn
