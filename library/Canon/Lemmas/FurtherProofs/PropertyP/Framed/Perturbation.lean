/-
Perturbations of the equation of anti-self-duality on a twisted framed four-manifold.
-/
import Canon.Lemmas.Manifold.WeakFrameBilinear
import Canon.Manifold.FrameVolume
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Perturbations of the equation of anti-self-duality

A perturbation adds to the self-dual curvature of a connection `A` a term `P A` which depends on
the values of `A` along paths.  Such a term is bounded, and its variation at a point is bounded by
averages of the variation of `A`.  The averages are kept as one operator `J` on functions to
`[0, ∞]`, the majorant of the perturbation, which is bounded on all Lebesgue spaces; so every
estimate of the perturbation in a norm follows from a pointwise one.  That the term is equivariant
is also asked in the form of an estimate: a function `f` that intertwines two connections up to the
error `df + A f - f B` intertwines the terms up to the averages of the error.

## Main definitions

* `FurtherProofs.PropertyP.Majorant μ`: an averaging operator.
* `FurtherProofs.PropertyP.Perturbation he q`: a perturbation with its derivative, a majorant
  and the pointwise estimates.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

/-- An averaging operator on functions to `[0, ∞]`: monotone, subadditive, homogeneous and bounded
on all Lebesgue spaces. -/
structure Majorant {M : Type*} [MeasurableSpace M] (μ : Measure M) where
  /-- The operator. -/
  toFun : (M → ℝ≥0∞) → M → ℝ≥0∞
  /-- The bound of its norms. -/
  bound : ℝ≥0
  mono {f h : M → ℝ≥0∞} : f ≤ h → toFun f ≤ toFun h
  add_le {f h : M → ℝ≥0∞} : Measurable f → Measurable h → toFun (f + h) ≤ toFun f + toFun h
  smul (c : ℝ≥0) {f : M → ℝ≥0∞} : Measurable f → toFun (fun x => c * f x) = fun x => c * toFun f x
  measurable {f : M → ℝ≥0∞} : Measurable f → Measurable (toFun f)
  eLpNorm_le {f : M → ℝ≥0∞} {p : ℝ≥0∞} : Measurable f → 1 ≤ p →
    eLpNorm (toFun f) p μ ≤ bound * eLpNorm f p μ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} [Fintype ι]

/-- The size of a one-form at a point. -/
def formSize (a : ι → M → ℍ[ℝ]) (x : M) : ℝ≥0∞ :=
  ∑ i, ‖a i x‖ₑ

/-- The size of a one-form and of its derivatives along the frame at a point. -/
def jetSize (e : ι → (x : M) → TangentSpace I x) (a : ι → M → ℍ[ℝ]) (x : M) : ℝ≥0∞ :=
  formSize a x + ∑ i, formSize (fun j => frameDeriv e i (a j)) x

/-- The size of a family of functions and of their derivatives along the frame up to the
order `k`. -/
def orderSize {κ : Type*} [Fintype κ] (e : ι → (x : M) → TangentSpace I x) :
    ℕ → (κ → M → ℍ[ℝ]) → M → ℝ≥0∞
  | 0, a => formSize a
  | k + 1, a => fun x => orderSize e k a x +
      ∑ i, orderSize e k (fun j => frameDeriv e i (a j)) x

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [IsManifold I ∞ M]
  (e : Fin 4 → (x : M) → TangentSpace I x) {G : Type*} [Group G] [MulAction G M]
  (q : G → ℍ[ℝ])

/-- A perturbation `P` of the equation `F⁺ = 0` on the connections of the twisted bundle, with its
derivative and the estimates which the analysis uses. -/
structure Perturbation where
  /-- The term added to the self-dual curvature. -/
  toFun : (Fin 4 → M → ℍ[ℝ]) → Fin 3 → M → ℍ[ℝ]
  /-- Its derivative at the first form in the direction of the second. -/
  deriv : (Fin 4 → M → ℍ[ℝ]) → (Fin 4 → M → ℍ[ℝ]) → Fin 3 → M → ℍ[ℝ]
  /-- The averages along the paths. -/
  majorant : Majorant (frameVolume e)
  /-- A bound of the term. -/
  bound : ℝ≥0
  /-- The set outside of which the term vanishes. -/
  support : Set M
  contMDiff {A : Fin 4 → M → ℍ[ℝ]} (i : Fin 3) : IsConnection I q A →
    ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (toFun A i)
  re_eq_zero {A : Fin 4 → M → ℍ[ℝ]} (i : Fin 3) (x : M) : IsConnection I q A →
    (toFun A i x).re = 0
  isTwisted {A : Fin 4 → M → ℍ[ℝ]} (i : Fin 3) : IsConnection I q A → IsTwisted q (toFun A i)
  eq_zero {A : Fin 4 → M → ℍ[ℝ]} (i : Fin 3) {x : M} : x ∉ support → toFun A i x = 0
  gaugeTransform {A : Fin 4 → M → ℍ[ℝ]} {u : M → ℍ[ℝ]} (i : Fin 3) (x : M) :
    IsConnection I q A → u ∈ gaugeGroup I q →
      toFun (gaugeTransform e u A) i x = (u x)⁻¹ * toFun A i x * u x
  formSize_mul_sub_le {A B : Fin 4 → M → ℍ[ℝ]} {f : M → ℍ[ℝ]} (x : M) :
    IsConnection I q A → IsConnection I q B → ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ f → IsTwisted q f →
      formSize (fun i y => f y * toFun B i y - toFun A i y * f y) x ≤
        majorant.toFun (formSize fun i y => frameDeriv e i f y + A i y * f y - f y * B i y) x
  formSize_le {A : Fin 4 → M → ℍ[ℝ]} (x : M) : IsConnection I q A →
    formSize (toFun A) x ≤ bound
  jetSize_le {A : Fin 4 → M → ℍ[ℝ]} (x : M) : IsConnection I q A →
    ∑ k, formSize (fun i => frameDeriv e k (toFun A i)) x ≤ bound + majorant.toFun (jetSize e A) x
  contMDiff_deriv {A a : Fin 4 → M → ℍ[ℝ]} (i : Fin 3) : IsConnection I q A →
    IsConnection I q a → ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (deriv A a i)
  deriv_add {A a b : Fin 4 → M → ℍ[ℝ]} : IsConnection I q A → IsConnection I q a →
    IsConnection I q b → deriv A (a + b) = deriv A a + deriv A b
  deriv_smul {A a : Fin 4 → M → ℍ[ℝ]} (c : ℝ) : IsConnection I q A → IsConnection I q a →
    deriv A (c • a) = c • deriv A a
  formSize_deriv_le {A a : Fin 4 → M → ℍ[ℝ]} (x : M) : IsConnection I q A → IsConnection I q a →
    formSize (deriv A a) x ≤ majorant.toFun (formSize a) x
  formSize_sub_le {A a : Fin 4 → M → ℍ[ℝ]} (x : M) : IsConnection I q A → IsConnection I q a →
    formSize (toFun (A + a) - toFun A - deriv A a) x ≤ majorant.toFun (formSize a) x ^ 2
  formSize_deriv_sub_le {A a b : Fin 4 → M → ℍ[ℝ]} (x : M) : IsConnection I q A →
    IsConnection I q a → IsConnection I q b →
      formSize (deriv (A + b) a - deriv A a) x ≤
        majorant.toFun (formSize b) x * majorant.toFun (formSize a) x
  jetSize_deriv_le {A a : Fin 4 → M → ℍ[ℝ]} (x : M) : IsConnection I q A → IsConnection I q a →
    ∑ k, formSize (fun i => frameDeriv e k (deriv A a i)) x ≤
      majorant.toFun (jetSize e a) x +
        majorant.toFun (jetSize e A) x * majorant.toFun (formSize a) x
  formSize_secondDifference_le {A a b c : Fin 4 → M → ℍ[ℝ]} (x : M) : IsConnection I q A →
    IsConnection I q a → IsConnection I q b → IsConnection I q c →
      formSize (deriv (A + b + c) a - deriv (A + b) a - deriv (A + c) a + deriv A a) x ≤
        majorant.toFun (formSize b) x * majorant.toFun (formSize c) x *
          majorant.toFun (formSize a) x
  exists_isCompact {K : Set M} : IsCompact K → ∃ L : Set M, IsCompact L ∧
    ∀ f h : M → ℝ≥0∞, EqOn f h L → EqOn (majorant.toFun f) (majorant.toFun h) K
  eLpNorm_six_le {a : Fin 4 → M → ℍ[ℝ]} : IsConnection I q a →
    eLpNorm (majorant.toFun (formSize a)) 6 (frameVolume e) ≤
      bound * eLpNorm (jetSize e a) 2 (frameVolume e)
  orderSize_le (m : ℕ) : IsLocalFrameOn I E ∞ e univ → ∃ C : ℝ≥0,
    ∀ (A : Fin 4 → M → ℍ[ℝ]) (x : M) (R : ℝ≥0), IsConnection I q A → 1 ≤ R →
    (∀ i, 1 ≤ i → i ≤ m → majorant.toFun (orderSize e i A) x ≤ R ^ i) →
      orderSize e m (toFun A) x ≤ C * R ^ m
  orderSize_deriv_le (m : ℕ) : IsLocalFrameOn I E ∞ e univ → ∃ C : ℝ≥0,
    ∀ (A a : Fin 4 → M → ℍ[ℝ]) (x : M) (R B : ℝ≥0),
    IsConnection I q A → IsConnection I q a → 1 ≤ R →
    (∀ i, 1 ≤ i → i ≤ m → majorant.toFun (orderSize e i A) x ≤ R ^ i) →
    (∀ i ≤ m, majorant.toFun (orderSize e i a) x ≤ B * R ^ i) →
      orderSize e m (deriv A a) x ≤ C * B * R ^ m

variable {e q} in
/-- The terms depend only on the connection on the set `L`. -/
def Perturbation.HasDomain (P : Perturbation (I := I) e q) (L : Set M) : Prop :=
  ∀ f h : M → ℝ≥0∞, EqOn f h L → P.majorant.toFun f = P.majorant.toFun h

variable {e q} in
/-- The terms depend only on the connection on a compact set. -/
def Perturbation.HasCompactDomain (P : Perturbation (I := I) e q) : Prop :=
  ∃ L : Set M, IsCompact L ∧ P.HasDomain L

/-- The operator zero as a majorant. -/
instance {M : Type*} [MeasurableSpace M] (μ : Measure M) : Zero (Majorant μ) where
  zero :=
    { toFun := fun _ => 0
      bound := 0
      mono := fun _ => le_rfl
      add_le := fun _ _ => by simp
      smul := fun c _ _ => by simp; rfl
      measurable := fun _ => measurable_zero
      eLpNorm_le := fun _ _ => by simp }

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [IsManifold I ∞ M] in
private theorem frameDeriv_zero (k : Fin 4) (x : M) : frameDeriv e k (0 : M → ℍ[ℝ]) x = 0 :=
  frameDeriv_fun_const e k 0 x

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [IsManifold I ∞ M] in
private theorem orderSize_zero (m : ℕ) (x : M) :
    orderSize e m (0 : Fin 3 → M → ℍ[ℝ]) x = 0 := by
  induction m with
  | zero => simp [orderSize, formSize]
  | succ m ih =>
    have h : ∀ k, (fun j => frameDeriv e k ((0 : Fin 3 → M → ℍ[ℝ]) j)) = 0 := fun k =>
      funext fun j => funext fun x => frameDeriv_zero e k x
    simp only [orderSize, h, ih, Finset.sum_const_zero, add_zero]

/-- The perturbation zero. -/
instance : Zero (Perturbation (I := I) e q) where
  zero :=
    { toFun := fun _ => 0
      deriv := fun _ _ => 0
      majorant := 0
      bound := 0
      support := ∅
      contMDiff := fun _ _ => contMDiff_const
      re_eq_zero := fun _ _ _ => rfl
      isTwisted := fun _ _ g x => by simp
      eq_zero := fun _ _ _ => rfl
      gaugeTransform := fun _ _ _ _ => by simp
      formSize_mul_sub_le := fun _ _ _ _ _ => by simp [formSize]
      formSize_le := fun _ _ => by simp [formSize]
      jetSize_le := fun _ _ => by simp [formSize, frameDeriv_zero]
      contMDiff_deriv := fun _ _ _ => contMDiff_const
      deriv_add := fun _ _ _ => by simp
      deriv_smul := fun _ _ _ => by simp
      formSize_deriv_le := fun _ _ _ => by simp [formSize]
      formSize_sub_le := fun _ _ _ => by simp [formSize]
      formSize_deriv_sub_le := fun _ _ _ _ => by simp [formSize]
      jetSize_deriv_le := fun _ _ _ => by simp [formSize, frameDeriv_zero]
      formSize_secondDifference_le := fun _ _ _ _ _ => by simp [formSize]
      exists_isCompact := fun _ => ⟨∅, isCompact_empty, fun _ _ _ _ _ => rfl⟩
      eLpNorm_six_le := fun _ => by simp [show (0 : Majorant (frameVolume e)).toFun _ = 0 from rfl]
      orderSize_le := fun m _ => ⟨0, fun _ x _ _ _ _ => by simp [orderSize_zero]⟩
      orderSize_deriv_le := fun m _ => ⟨0, fun _ _ x _ _ _ _ _ _ _ => by simp [orderSize_zero]⟩ }

end FurtherProofs.PropertyP
