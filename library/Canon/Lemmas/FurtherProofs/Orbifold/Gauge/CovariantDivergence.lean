/-
The covariant divergence of one-forms over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CovariantDivergence
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CovariantForm
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Family

/-!
# The covariant divergence over orbifolds

The divergence of one-forms with respect to a connection `A` of a bundle of quaternion algebras over
an orbifold, the rules of Leibniz for it and for the covariant derivative, and the derivatives in
the parameters of smooth families.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.covDivergence`: the covariant divergence.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.covForm_lie`,
  `FurtherProofs.Orbifold.QuaternionBundle.covDivergence_lie`: the rules of Leibniz.
* `FurtherProofs.Orbifold.QuaternionBundle.fderiv_covForm`,
  `FurtherProofs.Orbifold.QuaternionBundle.fderiv_covDivergence`: derivatives in parameters.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}

/-- The covariant divergence of the one-form `a`. -/
def covDivergence (F : QuaternionBundle T) (A a : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (x : X) :
    ℍ[ℝ] :=
  F.divergence a x + ∑ i, ⁅A x i, a x i⁆

variable {F : QuaternionBundle T} {A a b : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {f g : X → ℍ[ℝ]}
  {x : X}

/-- The covariant derivative is that on the manifold, at the chosen point. -/
theorem covForm_eq (A : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (f : X → ℍ[ℝ]) (x : X) :
    F.covForm A f x = F.onCover.covForm (A ∘ proj) (f ∘ proj) (lift x) := by
  ext i : 1
  rw [covForm_apply, InstantonKnot.QuaternionBundle.covForm_apply, Function.comp_apply,
    Function.comp_apply, proj_lift]
  rfl

/-- The covariant divergence is that on the manifold, at the chosen point. -/
theorem covDivergence_eq (A a : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (x : X) :
    F.covDivergence A a x = F.onCover.covDivergence (A ∘ proj) (a ∘ proj) (lift x) := by
  rw [covDivergence, InstantonKnot.QuaternionBundle.covDivergence, Function.comp_apply,
    Function.comp_apply, proj_lift]
  rfl

theorem covDivergence_add (ha : F.forms.IsDiffAt a x) (hb : F.forms.IsDiffAt b x) :
    F.covDivergence A (a + b) x = F.covDivergence A a x + F.covDivergence A b x := by
  simp only [covDivergence_eq]
  exact InstantonKnot.QuaternionBundle.covDivergence_add (F := F.onCover) ha.lift hb.lift

theorem covDivergence_sub (ha : F.forms.IsDiffAt a x) (hb : F.forms.IsDiffAt b x) :
    F.covDivergence A (a - b) x = F.covDivergence A a x - F.covDivergence A b x := by
  simp only [covDivergence_eq]
  exact InstantonKnot.QuaternionBundle.covDivergence_sub (F := F.onCover) ha.lift hb.lift

theorem covDivergence_smul (ha : F.forms.IsDiffAt a x) (c : ℝ) :
    F.covDivergence A (c • a) x = c • F.covDivergence A a x := by
  simp only [covDivergence_eq]
  exact InstantonKnot.QuaternionBundle.covDivergence_smul (F := F.onCover) ha.lift c

theorem covExtDeriv_smul (ha : F.forms.IsDiffAt a x) (c : ℝ) (i j : Fin n) :
    F.covExtDeriv A (c • a) i j x = c • F.covExtDeriv A a i j x := by
  simp only [covExtDeriv_eq]
  exact InstantonKnot.QuaternionBundle.covExtDeriv_smul (F := F.onCover) ha.lift c i j

/-- The covariant divergence of an imaginary form is imaginary. -/
theorem re_covDivergence (ha : F.forms.IsDiffAt a x) (h0 : ∀ x i, (a x i).re = 0) :
    (F.covDivergence A a x).re = 0 := by
  rw [covDivergence_eq]
  exact InstantonKnot.QuaternionBundle.re_covDivergence (F := F.onCover) ha.lift
    fun y => h0 (proj y)

/-- **The Leibniz rule for the covariant derivative of a bracket.** -/
theorem covForm_lie (hf : F.IsDiffAt f x) (hg : F.IsDiffAt g x) (i : Fin n) :
    F.covForm A (fun y => ⁅f y, g y⁆) x i =
      ⁅F.covForm A f x i, g x⁆ + ⁅f x, F.covForm A g x i⁆ := by
  have h := InstantonKnot.QuaternionBundle.covForm_lie (F := F.onCover) (A := A ∘ proj) hf.lift
    hg.lift i
  simp only [Function.comp_apply, proj_lift] at h
  rw [covForm_eq, covForm_eq, covForm_eq]
  exact h

/-- **The Leibniz rule for the covariant divergence of a bracket.** -/
theorem covDivergence_lie (hf : F.IsDiffAt f x) (ha : F.forms.IsDiffAt a x) :
    F.covDivergence A (fun y => WithLp.toLp 2 fun i => ⁅f y, a y i⁆) x =
      ∑ i, ⁅F.covForm A f x i, a x i⁆ + ⁅f x, F.covDivergence A a x⁆ := by
  have h := InstantonKnot.QuaternionBundle.covDivergence_lie (F := F.onCover) (A := A ∘ proj)
    hf.lift ha.lift
  simp only [Function.comp_apply, proj_lift] at h
  rw [covForm_eq, covDivergence_eq, covDivergence_eq]
  exact h

variable [I.Boundaryless]

/-- The covariant divergence on the manifold over the orbifold. -/
theorem covDivergence_comp_proj (A : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (ha : F.forms.IsSmooth a) :
    F.covDivergence A a ∘ proj = F.onCover.covDivergence (A ∘ proj) (a ∘ proj) :=
  funext fun y => congrArg (· + ∑ i, ⁅A (proj y) i, a (proj y) i⁆)
    (congrFun (MetricBundle.divergence_comp_proj ha) y)

/-- The covariant divergence of a smooth form is smooth. -/
theorem isSmooth_covDivergence (hA : F.forms.IsSmooth A) (ha : F.forms.IsSmooth a) :
    F.IsSmooth (F.covDivergence A a) := by
  rw [MetricBundle.IsSmooth, covDivergence_comp_proj A ha]
  exact InstantonKnot.QuaternionBundle.isSmooth_covDivergence (F := F.onCover) hA ha

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {U : Set P} {p : P}
  {B a : P → X → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {f : P → X → ℍ[ℝ]}

/-- The covariant derivatives of a smooth family of sections. -/
theorem isSmoothFamily_covForm (hU : IsOpen U) (hB : F.forms.IsSmoothFamily U B)
    (hf : F.IsSmoothFamily U f) :
    F.forms.IsSmoothFamily U fun p => F.covForm (B p) (f p) :=
  (InstantonKnot.QuaternionBundle.isSmoothFamily_covForm (F := F.onCover) hU hB hf).congr
    fun p hp y => covForm_proj (B p) ((hf.isSmooth hp).isDiffAt (proj y))

/-- The covariant divergences of a smooth family of forms. -/
theorem isSmoothFamily_covDivergence (hU : IsOpen U) (hB : F.forms.IsSmoothFamily U B)
    (ha : F.forms.IsSmoothFamily U a) :
    F.IsSmoothFamily U fun p => F.covDivergence (B p) (a p) :=
  (InstantonKnot.QuaternionBundle.isSmoothFamily_covDivergence (F := F.onCover) hU hB ha).congr
    fun p hp y => congrFun (covDivergence_comp_proj (B p) (ha.isSmooth hp)) y

/-- **The derivative of a covariant derivative** in the parameters. -/
theorem fderiv_covForm (hU : IsOpen U) (hB : F.forms.IsSmoothFamily U B) (hf : F.IsSmoothFamily U f)
    (hp : p ∈ U) (v : P) (x : X) (i : Fin n) :
    fderiv ℝ (fun q => F.covForm (B q) (f q) x) p v i =
      F.covForm (B p) (fun y => fderiv ℝ (fun q => f q y) p v) x i +
        ⁅fderiv ℝ (fun q => B q x) p v i, f p x⁆ := by
  have h := InstantonKnot.QuaternionBundle.fderiv_covForm (F := F.onCover) hU hB hf hp v (lift x) i
  simp only [Function.comp_apply, proj_lift] at h
  simp only [covForm_eq]
  exact h

/-- **The derivative of a covariant divergence** in the parameters. -/
theorem fderiv_covDivergence (hU : IsOpen U) (hB : F.forms.IsSmoothFamily U B)
    (ha : F.forms.IsSmoothFamily U a) (hp : p ∈ U) (v : P) (x : X) :
    fderiv ℝ (fun q => F.covDivergence (B q) (a q) x) p v =
      F.covDivergence (B p) (fun y => fderiv ℝ (fun q => a q y) p v) x +
        ∑ i, ⁅fderiv ℝ (fun q => B q x) p v i, a p x i⁆ := by
  have h := InstantonKnot.QuaternionBundle.fderiv_covDivergence (F := F.onCover) hU hB ha hp v
    (lift x)
  simp only [Function.comp_apply, proj_lift] at h
  simp only [covDivergence_eq]
  exact h

end FurtherProofs.Orbifold.QuaternionBundle
