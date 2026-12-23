/-
The curvature of a connection on a family in the directions of the parameters.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CovariantDivergence
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.SlantForm

/-!
# The identity of Bianchi for families

A smooth family `B` of connections over `M`, with parameters in an open set `U`, together with a
family `Θ` of one-forms on `U`, is a connection over `U × M`.  If the curvature in the mixed
directions has covariant divergence zero, the curvature on two directions of the parameters solves
an equation of second order on `M`.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.covForm_localCurvature`: the identity of Bianchi.
* `FurtherProofs.InstantonKnot.QuaternionBundle.covDivergence_covForm_localCurvature`: the
  equation.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {U : Set P} {p : P}
  {B : P → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {Θ : P → M → P →L[ℝ] ℍ[ℝ]}

/-- The curvature in the mixed directions is a smooth family of forms. -/
theorem isSmoothFamily_mixedCurvature (hU : IsOpen U) (hB : F.forms.IsSmoothFamily U B)
    (hΘ : ∀ v, F.IsSmoothFamily U fun p x => Θ p x v) (v : P) :
    F.forms.IsSmoothFamily U fun p => F.mixedCurvature B Θ p v :=
  (hB.fderiv hU v).sub (isSmoothFamily_covForm hU hB (hΘ v))

variable [FiniteDimensional ℝ P]

omit [FiniteDimensional ℝ E] in
/-- The derivatives of the values of `Θ`. -/
private theorem fderiv_apply (hU : IsOpen U) (hΘ : ∀ v, F.IsSmoothFamily U fun p x => Θ p x v)
    (hp : p ∈ U) (x : M) (v w : P) :
    fderiv ℝ (fun q => Θ q x w) p v = fderiv ℝ (fun q => Θ q x) p v w := by
  have hd : DifferentiableAt ℝ (fun q => Θ q x) p :=
    ((contDiffOn_clm_apply.2 fun v => (hΘ v).contDiffOn x).contDiffAt
      (hU.mem_nhds hp)).differentiableAt (by simp)
  exact congrArg (· v) (hasFDerivAt_apply_const hd w).fderiv

omit [FiniteDimensional ℝ E] in
/-- The curvature on two directions of the parameters. -/
theorem localCurvature_eq (hU : IsOpen U) (hΘ : ∀ v, F.IsSmoothFamily U fun p x => Θ p x v)
    (hp : p ∈ U) (x : M) (v w : P) : localCurvature (fun q => Θ q x) univ p v w =
      fderiv ℝ (fun q => Θ q x w) p v - fderiv ℝ (fun q => Θ q x v) p w + ⁅Θ p x v, Θ p x w⁆ := by
  rw [fderiv_apply hU hΘ hp, fderiv_apply hU hΘ hp, localCurvature, fderivWithin_univ, Ring.lie_def]

omit [FiniteDimensional ℝ E] in
/-- The curvature on two directions of the parameters is a smooth family of sections. -/
theorem isSmoothFamily_localCurvature (hU : IsOpen U)
    (hΘ : ∀ v, F.IsSmoothFamily U fun p x => Θ p x v) (v w : P) :
    F.IsSmoothFamily U fun p x => localCurvature (fun q => Θ q x) univ p v w := by
  have h := (((hΘ w).fderiv hU v).sub ((hΘ v).fderiv hU w)).add
    ((F.isParallelPairing_mul.isSmoothFamily (hΘ v) (hΘ w)).sub
      (F.isParallelPairing_mul.isSmoothFamily (hΘ w) (hΘ v)))
  exact h.congr fun p hp x => localCurvature_eq hU hΘ hp x v w

variable [I.Boundaryless]

omit [FiniteDimensional ℝ P] [I.Boundaryless] in
private theorem contDiffAt_apply (hU : IsOpen U) (hB : F.forms.IsSmoothFamily U B) (hp : p ∈ U)
    (x : M) : ContDiffAt ℝ 2 (fun q => B q x) p :=
  ((hB.contDiffOn x).contDiffAt (hU.mem_nhds hp)).of_le ENat.LEInfty.out

omit [FiniteDimensional ℝ P] in
/-- The derivative of the curvature in the mixed directions. -/
private theorem fderiv_mixedCurvature (hU : IsOpen U) (hB : F.forms.IsSmoothFamily U B)
    (hΘ : ∀ v, F.IsSmoothFamily U fun p x => Θ p x v) (hp : p ∈ U) (v w : P) (x : M) (i : Fin n) :
    fderiv ℝ (fun q => F.mixedCurvature B Θ q v x) p w i =
      fderiv ℝ (fderiv ℝ fun q => B q x) p w v i -
        (F.covForm (B p) (fun y => fderiv ℝ (fun q => Θ q y v) p w) x i +
          ⁅fderiv ℝ (fun q => B q x) p w i, Θ p x v⁆) := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ fun q => B q x) p :=
    (contDiffAt_apply hU hB hp x).fderiv_right (m := 1) (by norm_num) |>.differentiableAt (by simp)
  have h2 : HasFDerivAt (fun q => fderiv ℝ (fun q => B q x) q v)
      ((fderiv ℝ (fderiv ℝ fun q => B q x) p).flip v) p := by
    simpa using h1.hasFDerivAt.clm_apply (hasFDerivAt_const v p)
  have h3 : DifferentiableAt ℝ (fun q => F.covForm (B q) (fun y => Θ q y v) x) p :=
    (((isSmoothFamily_covForm hU hB (hΘ v)).contDiffOn x).contDiffAt
      (hU.mem_nhds hp)).differentiableAt (by simp)
  rw [← fderiv_covForm hU hB (hΘ v) hp w x i]
  exact congrArg (fun L => L w i) (h2.sub h3.hasFDerivAt).fderiv

/-- **The identity of Bianchi** for two directions of the parameters and one of the manifold. -/
theorem covForm_localCurvature (hU : IsOpen U) (hB : F.forms.IsSmoothFamily U B)
    (hΘ : ∀ v, F.IsSmoothFamily U fun p x => Θ p x v) (hp : p ∈ U) (v w : P) (x : M) (i : Fin n) :
    F.covForm (B p) (fun y => localCurvature (fun q => Θ q y) univ p v w) x i =
      fderiv ℝ (fun q => F.mixedCurvature B Θ q v x) p w i +
        ⁅Θ p x w, F.mixedCurvature B Θ p v x i⁆ -
      (fderiv ℝ (fun q => F.mixedCurvature B Θ q w x) p v i +
        ⁅Θ p x v, F.mixedCurvature B Θ p w x i⁆) := by
  have hs : fderiv ℝ (fderiv ℝ fun q => B q x) p w v = fderiv ℝ (fderiv ℝ fun q => B q x) p v w :=
    ((contDiffAt_apply hU hB hp x).isSymmSndFDerivAt (by simp)).eq w v
  have hd (v : P) := ((hΘ v).isSmooth hp).isDiffAt x
  have hdd (v w : P) := (((hΘ w).fderiv hU v).isSmooth hp).isDiffAt x
  have h1 : F.deriv i (fun y => localCurvature (fun q => Θ q y) univ p v w) x =
      F.deriv i (fun y => fderiv ℝ (fun q => Θ q y w) p v) x -
        F.deriv i (fun y => fderiv ℝ (fun q => Θ q y v) p w) x +
        (⁅F.deriv i (fun y => Θ p y v) x, Θ p x w⁆ +
          ⁅Θ p x v, F.deriv i (fun y => Θ p y w) x⁆) := by
    rw [show (fun y => localCurvature (fun q => Θ q y) univ p v w) = fun y =>
      fderiv ℝ (fun q => Θ q y w) p v - fderiv ℝ (fun q => Θ q y v) p w + ⁅Θ p y v, Θ p y w⁆ from
        funext fun y => localCurvature_eq hU hΘ hp y v w]
    rw [MetricBundle.deriv_add ((hdd v w).sub (hdd w v)) (isSmooth_lie ((hΘ v).isSmooth hp)
      ((hΘ w).isSmooth hp) |>.isDiffAt x), MetricBundle.deriv_sub (hdd v w) (hdd w v),
      deriv_lie (hd v) (hd w)]
  rw [covForm_apply, h1, localCurvature_eq hU hΘ hp, fderiv_mixedCurvature hU hB hΘ hp,
    fderiv_mixedCurvature hU hB hΘ hp, hs]
  simp only [mixedCurvature, covForm_apply, PiLp.sub_apply, Ring.lie_def]
  noncomm_ring

/-- The divergence of the identity of Bianchi. -/
theorem covDivergence_covForm_localCurvature_eq (hU : IsOpen U) (hB : F.forms.IsSmoothFamily U B)
    (hΘ : ∀ v, F.IsSmoothFamily U fun p x => Θ p x v) (hp : p ∈ U) (v w : P) (x : M) :
    F.covDivergence (B p) (F.covForm (B p) fun y => localCurvature (fun q => Θ q y) univ p v w) x =
      (2 : ℝ) • ∑ i, ⁅F.mixedCurvature B Θ p v x i, F.mixedCurvature B Θ p w x i⁆ +
        (fderiv ℝ (fun q => F.covDivergence (B q) (F.mixedCurvature B Θ q v) x) p w +
          ⁅Θ p x w, F.covDivergence (B p) (F.mixedCurvature B Θ p v) x⁆) -
        (fderiv ℝ (fun q => F.covDivergence (B q) (F.mixedCurvature B Θ q w) x) p v +
          ⁅Θ p x v, F.covDivergence (B p) (F.mixedCurvature B Θ p w) x⁆) := by
  have hm := isSmoothFamily_mixedCurvature hU hB hΘ
  have h1 (v w : P) : F.covDivergence (B p)
      (fun y => fderiv ℝ (fun q => F.mixedCurvature B Θ q v y) p w) x =
        fderiv ℝ (fun q => F.covDivergence (B q) (F.mixedCurvature B Θ q v) x) p w -
          ∑ i, ⁅fderiv ℝ (fun q => B q x) p w i, F.mixedCurvature B Θ p v x i⁆ :=
    eq_sub_of_add_eq (fderiv_covDivergence hU hB (hm v) hp w x).symm
  have h2 (v w : P) := covDivergence_lie (A := B p) (((hΘ w).isSmooth hp).isDiffAt x)
    (((hm v).isSmooth hp).isDiffAt x)
  have h3 : F.covForm (B p) (fun y => localCurvature (fun q => Θ q y) univ p v w) =
      ((fun y => fderiv ℝ (fun q => F.mixedCurvature B Θ q v y) p w) +
        fun y => WithLp.toLp 2 fun i => ⁅Θ p y w, F.mixedCurvature B Θ p v y i⁆) -
      ((fun y => fderiv ℝ (fun q => F.mixedCurvature B Θ q w y) p v) +
        fun y => WithLp.toLp 2 fun i => ⁅Θ p y v, F.mixedCurvature B Θ p w y i⁆) :=
    funext fun y => PiLp.ext fun i => covForm_localCurvature hU hB hΘ hp v w y i
  have h4 (v w : P) := (((hm v).fderiv hU w).isSmooth hp).isDiffAt x
  have h5 (v w : P) : F.forms.IsDiffAt
      (fun y => WithLp.toLp 2 fun i => ⁅Θ p y w, F.mixedCurvature B Θ p v y i⁆) x := by
    have h := ((F.isParallelPairing_mul.forms.isSmooth ((hΘ w).isSmooth hp)
      ((hm v).isSmooth hp)).sub (F.isParallelPairing_mul.flip.forms.isSmooth ((hΘ w).isSmooth hp)
        ((hm v).isSmooth hp))).isDiffAt x
    exact h
  have h7 (v w : P) : F.covDivergence (B p)
      ((fun y => fderiv ℝ (fun q => F.mixedCurvature B Θ q v y) p w) +
        fun y => WithLp.toLp 2 fun i => ⁅Θ p y w, F.mixedCurvature B Θ p v y i⁆) x =
      fderiv ℝ (fun q => F.covDivergence (B q) (F.mixedCurvature B Θ q v) x) p w +
        ⁅Θ p x w, F.covDivergence (B p) (F.mixedCurvature B Θ p v) x⁆ -
          ∑ i, ⁅F.mixedCurvature B Θ p w x i, F.mixedCurvature B Θ p v x i⁆ := by
    have h (i : Fin n) : ⁅F.mixedCurvature B Θ p w x i, F.mixedCurvature B Θ p v x i⁆ =
        ⁅fderiv ℝ (fun q => B q x) p w i, F.mixedCurvature B Θ p v x i⁆ -
          ⁅F.covForm (B p) (fun y => Θ p y w) x i, F.mixedCurvature B Θ p v x i⁆ := by
      simp only [mixedCurvature, PiLp.sub_apply, Ring.lie_def]
      noncomm_ring
    rw [covDivergence_add (h4 v w) (h5 v w), h1, h2]
    simp only [h, Finset.sum_sub_distrib]
    abel
  refine (congrArg (F.covDivergence (B p) · x) h3).trans ((covDivergence_sub ((h4 v w).add (h5 v w))
    ((h4 w v).add (h5 w v))).trans ((congrArg₂ (· - ·) (h7 v w) (h7 w v)).trans ?_))
  have h8 : ∑ i, ⁅F.mixedCurvature B Θ p w x i, F.mixedCurvature B Θ p v x i⁆ =
      -∑ i, ⁅F.mixedCurvature B Θ p v x i, F.mixedCurvature B Θ p w x i⁆ := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [Ring.lie_def, Ring.lie_def, neg_sub]
  rw [h8, two_smul]
  abel

/-- **The equation for the curvature on two directions of the parameters.** -/
theorem covDivergence_covForm_localCurvature (hU : IsOpen U) (hB : F.forms.IsSmoothFamily U B)
    (hΘ : ∀ v, F.IsSmoothFamily U fun p x => Θ p x v)
    (h0 : ∀ q ∈ U, ∀ v x, F.covDivergence (B q) (F.mixedCurvature B Θ q v) x = 0) (hp : p ∈ U)
    (v w : P) (x : M) : F.covDivergence (B p)
      (F.covForm (B p) fun y => localCurvature (fun q => Θ q y) univ p v w) x =
        (2 : ℝ) • ∑ i, ⁅F.mixedCurvature B Θ p v x i, F.mixedCurvature B Θ p w x i⁆ := by
  have h (v w : P) :
      fderiv ℝ (fun q => F.covDivergence (B q) (F.mixedCurvature B Θ q v) x) p w = 0 := by
    have h3 : (fun q => F.covDivergence (B q) (F.mixedCurvature B Θ q v) x) =ᶠ[nhds p] fun _ => 0 :=
      Filter.eventually_of_mem (hU.mem_nhds hp) fun q hq => h0 q hq v x
    rw [h3.fderiv_eq, fderiv_fun_const]
    rfl
  simp [covDivergence_covForm_localCurvature_eq hU hB hΘ hp, h, h0 p hp, Ring.lie_def]

end FurtherProofs.InstantonKnot.QuaternionBundle
