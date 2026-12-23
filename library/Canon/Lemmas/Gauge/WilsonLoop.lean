/-
Lemmas on the holonomy of an algebra-valued one-form along a path, for the Wilson loop observable:
gauge transformations, reparametrisations, the opposite algebra, explicit solutions, and the gauge
fields, contours and representations of the tests.
-/
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.Algebra.Module.Alternating.Basic
import Canon.Lemmas.Manifold.ConnectionHolonomy
import Canon.Manifold.ConnectionHolonomy

/-!
# Lemmas for the Wilson loop observable

The holonomy of a one-form `Ω` with values in a normed algebra along a path `Γ : [a, b] → M` is
the solution `h` of `h' t = Ω (Γ' t) * h t` with `h a = 1` (`Manifold.IsHolonomy`).  For a
one-form with values in the opposite algebra, it is the solution `k` of `k' t = k t * Ω (Γ' t)`:
the path-ordered exponential with later times to the right.

* `Gauge.isHolonomy_gauge`, `Gauge.isHolonomy_gauge_symm`: for maps `g`, `g'` from `M` to the
  algebra with `g * g' = 1` and `g' * g = 1`, the holonomy of `g Ω g' + dg g'` is
  `t ↦ g (Γ t) * h t * g' (Γ a)`, and conversely.
* `Gauge.isHolonomy_comp_reparam`: the holonomy along the reparametrised path `Γ ∘ φ` is
  `h ∘ φ`.
* `Gauge.isHolonomy_op_iff`: the holonomy in the opposite algebra is the only solution of
  `k' t = k t * Ω (Γ' t)` with `k a = 1`.
* `Gauge.isHolonomy_op_gauge`, `Gauge.isHolonomy_op_gauge_symm`: in the opposite algebra, the
  holonomy of `g' Ω g + g' dg` is `t ↦ g' (Γ a) * h t * g (Γ t)`, and conversely.
* `Gauge.linearOfOneForm`: the linear form `v ↦ η ![v]` of a differential one-form.
* `Gauge.isHolonomy_exp_of_const`: if `Ω (Γ' t)` is a constant `X` along a path of a normed
  space, the holonomy is `t ↦ exp ((t - a) X)`.
* `Gauge.isHolonomy_of_hasDerivWithinAt`, `Gauge.isHolonomy_apply_right_eq`: a solution of the
  equation with a continuous coefficient is the holonomy, and the holonomy is any solution.
* `Gauge.circlePath`, `Gauge.linePath`, `Gauge.circulationForm X`: the unit circle and a segment
  in `ℂ × ℝ`, and the one-form `(x dy - y dx) X` with values in a Lie algebra, which has the
  constant value `X` on the velocities of the circle and vanishes along the segment.
* `Gauge.twistForm`, `Gauge.twistHol`, `Gauge.twistHolRev`: a gauge field on `ℂ × ℝ` with values
  in the complex matrices of size two whose values along the circle do not commute, and its
  path-ordered exponentials along the circle for the two orders of the product.
* `Gauge.isHolonomy_circlePath_of_apply`, `Gauge.isHolonomy_linePath_of_apply`,
  `Gauge.isHolonomy_circlePath_of_hasDerivAt`, `Gauge.isHolonomy_unop_apply_circlePath`:
  holonomies of matrix-valued one-forms along the circle and the segment.
* `Gauge.diagonalRep d`, `Gauge.dualRep`: the representation `x ↦ x • diagonal d` of the abelian
  Lie algebra `ℝ`, and the dual `X ↦ -Xᵀ` of the defining representation of the matrices.
* `Gauge.trace_exp_smul_diagonal`: the trace of `exp (r • diagonal d)` is the sum of the
  numbers `exp (r d i)`.
-/

open scoped Manifold ContDiff

open Set Manifold MulOpposite

noncomputable section

namespace Gauge

/-! ### Gauge transformations and reparametrisations -/

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

omit [IsManifold I ∞ M] in
/-- The derivative along a path `Γ` of a differentiable map `u` from a manifold to a normed
algebra: the derivative of `u` applied to the velocity of `Γ`. -/
theorem hasDerivWithinAt_comp_path {u : M → 𝔸} {Γ : ℝ → M} {a b t : ℝ}
    (hu : MDifferentiableAt I 𝓘(ℝ, 𝔸) u (Γ t))
    (hΓ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I Γ (Icc a b) t) :
    HasDerivWithinAt (fun s => u (Γ s))
      (NormedSpace.fromTangentSpace (u (Γ t)) (mfderiv I 𝓘(ℝ, 𝔸) u (Γ t)
        (mfderivWithin 𝓘(ℝ, ℝ) I Γ (Icc a b) t (1 : ℝ)))) (Icc a b) t := by
  have h1 := hu.hasMFDerivAt.comp_hasMFDerivWithinAt t hΓ.hasMFDerivWithinAt
  have h2 : HasFDerivWithinAt (𝕜 := ℝ) (E := ℝ) (F := 𝔸) (fun s => u (Γ s)) _ (Icc a b) t :=
    hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 h1
  exact h2.hasDerivWithinAt

omit [IsManifold I ∞ M] in
/-- Let `g` and `g'` be differentiable maps from the manifold `M` to a normed algebra, inverse
to each other: `g x * g' x = 1`.  Along a differentiable path `Γ` the derivative of `g'` is
`-g' dg g'`. -/
theorem fromTangentSpace_mfderiv_inverse_path {g g' : M → 𝔸}
    (hg : MDifferentiable I 𝓘(ℝ, 𝔸) g) (hg' : MDifferentiable I 𝓘(ℝ, 𝔸) g')
    (h1 : ∀ x, g x * g' x = 1) (h2 : ∀ x, g' x * g x = 1) {a b : ℝ} (hab : a < b) {Γ : ℝ → M}
    {t : ℝ} (ht : t ∈ Icc a b) (hΓ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I Γ (Icc a b) t) :
    NormedSpace.fromTangentSpace (g' (Γ t)) (mfderiv I 𝓘(ℝ, 𝔸) g' (Γ t)
        (mfderivWithin 𝓘(ℝ, ℝ) I Γ (Icc a b) t (1 : ℝ))) =
      -(g' (Γ t) * (NormedSpace.fromTangentSpace (g (Γ t)) (mfderiv I 𝓘(ℝ, 𝔸) g (Γ t)
        (mfderivWithin 𝓘(ℝ, ℝ) I Γ (Icc a b) t (1 : ℝ))) * g' (Γ t))) := by
  have hud : UniqueDiffWithinAt ℝ (Icc a b) t := uniqueDiffOn_Icc hab t ht
  have hprod := (hasDerivWithinAt_comp_path (hg (Γ t)) hΓ).mul
    (hasDerivWithinAt_comp_path (hg' (Γ t)) hΓ)
  have hconst : HasDerivWithinAt (fun s => g (Γ s) * g' (Γ s)) (0 : 𝔸) (Icc a b) t := by
    have : (fun s => g (Γ s) * g' (Γ s)) = fun _ => (1 : 𝔸) := funext fun s => h1 (Γ s)
    rw [this]
    exact hasDerivWithinAt_const t (Icc a b) (1 : 𝔸)
  have hz := (hprod.derivWithin hud).symm.trans (hconst.derivWithin hud)
  have hz' := congrArg (fun y => g' (Γ t) * y) hz
  have c2 : ∀ (x : M) (y : 𝔸), g' x * (g x * y) = y := fun x y => by
    rw [← mul_assoc, h2, one_mul]
  simp only [mul_add, c2, mul_zero] at hz'
  exact eq_neg_of_add_eq_zero_right hz'

/-- Let `g` and `g'` be differentiable maps from the manifold `M` to a normed algebra, inverse
to each other: `g x * g' x = 1` and `g' x * g x = 1`.  Let `Ω'` be a one-form that agrees along
the path `Γ` with `g Ω g' + dg g'`.  If `h` is the holonomy of the one-form `Ω` along `Γ` on
`[a, b]`, then the holonomy of `Ω'` along `Γ` is `t ↦ g (Γ t) * h t * g' (Γ a)`. -/
theorem isHolonomy_gauge {Ω Ω' : (x : M) → TangentSpace I x →L[ℝ] 𝔸} {g g' : M → 𝔸}
    (hg : MDifferentiable I 𝓘(ℝ, 𝔸) g) (hg' : MDifferentiable I 𝓘(ℝ, 𝔸) g')
    (h1 : ∀ x, g x * g' x = 1) (h2 : ∀ x, g' x * g x = 1) {a b : ℝ} {Γ : ℝ → M}
    (hΩ : ∀ t ∈ Icc a b, Ω' (Γ t) (mfderivWithin 𝓘(ℝ, ℝ) I Γ (Icc a b) t (1 : ℝ)) =
      g (Γ t) * Ω (Γ t) (mfderivWithin 𝓘(ℝ, ℝ) I Γ (Icc a b) t (1 : ℝ)) * g' (Γ t) +
        NormedSpace.fromTangentSpace (g (Γ t)) (mfderiv I 𝓘(ℝ, 𝔸) g (Γ t)
          (mfderivWithin 𝓘(ℝ, ℝ) I Γ (Icc a b) t (1 : ℝ))) * g' (Γ t))
    {h : ℝ → 𝔸} (hh : IsHolonomy I Ω a b Γ h) :
    IsHolonomy I Ω' a b Γ fun t => g (Γ t) * h t * g' (Γ a) := by
  obtain ⟨hab, hΓ, h0, hd, huniq⟩ := hh
  have hΓd : ∀ t ∈ Icc a b, MDifferentiableWithinAt 𝓘(ℝ, ℝ) I Γ (Icc a b) t :=
    fun t ht => (hΓ t ht).mdifferentiableWithinAt (by simp)
  -- the derivatives of `g` and `g'` along the path
  have hD := fun t (ht : t ∈ Icc a b) => hasDerivWithinAt_comp_path (hg (Γ t)) (hΓd t ht)
  have hD' := fun t (ht : t ∈ Icc a b) => hasDerivWithinAt_comp_path (hg' (Γ t)) (hΓd t ht)
  -- cancellation rules
  have c1 : ∀ (x : M) (y : 𝔸), g x * (g' x * y) = y := fun x y => by
    rw [← mul_assoc, h1, one_mul]
  have c2 : ∀ (x : M) (y : 𝔸), g' x * (g x * y) = y := fun x y => by
    rw [← mul_assoc, h2, one_mul]
  refine ⟨hab, hΓ, ?_, fun t ht => ?_, fun k hk0 hk => ?_⟩
  · show g (Γ a) * h a * g' (Γ a) = 1
    rw [h0, mul_one, h1]
  · have hprod := ((hD t ht).mul (hd t ht)).mul_const (g' (Γ a))
    refine hprod.congr_deriv ?_
    rw [hΩ t ht]
    simp only [add_mul, mul_assoc, c2]
    rw [add_comm]
  · -- transport a solution back
    have hm : ∀ t ∈ Icc a b, HasDerivWithinAt (fun s => g' (Γ s) * k s * g (Γ a))
        (Ω (Γ t) (mfderivWithin 𝓘(ℝ, ℝ) I Γ (Icc a b) t (1 : ℝ)) *
          (g' (Γ t) * k t * g (Γ a))) (Icc a b) t := by
      intro t ht
      have hprod := ((hD' t ht).mul (hk t ht)).mul_const (g (Γ a))
      refine hprod.congr_deriv ?_
      rw [fromTangentSpace_mfderiv_inverse_path hg hg' h1 h2 hab ht (hΓd t ht), hΩ t ht]
      simp only [add_mul, mul_add, mul_assoc, c2, neg_mul]
      abel
    have hm0 : g' (Γ a) * k a * g (Γ a) = 1 := by rw [hk0, mul_one, h2]
    have hmh := huniq (fun s => g' (Γ s) * k s * g (Γ a)) hm0 hm
    intro t ht
    have := hmh ht
    show k t = g (Γ t) * h t * g' (Γ a)
    rw [← this]
    show k t = g (Γ t) * (g' (Γ t) * k t * g (Γ a)) * g' (Γ a)
    simp only [mul_assoc, c1, h1, mul_one]

/-- The converse of `Gauge.isHolonomy_gauge`: if `h'` is the holonomy along `Γ` of a one-form
`Ω'` that agrees along `Γ` with `g Ω g' + dg g'`, then the holonomy of `Ω` along `Γ` is
`t ↦ g' (Γ t) * h' t * g (Γ a)`. -/
theorem isHolonomy_gauge_symm {Ω Ω' : (x : M) → TangentSpace I x →L[ℝ] 𝔸} {g g' : M → 𝔸}
    (hg : MDifferentiable I 𝓘(ℝ, 𝔸) g) (hg' : MDifferentiable I 𝓘(ℝ, 𝔸) g')
    (h1 : ∀ x, g x * g' x = 1) (h2 : ∀ x, g' x * g x = 1) {a b : ℝ} {Γ : ℝ → M}
    (hΩ : ∀ t ∈ Icc a b, Ω' (Γ t) (mfderivWithin 𝓘(ℝ, ℝ) I Γ (Icc a b) t (1 : ℝ)) =
      g (Γ t) * Ω (Γ t) (mfderivWithin 𝓘(ℝ, ℝ) I Γ (Icc a b) t (1 : ℝ)) * g' (Γ t) +
        NormedSpace.fromTangentSpace (g (Γ t)) (mfderiv I 𝓘(ℝ, 𝔸) g (Γ t)
          (mfderivWithin 𝓘(ℝ, ℝ) I Γ (Icc a b) t (1 : ℝ))) * g' (Γ t))
    {h' : ℝ → 𝔸} (hh : IsHolonomy I Ω' a b Γ h') :
    IsHolonomy I Ω a b Γ fun t => g' (Γ t) * h' t * g (Γ a) := by
  refine isHolonomy_gauge hg' hg h2 h1 (fun t ht => ?_) hh
  have hΓd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I Γ (Icc a b) t :=
    (hh.2.1 t ht).mdifferentiableWithinAt (by simp)
  have c2 : ∀ (x : M) (y : 𝔸), g' x * (g x * y) = y := fun x y => by
    rw [← mul_assoc, h2, one_mul]
  rw [fromTangentSpace_mfderiv_inverse_path hg hg' h1 h2 hh.1 ht hΓd, hΩ t ht]
  simp only [add_mul, mul_add, mul_assoc, c2, h2, mul_one, neg_mul]
  abel

/-- Let `φ : [c, d] → [a, b]` be smooth with `φ c = a`, and let `ψ : [a, b] → [c, d]` be a
differentiable inverse of `φ`.  If `h` is the holonomy of the one-form `Ω` along the path `Γ` on
`[a, b]`, then `h ∘ φ` is the holonomy of `Ω` along the reparametrised path `Γ ∘ φ` on
`[c, d]`. -/
theorem isHolonomy_comp_reparam {Ω : (x : M) → TangentSpace I x →L[ℝ] 𝔸} {a b c d : ℝ}
    {φ ψ : ℝ → ℝ} {Γ : ℝ → M} {h : ℝ → 𝔸} (hcd : c < d)
    (hφ : ContDiffOn ℝ ∞ φ (Icc c d)) (hψ : DifferentiableOn ℝ ψ (Icc a b))
    (hφm : MapsTo φ (Icc c d) (Icc a b)) (hψm : MapsTo ψ (Icc a b) (Icc c d))
    (hφψ : ∀ t ∈ Icc a b, φ (ψ t) = t) (hψφ : ∀ s ∈ Icc c d, ψ (φ s) = s) (hφc : φ c = a)
    (hh : IsHolonomy I Ω a b Γ h) : IsHolonomy I Ω c d (Γ ∘ φ) (h ∘ φ) := by
  obtain ⟨hab, hΓ, h0, hd, huniq⟩ := hh
  have hudc : ∀ s ∈ Icc c d, UniqueDiffWithinAt ℝ (Icc c d) s := uniqueDiffOn_Icc hcd
  have huda : ∀ t ∈ Icc a b, UniqueDiffWithinAt ℝ (Icc a b) t := uniqueDiffOn_Icc hab
  have hφd : ∀ s ∈ Icc c d, HasDerivWithinAt φ (derivWithin φ (Icc c d) s) (Icc c d) s :=
    fun s hs => ((hφ s hs).differentiableWithinAt (by simp)).hasDerivWithinAt
  have hψd : ∀ t ∈ Icc a b, HasDerivWithinAt ψ (derivWithin ψ (Icc a b) t) (Icc a b) t :=
    fun t ht => (hψ t ht).hasDerivWithinAt
  -- the coefficient of the equation along `Γ ∘ φ`
  have hcoef : ∀ s ∈ Icc c d,
      Ω ((Γ ∘ φ) s) (mfderivWithin 𝓘(ℝ, ℝ) I (Γ ∘ φ) (Icc c d) s (1 : ℝ)) =
        derivWithin φ (Icc c d) s •
          Ω (Γ (φ s)) (mfderivWithin 𝓘(ℝ, ℝ) I Γ (Icc a b) (φ s) (1 : ℝ)) := by
    intro s hs
    have hΓd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I Γ (Icc a b) (φ s) :=
      (hΓ (φ s) (hφm hs)).mdifferentiableWithinAt (by simp)
    have hφmd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) φ (Icc c d) s :=
      ((hφ s hs).differentiableWithinAt (by simp)).mdifferentiableWithinAt
    have hcomp := mfderivWithin_comp s hΓd hφmd hφm ((hudc s hs).uniqueMDiffWithinAt)
    have h1 : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) φ (Icc c d) s (1 : ℝ) =
        derivWithin φ (Icc c d) s := by
      rw [mfderivWithin_eq_fderivWithin]
      rfl
    have h2 : mfderivWithin 𝓘(ℝ, ℝ) I (Γ ∘ φ) (Icc c d) s (1 : ℝ) =
        derivWithin φ (Icc c d) s •
          mfderivWithin 𝓘(ℝ, ℝ) I Γ (Icc a b) (φ s) (1 : ℝ) := by
      rw [hcomp]
      show mfderivWithin 𝓘(ℝ, ℝ) I Γ (Icc a b) (φ s)
        (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) φ (Icc c d) s (1 : ℝ)) = _
      rw [h1]
      have h3 : (derivWithin φ (Icc c d) s : ℝ) = derivWithin φ (Icc c d) s • (1 : ℝ) := by
        simp
      conv_lhs => rw [h3]
      exact map_smul _ _ _
    show Ω (Γ (φ s)) (mfderivWithin 𝓘(ℝ, ℝ) I (Γ ∘ φ) (Icc c d) s (1 : ℝ)) = _
    rw [h2, map_smul]
  refine ⟨hcd, hΓ.comp (contMDiffOn_iff_contDiffOn.2 hφ) hφm, ?_, fun s hs => ?_,
    fun k hk0 hk => ?_⟩
  · show h (φ c) = 1
    rw [hφc, h0]
  · have hs' := (hd (φ s) (hφm hs)).scomp s (hφd s hs) hφm
    refine hs'.congr_deriv ?_
    rw [hcoef s hs, smul_mul_assoc]
    rfl
  · -- transport a solution back along `ψ`
    have hinv : ∀ t ∈ Icc a b,
        derivWithin ψ (Icc a b) t * derivWithin φ (Icc c d) (ψ t) = 1 := by
      intro t ht
      have h1 := (hφd (ψ t) (hψm ht)).scomp t (hψd t ht) hψm
      have h2 : HasDerivWithinAt (φ ∘ ψ) (1 : ℝ) (Icc a b) t :=
        (hasDerivWithinAt_id t (Icc a b)).congr (fun u hu => hφψ u hu) (hφψ t ht)
      exact (h1.derivWithin (huda t ht)).symm.trans (h2.derivWithin (huda t ht))
    have hm : ∀ t ∈ Icc a b, HasDerivWithinAt (k ∘ ψ)
        (Ω (Γ t) (mfderivWithin 𝓘(ℝ, ℝ) I Γ (Icc a b) t (1 : ℝ)) * (k ∘ ψ) t) (Icc a b) t := by
      intro t ht
      have h1 := (hk (ψ t) (hψm ht)).scomp t (hψd t ht) hψm
      refine h1.congr_deriv ?_
      rw [hcoef (ψ t) (hψm ht), smul_mul_assoc, smul_smul, hinv t ht, one_smul]
      have h2 : ∀ u v : ℝ, u = v →
          Ω (Γ u) (mfderivWithin 𝓘(ℝ, ℝ) I Γ (Icc a b) u (1 : ℝ)) =
            Ω (Γ v) (mfderivWithin 𝓘(ℝ, ℝ) I Γ (Icc a b) v (1 : ℝ)) := by
        rintro u v rfl
        rfl
      rw [h2 _ _ (hφψ t ht)]
      rfl
    have hm0 : (k ∘ ψ) a = 1 := by
      show k (ψ a) = 1
      rw [← hφc, hψφ c (left_mem_Icc.2 hcd.le), hk0]
    have hmh := huniq (k ∘ ψ) hm0 hm
    intro s hs
    have := hmh (hφm hs)
    show k s = h (φ s)
    rw [← this]
    show k s = k (ψ (φ s))
    rw [hψφ s hs]
end General

/-! ### The opposite algebra: path ordering with later times to the right -/

section Opposite

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

omit [IsManifold I ∞ M] in
/-- A map to a normed algebra has the derivative `y` if and only if, read in the opposite
algebra, it has the derivative `y` read there. -/
theorem hasDerivWithinAt_op_iff {k : ℝ → 𝔸} {y : 𝔸} {s : Set ℝ} {t : ℝ} :
    HasDerivWithinAt (fun r => op (k r)) (op y) s t ↔ HasDerivWithinAt k y s t := by
  constructor
  · intro h
    exact (opContinuousLinearEquiv ℝ (M := 𝔸)).symm.toContinuousLinearMap.hasFDerivAt
      (x := op (k t)) |>.comp_hasDerivWithinAt t h
  · intro h
    exact (opContinuousLinearEquiv ℝ (M := 𝔸)).toContinuousLinearMap.hasFDerivAt
      (x := k t) |>.comp_hasDerivWithinAt t h

/-- The holonomy in the opposite algebra: the map `t ↦ op (k t)` is the holonomy of the
one-form `Ω` with values in the opposite of a normed algebra if and only if `k` is the only
solution on `[a, b]` of `k' t = k t * Ω (Γ' t)` with `k a = 1`, the product being that of the
algebra itself. -/
theorem isHolonomy_op_iff {Ω : (x : M) → TangentSpace I x →L[ℝ] 𝔸ᵐᵒᵖ} {a b : ℝ} {Γ : ℝ → M}
    {k : ℝ → 𝔸} :
    IsHolonomy I Ω a b Γ (fun t => op (k t)) ↔
      a < b ∧ ContMDiffOn 𝓘(ℝ, ℝ) I ∞ Γ (Icc a b) ∧ k a = 1 ∧
        (∀ t ∈ Icc a b, HasDerivWithinAt k
          (k t * unop (Ω (Γ t) (mfderivWithin 𝓘(ℝ, ℝ) I Γ (Icc a b) t (1 : ℝ)))) (Icc a b) t) ∧
        ∀ g : ℝ → 𝔸, g a = 1 →
          (∀ t ∈ Icc a b, HasDerivWithinAt g
            (g t * unop (Ω (Γ t) (mfderivWithin 𝓘(ℝ, ℝ) I Γ (Icc a b) t (1 : ℝ)))) (Icc a b) t) →
          EqOn g k (Icc a b) := by
  constructor
  · rintro ⟨hab, hΓ, h0, hd, hu⟩
    refine ⟨hab, hΓ, op_injective h0, fun t ht => hasDerivWithinAt_op_iff.1 (hd t ht),
      fun g hg0 hg t ht => ?_⟩
    exact op_injective (hu (fun t => op (g t)) (congrArg op hg0)
      (fun t ht => hasDerivWithinAt_op_iff.2 (hg t ht)) ht)
  · rintro ⟨hab, hΓ, h0, hd, hu⟩
    refine ⟨hab, hΓ, congrArg op h0, fun t ht => hasDerivWithinAt_op_iff.2 (hd t ht),
      fun g hg0 hg t ht => ?_⟩
    exact congrArg op (hu (fun t => unop (g t)) (congrArg unop hg0)
      (fun t ht => hasDerivWithinAt_op_iff.1 (hg t ht)) ht)

omit [IsManifold I ∞ M] in
/-- The derivative of a map to a normed algebra, read in the opposite algebra. -/
theorem fromTangentSpace_mfderiv_op {g : M → 𝔸} {x : M} (hg : MDifferentiableAt I 𝓘(ℝ, 𝔸) g x)
    (v : TangentSpace I x) :
    NormedSpace.fromTangentSpace (op (g x)) (mfderiv I 𝓘(ℝ, 𝔸ᵐᵒᵖ) (fun y => op (g y)) x v) =
      op (NormedSpace.fromTangentSpace (g x) (mfderiv I 𝓘(ℝ, 𝔸) g x v)) := by
  have hop : MDifferentiableAt 𝓘(ℝ, 𝔸) 𝓘(ℝ, 𝔸ᵐᵒᵖ) (fun y : 𝔸 => op y) (g x) :=
    ((opContinuousLinearEquiv ℝ (M := 𝔸)).toContinuousLinearMap.differentiableAt).mdifferentiableAt
  have h := mfderiv_comp x hop hg
  have h' : mfderiv I 𝓘(ℝ, 𝔸ᵐᵒᵖ) (fun y => op (g y)) x = _ := h
  rw [h']
  have h2 : mfderiv 𝓘(ℝ, 𝔸) 𝓘(ℝ, 𝔸ᵐᵒᵖ) (fun y : 𝔸 => op y) (g x) =
      (opContinuousLinearEquiv ℝ (M := 𝔸)).toContinuousLinearMap := by
    rw [mfderiv_eq_fderiv]
    exact (opContinuousLinearEquiv ℝ (M := 𝔸)).toContinuousLinearMap.fderiv
  rw [h2]
  rfl

/-- Gauge transformations in the opposite algebra.  Let `g` and `g'` be differentiable maps from
the manifold `M` to a normed algebra, inverse to each other: `g x * g' x = 1` and
`g' x * g x = 1`.  Let `Ω` and `Ω'` be one-forms with values in the opposite algebra such that,
along the path `Γ`, the form `Ω'` agrees with `g' Ω g + g' dg`, the products being those of the
algebra itself.  If `h` is the holonomy of `Ω` along `Γ` on `[a, b]`, then the holonomy of `Ω'`
along `Γ` is `t ↦ g' (Γ a) * h t * g (Γ t)`. -/
theorem isHolonomy_op_gauge {Ω Ω' : (x : M) → TangentSpace I x →L[ℝ] 𝔸ᵐᵒᵖ} {g g' : M → 𝔸}
    (hg : MDifferentiable I 𝓘(ℝ, 𝔸) g) (hg' : MDifferentiable I 𝓘(ℝ, 𝔸) g')
    (h1 : ∀ x, g x * g' x = 1) (h2 : ∀ x, g' x * g x = 1) {a b : ℝ} {Γ : ℝ → M}
    (hΩ : ∀ t ∈ Icc a b, unop (Ω' (Γ t) (mfderivWithin 𝓘(ℝ, ℝ) I Γ (Icc a b) t (1 : ℝ))) =
      g' (Γ t) * unop (Ω (Γ t) (mfderivWithin 𝓘(ℝ, ℝ) I Γ (Icc a b) t (1 : ℝ))) * g (Γ t) +
        g' (Γ t) * NormedSpace.fromTangentSpace (g (Γ t)) (mfderiv I 𝓘(ℝ, 𝔸) g (Γ t)
          (mfderivWithin 𝓘(ℝ, ℝ) I Γ (Icc a b) t (1 : ℝ))))
    {h : ℝ → 𝔸ᵐᵒᵖ} (hh : IsHolonomy I Ω a b Γ h) :
    IsHolonomy I Ω' a b Γ fun t => op (g' (Γ a) * unop (h t) * g (Γ t)) := by
  have hop : ∀ u : M → 𝔸, MDifferentiable I 𝓘(ℝ, 𝔸) u →
      MDifferentiable I 𝓘(ℝ, 𝔸ᵐᵒᵖ) fun x => op (u x) := fun u hu x =>
    (((opContinuousLinearEquiv ℝ (M := 𝔸)).toContinuousLinearMap.differentiableAt).mdifferentiableAt
      (x := u x)).comp x (hu x)
  have key := isHolonomy_gauge (𝔸 := 𝔸ᵐᵒᵖ) (Ω := Ω) (Ω' := Ω') (g := fun x => op (g x))
    (g' := fun x => op (g' x)) (hop g hg) (hop g' hg')
    (fun x => by rw [← op_mul, h2, op_one]) (fun x => by rw [← op_mul, h1, op_one])
    (a := a) (b := b) (Γ := Γ) (fun t ht => ?_) hh
  · have e : (fun t => op (g' (Γ a) * unop (h t) * g (Γ t))) =
        fun t => op (g (Γ t)) * h t * op (g' (Γ a)) := by
      funext t
      rw [op_mul, op_mul, op_unop, mul_assoc]
    rw [e]
    exact key
  · rw [fromTangentSpace_mfderiv_op (hg (Γ t)), ← op_mul, ← op_unop (Ω (Γ t) _), ← op_mul,
      ← op_mul, ← op_add, ← mul_assoc, ← hΩ t ht, op_unop]

/-- The converse of `Gauge.isHolonomy_op_gauge`: if `h'` is the holonomy along `Γ` of a one-form
`Ω'` that agrees along `Γ` with `g' Ω g + g' dg`, then the holonomy of `Ω` along `Γ` is
`t ↦ g (Γ a) * h' t * g' (Γ t)`. -/
theorem isHolonomy_op_gauge_symm {Ω Ω' : (x : M) → TangentSpace I x →L[ℝ] 𝔸ᵐᵒᵖ} {g g' : M → 𝔸}
    (hg : MDifferentiable I 𝓘(ℝ, 𝔸) g) (hg' : MDifferentiable I 𝓘(ℝ, 𝔸) g')
    (h1 : ∀ x, g x * g' x = 1) (h2 : ∀ x, g' x * g x = 1) {a b : ℝ} {Γ : ℝ → M}
    (hΩ : ∀ t ∈ Icc a b, unop (Ω' (Γ t) (mfderivWithin 𝓘(ℝ, ℝ) I Γ (Icc a b) t (1 : ℝ))) =
      g' (Γ t) * unop (Ω (Γ t) (mfderivWithin 𝓘(ℝ, ℝ) I Γ (Icc a b) t (1 : ℝ))) * g (Γ t) +
        g' (Γ t) * NormedSpace.fromTangentSpace (g (Γ t)) (mfderiv I 𝓘(ℝ, 𝔸) g (Γ t)
          (mfderivWithin 𝓘(ℝ, ℝ) I Γ (Icc a b) t (1 : ℝ))))
    {h' : ℝ → 𝔸ᵐᵒᵖ} (hh : IsHolonomy I Ω' a b Γ h') :
    IsHolonomy I Ω a b Γ fun t => op (g (Γ a) * unop (h' t) * g' (Γ t)) := by
  refine isHolonomy_op_gauge hg' hg h2 h1 (fun t ht => ?_) hh
  have hΓd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I Γ (Icc a b) t :=
    (hh.2.1 t ht).mdifferentiableWithinAt (by simp)
  have c1 : ∀ (x : M) (y : 𝔸), g x * (g' x * y) = y := fun x y => by
    rw [← mul_assoc, h1, one_mul]
  rw [fromTangentSpace_mfderiv_inverse_path hg hg' h1 h2 hh.1 ht hΓd, hΩ t ht]
  simp only [add_mul, mul_add, mul_assoc, c1, h1, mul_one, mul_neg]
  abel

end Opposite

/-! ### Differential one-forms as linear forms -/

section LinearForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The linear form `v ↦ η ![v]` on the tangent spaces, for a differential one-form `η` given
as a field of alternating maps of one vector. -/
def linearOfOneForm (η : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] V) (x : M) :
    TangentSpace I x →ₗ[ℝ] V :=
  ((ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) V (0 : Fin 1)).symm (η x) :
    TangentSpace I x →L[ℝ] V)

/-- The value of the linear form of a differential one-form. -/
theorem linearOfOneForm_apply (η : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] V) (x : M)
    (v : TangentSpace I x) : linearOfOneForm η x v = η x ![v] := by
  show η x (fun _ => v) = η x ![v]
  congr 1
  funext i
  fin_cases i
  rfl

end LinearForm

/-! ### Constant coefficients -/

section Exp

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

/-- In a Banach algebra, along a smooth path `Γ` of a normed space with derivative `Γ'` such
that `Ω (Γ' t)` is a constant `X` on `[a, b]`, the holonomy of the one-form `Ω` is
`t ↦ exp ((t - a) X)`. -/
theorem isHolonomy_exp_of_const {Ω : (x : F) → TangentSpace 𝓘(ℝ, F) x →L[ℝ] 𝔸} {Γ Γ' : ℝ → F}
    {X : 𝔸} {a b : ℝ} (hab : a < b) (hΓ : ContDiffOn ℝ ∞ Γ (Icc a b))
    (hΓ' : ∀ t ∈ Icc a b, HasDerivWithinAt Γ (Γ' t) (Icc a b) t)
    (hX : ∀ t ∈ Icc a b, Ω (Γ t) (Γ' t) = X) :
    IsHolonomy 𝓘(ℝ, F) Ω a b Γ fun t => NormedSpace.exp ((t - a) • X) := by
  have hv : ∀ t ∈ Icc a b,
      Ω (Γ t) (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, F) Γ (Icc a b) t (1 : ℝ)) = X := fun t ht =>
    (congrArg (Ω (Γ t)) (mfderivWithin_Icc_one hab ht (hΓ' t ht))).trans (hX t ht)
  have hd : ∀ t ∈ Icc a b, HasDerivWithinAt (fun t : ℝ => NormedSpace.exp ((t - a) • X))
      (Ω (Γ t) (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, F) Γ (Icc a b) t (1 : ℝ)) *
        NormedSpace.exp ((t - a) • X)) (Icc a b) t := by
    intro t ht
    rw [hv t ht]
    have h1 : HasDerivAt (fun s : ℝ => s - a) 1 t := (hasDerivAt_id t).sub_const a
    have h2 := (hasDerivAt_exp_smul_const' X (t - a)).scomp t h1
    rw [one_smul] at h2
    exact h2.hasDerivWithinAt
  refine ⟨hab, contMDiffOn_iff_contDiffOn.2 hΓ, by simp, hd, fun k hk0 hk => ?_⟩
  refine eqOn_Icc_of_hasDerivWithinAt_mul (K := ‖X‖) (fun t ht => ?_) hk hd ?_
  · rw [hv t ht]
  · rw [hk0]
    simp

end Exp

/-! ### Explicit solutions -/

section Explicit

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- In a normed algebra, along a smooth path `Γ` of a normed space with derivative `Γ'` such
that the coefficient `c t = Ω (Γ' t)` is continuous on `[a, b]`, a solution `h` of
`h' t = c t * h t` on `[a, b]` with `h a = 1` is the holonomy of the one-form `Ω`. -/
theorem isHolonomy_of_hasDerivWithinAt {Ω : (x : F) → TangentSpace 𝓘(ℝ, F) x →L[ℝ] 𝔸}
    {Γ Γ' : ℝ → F} {c h : ℝ → 𝔸} {a b : ℝ} (hab : a < b) (hΓ : ContDiffOn ℝ ∞ Γ (Icc a b))
    (hΓ' : ∀ t ∈ Icc a b, HasDerivWithinAt Γ (Γ' t) (Icc a b) t)
    (hc : ∀ t ∈ Icc a b, Ω (Γ t) (Γ' t) = c t) (hcont : ContinuousOn c (Icc a b))
    (h0 : h a = 1) (hd : ∀ t ∈ Icc a b, HasDerivWithinAt h (c t * h t) (Icc a b) t) :
    IsHolonomy 𝓘(ℝ, F) Ω a b Γ h := by
  have hv : ∀ t ∈ Icc a b,
      Ω (Γ t) (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, F) Γ (Icc a b) t (1 : ℝ)) = c t := fun t ht =>
    (congrArg (Ω (Γ t)) (mfderivWithin_Icc_one hab ht (hΓ' t ht))).trans (hc t ht)
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  have hd' : ∀ t ∈ Icc a b, HasDerivWithinAt h
      (Ω (Γ t) (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, F) Γ (Icc a b) t (1 : ℝ)) * h t) (Icc a b) t :=
    fun t ht => by rw [hv t ht]; exact hd t ht
  refine ⟨hab, contMDiffOn_iff_contDiffOn.2 hΓ, h0, hd', fun k hk0 hk => ?_⟩
  refine eqOn_Icc_of_hasDerivWithinAt_mul (K := K) (fun t ht => ?_) hk hd' (hk0.trans h0.symm)
  rw [hv t ht]
  exact hK t ht

/-- The value at the end of the holonomy `h` of a one-form `Ω` along a path `Γ` of a normed
space with derivative `Γ'`: it is the value of any solution `k` of `k' t = Ω (Γ' t) * k t` on
`[a, b]` with `k a = 1`. -/
theorem isHolonomy_apply_right_eq {Ω : (x : F) → TangentSpace 𝓘(ℝ, F) x →L[ℝ] 𝔸}
    {Γ Γ' : ℝ → F} {h k : ℝ → 𝔸} {a b : ℝ} (hh : IsHolonomy 𝓘(ℝ, F) Ω a b Γ h)
    (hΓ' : ∀ t ∈ Icc a b, HasDerivWithinAt Γ (Γ' t) (Icc a b) t) (k0 : k a = 1)
    (hk : ∀ t ∈ Icc a b, HasDerivWithinAt k (Ω (Γ t) (Γ' t) * k t) (Icc a b) t) :
    h b = k b := by
  obtain ⟨hab, -, -, -, huniq⟩ := hh
  refine (huniq k k0 (fun t ht => ?_) (right_mem_Icc.2 hab.le)).symm
  rw [mfderivWithin_Icc_one hab ht (hΓ' t ht)]
  exact hk t ht

end Explicit

/-! ### A circle, a segment and a one-form in `ℂ × ℝ` -/

section Data

/-- The unit circle of the plane `ℂ × {0}` of `ℂ × ℝ`. -/
def circlePath (t : ℝ) : ℂ × ℝ := (Complex.exp (t * Complex.I), 0)

/-- The velocity of the unit circle. -/
def circleVelocity (t : ℝ) : ℂ × ℝ := (Complex.I * Complex.exp (t * Complex.I), 0)

/-- The unit circle is a smooth path. -/
theorem contDiff_circlePath : ContDiff ℝ ∞ circlePath :=
  (Complex.contDiff_exp.comp
    (Complex.ofRealCLM.contDiff.mul contDiff_const)).prodMk contDiff_const

/-- The derivative of the unit circle is its velocity. -/
theorem hasDerivAt_circlePath (t : ℝ) : HasDerivAt circlePath (circleVelocity t) t :=
  (hasDerivAt_cexp_mul_I t).prodMk (hasDerivAt_const t (0 : ℝ))

/-- The unit circle starts at the point `(1, 0)`. -/
theorem circlePath_zero : circlePath 0 = (1, 0) := by simp [circlePath]

/-- The unit circle is back at the point `(1, 0)` at the time `2 π`. -/
theorem circlePath_two_pi : circlePath (2 * Real.pi) = (1, 0) := by
  simp [circlePath, Complex.exp_two_pi_mul_I]

/-- The unit circle has the period `2 π`. -/
theorem circlePath_add_two_pi (t : ℝ) : circlePath (t + 2 * Real.pi) = circlePath t := by
  have h : ((t + 2 * Real.pi : ℝ) : ℂ) * Complex.I = t * Complex.I + 2 * Real.pi * Complex.I := by
    push_cast
    ring
  rw [circlePath, circlePath, h, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- A segment of the line `ℝ × {0}` of `ℂ × ℝ`. -/
def linePath (t : ℝ) : ℂ × ℝ := ((t : ℂ), 0)

/-- The segment is a smooth path. -/
theorem contDiff_linePath : ContDiff ℝ ∞ linePath :=
  Complex.ofRealCLM.contDiff.prodMk contDiff_const

/-- The velocity of the segment is the vector `(1, 0)`. -/
theorem hasDerivAt_linePath (t : ℝ) : HasDerivAt linePath ((1 : ℂ), (0 : ℝ)) t :=
  ((hasDerivAt_id t).ofReal_comp).prodMk (hasDerivAt_const t (0 : ℝ))

/-- The segment has no double point. -/
theorem linePath_injective : Function.Injective linePath := fun s t h => by
  simpa [linePath] using congrArg Prod.fst h

variable {𝔤 : Type*} [AddCommGroup 𝔤] [Module ℝ 𝔤]

/-- The one-form `(x dy - y dx) X` on `ℂ × ℝ`, for the coordinates `x + y i` of `ℂ`, with values
in a real vector space: at the point `(z, s)` it sends the tangent vector `(ζ, r)` to
`Im (conj z * ζ) • X`. -/
def circulationForm (X : 𝔤) (p : ℂ × ℝ) : TangentSpace 𝓘(ℝ, ℂ × ℝ) p →ₗ[ℝ] 𝔤 :=
  LinearMap.smulRight
    (Complex.imLm ∘ₗ LinearMap.mulLeft ℝ ((starRingEnd ℂ) p.1) ∘ₗ LinearMap.fst ℝ ℂ ℝ) X

/-- The value of the one-form `(x dy - y dx) X` on a tangent vector. -/
theorem circulationForm_apply (X : 𝔤) (p v : ℂ × ℝ) :
    circulationForm X p v = ((starRingEnd ℂ) p.1 * v.1).im • X := rfl

/-- Along the unit circle the one-form `(x dy - y dx) X` has the constant value `X`. -/
theorem circulationForm_circlePath (X : 𝔤) (t : ℝ) :
    circulationForm X (circlePath t) (circleVelocity t) = X := by
  rw [circulationForm_apply]
  have h : ((starRingEnd ℂ) (circlePath t).1 * (circleVelocity t).1).im = 1 := by
    simp only [circlePath, circleVelocity]
    rw [mul_left_comm, Complex.conj_mul', Complex.norm_exp_ofReal_mul_I]
    simp
  rw [h, one_smul]

/-- The one-form `(x dy - y dx) X` on the opposite of a tangent vector. -/
theorem circulationForm_neg (X : 𝔤) (p v : ℂ × ℝ) :
    circulationForm X p (-v) = -circulationForm X p v := by
  rw [circulationForm_apply, circulationForm_apply, ← neg_smul, Prod.fst_neg, mul_neg,
    Complex.neg_im]

/-- Along the segment the one-form `(x dy - y dx) X` vanishes. -/
theorem circulationForm_linePath (X : 𝔤) (t : ℝ) :
    circulationForm X (linePath t) ((1 : ℂ), (0 : ℝ)) = 0 := by
  rw [circulationForm_apply]
  simp [linePath]

end Data

/-! ### A gauge field on `ℂ × ℝ` whose values along the unit circle do not commute -/

section Twist

open scoped Matrix.Norms.L2Operator

/-- A map to the complex matrices has a derivative as soon as its coefficients have. -/
theorem hasDerivAt_matrix {m n : Type*} [Fintype m] [Fintype n] {φ : ℝ → Matrix m n ℂ}
    {φ' : Matrix m n ℂ} {t : ℝ} (h : ∀ i j, HasDerivAt (fun s => φ s i j) (φ' i j) t) :
    HasDerivAt φ φ' t := by
  have h1 : HasDerivAt (fun s => (φ s : m → n → ℂ)) (φ' : m → n → ℂ) t :=
    hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => h i j
  exact h1

/-- The field of matrices `[[i, 2 z̄ ^ 2], [2 z ^ 2, -i]]` on `ℂ × ℝ`, at the point `(z, s)`. -/
def twistField (p : ℂ × ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.I, 2 * (starRingEnd ℂ) p.1 ^ 2; 2 * p.1 ^ 2, -Complex.I]

/-- The gauge field `(x dy - y dx) [[i, 2 z̄ ^ 2], [2 z ^ 2, -i]]` on `ℂ × ℝ`, with values in the
Lie algebra of the complex matrices of size two; its values at different points of the unit
circle do not commute. -/
def twistForm (p : ℂ × ℝ) : TangentSpace 𝓘(ℝ, ℂ × ℝ) p →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  circulationForm (twistField p) p

/-- The coefficient of the gauge field `Gauge.twistForm` along the unit circle. -/
def twistCoeff (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.I, 2 * Complex.exp (-(t * Complex.I)) ^ 2;
    2 * Complex.exp (t * Complex.I) ^ 2, -Complex.I]

/-- Along the unit circle the gauge field `Gauge.twistForm` has the coefficient
`Gauge.twistCoeff`. -/
theorem twistForm_circlePath (t : ℝ) :
    twistForm (circlePath t) (circleVelocity t) = twistCoeff t := by
  rw [twistForm, circulationForm_circlePath]
  have h : (starRingEnd ℂ) (Complex.exp (t * Complex.I)) = Complex.exp (-(t * Complex.I)) := by
    rw [← Complex.exp_conj]
    simp
  simp only [twistField, twistCoeff, circlePath, h]

/-- The coefficient of the gauge field `Gauge.twistForm` along the unit circle is continuous. -/
theorem continuous_twistCoeff : Continuous twistCoeff := by
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [twistCoeff] <;> fun_prop

/-- The path-ordered exponential of the gauge field `Gauge.twistForm` along the unit circle,
with later times to the right: the product of `exp (t [[0, 2], [2, 0]])` and
`exp (t [[i, 0], [0, -i]])`. -/
def twistHol (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.cosh (2 * t) * Complex.exp (t * Complex.I),
      Complex.sinh (2 * t) * Complex.exp (-(t * Complex.I));
    Complex.sinh (2 * t) * Complex.exp (t * Complex.I),
      Complex.cosh (2 * t) * Complex.exp (-(t * Complex.I))]

/-- The path-ordered exponential `Gauge.twistHol` starts at `1`. -/
theorem twistHol_zero : twistHol 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [twistHol]

/-- The path-ordered exponential `Gauge.twistHol` solves `k' = k * c` for the coefficient
`c = Gauge.twistCoeff`. -/
theorem hasDerivAt_twistHol (t : ℝ) : HasDerivAt twistHol (twistHol t * twistCoeff t) t := by
  have hE : Complex.exp (t * Complex.I) * Complex.exp (-(t * Complex.I)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hc : HasDerivAt (fun s : ℝ => Complex.cosh (2 * s)) (Complex.sinh (2 * t) * 2) t :=
    (((hasDerivAt_id (t : ℂ)).const_mul 2).ccosh.comp_ofReal).congr_deriv (by simp)
  have hs : HasDerivAt (fun s : ℝ => Complex.sinh (2 * s)) (Complex.cosh (2 * t) * 2) t :=
    (((hasDerivAt_id (t : ℂ)).const_mul 2).csinh.comp_ofReal).congr_deriv (by simp)
  have he : HasDerivAt (fun s : ℝ => Complex.exp (s * Complex.I))
      (Complex.exp (t * Complex.I) * Complex.I) t :=
    (((hasDerivAt_id (t : ℂ)).mul_const Complex.I).cexp.comp_ofReal).congr_deriv (by simp)
  have he' : HasDerivAt (fun s : ℝ => Complex.exp (-(s * Complex.I)))
      (Complex.exp (-(t * Complex.I)) * -Complex.I) t :=
    ((((hasDerivAt_id (t : ℂ)).mul_const Complex.I).neg).cexp.comp_ofReal).congr_deriv (by simp)
  refine hasDerivAt_matrix fun i j => ?_
  fin_cases i <;> fin_cases j
  · refine (hc.mul he).congr_deriv ?_
    simp [twistHol, twistCoeff, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination (-2 * Complex.sinh (2 * t) * Complex.exp (t * Complex.I)) * hE
  · refine (hs.mul he').congr_deriv ?_
    simp [twistHol, twistCoeff, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination (-2 * Complex.cosh (2 * t) * Complex.exp (-(t * Complex.I))) * hE
  · refine (hs.mul he).congr_deriv ?_
    simp [twistHol, twistCoeff, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination (-2 * Complex.cosh (2 * t) * Complex.exp (t * Complex.I)) * hE
  · refine (hc.mul he').congr_deriv ?_
    simp [twistHol, twistCoeff, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination (-2 * Complex.sinh (2 * t) * Complex.exp (-(t * Complex.I))) * hE

/-- Once around the unit circle, the trace of the path-ordered exponential `Gauge.twistHol` is
`2 cosh (4 π)`. -/
theorem trace_twistHol_two_pi :
    Matrix.trace (twistHol (2 * Real.pi)) = 2 * Complex.cosh (4 * Real.pi) := by
  have h1 : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
    push_cast
    exact Complex.exp_two_pi_mul_I
  have h2 : Complex.exp (-(((2 * Real.pi : ℝ) : ℂ) * Complex.I)) = 1 := by
    rw [Complex.exp_neg, h1, inv_one]
  rw [Matrix.trace_fin_two]
  simp only [twistHol, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, h1, h2]
  push_cast
  ring_nf

/-- The number `2 cosh (4 π)` is not `2`. -/
theorem two_mul_cosh_four_pi_ne_two : (2 * Complex.cosh (4 * Real.pi) : ℂ) ≠ 2 := by
  intro h
  have h1 : Complex.cosh ((4 * Real.pi : ℝ) : ℂ) = 1 := by
    push_cast
    linear_combination h / 2
  rw [← Complex.ofReal_cosh] at h1
  have h2 : Real.cosh (4 * Real.pi) = 1 := by exact_mod_cast h1
  have h3 : (1 : ℝ) < Real.cosh (4 * Real.pi) := Real.one_lt_cosh.2 (by positivity)
  linarith

/-- The inverse of the path-ordered exponential `Gauge.twistHol`. -/
def twistHolInv (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.cosh (2 * t) * Complex.exp (-(t * Complex.I)),
      -(Complex.sinh (2 * t) * Complex.exp (-(t * Complex.I)));
    -(Complex.sinh (2 * t) * Complex.exp (t * Complex.I)),
      Complex.cosh (2 * t) * Complex.exp (t * Complex.I)]

/-- The matrix `Gauge.twistHolInv t` is a left inverse of `Gauge.twistHol t`. -/
theorem twistHolInv_mul_twistHol (t : ℝ) : twistHolInv t * twistHol t = 1 := by
  have hE : Complex.exp (t * Complex.I) * Complex.exp (-(t * Complex.I)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hCS := Complex.cosh_sq_sub_sinh_sq (2 * (t : ℂ))
  ext i j
  fin_cases i <;> fin_cases j
  · simp [twistHolInv, twistHol, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination (Complex.cosh (2 * t) ^ 2 - Complex.sinh (2 * t) ^ 2) * hE + hCS
  · simp [twistHolInv, twistHol, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · simp [twistHolInv, twistHol, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · simp [twistHolInv, twistHol, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination (Complex.cosh (2 * t) ^ 2 - Complex.sinh (2 * t) ^ 2) * hE + hCS

/-- Once around the unit circle from the time `s`, the trace of the path-ordered exponential
`t ↦ (twistHol s)⁻¹ * twistHol t` is `2 cosh (4 π)`, whatever `s` is. -/
theorem trace_twistHolInv_mul_twistHol (s : ℝ) :
    Matrix.trace (twistHolInv s * twistHol (s + 2 * Real.pi)) = 2 * Complex.cosh (4 * Real.pi) := by
  have hE : Complex.exp (s * Complex.I) * Complex.exp (-(s * Complex.I)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hCS := Complex.cosh_sq_sub_sinh_sq (2 * (s : ℂ))
  have h1 : Complex.exp (((s + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
      Complex.exp (s * Complex.I) := by
    have h : ((s + 2 * Real.pi : ℝ) : ℂ) * Complex.I = s * Complex.I + 2 * Real.pi * Complex.I := by
      push_cast
      ring
    rw [h, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have h2 : Complex.exp (-(((s + 2 * Real.pi : ℝ) : ℂ) * Complex.I)) =
      Complex.exp (-(s * Complex.I)) := by
    rw [Complex.exp_neg, h1, Complex.exp_neg]
  have h3 : (2 : ℂ) * ((s + 2 * Real.pi : ℝ) : ℂ) = 2 * s + 4 * Real.pi := by
    push_cast
    ring
  rw [Matrix.trace_fin_two]
  simp only [twistHolInv, twistHol, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, h1, h2,
    h3, Complex.cosh_add, Complex.sinh_add]
  linear_combination (2 * Complex.cosh (4 * Real.pi) *
    (Complex.cosh (2 * s) ^ 2 - Complex.sinh (2 * s) ^ 2)) * hE +
    (2 * Complex.cosh (4 * Real.pi)) * hCS

/-- The transpose of the path-ordered exponential of the gauge field `Gauge.twistForm` along the
unit circle with later times to the left. -/
def twistHolRev (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.exp (-(t * Complex.I)) * (1 + 2 * t * Complex.I),
      2 * t * Complex.exp (t * Complex.I);
    2 * t * Complex.exp (-(t * Complex.I)),
      Complex.exp (t * Complex.I) * (1 - 2 * t * Complex.I)]

/-- The map `Gauge.twistHolRev` starts at `1`. -/
theorem twistHolRev_zero : twistHolRev 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [twistHolRev]

/-- The map `Gauge.twistHolRev` solves `k' = k * cᵀ` for the coefficient `c = Gauge.twistCoeff`:
its transpose solves `h' = c * h`. -/
theorem hasDerivAt_twistHolRev (t : ℝ) :
    HasDerivAt twistHolRev (twistHolRev t * (twistCoeff t).transpose) t := by
  have hE : Complex.exp (t * Complex.I) * Complex.exp (-(t * Complex.I)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have he : HasDerivAt (fun s : ℝ => Complex.exp (s * Complex.I))
      (Complex.exp (t * Complex.I) * Complex.I) t :=
    (((hasDerivAt_id (t : ℂ)).mul_const Complex.I).cexp.comp_ofReal).congr_deriv (by simp)
  have he' : HasDerivAt (fun s : ℝ => Complex.exp (-(s * Complex.I)))
      (Complex.exp (-(t * Complex.I)) * -Complex.I) t :=
    ((((hasDerivAt_id (t : ℂ)).mul_const Complex.I).neg).cexp.comp_ofReal).congr_deriv (by simp)
  have hl : HasDerivAt (fun s : ℝ => (2 * s : ℂ)) 2 t :=
    ((((hasDerivAt_id (t : ℂ)).const_mul 2)).comp_ofReal).congr_deriv (by simp)
  have hp : HasDerivAt (fun s : ℝ => (1 + 2 * s * Complex.I : ℂ)) (2 * Complex.I) t :=
    ((hl.mul_const Complex.I).const_add 1)
  have hm : HasDerivAt (fun s : ℝ => (1 - 2 * s * Complex.I : ℂ)) (-(2 * Complex.I)) t :=
    ((hl.mul_const Complex.I).const_sub 1)
  refine hasDerivAt_matrix fun i j => ?_
  fin_cases i <;> fin_cases j
  · refine (he'.mul hp).congr_deriv ?_
    simp [twistHolRev, twistCoeff, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination (-4 * t * Complex.exp (-(t * Complex.I))) * hE +
      (-4 * t * Complex.exp (-(t * Complex.I))) * hI
  · refine (hl.mul he).congr_deriv ?_
    simp [twistHolRev, twistCoeff, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination (-2 * (1 + 2 * t * Complex.I) * Complex.exp (t * Complex.I)) * hE
  · refine (hl.mul he').congr_deriv ?_
    simp [twistHolRev, twistCoeff, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination (-2 * (1 - 2 * t * Complex.I) * Complex.exp (-(t * Complex.I))) * hE
  · refine (he.mul hm).congr_deriv ?_
    simp [twistHolRev, twistCoeff, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination (-4 * t * Complex.exp (t * Complex.I)) * hE +
      (-4 * t * Complex.exp (t * Complex.I)) * hI

/-- Once around the unit circle, the trace of `Gauge.twistHolRev` is `2`. -/
theorem trace_twistHolRev_two_pi : Matrix.trace (twistHolRev (2 * Real.pi)) = 2 := by
  have h1 : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
    push_cast
    exact Complex.exp_two_pi_mul_I
  have h2 : Complex.exp (-(((2 * Real.pi : ℝ) : ℂ) * Complex.I)) = 1 := by
    rw [Complex.exp_neg, h1, inv_one]
  rw [Matrix.trace_fin_two]
  simp only [twistHolRev, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, h1, h2]
  ring

end Twist

/-! ### Holonomies of matrix-valued one-forms along the circle and the segment -/

section MatrixHolonomy

open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- If a one-form `Ω` on `ℂ × ℝ` with values in the opposite of the algebra of complex matrices
has the constant value `Y` on the velocities of the unit circle, its holonomy along the unit
circle is `t ↦ exp (t Y)`. -/
theorem isHolonomy_circlePath_of_apply
    {Ω : (p : ℂ × ℝ) → TangentSpace 𝓘(ℝ, ℂ × ℝ) p →L[ℝ] (Matrix ι ι ℂ)ᵐᵒᵖ} {Y : Matrix ι ι ℂ}
    (hΩ : ∀ t, Ω (circlePath t) (circleVelocity t) = op Y) {b : ℝ} (hb : 0 < b) :
    IsHolonomy 𝓘(ℝ, ℂ × ℝ) Ω 0 b circlePath fun t => op (NormedSpace.exp (t • Y)) := by
  have h := isHolonomy_exp_of_const (𝔸 := (Matrix ι ι ℂ)ᵐᵒᵖ) (Ω := Ω) (Γ' := circleVelocity)
    (X := op Y) (a := 0) (b := b) hb contDiff_circlePath.contDiffOn
    (fun t _ => (hasDerivAt_circlePath t).hasDerivWithinAt) (fun t _ => hΩ t)
  simpa only [sub_zero, ← op_smul, NormedSpace.exp_op] using h

/-- If a one-form `Ω` on `ℂ × ℝ` with values in the opposite of the algebra of complex matrices
has the constant value `Y` on the velocities of the segment, its holonomy along the segment is
`t ↦ exp (t Y)`. -/
theorem isHolonomy_linePath_of_apply
    {Ω : (p : ℂ × ℝ) → TangentSpace 𝓘(ℝ, ℂ × ℝ) p →L[ℝ] (Matrix ι ι ℂ)ᵐᵒᵖ} {Y : Matrix ι ι ℂ}
    (hΩ : ∀ t, Ω (linePath t) ((1 : ℂ), (0 : ℝ)) = op Y) {b : ℝ} (hb : 0 < b) :
    IsHolonomy 𝓘(ℝ, ℂ × ℝ) Ω 0 b linePath fun t => op (NormedSpace.exp (t • Y)) := by
  have h := isHolonomy_exp_of_const (𝔸 := (Matrix ι ι ℂ)ᵐᵒᵖ) (Ω := Ω)
    (Γ' := fun _ => ((1 : ℂ), (0 : ℝ))) (X := op Y) (a := 0) (b := b) hb
    contDiff_linePath.contDiffOn (fun t _ => (hasDerivAt_linePath t).hasDerivWithinAt)
    (fun t _ => hΩ t)
  simpa only [sub_zero, ← op_smul, NormedSpace.exp_op] using h

/-- Let `Ω` be a one-form on `ℂ × ℝ` with values in the opposite of the algebra of complex
matrices, with the continuous coefficient `c t` on the velocities of the unit circle.  A solution
`k` of `k' t = k t * c t` with `k a = 1`, the product being that of the matrices, is the holonomy
of `Ω` along the unit circle on `[a, b]`. -/
theorem isHolonomy_circlePath_of_hasDerivAt
    {Ω : (p : ℂ × ℝ) → TangentSpace 𝓘(ℝ, ℂ × ℝ) p →L[ℝ] (Matrix ι ι ℂ)ᵐᵒᵖ}
    {c k : ℝ → Matrix ι ι ℂ} (hΩ : ∀ t, Ω (circlePath t) (circleVelocity t) = op (c t))
    (hc : Continuous c) {a b : ℝ} (hab : a < b) (k0 : k a = 1)
    (hk : ∀ t, HasDerivAt k (k t * c t) t) :
    IsHolonomy 𝓘(ℝ, ℂ × ℝ) Ω a b circlePath fun t => op (k t) :=
  isHolonomy_of_hasDerivWithinAt (𝔸 := (Matrix ι ι ℂ)ᵐᵒᵖ) (c := fun t => op (c t)) hab
    contDiff_circlePath.contDiffOn (fun t _ => (hasDerivAt_circlePath t).hasDerivWithinAt)
    (fun t _ => hΩ t) (continuous_op.comp hc).continuousOn (congrArg op k0)
    (fun t _ => hasDerivWithinAt_op_iff.2 (hk t).hasDerivWithinAt)

/-- Let `h` be the holonomy along the unit circle on `[a, b]` of a one-form `Ω` on `ℂ × ℝ` with
values in the opposite of the algebra of complex matrices, with the coefficient `c t` on the
velocities of the circle.  Its value at the end is the value of any solution `k` of
`k' t = k t * c t` with `k a = 1`, the product being that of the matrices. -/
theorem isHolonomy_unop_apply_circlePath
    {Ω : (p : ℂ × ℝ) → TangentSpace 𝓘(ℝ, ℂ × ℝ) p →L[ℝ] (Matrix ι ι ℂ)ᵐᵒᵖ}
    {h : ℝ → (Matrix ι ι ℂ)ᵐᵒᵖ} {c k : ℝ → Matrix ι ι ℂ} {a b : ℝ}
    (hh : IsHolonomy 𝓘(ℝ, ℂ × ℝ) Ω a b circlePath h)
    (hΩ : ∀ t, Ω (circlePath t) (circleVelocity t) = op (c t)) (k0 : k a = 1)
    (hk : ∀ t, HasDerivAt k (k t * c t) t) : unop (h b) = k b :=
  congrArg unop (isHolonomy_apply_right_eq (k := fun t => op (k t)) hh
    (fun t _ => (hasDerivAt_circlePath t).hasDerivWithinAt) (congrArg op k0)
    (fun t _ => by
      rw [hΩ t]
      exact hasDerivWithinAt_op_iff.2 (hk t).hasDerivWithinAt))

end MatrixHolonomy

/-! ### Representations by matrices -/

section Representations

attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The representation `x ↦ x • diagonal d` of the abelian Lie algebra `ℝ` by diagonal matrices,
with the weights `d i`. -/
def diagonalRep (d : ι → ℂ) : ℝ →ₗ⁅ℝ⁆ Matrix ι ι ℂ where
  toLinearMap := LinearMap.smulRight (LinearMap.id : ℝ →ₗ[ℝ] ℝ) (Matrix.diagonal d)
  map_lie' := by
    intro x y
    simp only [LieRing.of_associative_ring_bracket, AddHom.toFun_eq_coe, LinearMap.coe_toAddHom,
      LinearMap.coe_smulRight, LinearMap.id_coe, id_eq]
    rw [mul_comm x y, sub_self, zero_smul, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm x y,
      sub_self]

/-- The value of the representation with the weights `d i`. -/
theorem diagonalRep_apply (d : ι → ℂ) (x : ℝ) : diagonalRep d x = x • Matrix.diagonal d := rfl

/-- The dual of the defining representation of the Lie algebra of all complex matrices:
`X ↦ -Xᵀ`. -/
def dualRep : Matrix ι ι ℂ →ₗ⁅ℝ⁆ Matrix ι ι ℂ where
  toLinearMap :=
    { toFun := fun X => -X.transpose
      map_add' := fun X Y => by rw [Matrix.transpose_add, neg_add]
      map_smul' := fun r X => by simp [Matrix.transpose_smul] }
  map_lie' := by
    intro X Y
    show -(X * Y - Y * X).transpose = -X.transpose * -Y.transpose - -Y.transpose * -X.transpose
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul]
    noncomm_ring

/-- The value of the dual of the defining representation. -/
theorem dualRep_apply (X : Matrix ι ι ℂ) : dualRep X = -X.transpose := rfl

/-- The trace of the exponential of a real multiple of a diagonal matrix. -/
theorem trace_exp_smul_diagonal (r : ℝ) (d : ι → ℂ) :
    Matrix.trace (NormedSpace.exp (r • Matrix.diagonal d)) = ∑ i, Complex.exp (r * d i) := by
  have h1 : r • Matrix.diagonal d = Matrix.diagonal (r • d) := (Matrix.diagonal_smul r d).symm
  rw [h1, Matrix.exp_diagonal, Matrix.trace_diagonal]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.coe_exp, Complex.exp_eq_exp_ℂ]
  simp

end Representations

end Gauge
