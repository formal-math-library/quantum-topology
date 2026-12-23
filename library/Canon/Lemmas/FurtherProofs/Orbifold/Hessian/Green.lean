/-
The inverses of the covariant Laplacians over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CovariantDivergence
import Canon.Lemmas.FurtherProofs.Orbifold.Universal.CurvatureFamily

/-!
# The inverses of the covariant Laplacians over orbifolds

The Laplacian of a connection `A` is the covariant divergence of the covariant derivative.  On a
closed orbifold it is onto the imaginary sections if no section is parallel, and sections whose
Laplacians are a smooth family are a smooth family.  These two properties make it a bijection of the
imaginary sections, whose inverse is linear and carries smooth families to smooth families.

## Main definitions

* `FurtherProofs.Orbifold.QuaternionBundle.IsIrreducible`: no section is parallel.
* `FurtherProofs.Orbifold.MetricFrame.HasGreen`: the two properties.
* `FurtherProofs.Orbifold.QuaternionBundle.green`: the inverse of the Laplacian.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.eq_green`: the Laplacian of an irreducible
  connection is one to one.
* `FurtherProofs.Orbifold.QuaternionBundle.isSmoothFamily_green`: smooth families.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}

/-- No imaginary section is parallel for the connection `A`. -/
def QuaternionBundle.IsIrreducible (F : QuaternionBundle T)
    (A : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]) : Prop :=
  ∀ f, F.IsSmooth f → (∀ x, (f x).re = 0) → F.covForm A f = 0 → f = 0

variable (T) in
/-- The Laplacians of the irreducible connections are onto the imaginary sections, and imaginary
sections are a smooth family if their Laplacians are. -/
class MetricFrame.HasGreen : Prop where
  exists_covDivergence_covForm_eq (F : QuaternionBundle T) {A : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    {g : X → ℍ[ℝ]} : F.forms.IsSmooth A → F.IsIrreducible A → F.IsSmooth g → (∀ x, (g x).re = 0) →
      ∃ f, F.IsSmooth f ∧ (∀ x, (f x).re = 0) ∧ ∀ x, F.covDivergence A (F.covForm A f) x = g x
  isSmoothFamily_of_covDivergence (F : QuaternionBundle T) {P : Type} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [FiniteDimensional ℝ P] {U : Set P}
    {B : P → X → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {f : P → X → ℍ[ℝ]} : IsOpen U →
      F.forms.IsSmoothFamily U B → (∀ p ∈ U, F.IsIrreducible (B p)) → (∀ p ∈ U, F.IsSmooth (f p)) →
        (∀ p ∈ U, ∀ x, (f p x).re = 0) →
          F.IsSmoothFamily U (fun p => F.covDivergence (B p) (F.covForm (B p) (f p))) →
            F.IsSmoothFamily U f

namespace QuaternionBundle

variable {F : QuaternionBundle T} {A : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

open Classical in
variable (F A) in
/-- The imaginary section with the Laplacian `g`; zero if there is none. -/
def green (g : X → ℍ[ℝ]) : X → ℍ[ℝ] :=
  if h : ∃ f, F.IsSmooth f ∧ (∀ x, (f x).re = 0) ∧
    ∀ x, F.covDivergence A (F.covForm A f) x = g x then h.choose else 0

theorem isSmooth_green (g : X → ℍ[ℝ]) : F.IsSmooth (F.green A g) := by
  unfold green
  split_ifs with h
  exacts [h.choose_spec.1, MetricBundle.isSmooth_zero]

theorem re_green (g : X → ℍ[ℝ]) (x : X) : (F.green A g x).re = 0 := by
  unfold green
  split_ifs with h
  exacts [h.choose_spec.2.1 x, rfl]

variable [I.Boundaryless] {f g : X → ℍ[ℝ]}

private theorem covDivergence_covForm_add (hA : F.forms.IsSmooth A) (hf : F.IsSmooth f)
    (hg : F.IsSmooth g) (x : X) : F.covDivergence A (F.covForm A (f + g)) x =
      F.covDivergence A (F.covForm A f) x + F.covDivergence A (F.covForm A g) x := by
  rw [covForm_add A hf hg, covDivergence_add ((isSmooth_covForm hA hf).isDiffAt x)
    ((isSmooth_covForm hA hg).isDiffAt x)]

private theorem covDivergence_covForm_smul (hA : F.forms.IsSmooth A) (hf : F.IsSmooth f) (c : ℝ)
    (x : X) : F.covDivergence A (F.covForm A (c • f)) x =
      c • F.covDivergence A (F.covForm A f) x := by
  rw [covForm_smul A hf, covDivergence_smul ((isSmooth_covForm hA hf).isDiffAt x)]

variable [T.HasGreen]

section

variable (hA : F.forms.IsSmooth A) (hirr : F.IsIrreducible A)
include hA hirr

/-- Sections with zero Laplacian vanish, since their multiples by `|t|` are a smooth family. -/
private theorem eq_zero_of_covDivergence (hf : F.IsSmooth f) (h0 : ∀ x, (f x).re = 0)
    (h : ∀ x, F.covDivergence A (F.covForm A f) x = 0) : f = 0 := by
  have h1 : F.IsSmoothFamily univ fun t : ℝ => |t| • f :=
    MetricFrame.HasGreen.isSmoothFamily_of_covDivergence F isOpen_univ hA.isSmoothFamily
      (fun _ _ => hirr) (fun t _ => hf.const_smul |t|)
      (fun t _ x => by rw [Pi.smul_apply, Quaternion.re_smul, h0, smul_zero])
      (MetricBundle.isSmooth_zero.isSmoothFamily.congr fun t _ x => by
        rw [covDivergence_covForm_smul hA hf, h x, smul_zero, Pi.zero_apply])
  funext x
  by_contra hx
  have h2 : DifferentiableAt ℝ (fun t : ℝ => |t| • f x) 0 :=
    ((h1.contDiffOn x).contDiffAt Filter.univ_mem).differentiableAt (by simp)
  refine not_differentiableAt_abs_zero (((h2.inner ℝ (differentiableAt_const (f x))).mul_const
    (‖f x‖ ^ 2)⁻¹).congr_of_eventuallyEq (.of_forall fun t => ?_))
  beta_reduce
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq,
    mul_inv_cancel_right₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 hx))]

omit [I.Boundaryless] in
theorem covDivergence_covForm_green (hg : F.IsSmooth g) (h0 : ∀ x, (g x).re = 0) (x : X) :
    F.covDivergence A (F.covForm A (F.green A g)) x = g x := by
  have h := MetricFrame.HasGreen.exists_covDivergence_covForm_eq F hA hirr hg h0
  rw [green, dif_pos h]
  exact h.choose_spec.2.2 x

/-- **The Laplacian of an irreducible connection is one to one.** -/
theorem eq_green (hf : F.IsSmooth f) (h0 : ∀ x, (f x).re = 0)
    (h : ∀ x, F.covDivergence A (F.covForm A f) x = g x) : f = F.green A g := by
  obtain rfl : F.covDivergence A (F.covForm A f) = g := funext h
  have hG := isSmooth_green (F := F) (A := A) (F.covDivergence A (F.covForm A f))
  refine (neg_add_eq_zero.1 ((congrArg (· + f) (neg_one_smul ℝ _).symm).trans
    (eq_zero_of_covDivergence hA hirr ((hG.const_smul (-1)).add hf) (fun x => ?_)
      fun x => ?_))).symm
  · rw [Pi.add_apply, Quaternion.re_add, Pi.smul_apply, Quaternion.re_smul, re_green, h0, smul_zero,
      add_zero]
  · refine (covDivergence_covForm_add hA (hG.const_smul (-1)) hf x).trans ?_
    refine (congrArg (· + _) (covDivergence_covForm_smul hA hG (-1) x)).trans ?_
    rw [covDivergence_covForm_green hA hirr (isSmooth_covDivergence hA (isSmooth_covForm hA hf)),
      neg_one_smul, neg_add_cancel]
    exact fun x => re_covDivergence ((isSmooth_covForm hA hf).isDiffAt x) fun x =>
      re_covForm A (hf.isDiffAt x) h0

theorem green_add (hf : F.IsSmooth f) (hf0 : ∀ x, (f x).re = 0) (hg : F.IsSmooth g)
    (hg0 : ∀ x, (g x).re = 0) : F.green A (f + g) = F.green A f + F.green A g := by
  have h1 := isSmooth_green (F := F) (A := A) f
  have h2 := isSmooth_green (F := F) (A := A) g
  refine (eq_green hA hirr (h1.add h2) (fun x => ?_) fun x => ?_).symm
  · rw [Quaternion.re_add, re_green, re_green, add_zero]
  · refine (covDivergence_covForm_add hA h1 h2 x).trans ?_
    rw [covDivergence_covForm_green hA hirr hf hf0, covDivergence_covForm_green hA hirr hg hg0,
      Pi.add_apply]

theorem green_smul (hg : F.IsSmooth g) (hg0 : ∀ x, (g x).re = 0) (c : ℝ) :
    F.green A (c • g) = c • F.green A g := by
  have h1 := isSmooth_green (F := F) (A := A) g
  refine (eq_green hA hirr (h1.const_smul c) (fun x => ?_) fun x => ?_).symm
  · rw [Quaternion.re_smul, re_green, smul_zero]
  · refine (covDivergence_covForm_smul hA h1 c x).trans ?_
    rw [covDivergence_covForm_green hA hirr hg hg0, Pi.smul_apply]

end

omit [I.Boundaryless] in
/-- **The inverses of the Laplacians** of a smooth family of irreducible connections. -/
theorem isSmoothFamily_green {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {U : Set P} (hU : IsOpen U) {B : P → X → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (hB : F.forms.IsSmoothFamily U B) (hirr : ∀ p ∈ U, F.IsIrreducible (B p)) {g : P → X → ℍ[ℝ]}
    (hg : F.IsSmoothFamily U g) (h0 : ∀ p ∈ U, ∀ x, (g p x).re = 0) :
    F.IsSmoothFamily U fun p => F.green (B p) (g p) := by
  let e := toEuclidean (E := P)
  have h := MetricFrame.HasGreen.isSmoothFamily_of_covDivergence F (hU.preimage e.symm.continuous)
    (hB.comp_param e.symm.contDiff.contDiffOn (mapsTo_preimage e.symm U))
    (fun p hp => hirr _ hp) (fun p _ => isSmooth_green (g (e.symm p))) (fun p _ => re_green _)
    ((hg.comp_param e.symm.contDiff.contDiffOn (mapsTo_preimage e.symm U)).congr fun p hp =>
      covDivergence_covForm_green (hB.isSmooth hp) (hirr _ hp) (hg.isSmooth hp) (h0 _ hp))
  refine (h.comp_param (W := U) e.contDiff.contDiffOn fun p hp => ?_).congr fun p hp x => ?_
  · rwa [mem_preimage, e.symm_apply_apply]
  · rw [e.symm_apply_apply]

end QuaternionBundle

end FurtherProofs.Orbifold
