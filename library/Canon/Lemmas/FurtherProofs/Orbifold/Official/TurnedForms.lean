/-
Connection forms in changed frames, and means of connections.
-/
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Tactic.NoncommRing
import Mathlib.Topology.PartitionOfUnity
import Canon.Lemmas.GaugeAnalysis.FrameAlgebra
import Canon.Lemmas.GaugeAnalysis.Marking.Rotations
import Canon.Lemmas.GaugeAnalysis.WebRotationFrames

/-!
# Connection forms in changed frames

When the frames of a bundle are changed by unitary elements, a connection has another form in the
new frames.  Connections on parts of a bifold which correspond under changes of frames have a mean,
for a partition of unity.

## Main definitions

* `FurtherProofs.Orbifold.Official.turnForm`: the form in the new frames.
* `FurtherProofs.Orbifold.Official.meanForm`: the mean of the forms in several new frames.

## Main results

* `FurtherProofs.Orbifold.Official.turnForm_eq_iff`: the law of a connection of a bifold bundle.
* `FurtherProofs.Orbifold.Official.turnForm_sum`: the mean in other frames.
-/

open scoped ContDiff Topology
open Set Filter InstantonWeb GaugeAnalysis

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.Orbifold.Official

section Calculus

variable {V W 𝔸 : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [StarRing 𝔸] {a b : V → 𝔸} {x : V}

/-- The form `X` at `x` of a connection in the frames which are changed by `a`. -/
def turnForm (a : V → 𝔸) (x : V) (X : V →L[ℝ] 𝔸) : V →L[ℝ] 𝔸 :=
  ((ContinuousLinearMap.mul ℝ 𝔸).flip (star (a x))).comp
    ((ContinuousLinearMap.mul ℝ 𝔸 (a x)).comp X - fderiv ℝ a x)

theorem turnForm_apply (a : V → 𝔸) (x : V) (X : V →L[ℝ] 𝔸) (v : V) :
    turnForm a x X v = (a x * X v - fderiv ℝ a x v) * star (a x) := rfl

theorem turnForm_congr (h : a =ᶠ[𝓝 x] b) (X : V →L[ℝ] 𝔸) : turnForm a x X = turnForm b x X := by
  rw [turnForm, turnForm, h.fderiv_eq, h.self_of_nhds]

/-- Two changes of frames after each other. -/
theorem turnForm_mul (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x)
    (h : a x * star (a x) = 1) (X : V →L[ℝ] 𝔸) :
    turnForm (fun y => b y * a y) x X = turnForm b x (turnForm a x X) := by
  ext v
  rw [turnForm_apply, turnForm_apply, turnForm_apply, fderiv_fun_mul' hb ha, star_mul]
  simp only [add_apply, smul_apply, smul_eq_mul, op_smul_eq_mul]
  rw [mul_assoc (b x) (a x), ← sub_sub, ← mul_sub, ← mul_assoc, ← mul_assoc,
    sub_mul _ _ (star (a x)), mul_assoc _ (a x) (star (a x)), h, mul_one, mul_assoc]

/-- The mean of connections in new frames. -/
theorem turnForm_sum {ι : Type*} {s : Finset ι} {w : ι → ℝ} (hw : ∑ m ∈ s, w m = 1)
    (X : ι → V →L[ℝ] 𝔸) :
    turnForm a x (∑ m ∈ s, w m • X m) = ∑ m ∈ s, w m • turnForm a x (X m) := by
  ext v
  simp only [turnForm_apply, sum_apply, smul_apply, Finset.mul_sum, mul_smul_comm, sub_mul,
    smul_sub, Finset.sum_sub_distrib, Finset.sum_mul, smul_mul_assoc, ← Finset.sum_smul, hw,
    one_smul]

/-- Pullbacks. -/
theorem turnForm_comp {ψ : W → V} {y : W} (hψ : DifferentiableAt ℝ ψ y)
    (ha : DifferentiableAt ℝ a (ψ y)) (X : V →L[ℝ] 𝔸) :
    turnForm (fun z => a (ψ z)) y (X.comp (fderiv ℝ ψ y)) =
      (turnForm a (ψ y) X).comp (fderiv ℝ ψ y) := by
  ext v
  rw [ContinuousLinearMap.comp_apply, turnForm_apply, turnForm_apply, fderiv_fun_comp y ha hψ]
  rfl

theorem turnForm_mul_apply (h : star (a x) * a x = 1) (X : V →L[ℝ] 𝔸) (v : V) :
    turnForm a x X v * a x = a x * X v - fderiv ℝ a x v := by
  rw [turnForm_apply, mul_assoc, h, mul_one]

variable [ContinuousStar 𝔸] [StarModule ℝ 𝔸]

/-- The form of a connection stays skew. -/
theorem star_turnForm (ha : DifferentiableAt ℝ a x) (h : ∀ᶠ y in 𝓝 x, a y * star (a y) = 1)
    {X : V →L[ℝ] 𝔸} (hX : ∀ v, star (X v) = -X v) (v : V) :
    star (turnForm a x X v) = -turnForm a x X v := by
  have h1 := ha.hasFDerivAt.star
  have h3 : fderiv ℝ (fun y => a y * star (a y)) x v = 0 := by
    rw [(show (fun y => a y * star (a y)) =ᶠ[𝓝 x] fun _ => 1 from h).fderiv_eq, fderiv_fun_const]
    rfl
  rw [fderiv_fun_mul' ha h1.differentiableAt, h1.fderiv] at h3
  simp only [add_apply, smul_apply, smul_eq_mul, op_smul_eq_mul] at h3
  have h4 : a x * star (fderiv ℝ a x v) = -(fderiv ℝ a x v * star (a x)) :=
    eq_neg_of_add_eq_zero_left h3
  rw [turnForm_apply, star_mul, star_star, star_sub, star_mul, hX, mul_sub, h4, sub_mul]
  noncomm_ring

theorem contDiffAt_turnForm (ha : ContDiffAt ℝ ∞ a x) {X : V → V →L[ℝ] 𝔸}
    (hX : ContDiffAt ℝ ∞ X x) : ContDiffAt ℝ ∞ (fun y => turnForm a y (X y)) x := by
  have h1 : ContDiffAt ℝ ∞ (fun y => star (a y)) x :=
    (starL' ℝ : 𝔸 ≃L[ℝ] 𝔸).contDiff.contDiffAt.comp x ha
  exact ((ContinuousLinearMap.contDiff _).contDiffAt.comp x h1).clm_comp
    ((((ContinuousLinearMap.contDiff _).contDiffAt.comp x ha).clm_comp hX).sub
      (ha.fderiv_right (by simp)))

end Calculus

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S} {P : BifoldBundle A}
  {B : FrameOneForm A}

theorem formPotential_single (B : FrameOneForm A) (i : A.Index) (x : Coord n) (μ : Fin n) :
    formPotential B i x (EuclideanSpace.single μ 1) = B i x μ := by
  simp [formPotential_apply, ite_smul]

private theorem star_formPotential (hB : P.IsConnection B) (i : A.Index) (x v : Coord n) :
    star (formPotential B i x v) = -formPotential B i x v := by
  rw [formPotential_apply, star_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun μ _ => by rw [star_smul, star_trivial, hB.2.2.1, smul_neg]

/-- **The law of a connection** along a change of charts, for its values on vectors. -/
theorem turnForm_eq_iff {h : Coord n → End3} {ψ : Coord n → Coord n} {r : Coord n}
    (hr : IsRotation (h r)) {i j : A.Index} :
    turnForm h r (formPotential B i r) = (formPotential B j (ψ r)).comp (fderiv ℝ ψ r) ↔
      ∀ μ, (∑ ν, jacobian ψ r ν μ • B j (ψ r) ν) * h r = h r * B i r μ - pderiv μ h r := by
  have h2 (μ : Fin n) : (formPotential B j (ψ r)).comp (fderiv ℝ ψ r) (EuclideanSpace.single μ 1) =
      ∑ ν, jacobian ψ r ν μ • B j (ψ r) ν := formPotential_apply _ _ _ _
  refine ⟨fun e μ => ?_, fun e => ?_⟩
  · rw [← h2, ← e, turnForm_mul_apply hr.1, formPotential_single]
    rfl
  · have h3 : (turnForm h r (formPotential B i r)).toLinearMap =
        ((formPotential B j (ψ r)).comp (fderiv ℝ ψ r)).toLinearMap :=
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.ext fun μ => by
        rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
        refine Eq.trans ?_ (h2 μ).symm
        refine (turnForm_apply _ _ _ _).trans ?_
        rw [formPotential_single]
        refine (congrArg (· * star (h r)) (e μ).symm).trans ?_
        rw [mul_assoc, (Marking.isRotation_iff_isRot.1 hr).self_mul_star, mul_one]
    exact ContinuousLinearMap.coe_injective h3

section Mean

/-- The mean of the connection `B` in the frames which are changed by the rotations `a m`. -/
def meanForm {κ : Type*} (ρ : PartitionOfUnity κ M univ) (B : FrameOneForm A) (i : A.Index)
    (a : κ → Coord n → End3) (x : Coord n) : Coord n →L[ℝ] End3 :=
  ∑ m ∈ ρ.finsupport (A.chart i x), ρ m (A.chart i x) • turnForm (a m) x (formPotential B i x)

variable {κ : Type*} {ρ : PartitionOfUnity κ M univ} {i : A.Index} {a : κ → Coord n → End3}

private theorem meanForm_eq {x : Coord n} {s : Finset κ} (hs : ρ.finsupport (A.chart i x) ⊆ s) :
    meanForm ρ B i a x =
      ∑ m ∈ s, ρ m (A.chart i x) • turnForm (a m) x (formPotential B i x) :=
  Finset.sum_subset hs fun m _ hm => by
    rw [ρ.mem_finsupport, Function.mem_support, not_not] at hm
    rw [hm, zero_smul]

variable {x : Coord n}

theorem contDiffAt_meanForm (hx : x ∈ A.domain i) (hB : P.IsConnection B)
    (hρ : ∀ m, ContDiffOn ℝ ∞ (fun x => ρ m (A.chart i x)) (A.domain i))
    (ha : ∀ m, A.chart i x ∈ tsupport (ρ m) → ContDiffAt ℝ ∞ (a m) x) :
    ContDiffAt ℝ ∞ (meanForm ρ B i a) x := by
  have hd := (A.isOpen_domain i).mem_nhds hx
  have h1 := (A.continuousOn_chart i).continuousAt hd
  have h2 := (contDiffOn_formPotential (B := fun _ => B) (f := id) (hB.1 i)).contDiffAt hd
  refine ContDiffAt.congr_of_eventuallyEq (ContDiffAt.sum fun m hm => ((hρ m).contDiffAt hd).smul
    (contDiffAt_turnForm (ha m ((ρ.mem_fintsupport_iff _ m).1 hm)) h2)) ?_
  filter_upwards [h1.eventually (ρ.eventually_finsupport_subset _)] with y hy
    using meanForm_eq hy

theorem star_meanForm (hB : P.IsConnection B) (ha : ∀ m, A.chart i x ∈ tsupport (ρ m) →
    DifferentiableAt ℝ (a m) x ∧ ∀ᶠ y in 𝓝 x, a m y * star (a m y) = 1) (v : Coord n) :
    star (meanForm ρ B i a x v) = -meanForm ρ B i a x v := by
  simp only [meanForm, sum_apply, smul_apply, star_sum, star_smul, star_trivial]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m hm => ?_
  obtain ⟨h1, h2⟩ := ha m (subset_tsupport _ ((ρ.mem_finsupport _).1 hm))
  rw [star_turnForm h1 h2 (star_formPotential hB i x), smul_neg]

end Mean

end FurtherProofs.Orbifold.Official
