/-
The equations along a trajectory over an orbifold which are moved to `∂̄ + ∂̄*`.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.EndIndex
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.TwoSwitches
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SliceFieldSum
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.DolbeaultHessians
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.SlidingOperators

/-!
# Trajectories and `∂̄ + ∂̄*`

The linearised equation along a trajectory over a closed three-orbifold is moved to the operator
`∂̄ + ∂̄*` of the cylinder at another time.  The terms of order zero slide.

## Main definition

* `FurtherProofs.Orbifold.SliceDatum.UnitForm.IsSmooth.dolbeaultTerm`: the terms of order zero.

## Main result

* `FurtherProofs.Orbifold.SliceDatum.UnitForm.IsSmooth.exists_isSlidingTerm_dolbeaultTerm`: they
  slide.
-/

open Filter Module UniformSpace
open SpectralFlow (SolvableOperator)
open scoped Manifold Quaternion RealInnerProductSpace Topology

noncomputable section

namespace FurtherProofs.Orbifold

set_option maxSynthPendingDepth 3

open InstantonKnot (IsBoundedTerm IsSlidingTerm IsSwitch exists_isSlidingTerm_path isBoundedTerm_id
  isDirac_neg isSwitch_switchTime switchTime)

/-- Operators which are moved to those of `dolbeaultPart` differ from a constant one by terms which
slide. -/
private theorem exists_isSlidingTerm_dolbeaultPart {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℝ S] {T J p P P' : End ℝ S} {hT : SolvableOperator T}
    {D D' : EReal → End ℝ S} (hP : P' = P) (hD : ∃ B, IsSlidingTerm hT (fun _ q => D q - P') B)
    (hD' : ∃ B, IsSlidingTerm hT (fun _ q => D' q - P') B) (hJ : IsBoundedTerm hT J)
    (hp : IsBoundedTerm hT p) (hR : IsBoundedTerm hT (P + J ∘ₗ P ∘ₗ J)) {θ : EReal → ℝ}
    (hθ : IsSwitch θ) : ∃ K, IsSlidingTerm hT
      (fun a q => (1 - θ a) • D q + θ a • dolbeaultPart J p (D' q) - P') K := by
  subst hP
  obtain ⟨_, h⟩ := hD
  obtain ⟨_, h'⟩ := hD'
  have hk := hp.add (hJ.comp (hp.comp hJ))
  have h₁ := (isBoundedTerm_id.add hk).smul (1 / 2)
  have h₂ := (hk.sub isBoundedTerm_id).smul (1 / 2)
  obtain ⟨_, k₁⟩ := h.exists_smul_comp isBoundedTerm_id isBoundedTerm_id (hθ.const_add_mul 1 (-1))
  obtain ⟨_, k₂⟩ := h'.exists_smul_comp h₁ isBoundedTerm_id hθ
  obtain ⟨_, k₃⟩ := h'.exists_smul_comp (h₂.comp hJ) hJ hθ
  obtain ⟨_, k₄⟩ := (h₂.comp hR).exists_isSlidingTerm
  obtain ⟨_, k₄⟩ := k₄.exists_smul_comp isBoundedTerm_id isBoundedTerm_id hθ
  refine ⟨_, (congrArg (IsSlidingTerm hT · _) (funext fun a => funext fun q =>
    LinearMap.ext fun u => ?_)).mp (((k₁.add k₂).add k₃).add k₄)⟩
  simp only [dolbeaultPart, complexHomotopy, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.id_apply, map_add, map_sub, map_smul]
  module

/-- The adjoint of a moved operator. -/
private theorem inner_moved {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    {D G P R : End ℝ S} (hD : D.IsSymmetric) (hP : P.IsSymmetric)
    (hG : ∀ u w, ⟪(G - P) u, w⟫ = ⟪u, R w⟫) (r : ℝ) (u w : S) :
    ⟪((1 - r) • D + r • G - P) u, w⟫ = ⟪u, ((1 - r) • (D - P) + r • R) w⟫ := by
  have h1 : ((1 - r) • D + r • G - P) u = (1 - r) • (D - P) u + r • (G - P) u := by
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply]
    module
  simp [h1, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hG, hD.sub hP u w,
    -LinearMap.sub_apply]

private theorem moved_eq {S : Type*} [AddCommGroup S] [Module ℝ S] {J D P R : End ℝ S} {r : ℝ}
    (hr : r = 0) : (1 - r) • (D - P) + r • R = complexHomotopy J D r - P := by
  simp [hr, complexHomotopy]

namespace SliceDatum.UnitForm.IsSmooth

variable {N : SliceDatum (𝓡 3)} {v : N.UnitForm} {Y Z : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  {a : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- The perturbed Hessians along a trajectory and its limits, moved to `∂̄ + ∂̄*` at another time,
as terms of order zero. -/
def dolbeaultTerm (hv : v.IsSmooth) (h : N.term.IsTrajectory Y Z a) (p q : EReal) :
    End ℝ (SmoothSection N.bundle.imaginaryPairs) :=
  (1 - switchTime p) • N.term.hessian (h.isConnection_withEnds q) +
    switchTime p • hv.dolbeaultHessian (h.isConnection_withEnds q).1 -
      N.bundle.hessian N.bundle.isConnection_zero.1

variable (hv : v.IsSmooth) (h : N.term.IsTrajectory Y Z a)

private theorem exists_isSlidingTerm_zero : ∃ K : C(EReal × EReal, N.ZeroTerm),
    IsSlidingTerm N.solvableOperator (hv.dolbeaultTerm h) K := by
  obtain ⟨_, _, h0⟩ := QuaternionBundle.exists_isDirac_hessian N.bundle.isConnection_zero.1
  have hT := isDirac_neg h0
  have h1 (S : SliceTerm N.bundle) :=
    h.exists_isSlidingTerm_hessian S (by simp) h.isConnection_withEnds hT
  have h2 (q : EReal) : (0 : SliceTerm N.bundle).hessian (h.isConnection_withEnds q) =
      N.bundle.hessian (h.isConnection_withEnds q).1 := add_zero _
  have h3 := h1 0
  simp only [h2] at h3
  have hJ := hv.isBoundedTerm hT
  exact exists_isSlidingTerm_dolbeaultPart (QuaternionBundle.hessian_eq_operator _) (h1 N.term) h3
    hJ.1 (N.bundle.isFieldTerm_functionPart.isBoundedTerm hT) hJ.2 isSwitch_switchTime

private theorem exists_inner_eq :
    ∃ k : EReal → EReal → End ℝ (SmoothSection N.bundle.imaginaryPairs),
      (∀ p q u w, ⟪hv.dolbeaultTerm h p q u, w⟫ = ⟪u, k p q w⟫) ∧
        k ⊤ ⊤ = hv.trajectoryTerm h ⊤ ⊤ := by
  have h0 (q : EReal) := (hv.isBoundedTerm_dolbeaultHessian (h.isConnection_withEnds q).1).2
  refine ⟨fun p q => (1 - switchTime p) • (N.term.hessian (h.isConnection_withEnds q) -
    N.bundle.hessian N.bundle.isConnection_zero.1) + switchTime p • (h0 q).choose,
    fun p q u w => ?_, ?_⟩
  · exact inner_moved (SliceTerm.isSymmetric_hessian _)
      (QuaternionBundle.isSymmetric_hessian N.bundle.isConnection_zero.1) (h0 q).choose_spec.2 _ u w
  · exact moved_eq rfl

/-- **The terms slide**, and they have adjoints. -/
theorem exists_isSlidingTerm_dolbeaultTerm : ∃ (K : C(EReal × EReal, N.ZeroTerm))
    (k : EReal → EReal → End ℝ (SmoothSection N.bundle.imaginaryPairs)),
    IsSlidingTerm N.solvableOperator (hv.dolbeaultTerm h) K ∧
      (∀ p q (u : SmoothSection N.bundle.imaginaryPairs), (K (p, q)).adjoint u = k p q u) ∧
        k ⊤ ⊤ = hv.trajectoryTerm h ⊤ ⊤ :=
  (exists_isSlidingTerm_zero hv h).elim fun K hK => (exists_inner_eq hv h).elim fun k hk =>
    ⟨K, k, hK, hK.adjoint_apply hk.1, hk.2⟩

end SliceDatum.UnitForm.IsSmooth

end FurtherProofs.Orbifold
