/-
Linearised equations along a trajectory over an orbifold have no imaginary eigenvalue late at its
limits.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SlowEquations
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.SlidingOperators

/-!
# Gaps of the equations along a trajectory

The linearised equations along a trajectory over a closed three-orbifold are moved to complex linear
ones.  If they are not moved, then they have no imaginary eigenvalue at non-degenerate critical
connections.

## Main result

* `FurtherProofs.Orbifold.SliceDatum.UnitForm.IsSmooth.IsTrajectoryTerm.hasGap`: **there is no
  imaginary eigenvalue**.
-/

open scoped Manifold Quaternion RealInnerProductSpace
open Module UniformSpace
open SpectralFlow (SolvableOperator)

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (HasGap HasSmoothCore IsSlidingTerm IsWeakEigenvector diagonal_apply
  hasGap_zero_of_isSymmetric switchTime withEnds)

section Abstract

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}
  {hT : SolvableOperator T} {k : EReal → EReal → End ℝ S}
  {K : C(EReal × EReal, Completion S →L[ℝ] Completion S)} (h : IsSlidingTerm hT k K)
  (hK : ∀ p q (u : S), (K (p, q)).adjoint u = k p q u) (hc : HasSmoothCore hT) {p q : EReal}
  (h0 : ∀ u, k p q u - T u = 0 → u = 0)

include h hK hc h0

/-- Injective operators with terms which are their own adjoints have no imaginary eigenvalue. -/
private theorem hasGap_zero : HasGap T 0 (K (p, q)) := by
  have h1 (u : S) : K (p, q) u = k p q u := by
    simpa [diagonal_apply] using (h.isOrderZero p q).apply_coe 0 u
  refine hasGap_zero_of_isSymmetric hc h1 (fun n => ?_) (fun u w => ?_) h0
  · obtain ⟨C, hC⟩ := h.exists_norm_embed_le n
    exact ⟨C, fun u => by simpa [SolvableOperator.embed_apply] using hC p q u⟩
  · have h2 := (K (p, q)).adjoint_inner_right (u : Completion S) w
    rw [hK, h1, Completion.inner_coe, Completion.inner_coe] at h2
    exact h2.symm

private theorem eq_zero_of_isWeakEigenvector (τ : ℝ) (x y : Completion S)
    (hxy : IsWeakEigenvector (-T + k p q) 0 τ x y) : x = 0 ∧ y = 0 := by
  obtain ⟨Q, Q', -, hQ', h1⟩ := hasGap_zero h hK hc h0
  obtain rfl : Q' = k p q := LinearMap.ext fun u => Completion.coe_injective _
    ((hQ' u).symm.trans (hK p q u))
  exact h1 0 τ x y abs_zero.le hxy

end Abstract

set_option maxSynthPendingDepth 3

namespace SliceDatum.UnitForm.IsSmooth.IsTrajectoryTerm

variable {N : SliceDatum (𝓡 3)} {v : N.UnitForm} {hv : v.IsSmooth}
  {Y Z : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {a : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  {h : N.term.IsTrajectory Y Z a} {K : C(EReal × EReal, N.ZeroTerm)}
  (hK : hv.IsTrajectoryTerm h K) (hN : N.term.IsRegular) {q : EReal}
  (hq : N.term.IsCritical (withEnds Y Z a q))

include hN hq

omit hK in
private theorem eq_zero_of_trajectoryTerm (u : SmoothSection N.bundle.imaginaryPairs)
    (hu : hv.trajectoryTerm h ⊤ q u - (-N.bundle.hessian N.bundle.isConnection_zero.1) u = 0) :
    u = 0 := by
  refine hN _ hq u ?_
  simpa [trajectoryTerm, complexHomotopy, switchTime] using hu

include hK

/-- **The linearised equations** at a non-degenerate critical connection have no imaginary
eigenvalue. -/
theorem hasGap : HasGap (-N.bundle.hessian N.bundle.isConnection_zero.1) 0 (K (⊤, q)) :=
  hasGap_zero hK.isSlidingTerm hK.adjoint_coe N.hasSmoothCore (eq_zero_of_trajectoryTerm hN hq)

theorem eq_zero_of_isWeakEigenvector (τ : ℝ)
    (x y : Completion (SmoothSection N.bundle.imaginaryPairs))
    (hxy : IsWeakEigenvector (-(-N.bundle.hessian N.bundle.isConnection_zero.1) +
      hv.trajectoryTerm h ⊤ q) 0 τ x y) : x = 0 ∧ y = 0 :=
  Orbifold.eq_zero_of_isWeakEigenvector hK.isSlidingTerm hK.adjoint_coe N.hasSmoothCore
    (eq_zero_of_trajectoryTerm hN hq) τ x y hxy

end SliceDatum.UnitForm.IsSmooth.IsTrajectoryTerm

end FurtherProofs.Orbifold
