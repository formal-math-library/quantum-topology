/-
Connections on four-manifolds with long necks as connections on the halves.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.Neck

/-!
# The halves of a connection

A connection on a four-manifold with a long neck is given by connections on both halves, which are
defined on the whole infinite ends.  If it solves an equation, so do these connections, up to the
other end of the neck.

## Main definition

* `FurtherProofs.Orbifold.LongNeck.HasHalves`: the connections on the halves.

## Main results

* `FurtherProofs.Orbifold.LongNeck.exists_hasHalves`: they exist.
* `FurtherProofs.Orbifold.LongNeck.HasHalves.equation_eq_zero`: the equation.
* `FurtherProofs.Orbifold.LongNeck.HasHalves.exists_condition_eq`: the conditions.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.LongNeck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [FiniteDimensional ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  [I₁.Boundaryless] {L : Type*} [TopologicalSpace L] [OrbifoldSpace I₁ L] {E₂ : Type*}
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] {H₂ : Type*}
  [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} [I₂.Boundaryless] {R : Type*}
  [TopologicalSpace R] [OrbifoldSpace I₂ R] {T : MetricFrame I M 4} {T' : MetricFrame I₁ L 4}
  {T'' : MetricFrame I₂ R 4} {F : QuaternionBundle T} {s : L → ℝ} {s' : R → ℝ} {r : ℝ}

/-- On the halves the connection `A` is `B` and `B'`, up to the other end of the neck. -/
structure HasHalves (X : LongNeck T' s T'' s' T r) (F' : QuaternionBundle T')
    (F'' : QuaternionBundle T'') (A : M → FormSpace) (B : L → FormSpace) (B' : R → FormSpace) :
    Prop where
  isConnection_left : F'.IsConnection B
  isConnection_right : F''.IsConnection B'
  eventuallyEq_left (x : L) : s x ≤ 2 * r - 1 → B =ᶠ[𝓝 x] A ∘ X.left
  eventuallyEq_right (x : R) : s' x ≤ 2 * r - 1 → B' =ᶠ[𝓝 x] A ∘ X.right

variable {X : LongNeck T' s T'' s' T r} {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''}
  {A : M → FormSpace} {B : L → FormSpace} {B' : R → FormSpace}

omit [I.Boundaryless] [I₁.Boundaryless] [I₂.Boundaryless] in
/-- The halves of a connection, seen from the other side. -/
theorem HasHalves.swap (h : X.HasHalves F' F'' A B B') : X.swap.HasHalves F'' F' A B' B :=
  ⟨h.isConnection_right, h.isConnection_left, h.eventuallyEq_right, h.eventuallyEq_left⟩

/-- **The halves of a connection** exist. -/
theorem exists_hasHalves [T2Space L] [SigmaCompactSpace L] [T2Space R] [SigmaCompactSpace R]
    (h : F'.toMetricBundle.IsIdentification F.toMetricBundle X.left)
    (h' : F''.toMetricBundle.IsIdentification F.toMetricBundle X.right) (hA : F.IsConnection A) :
    ∃ B B', X.HasHalves F' F'' A B B' := by
  obtain ⟨B, hB, hBA⟩ := exists_isConnection_left h hA (sub_one_lt (2 * r))
  obtain ⟨B', hB', hBA'⟩ := exists_isConnection_left (X := X.swap) h' hA (sub_one_lt (2 * r))
  exact ⟨B, B', hB, hB', hBA, hBA'⟩

omit [I₂.Boundaryless] in
/-- **The equation on the left half**, up to the other end of the neck. -/
theorem HasHalves.equation_eq_zero {Λ Λ' Φ Φ' : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
    [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ'] (h : X.HasHalves F' F'' A B B')
    {P : Problem F.theory Λ Φ}
    {P' : Problem F'.theory Λ' Φ'} {π : Λ →L[ℝ] Λ'} {ϖ : Φ →L[ℝ] Φ'}
    (hP : X.IsHalfProblem P P' π ϖ) (hA : F.IsConnection A) {l : Λ} (h0 : P.equation (l, A) = 0)
    (hr : 1 < r) {x : L} (hx : s x < 2 * r - 1) : P'.equation (π l, B) x = 0 :=
  (hP.equation_eq l hA h.isConnection_left (by linarith) (sub_le_self _ zero_le_one)
    (fun x hx => (h.eventuallyEq_left x hx.le).eq_of_nhds) hx).trans (congrFun h0 _)

omit [I₂.Boundaryless] in
/-- **The conditions on the left half.** -/
theorem HasHalves.exists_condition_eq {Λ Λ' Φ Φ' : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
    [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ'] (h : X.HasHalves F' F'' A B B')
    {P : Problem F.theory Λ Φ} {P' : Problem F'.theory Λ' Φ'} {π : Λ →L[ℝ] Λ'} {ϖ : Φ →L[ℝ] Φ'}
    (hP : X.IsHalfProblem P P' π ϖ) (hA : F.theory.IsField A) (l : Λ) (hr : 2 < r) :
    ∃ C, F'.theory.IsField C ∧ (∀ x, s x < r → C x = B x) ∧
      P'.condition (π l) C = ϖ (P.condition l A) := by
  obtain ⟨K, hK⟩ := hA.2
  have h1 (x : L) (hx : s x < r) : Real.smoothTransition (2 * r - 1 - s x) • B x = B x := by
    rw [Real.smoothTransition.one_of_one_le (by linarith), one_smul]
  have h2 : F'.theory.IsField fun x => Real.smoothTransition (2 * r - 1 - s x) • B x := by
    refine ⟨⟨MetricBundle.isSmooth_iff.2 fun x => (h.isConnection_left.1.isSmoothAt x).smul
      (Real.smoothTransition.contDiff.contMDiff.comp
        (contMDiff_const.sub X.isNeckTime_left.contMDiff)).contMDiffAt, fun x i => ?_⟩,
      |K|, fun x => ?_⟩
    · rw [PiLp.smul_apply, Quaternion.re_smul, h.isConnection_left.2, smul_zero]
    · beta_reduce
      rcases le_or_gt (s x) (2 * r - 1) with hx | hx
      · rw [norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _),
          (h.eventuallyEq_left x hx).eq_of_nhds]
        exact (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)).trans
          ((hK _).trans (le_abs_self K))
      · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul, norm_zero]
        exact abs_nonneg K
  exact ⟨_, h2, h1, (hP.condition_eq l hA h2 fun x hx => (h.eventuallyEq_left x
    (by linarith)).eq_of_nhds.symm.trans (h1 x hx).symm).symm⟩

end FurtherProofs.Orbifold.LongNeck
