/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.TwistContinuous
import Canon.Lemmas.Teichmuller.Penner.LambdaCoordinates
import Canon.Lemmas.Teichmuller.Penner.WPAssembly
import Canon.Lemmas.Teichmuller.Penner.WPReflection
import Canon.Lemmas.Teichmuller.Penner.WPSeamGlue
import Canon.Lemmas.Teichmuller.Penner.WPTwistField
import Mathlib.Topology.DiscreteSubset

/-!
# Penner's formula from seams and reflections

Suppose that the twist values along a pants system are the differences of the feet of deck
elements up to half lengths, and that wherever these differences vanish a reflection fixes the
lambda lengths.  Then every twist, being continuous, differs from the difference by a
constant multiple of half the length, and Penner's formula holds in every twist coordinate.

## Main statements

* `Teichmuller.FurtherTheory.exists_forgetful_coordinates`: the formula from the logarithms.
* `Teichmuller.FurtherTheory.exists_forget_formula`: the formula.
-/

namespace Teichmuller.FurtherTheory

section Conclude

open Teichmuller.Penner (sideForm)
open Topology Filter
open scoped ContDiff

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {j : S → Sbar}
  {F K κ : Type*} [Fintype F] [Fintype K] [Fintype κ]

omit [TopologicalSpace Sbar] in
/-- The lambda lengths in Penner's normalisation are analytic with those without `√2`. -/
theorem isRealAnalytic_sqrt_two_mul_exp {δ : DecoratedSpace j → ℝ}
    (h : DecoratedSpace.IsRealAnalytic fun x => Real.exp (δ x / 2)) :
    DecoratedSpace.IsRealAnalytic fun x => Real.sqrt (2 * Real.exp (δ x)) := by
  intro x
  obtain ⟨k, m, c, q, G, hG, he⟩ := h x
  refine ⟨k, m, c, q, fun v => Real.sqrt 2 * G v, analyticAt_const.mul hG, ?_⟩
  filter_upwards [he] with y hy
  rw [← hy, Real.sqrt_mul zero_le_two, ← Real.exp_half]

/-- A lambda length with `√2` determines the one without. -/
theorem log_lambda_sub {a : ℝ} :
    Real.log (Real.sqrt (2 * Real.exp a) / Real.sqrt 2) = a / 2 := by
  rw [Real.sqrt_mul zero_le_two, mul_div_cancel_left₀ _ (by positivity), ← Real.exp_half,
    Real.log_exp]

variable {lam : Surface.IdealTriangulation S F K} {c : κ → C(Circle, S)}
  {L τ₀ : κ → (K → ℝ) → ℝ}
  (Ψ : DecoratedSpace j ≃ₜ (K → {r : ℝ // 0 < r}))
  (hΨ : ∀ x e, (Ψ x e : ℝ) = Real.exp (DecoratedSpace.signedLength x (lam.edgeSet e) / 2))
  (hlen : ∀ (x : DecoratedSpace j) i, FiniteAreaSpace.lengthFunction (c i) x.forget =
    L i fun e => DecoratedSpace.signedLength x (lam.edgeSet e) / 2)
  (htw : ∀ (x : DecoratedSpace j) i t, t ∈ twistValues j lam c i x.forget ↔
    ∃ m : ℤ, t = τ₀ i (fun e => DecoratedSpace.signedLength x (lam.edgeSet e) / 2) +
      m * (L i (fun e => DecoratedSpace.signedLength x (lam.edgeSet e) / 2) / 2))
  (hτ₀ : ∀ i, ContDiff ℝ ∞ (τ₀ i))

include Ψ hΨ hτ₀

variable (hL : ∀ i, ContDiff ℝ ∞ (L i)) (hL0 : ∀ i y, 0 < L i y)
  (hform : ∀ y u v, -2 * sideForm lam.side u v =
    ∑ i, (fderiv ℝ (L i) y u * fderiv ℝ (τ₀ i) y v - fderiv ℝ (L i) y v * fderiv ℝ (τ₀ i) y u))

include hlen htw hL hL0 hform

/-- **Penner's formula**: the map that forgets the horocycles, in lambda lengths, pulls any
Fenchel–Nielsen form back to the form of the faces. -/
theorem exists_forgetful_coordinates {τ : κ → FiniteAreaSpace S → ℝ}
    (hτ : ∀ i, Continuous (τ i) ∧ ∀ x, τ i x ∈ twistValues j lam c i x) :
    let lamb : DecoratedSpace j → K → ℝ := fun x e =>
      Real.sqrt (2 * Real.exp (DecoratedSpace.signedLength x (lam.edgeSet e)))
    ∃ X : (K → ℝ) → FiniteAreaSpace S, (∀ x, X (lamb x) = x.forget) ∧
      ∀ (x : DecoratedSpace j),
        (∀ i, DifferentiableAt ℝ (fun u => FiniteAreaSpace.lengthFunction (c i) (X u)) (lamb x) ∧
          DifferentiableAt ℝ (fun u => τ i (X u)) (lamb x)) ∧
        ∀ v w : K → ℝ, weilPeterssonPullback c τ X (lamb x) v w =
          -2 * ∑ f, ∑ k : Fin 3,
            (v (lam.side f k) / lamb x (lam.side f k) *
                (w (lam.side f (k + 1)) / lamb x (lam.side f (k + 1))) -
              w (lam.side f k) / lamb x (lam.side f k) *
                (v (lam.side f (k + 1)) / lamb x (lam.side f (k + 1)))) := by
  classical
  intro lamb
  let pos : (K → ℝ) → K → {r : ℝ // 0 < r} := fun v e =>
    ⟨Real.exp (Real.log (v e / Real.sqrt 2)), Real.exp_pos _⟩
  let X : (K → ℝ) → FiniteAreaSpace S := fun v => (Ψ.symm (pos v)).forget
  let pt : (K → ℝ) → DecoratedSpace j := fun y => Ψ.symm fun e => ⟨Real.exp (y e), Real.exp_pos _⟩
  have hpt : ∀ y, (fun e => DecoratedSpace.signedLength (pt y) (lam.edgeSet e) / 2) = y := fun y =>
    funext fun e => by
      have h := hΨ (pt y) e
      rw [show Ψ (pt y) = fun e => (⟨Real.exp (y e), Real.exp_pos _⟩ : {r : ℝ // 0 < r}) from
        Ψ.apply_symm_apply _] at h
      exact (Real.exp_injective h).symm
  have hLg : ∀ y, ∀ i, FiniteAreaSpace.lengthFunction (c i) (pt y).forget = L i y := fun y i => by
    rw [hlen, hpt]
  -- the twist differs from the function by a constant multiple of half the length
  have hconst : ∀ i, ∃ m : ℤ, ∀ y, τ i (pt y).forget = τ₀ i y + m * (L i y / 2) := by
    intro i
    have hm : ∀ y, ∃ m : ℤ, τ i (pt y).forget = τ₀ i y + m * (L i y / 2) := fun y => by
      obtain ⟨m, hm⟩ := (htw (pt y) i _).1 ((hτ i).2 (pt y).forget)
      rw [hpt] at hm
      exact ⟨m, hm⟩
    choose m hm using hm
    have hforget : Continuous fun x : DecoratedSpace j => x.forget := by
      have h : Continuous fun x : DecoratedSpace j => (x.forget, x.horocycleLength) :=
        continuous_induced_dom
      exact continuous_fst.comp h
    have hptc : Continuous fun y => pt y := Ψ.symm.continuous.comp
      (continuous_pi fun e => (Real.continuous_exp.comp (continuous_apply e)).subtype_mk _)
    have hcm : Continuous fun y => (m y : ℝ) := by
      have e : (fun y => (m y : ℝ)) = fun y => (τ i (pt y).forget - τ₀ i y) / (L i y / 2) := by
        funext y
        rw [hm y, add_sub_cancel_left, mul_div_cancel_right₀ _ (by linarith [hL0 i y])]
      rw [e]
      exact (((hτ i).1.comp (hforget.comp hptc)).sub (hτ₀ i).continuous).div
        ((hL i).continuous.div_const 2) fun y => by linarith [hL0 i y]
    have hcm' : Continuous m := Int.isClosedEmbedding_coe_real.continuous_iff.2 hcm
    exact ⟨m 0, fun y => by rw [hm y, PreconnectedSpace.constant inferInstance hcm' (y := 0)]⟩
  choose m hm using hconst
  set logv : (K → ℝ) → K → ℝ := fun v e => Real.log (v e / Real.sqrt 2)
  have hXpt : ∀ v, X v = (pt (logv v)).forget := fun v => rfl
  have hX : ∀ x, X (lamb x) = x.forget := fun x => by
    have e : pos (lamb x) = Ψ x := funext fun e => Subtype.ext (by
      rw [hΨ]
      simp only [pos, lamb, log_lambda_sub])
    simp only [X, e, Homeomorph.symm_apply_apply]
  refine ⟨X, hX, fun x => ?_⟩
  set v₀ := lamb x
  have hv₀ : ∀ e, v₀ e ≠ 0 := fun e => (Real.sqrt_pos.2 (by positivity)).ne'
  have hlog : HasFDerivAt logv (ContinuousLinearMap.pi fun e =>
      (v₀ e)⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : K => ℝ) e) v₀ := by
    refine hasFDerivAt_pi.2 fun e => ?_
    have h := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : K => ℝ) e).hasFDerivAt
      (x := v₀)).const_mul (Real.sqrt 2)⁻¹
    have h' := h.log (mul_ne_zero (by positivity) (hv₀ e))
    refine (h'.congr_fderiv ?_).congr_of_eventuallyEq (.of_forall fun v => ?_)
    · have h2 : Real.sqrt 2 ≠ 0 := by positivity
      ext w
      simp only [_root_.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
      field_simp
    · simp only [ContinuousLinearMap.proj_apply, div_eq_inv_mul]
  have hℓ : ∀ i, HasFDerivAt (fun u => FiniteAreaSpace.lengthFunction (c i) (X u))
      ((fderiv ℝ (L i) (logv v₀)).comp (ContinuousLinearMap.pi fun e =>
        (v₀ e)⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : K => ℝ) e)) v₀ := fun i => by
    refine (((hL i).differentiable (by simp) _).hasFDerivAt.comp v₀ hlog).congr_of_eventuallyEq
      (.of_forall fun u => ?_)
    simp only [hXpt, hLg, Function.comp_apply]
  have hτd : ∀ i, HasFDerivAt (fun u => τ i (X u))
      ((fderiv ℝ (τ₀ i) (logv v₀) + (m i / 2 : ℝ) • fderiv ℝ (L i) (logv v₀)).comp
        (ContinuousLinearMap.pi fun e =>
        (v₀ e)⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : K => ℝ) e)) v₀ := fun i => by
    refine ((((hτ₀ i).differentiable (by simp) _).hasFDerivAt.add
      (((hL i).differentiable (by simp) _).hasFDerivAt.const_mul (m i / 2 : ℝ))).comp v₀
      hlog).congr_of_eventuallyEq (.of_forall fun u => ?_)
    simp only [hXpt, hm, Function.comp_apply, Pi.add_apply]
    ring
  refine ⟨fun i => ⟨(hℓ i).differentiableAt, (hτd i).differentiableAt⟩, fun v w => ?_⟩
  set D := ContinuousLinearMap.pi fun e =>
    (v₀ e)⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : K => ℝ) e
  have hD : ∀ u e, D u e = u e / v₀ e := fun u e => by
    simp only [D, ContinuousLinearMap.pi_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul, div_eq_inv_mul]
  have hrhs : -2 * ∑ f, ∑ k : Fin 3, (v (lam.side f k) / v₀ (lam.side f k) *
      (w (lam.side f (k + 1)) / v₀ (lam.side f (k + 1))) -
        w (lam.side f k) / v₀ (lam.side f k) *
          (v (lam.side f (k + 1)) / v₀ (lam.side f (k + 1)))) =
      -2 * sideForm lam.side (D v) (D w) := by
    simp only [sideForm, hD]
  rw [hrhs, hform (logv v₀), weilPeterssonPullback]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(hℓ i).fderiv, (hτd i).fderiv]
  simp only [ContinuousLinearMap.comp_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

end Conclude

section Seams

open Teichmuller.Penner
open Matrix FareySet FareySet.IdealTriangulation FareySet.Developing Topology Filter Set
open scoped MatrixGroups UpperHalfPlane ContDiff

variable {S E : Type*} [TopologicalSpace S] [TopologicalSpace E] {G : Type*} {C : Type*} [Group G]
  [CircularOrder C] [MulAction G C] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} {Sbar : Type*} [TopologicalSpace Sbar]
  {j : S → Sbar} {g₀ k₀ : ℕ} {T : FareySet.IdealTriangulation G p cusp ι} {B : BaseFace T}
  {n : ℕ} {T₀ : Surface.IdealTriangulation S (Fin n) ι} {π : C × C × C → Fin n × Fin 3}

/-- The deck group of the lifted triangulation of a punctured surface is countable. -/
theorem countable_deck (B : BaseFace T) [Fintype ι] (hS : Surface.IsPuncturedSurface j g₀ k₀)
    (hπ : IsCornerMap G T.label T₀.side π) (hL : HasFaceLifts p cusp T.label T₀ π) :
    Countable G := by
  obtain ⟨Φ, x, hx, -⟩ := exists_isVectorModel_pennerVec (j := j) hS T hπ hL B
    (lam := fun _ => 1) fun _ => one_pos
  obtain ⟨Δ, hΔ, hmem⟩ := exists_isUniformization_developed T Φ hx.map_smul hx.exists_matrix
  have := hΔ.countable
  choose N hN using hx.exists_matrix
  refine Function.Injective.countable (f := fun a => (⟨N a, (hmem _).2 ⟨a, hN a⟩⟩ : Δ))
    fun a b h => ?_
  obtain ⟨e⟩ := (inferInstance : Nonempty E)
  have h' : N a = N b := congrArg Subtype.val h
  have he : a • e = b • e := Φ.injective (by
    rw [hx.map_smul a _ (hN a), hx.map_smul b _ (hN b), h'])
  obtain ⟨U, hU, hfree⟩ := T.isQuotientCoveringMap.disjoint e
  refine (inv_mul_eq_one.1 (hfree (b⁻¹ * a) ⟨e, ⟨e, mem_of_mem_nhds hU, ?_⟩,
    mem_of_mem_nhds hU⟩)).symm
  show (b⁻¹ * a) • e = e
  rw [mul_smul, he, inv_smul_smul]

/-- The cusps are countable. -/
theorem countable_cusps_of_deck [Countable G] (T : FareySet.IdealTriangulation G p cusp ι)
    {F : Type*} [Finite F] {side : F → Fin 3 → ι} (hlo : LiesOver G T.label side) :
    Countable C := by
  obtain ⟨π, -, h2, h3, h4⟩ := hlo
  choose v x y hc hπ using h3
  refine Function.Surjective.countable (f := fun q : G × F × Fin 3 => q.1 • v q.2) fun c => ?_
  obtain ⟨a, b, d, hcor, hcd⟩ := exists_isCorner_of_cusp T.not_crosses T.finite_crosses
    T.exists_crosses T.exists_three c
  obtain ⟨a', b', d', hcor', rfl⟩ : ∃ a' b' d', IsCorner T.label a' b' d' ∧ a' = c := by
    rcases hcd with rfl | rfl | rfl
    exacts [⟨_, _, _, hcor, rfl⟩, ⟨_, _, _, hcor.rotate, rfl⟩, ⟨_, _, _, hcor.rotate.rotate, rfl⟩]
  obtain ⟨g, hg⟩ := (h4 _ _ _ _ _ _ (hc (π (a', b', d'))) hcor').1 (hπ _)
  exact ⟨(g, π (a', b', d')), congrArg Prod.fst hg⟩

variable [Fintype ι] {F : Type*} [Fintype F] {lam : Surface.IdealTriangulation S F ι}
  {κ : Type*} [Fintype κ] {c : κ → C(Circle, S)}

/-- **Penner's formula** in every system of twist coordinates, the twists as lengths. -/
theorem exists_forget_formula (hS : Surface.IsPuncturedSurface j g₀ k₀)
    (hπ : IsCornerMap G T.label T₀.side π) (hL : HasFaceLifts p cusp T.label T₀ π)
    (hedge : ∀ e, T₀.edgeSet e = lam.edgeSet e) (hlo : LiesOver G T.label lam.side)
    (Ψ : DecoratedSpace j ≃ₜ (ι → {r : ℝ // 0 < r}))
    (hΨ : ∀ x e, (Ψ x e : ℝ) = Real.exp (DecoratedSpace.signedLength x (lam.edgeSet e) / 2))
    {ρ : G → (ι → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : ∀ g y, (ρ g y).det = 1) (hsm : ∀ g i j, ContDiff ℝ ∞ fun y => ρ g y i j)
    (hsgn : ∀ g d, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∀ y, logVec T B y (g • d) = s • (ρ g y *ᵥ logVec T B y d))
    {γ hl hr : κ → G} (hyp : ∀ i y, 2 < |ρ (γ i) y 0 0 + ρ (γ i) y 1 1|)
    (hlen : ∀ i y (x : DecoratedSpace j),
      (∀ e, Real.exp (DecoratedSpace.signedLength x (T₀.edgeSet e) / 2) = Real.exp (y e)) →
      FiniteAreaSpace.lengthFunction (c i) x.forget = axisLength ρ (γ i) y)
    (hun : ∀ i i' y (b : C) (k : G ⧸ Subgroup.zpowers (γ i)),
      (i = i' → k ≠ ((1 : G) : G ⧸ Subgroup.zpowers (γ i))) →
      0 < axisForm (axisAt ρ (γ i) y k) (endPlus (axisMat (ρ (γ i') y)) (logVec T B y b)) *
        axisForm (axisAt ρ (γ i) y k) (endMinus (axisMat (ρ (γ i') y)) (logVec T B y b)))
    {b : C}
    (hne : ∀ i, ∀ h ∈ ({hl i, hr i} : Set G),
      h • ((1 : G) : G ⧸ Subgroup.zpowers (γ i)) ≠ ((1 : G) : G ⧸ Subgroup.zpowers (γ i)))
    (hsame : ∀ i i', ∀ h ∈ ({hl i', hr i'} : Set G), ∀ k : G ⧸ Subgroup.zpowers (γ i),
      (i = i' → k ≠ ((1 : G) : G ⧸ Subgroup.zpowers (γ i))) →
      (i = i' → k ≠ h • ((1 : G) : G ⧸ Subgroup.zpowers (γ i))) →
      (vecSide ρ (γ i) 0 k (endPlus (axisMat (ρ (γ i') 0)) (logVec T B 0 b)) ↔
        vecSide ρ (γ i) 0 k (ρ h 0 *ᵥ endPlus (axisMat (ρ (γ i') 0)) (logVec T B 0 b))))
    (hleft : ∀ i, vecSide ρ (γ i) 0 ((1 : G) : G ⧸ Subgroup.zpowers (γ i))
        (ρ (hl i) 0 *ᵥ endPlus (axisMat (ρ (γ i) 0)) (logVec T B 0 b)) ∧
      vecSide ρ (γ i) 0 (hl i • ((1 : G) : G ⧸ Subgroup.zpowers (γ i)))
        (endPlus (axisMat (ρ (γ i) 0)) (logVec T B 0 b)))
    (hright : ∀ i, ¬vecSide ρ (γ i) 0 ((1 : G) : G ⧸ Subgroup.zpowers (γ i))
        (ρ (hr i) 0 *ᵥ endPlus (axisMat (ρ (γ i) 0)) (logVec T B 0 b)) ∧
      ¬vecSide ρ (γ i) 0 (hr i • ((1 : G) : G ⧸ Subgroup.zpowers (γ i)))
        (endPlus (axisMat (ρ (γ i) 0)) (logVec T B 0 b)))
    (htw : ∀ i y (x : DecoratedSpace j),
      (∀ e, Real.exp (DecoratedSpace.signedLength x (T₀.edgeSet e) / 2) = Real.exp (y e)) →
      ∀ t, t ∈ twistValues j lam c i x.forget ↔
        ∃ m : ℤ, t = twistCoord T B ρ (γ i) b (hl i) (hr i) y + m * (axisLength ρ (γ i) y / 2))
    (hrefl : ∀ z, (∀ i, twistCoord T B ρ (γ i) b (hl i) (hr i) z = 0) →
      ∃ (m : S ≃ₜ S) (Θ : E ≃ₜ E) (φ : C ≃ C), (∀ e, m (p e) = p (Θ e)) ∧
        (∀ d, map Θ (cusp d) = cusp (φ d)) ∧
        (∀ u v w, sbtw u v w → sbtw (φ w) (φ v) (φ u)) ∧
        ∀ u v i, T.label s(u, v) = some i →
          |det (of ![logVec T B z (φ u), logVec T B z (φ v)])| =
            |det (of ![logVec T B z u, logVec T B z v])|) :
    let lamb : DecoratedSpace j → ι → ℝ := fun x e =>
      Real.sqrt (2 * Real.exp (DecoratedSpace.signedLength x (lam.edgeSet e)))
    ∀ (aR aL : κ → C(Circle, S)) (τ : κ → FiniteAreaSpace S → ℝ),
      (∀ i, IsOrientedTwistFunction j lam c i (aR i) (aL i) (τ i)) →
      ∃ X : (ι → ℝ) → FiniteAreaSpace S, (∀ x, X (lamb x) = x.forget) ∧
        ∀ (x : DecoratedSpace j),
          (∀ i, DifferentiableAt ℝ (fun u => FiniteAreaSpace.lengthFunction (c i) (X u)) (lamb x) ∧
            DifferentiableAt ℝ (fun u => twistLength (c i) (τ i) (X u)) (lamb x)) ∧
          ∀ v w : ι → ℝ,
            weilPeterssonPullback c (fun i => twistLength (c i) (τ i)) X (lamb x) v w =
              -2 * ∑ f, ∑ k : Fin 3,
              (v (lam.side f k) / lamb x (lam.side f k) *
                  (w (lam.side f (k + 1)) / lamb x (lam.side f (k + 1))) -
                w (lam.side f k) / lamb x (lam.side f k) *
                  (v (lam.side f (k + 1)) / lamb x (lam.side f (k + 1)))) := by
  classical
  intro lamb
  have hin : ∀ u v, T.IsEdge s(u, v) → ∃ w, sbtw u w v := fun u v h => by
    obtain ⟨i, hi⟩ := T.isEdge_iff_exists.1 h
    exact T.isInnerEdge_of_isOfType hS.isOfType i u v hi
  have hlo₀ : LiesOver G T.label T₀.side := ⟨π, hπ.label_eq, hπ.rotate, hπ.surj, hπ.eq_iff⟩
  have : Countable G := countable_deck B hS hπ hL
  have : Countable C := countable_cusps_of_deck T hlo₀
  have hnd : ∀ i, ∀ h ∈ ({hl i, hr i} : Set G), ∀ y, _ := fun i h hh y =>
    det_translate_ne_zero (T := T) (B := B) hdet hsgn hyp hun (hne i h hh) b y
  -- the countably many reflections
  let I := {e : ι → C × C // ∃ σ : (ι → ℝ) → ι → ℝ, ContDiff ℝ ∞ σ ∧
    (∀ y i, σ y i = Real.log |det (of ![logVec T B y (e i).1, logVec T B y (e i).2])|) ∧
    ∀ y v w, sideForm T₀.side (fderiv ℝ σ y v) (fderiv ℝ σ y w) = -sideForm T₀.side v w}
  choose σ hσ hσv hσa using fun e : I => e.2
  have hcover : ∀ z, (∀ i, twistCoord T B ρ (γ i) b (hl i) (hr i) z = 0) → ∃ e, σ e z = z := by
    intro z hz
    obtain ⟨m, Θ, φ, hm, hφ, hrev, habs⟩ := hrefl z hz
    obtain ⟨σ', hσ', hval, hanti⟩ := exists_reflected (B := B) hin m Θ hm φ hφ hrev
    have hex : ∀ i : ι, ∃ q : C × C, T.label s(q.1, q.2) = some i := fun i => by
      obtain ⟨s, hs⟩ := T.exists_label_eq i
      induction s using Sym2.ind with
      | _ u v => exact ⟨(u, v), hs⟩
    choose q hq using hex
    refine ⟨⟨fun i => (φ (q i).1, φ (q i).2), σ', hσ', fun y i => hval y _ _ i (hq i),
      fun y v w => hanti hlo₀ y v w⟩, funext fun i => ?_⟩
    rw [hσv, habs _ _ i (hq i), log_abs_det_logVec hin z (hq i)]
  have hform := neg_two_mul_sideForm_eq_sum_wedge hdet hsm hsgn hyp (b := b) hnd
    (fun i i' hii y k => hun i i' y b k fun e => absurd e hii)
    (fun i y k hk => hun i i y b k fun _ => hk)
    (fun i i' hii y h hh k => by
      have h1 := hsame i i' h hh k (fun e => absurd e hii) (fun e => absurd e hii)
      rwa [vecSide_endPlus_iff hdet hsm hsgn hyp hun (fun e => absurd e hii) b 0 y,
        vecSide_translate_iff hdet hsm hsgn hyp hun (fun e => absurd e hii) b 0 y] at h1)
    (fun i y h hh k hk hk' => by
      have h1 := hsame i i h hh k (fun _ => hk) (fun _ => hk')
      rwa [vecSide_endPlus_iff hdet hsm hsgn hyp hun (fun _ => hk) b 0 y,
        vecSide_translate_iff hdet hsm hsgn hyp hun (fun _ => hk') b 0 y] at h1)
    hne
    (fun i y => by
      have hne' := hne i (hl i) (by simp)
      have h1 := hleft i
      rwa [vecSide_translate_iff hdet hsm hsgn hyp hun (fun _ => hne'.symm) b 0 y,
        vecSide_endPlus_iff hdet hsm hsgn hyp hun (fun _ => hne') b 0 y] at h1)
    (fun i y => by
      have hne' := hne i (hr i) (by simp)
      have h1 := hright i
      rwa [vecSide_translate_iff hdet hsm hsgn hyp hun (fun _ => hne'.symm) b 0 y,
        vecSide_endPlus_iff hdet hsm hsgn hyp hun (fun _ => hne') b 0 y] at h1)
    hin hlo₀ σ hσ hσa hcover
  obtain ⟨ε, hrot, hside⟩ := LiesOver.exists_sideEquiv hlo₀ hlo
  have hsame' : ∀ u v : ι → ℝ, sideForm lam.side u v = sideForm T₀.side u v :=
    sideForm_eq_of_sideEquiv ε hrot hside
  have hyE : ∀ (x : DecoratedSpace j) e,
      Real.exp (DecoratedSpace.signedLength x (T₀.edgeSet e) / 2) =
        Real.exp ((fun e => DecoratedSpace.signedLength x (lam.edgeSet e) / 2) e) := fun x e => by
    rw [hedge]
  have hτ : ∀ i, ContDiff ℝ ∞ (twistCoord T B ρ (γ i) b (hl i) (hr i)) := fun i =>
    (contDiff_footCoord hdet hsm hsgn (hyp i) b (hnd i (hl i) (by simp))).sub
      (contDiff_footCoord hdet hsm hsgn (hyp i) b (hnd i (hr i) (by simp)))
  intro aR aL τ hτf
  exact exists_forgetful_coordinates Ψ hΨ (L := fun i => axisLength ρ (γ i))
    (τ₀ := fun i => twistCoord T B ρ (γ i) b (hl i) (hr i))
    (fun x i => hlen i _ x (hyE x)) (fun x i t => htw i _ x (hyE x) t) hτ
    (fun i => contDiff_axisLength hsm (hyp i))
    (fun i y => mul_pos two_pos (Real.arcosh_pos (by linarith [hyp i y])))
    (fun y u v => by rw [hsame', hform])
    fun i => ⟨continuous_twistLength (c i) (IsOrientedTwistFunction.continuous (hτf i)),
      IsOrientedTwistFunction.mem_twistValues (hτf i)⟩

end Seams

end Teichmuller.FurtherTheory
