/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.TwistFeet
import Canon.Lemmas.Teichmuller.Penner.DeckLoop
import Canon.Lemmas.Teichmuller.Penner.LambdaCoordinates
import Canon.Lemmas.Teichmuller.Penner.PantsPartners
import Canon.Lemmas.Teichmuller.Penner.WPAuxiliaryLoops
import Canon.Lemmas.Teichmuller.Penner.WPFootField
import Canon.Lemmas.Teichmuller.Penner.WPLeftRight
import Canon.Lemmas.Teichmuller.Penner.WPLiftFaces
import Canon.Lemmas.Teichmuller.Penner.WPTwistFeet

/-!
# A twist is continuous

In the developed model of an ideal triangulation the halves of an auxiliary curve have fixed deck
elements.  The twist is the difference of the feet of their holonomies, a smooth function of the
logarithms of the lambda lengths.  So a function that takes at every point a twist of given loops
is continuous; this is a consequence of the definition and no condition in it.  The length of the
curve is continuous and positive, so the angle is continuous too.

## Main statements

* `Teichmuller.FurtherTheory.continuous_of_mem`: twists depend continuously on the point.
* `Teichmuller.FurtherTheory.IsTwistAngle.continuous`: a twist angle is continuous.
* `Teichmuller.FurtherTheory.continuous_twistLength`: so is its length.
-/

open UpperHalfPlane Topology Filter Set Matrix
open FareySet FareySet.IdealTriangulation FareySet.Developing
open scoped MatrixGroups ContDiff

noncomputable section

namespace Teichmuller.FurtherTheory

open Teichmuller.Penner (endMinus endPlus axisMat slHolonomy logVec)

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar} {g n : ℕ}
  {F E κ : Type*} [Fintype F] [Fintype E] [Fintype κ] {c : κ → C(Circle, S)} {i : κ}
  {aR aL : C(Circle, S)} {τ : FiniteAreaSpace S → ℝ}

omit [TopologicalSpace S] [TopologicalSpace Sbar] [Fintype F] [Fintype E] [Fintype κ] in
/-- The logarithm of a foot is half that of the ratio of the entries off the diagonal. -/
theorem log_foot_eq {δ : SL(2, ℝ)} {ε : ℝ} {R : {R : ℝ // 0 < R}} (h : IsFootOf δ ε R) :
    δ 0 1 ≠ 0 ∧ δ 1 0 ≠ 0 ∧ Real.log R = Real.log |δ 0 1 / δ 1 0| / 2 := by
  have h10 : δ 1 0 ≠ 0 := fun hz => by simpa [hz] using h.2
  have e : δ 0 1 = -(δ 1 0 * (R : ℝ) ^ 2) := by linarith [h.1]
  refine ⟨?_, h10, ?_⟩
  · rw [e]
    exact neg_ne_zero.2 (mul_ne_zero h10 (pow_ne_zero 2 R.2.ne'))
  · rw [show δ 0 1 / δ 1 0 = -((R : ℝ) ^ 2) by rw [e]; field_simp, abs_neg, abs_pow,
      Real.log_pow, abs_of_pos R.2]
    push_cast
    ring

omit [Fintype F] in
/-- **Twists depend continuously on the point**: a function that takes at every point a twist of
given loops is continuous. -/
theorem continuous_of_mem (hS : Surface.IsPuncturedSurface ι g n)
    (T : Surface.IdealTriangulation S F E) (hc : IsPantsSystem c)
    (h : ∀ x, ∃ p hp, FiniteAreaSpace.mk p hp = x ∧ τ x ∈ auxiliaryTwists ι p c i aR aL) :
    Continuous τ := by
  have : ConnectedSpace S := hS.isOfType.connectedSpace
  have : T2Space S := hS.isOfType.t2Space
  obtain ⟨G, C, X, _, _, _, _, _, _, p, cusp, U, m, T₀, π, ε, -, hπ, hL, hedge, -⟩ :=
    Penner.exists_lift_with_faces T
  obtain ⟨B⟩ := FareySet.Developing.nonempty_baseFace (T := U)
  have hin : ∀ u v, U.IsEdge s(u, v) → ∃ w, sbtw u w v := fun u v h => by
    obtain ⟨k, hk⟩ := U.isEdge_iff_exists.1 h
    exact U.isInnerEdge_of_isOfType hS.isOfType k u v hk
  obtain ⟨ρ, hdet, hsm, hsgn⟩ := Penner.exists_holonomy B hin
  obtain ⟨γ, hlift, hyp, -, -⟩ := Penner.exists_curve_elements hS hπ hL hc hdet hsgn
  choose l hl hγ using hlift
  obtain ⟨-, -, -, Ψ, hΨ⟩ := exists_homeomorph_lambdaLength (j := ι) hS T
  obtain ⟨b, -, -, -⟩ := U.exists_three
  -- both loops start at the base point of the curve
  obtain ⟨p₁, hp₁, -, γ₁, -, g₁, z, -, ⟨δ₀, L₀, -, ⟨-, m₀, hm₀, -, hm₀'⟩, -⟩, δr, δl, R₁, R₂,
      ⟨-, mr, hmr, -, hmr'⟩, -, ⟨-, ml, hml, -, hml'⟩, -, -, -, -⟩ :=
    h (Ψ.symm fun _ => ⟨1, one_pos⟩).forget
  have hbase : aR 1 = p (l i 0) ∧ aL 1 = p (l i 0) := by
    have h0 := hm₀' 0
    have hR := hmr' 0
    have hL := hml' 0
    simp only [mul_zero, Circle.exp_zero, hm₀, hmr, hml] at h0 hR hL
    rw [hl, mul_zero, Circle.exp_zero, ← h0, ← hR, ← hL]
    exact ⟨rfl, rfl⟩
  have hq := U.isQuotientCoveringMap
  have lift : ∀ d : C(Circle, S), d 1 = p (l i 0) → ∃ (a : G) (md : C(ℝ, X)),
      (∀ s : ℝ, p (md s) = d (Circle.exp (2 * Real.pi * s))) ∧ md 0 = l i 0 ∧
        md 1 = a • l i 0 := by
    intro d hd
    obtain ⟨md, ⟨hmd0, hmd⟩, -⟩ := hq.isCoveringMap.existsUnique_continuousMap_lifts
      ⟨fun s : ℝ => d (Circle.exp (2 * Real.pi * s)), by fun_prop⟩ 0 (l i 0) (by
        show p (l i 0) = d (Circle.exp (2 * Real.pi * 0))
        rw [mul_zero, Circle.exp_zero, hd])
    have hmd' : ∀ s : ℝ, p (md s) = d (Circle.exp (2 * Real.pi * s)) := congrFun hmd
    obtain ⟨a, ha⟩ := hq.apply_eq_iff_mem_orbit.1 (show p (md 1) = p (l i 0) by
      rw [hmd', mul_one, Circle.exp_two_pi, hd])
    exact ⟨a, md, hmd', hmd0, ha.symm⟩
  obtain ⟨kR, mR, hmR, hmR0, hmR1⟩ := lift aR hbase.1
  obtain ⟨kL, mL, hmL, hmL0, hmL1⟩ := lift aL hbase.2
  -- the twist at a decorated point in the coordinates `y`
  have key : ∀ (y : E → ℝ) (x : DecoratedSpace ι),
      (∀ e, Real.exp (DecoratedSpace.signedLength x (T₀.edgeSet e) / 2) = Real.exp (y e)) →
      τ x.forget = Penner.twistCoord U B ρ (γ i) b kL kR y ∧
        ∀ a ∈ ({kL, kR} : Set G),
          det (of ![ρ a y *ᵥ endMinus (axisMat (ρ (γ i) y)) (logVec U B y b),
              endMinus (axisMat (ρ (γ i) y)) (logVec U B y b)]) ≠ 0 ∧
            det (of ![endPlus (axisMat (ρ (γ i) y)) (logVec U B y b),
              ρ a y *ᵥ endPlus (axisMat (ρ (γ i) y)) (logVec U B y b)]) ≠ 0 := by
    intro y x hx
    obtain ⟨Φ, x', hx', hlen⟩ := exists_isVectorModel_pennerVec (j := ι) hS U hπ hL B
      (lam := fun e => Real.exp (y e)) fun e => Real.exp_pos _
    obtain rfl : x = x' := eq_of_signedLength_eq hS U hπ hL fun e => by
      simpa using (hx e).trans (hlen e).symm
    obtain ⟨Δ, hΔ, hmem⟩ := exists_isUniformization_developed U Φ hx'.map_smul hx'.exists_matrix
    have hM : Penner.IsDeckModel U B ι hdet y Φ Δ :=
      ⟨⟨x, hx'⟩, hΔ, fun a => (hmem _).2 ⟨a, Penner.mobVec_holonomy hdet hsgn a y⟩,
        Penner.holonomy_smul_eq hdet hsgn hx', fun N hN => by
          obtain ⟨a, ha⟩ := (hmem N).1 hN
          refine ⟨a, fun z => ?_⟩
          rw [← Φ.apply_symm_apply z, ← hx'.map_smul a N ha,
            Penner.holonomy_smul_eq hdet hsgn hx']
          rfl⟩
    have hmi : ∀ s, (p ∘ Φ.symm) (Φ (l i s)) = turns (c i) s := fun s => by simp [turns, hl]
    obtain ⟨-, q, t, ht, hg, -, -⟩ := exists_axis_coordinate hΔ hc
      (l := ⟨fun s => Φ (l i s), Φ.continuous.comp (l i).continuous⟩) (i := i) hmi (hM.mem (γ i))
      fun k s => hM.lift_add_intCast (hl i) (hγ i) k s
    obtain ⟨hpq, hforget⟩ := hx'.forget_eq
    obtain ⟨p', hp', hpx', haux⟩ := h x.forget
    have hz : (fun w => (p ∘ Φ.symm) (q • w)) = fun w => p (Φ.symm (q • w)) := rfl
    obtain ⟨_, _, hφ⟩ := FiniteAreaSpace.mk_eq_mk_iff.1 (hpx'.trans hforget)
    obtain ⟨s, Rr, Rl, -, hfr, hfl, hval⟩ := exists_feet_of_deck hS hp' hφ haux
      (a' := q) (z' := q⁻¹ • Φ (l i 0)) (L' := 2 * t) (δ₀' := dil t)
      (δr' := q⁻¹ * slHolonomy hdet y kR * q) (δl' := q⁻¹ * slHolonomy hdet y kL * q)
      (mul_pos two_pos ht)
      (by
        refine ⟨fun w => ?_, ⟨fun r => q⁻¹ • Φ (l i r), (continuous_const_smul _).comp
          (Φ.continuous.comp (l i).continuous)⟩, rfl, ?_, fun r => ?_⟩
        · show (p ∘ Φ.symm) (q • dil t • w) = _
          rw [← hg, hΔ.apply_smul (hM.mem _)]
        · show q⁻¹ • Φ (l i 1) = dil t • q⁻¹ • Φ (l i 0)
          rw [inv_smul_eq_iff, ← hg, smul_inv_smul, ← hγ i, hM.map_smul]
        · show (p ∘ Φ.symm) (q • q⁻¹ • Φ (l i r)) = _
          simp [hl])
      (fun w => dil_smul_coe t w) (hz ▸ Penner.isDeckOfLoop_of_lift hM q hmR hmR0 hmR1)
      (hz ▸ Penner.isDeckOfLoop_of_lift hM q hmL hmL0 hmL1)
    obtain ⟨r01, r10, er⟩ := log_foot_eq hfr
    obtain ⟨l01, l10, el⟩ := log_foot_eq hfl
    have hne : ∀ a ∈ ({kL, kR} : Set G),
        ((q : Matrix (Fin 2) (Fin 2) ℝ).adjugate * ρ a y * q) 0 1 ≠ 0 ∧
          ((q : Matrix (Fin 2) (Fin 2) ℝ).adjugate * ρ a y * q) 1 0 ≠ 0 := by
      rintro a (rfl | rfl)
      exacts [⟨l01, l10⟩, ⟨r01, r10⟩]
    refine ⟨?_, fun a ha => ?_⟩
    · rw [hval, Penner.twistCoord_eq_of_frame hdet hsgn ht hg (hyp i) b hne, er, el]
      rfl
    · obtain ⟨e1, e2⟩ := Penner.det_endMinus_endPlus_frame q.det_coe (H := ρ a y)
        (logVec U B y b)
      obtain ⟨h01, h10⟩ := hne a ha
      obtain ⟨hw0, hw1⟩ :=
        Penner.cusp_coord_ne_zero (T := U) (B := B) hdet hsgn ht hg (hyp i) b
      rw [Penner.axisMat_eq_of_frame hdet ht hg, e1, e2]
      exact ⟨mul_ne_zero h01 (pow_ne_zero 2 hw1), mul_ne_zero h10 (pow_ne_zero 2 hw0)⟩
  -- every `y` is the coordinate of a point
  let pt : (E → ℝ) → DecoratedSpace ι := fun y => Ψ.symm fun e => ⟨Real.exp (y e), Real.exp_pos _⟩
  have hpt : ∀ y e, Real.exp (DecoratedSpace.signedLength (pt y) (T₀.edgeSet e) / 2) =
      Real.exp (y e) := fun y e => by
    rw [hedge, ← hΨ (pt y) e]
    simp [pt]
  have hnd : ∀ a ∈ ({kL, kR} : Set G), ∀ y, _ := fun a ha y => (key y (pt y) (hpt y)).2 a ha
  have hsm' : ContDiff ℝ ∞ (Penner.twistCoord U B ρ (γ i) b kL kR) :=
    (Penner.contDiff_footCoord hdet hsm hsgn (hyp i) b (hnd kL (by simp))).sub
      (Penner.contDiff_footCoord hdet hsm hsgn (hyp i) b (hnd kR (by simp)))
  let sec : FiniteAreaSpace S → DecoratedSpace ι := fun x => ⟨x, fun _ => ⟨1, one_pos⟩⟩
  have hsec : Continuous sec :=
    continuous_induced_rng.2 (continuous_id.prodMk continuous_const)
  have hval : τ = fun x => Penner.twistCoord U B ρ (γ i) b kL kR fun e =>
      Real.log (Ψ (sec x) e : ℝ) := funext fun x => (key _ (sec x) fun e => by
    rw [Real.exp_log (Ψ (sec x) e).2, hΨ, hedge]).1
  rw [hval]
  refine hsm'.continuous.comp (continuous_pi fun e => ?_)
  exact (continuous_subtype_val.comp ((continuous_apply e).comp
    (Ψ.continuous.comp hsec))).log fun x => (Ψ (sec x) e).2.ne'

omit [Fintype E] [Fintype F] [Fintype κ] [TopologicalSpace Sbar] in
/-- The length of a curve is continuous: the topology is that of the lengths. -/
theorem continuous_lengthFunction (γ : C(Circle, S)) :
    Continuous (FiniteAreaSpace.lengthFunction γ) :=
  (continuous_apply γ).comp
    (continuous_induced_dom (f := fun x d => FiniteAreaSpace.lengthFunction (S := S) d x))

omit [Fintype E] [Fintype F] [Fintype κ] [TopologicalSpace Sbar] in
/-- The length of a continuous twist is continuous. -/
theorem continuous_twistLength (γ : C(Circle, S)) (hτ : Continuous τ) :
    Continuous (twistLength γ τ) :=
  ((continuous_lengthFunction γ).mul hτ).div_const _

omit [Fintype F] in
/-- **A twist angle is continuous.** -/
theorem IsTwistAngle.continuous (T : Surface.IdealTriangulation S F E)
    (h : IsTwistAngle ι c i aR aL τ) : Continuous τ := by
  obtain ⟨g, n, hS⟩ := h.2.1
  have hpos : ∀ x, FiniteAreaSpace.lengthFunction (c i) x ≠ 0 := fun x => by
    obtain ⟨p, hp, rfl, ht⟩ := exists_mem h x
    exact (lengthFunction_pos hS ht).ne'
  have e : τ = fun x => twistLength (c i) τ x * (2 * Real.pi) /
      FiniteAreaSpace.lengthFunction (c i) x := funext fun x => by
    rw [twistLength, div_mul_cancel₀ _ Real.two_pi_pos.ne', mul_div_cancel_left₀ _ (hpos x)]
  rw [e]
  exact ((continuous_of_mem hS T h.1 (exists_mem h)).mul_const _).div
    (continuous_lengthFunction _) hpos

omit [Fintype F] in
/-- An oriented twist function is continuous. -/
theorem IsOrientedTwistFunction.continuous {T : Surface.IdealTriangulation S F E}
    (h : IsOrientedTwistFunction ι T c i aR aL τ) : Continuous τ :=
  FurtherTheory.IsTwistAngle.continuous T (IsOrientedTwistFunction.isTwistAngle h)

end Teichmuller.FurtherTheory
