/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Teichmuller.Penner.PantsAxes
import Canon.Lemmas.Teichmuller.Penner.PantsPieceModel
import Canon.Lemmas.Teichmuller.Penner.PantsSeamCusp
import Canon.Lemmas.Teichmuller.Penner.RegionSign
import Canon.Lemmas.Teichmuller.Penner.WPClosedGeodesic
import Canon.FurtherNotions.WeilPetersson

/-!
# Closed geodesics in the deck group of a decorated surface

The deck transformations of a model by horocycle vectors are its holonomy up to sign.  One of them
is hyperbolic exactly when it fixes no cusp, so at all lambda lengths or at none.  Every closed
geodesic is the axis of one, which gives its length at all lambda lengths.

## Main statements

* `FurtherNotions.WeilPetersson.two_lt_abs_trace_iff`: hyperbolic deck transformations.
* `FurtherNotions.WeilPetersson.mem_deckGroup_iff`: the deck group.
* `FurtherNotions.WeilPetersson.exists_deck_of_geodesic`: the deck transformation of a closed
  geodesic.
-/

open UpperHalfPlane Topology Filter Set
open scoped MatrixGroups

noncomputable section

namespace FurtherNotions.WeilPetersson

open Teichmuller Teichmuller.Penner Matrix FareySet FareySet.IdealTriangulation FareySet.Developing

variable {S E : Type*} [TopologicalSpace S] [TopologicalSpace E] {G : Type*} {C : Type*} [Group G]
  [CircularOrder C] [MulAction G C] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} {Sbar : Type*} [TopologicalSpace Sbar]
  {j : S → Sbar} {g₀ k₀ : ℕ} {T : FareySet.IdealTriangulation G p cusp ι} {B : BaseFace T}
  {ρ : G → (ι → ℝ) → Matrix (Fin 2) (Fin 2) ℝ} {hdet : ∀ g y, (ρ g y).det = 1}
  {y : ι → ℝ} {Φ : E ≃ₜ ℍ} {Δ : Subgroup SL(2, ℝ)}

/-- A deck transformation whose holonomy acts as a translation fixes a cusp. -/
theorem exists_smul_eq_of_trans (hM : IsDeckModel T B j hdet y Φ Δ)
    (hS : Surface.IsPuncturedSurface j g₀ k₀) {a : G} {q : SL(2, ℝ)} {t : ℝ} (ht : t ≠ 0)
    (hq : ∀ w : ℍ, slHolonomy hdet y a • q • w = q • trans t • w) : ∃ d : C, a • d = d := by
  have := t2Space_of_isPuncturedSurface hS
  obtain ⟨v, hv, hlim⟩ := exists_puncture_of_trans hM.isUniformization hS (hM.mem a) ht hq
  set endF := map (fun w : ℍ => Φ.symm (q • w)) atImInfty with hendF
  have hleave : Tendsto p endF (cocompact S) := by
    refine (hasBasis_cocompact.tendsto_right_iff).2 fun K hK => ?_
    rw [hendF, eventually_map]
    filter_upwards [hlim.eventually ((hK.image hS.2.1.continuous).isClosed.isOpen_compl.mem_nhds
      fun ⟨y, _, hy⟩ => hv ⟨y, hy⟩)] with w hw hwK
    exact hw ⟨_, hwK, rfl⟩
  have hconn : ∀ A ∈ endF, ∃ B ∈ endF, B ⊆ A ∧ IsPreconnected B := by
    intro A hA
    obtain ⟨Y, hY⟩ := (atImInfty_mem _).1 hA
    refine ⟨Φ.symm '' cuspHoroball q (max Y 0), ?_, ?_,
      (isPreconnected_cuspHoroball q (le_max_right _ _)).image _
        Φ.symm.continuous.continuousOn⟩
    · refine (atImInfty_mem _).2 ⟨max Y 0 + 1, fun w hw => ⟨q • w, ?_, rfl⟩⟩
      exact smul_mem_cuspHoroball.2 (lt_of_lt_of_le (lt_add_one _) hw)
    · rintro _ ⟨z, hz, rfl⟩
      have h := hY (q⁻¹ • z) ((le_max_left Y 0).trans (le_of_lt hz))
      simpa using h
  have : endF.NeBot := map_neBot
  obtain ⟨d, hd⟩ := T.exists_le_cusp endF inferInstance hleave hconn
  refine ⟨d, ?_⟩
  by_contra hne
  have h1 : map (fun e : E => a • e) endF ≤ endF := by
    rw [hendF, Filter.map_map]
    have : Tendsto (fun w : ℍ => trans t • w) atImInfty atImInfty :=
      atImInfty_basis.tendsto_right_iff.2 fun A _ => (atImInfty_mem _).2
        ⟨A, fun w hw => show A ≤ (trans t • w).im by rwa [trans_smul_im]⟩
    have e : (fun e : E => a • e) ∘ (fun w : ℍ => Φ.symm (q • w)) =
        (fun w : ℍ => Φ.symm (q • w)) ∘ fun w => trans t • w := funext fun w => by
      simp only [Function.comp_apply]
      rw [← hq, ← Φ.apply_symm_apply (q • w), ← hM.map_smul, Φ.symm_apply_apply,
        Φ.symm_apply_apply]
    rw [e, ← Filter.map_map]
    exact map_mono this
  have h2 : map (fun e : E => a • e) endF ≤ cusp (a • d) ⊓ cusp d :=
    le_inf ((map_mono hd).trans_eq (T.map_smul_cusp a d)) (h1.trans hd)
  rw [(T.disjoint_cusp _ _ hne).eq_bot] at h2
  exact (inferInstance : (map (fun e : E => a • e) endF).NeBot).ne (le_bot_iff.1 h2)

/-- **Hyperbolic deck transformations** are those that fix no cusp, at every choice of lambda
lengths. -/
theorem two_lt_abs_trace_iff [Fintype ι] {n : ℕ} {T₀ : Surface.IdealTriangulation S (Fin n) ι}
    {π : C × C × C → Fin n × Fin 3} (hdet : ∀ g y, (ρ g y).det = 1)
    (hsgn : ∀ g d, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∀ y, logVec T B y (g • d) = s • (ρ g y *ᵥ logVec T B y d))
    (hS : Surface.IsPuncturedSurface j g₀ k₀)
    (hπ : IsCornerMap G T.label T₀.side π) (hL : HasFaceLifts p cusp T.label T₀ π) {a : G}
    (y : ι → ℝ) : 2 < |ρ a y 0 0 + ρ a y 1 1| ↔ ∀ d : C, a • d ≠ d := by
  refine ⟨fun h d he => ?_, fun h => ?_⟩
  · obtain ⟨s, hs, h0⟩ := hsgn a d
    have h0 := h0 y
    rw [he] at h0
    have ht : ρ a y *ᵥ logVec T B y d = s • logVec T B y d := by
      conv_rhs => rw [h0, smul_smul]
      rcases hs with rfl | rfl <;> simp
    have htr := trace_eq_of_mulVec (hdet a y) (logVec_ne_zero y d) ht
    rcases hs with rfl | rfl <;> rcases abs_cases (ρ a y 0 0 + ρ a y 1 1) with ⟨e, -⟩ | ⟨e, -⟩ <;>
      nlinarith
  · obtain ⟨Φ, Δ, hM⟩ := exists_deckModel (j := j) hsgn hS hπ hL y (hdet := hdet)
    have hfree : ∀ z : ℍ, slHolonomy hdet y a • z ≠ z := fun z hz => by
      obtain ⟨d, -⟩ := T.exists_three
      refine h d ?_
      rw [hM.eq_of_smul_eq (g := a) (h := 1) (z := z) ?_, one_smul]
      rw [hz, ← Φ.apply_symm_apply z, ← hM.map_smul, one_smul]
    obtain ⟨q, ⟨t, ht, hq⟩ | ⟨t, ht, hq⟩⟩ := exists_translation_or_dilation hfree
    · obtain ⟨d, hd⟩ := exists_smul_eq_of_trans hM hS ht hq
      exact absurd hd (h d)
    · exact two_lt_abs_trace_of_dil ht hq

/-- **The deck transformations of a model** are its holonomy, up to sign. -/
theorem mem_deckGroup_iff (hM : IsDeckModel T B j hdet y Φ Δ) {γ : SL(2, ℝ)} :
    γ ∈ deckGroup (p ∘ Φ.symm) ↔ ∃ a : G, γ = slHolonomy hdet y a ∨ γ = -slHolonomy hdet y a := by
  have hp := hM.isUniformization
  have hmem : ∀ a : G, slHolonomy hdet y a ∈ deckGroup (p ∘ Φ.symm) := fun a z =>
    hp.apply_smul (hM.mem a) z
  refine ⟨fun h => ?_, ?_⟩
  · have cov : IsCoveringMap (p ∘ Φ.symm) := isCoveringMap_of_orbits Δ _ hp.2.1 hp.2.2.1 hp.2.2.2
    obtain ⟨δ, hδ, hδI⟩ := (hp.2.2.2 I (γ • I)).1 (h I).symm
    obtain ⟨a, ha⟩ := hM.exists_eq δ hδ
    refine ⟨a, eq_or_eq_neg_of_forall_smul fun w => ?_⟩
    rw [← ha]
    exact congrFun (cov.eq_of_comp_eq (continuous_const_smul γ) (continuous_const_smul δ)
      (funext fun z => (h z).trans (hp.apply_smul hδ z).symm) I hδI.symm) w
  · rintro ⟨a, rfl | rfl⟩
    · exact hmem a
    · intro z
      rw [neg_smul_eq]
      exact hmem a z

/-- **The deck transformation of a closed geodesic.**  It is hyperbolic with this axis, and it
gives the length of the curve at every choice of lambda lengths. -/
theorem exists_deck_of_geodesic [Fintype ι] {n : ℕ} {T₀ : Surface.IdealTriangulation S (Fin n) ι}
    {π : C × C × C → Fin n × Fin 3}
    (hM : IsDeckModel T B j hdet y Φ Δ)
    (hsgn : ∀ g d, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∀ y, logVec T B y (g • d) = s • (ρ g y *ᵥ logVec T B y d))
    (hS : Surface.IsPuncturedSurface j g₀ k₀)
    (hπ : IsCornerMap G T.label T₀.side π) (hL : HasFaceLifts p cusp T.label T₀ π)
    {c : C(Circle, S)} {q : SL(2, ℝ)} {L : ℝ} (hL0 : 0 < L)
    (hc : ∀ s : ℝ, c (Circle.exp (2 * Real.pi * s)) =
      (p ∘ Φ.symm) (q • (⟨Real.exp (L * s), Real.exp_pos _⟩ : {r : ℝ // 0 < r}) • I)) :
    ∃ a : G, (∀ w : ℍ, slHolonomy hdet y a • q • w = q • dil (L / 2) • w) ∧
      (∀ y, 2 < |ρ a y 0 0 + ρ a y 1 1|) ∧
      ∀ (y' : ι → ℝ) (x : DecoratedSpace j),
        (∀ e, Real.exp (DecoratedSpace.signedLength x (T₀.edgeSet e) / 2) = Real.exp (y' e)) →
        FiniteAreaSpace.lengthFunction c x.forget = axisLength ρ a y' := by
  have : T2Space S := hS.isOfType.t2Space
  have hp := hM.isUniformization
  have hq := T.isQuotientCoveringMap
  let m : C(ℝ, ℍ) := ⟨fun s => q • radialPoint ⟨Real.exp (L * s), Real.exp_pos _⟩ 0, by
    refine (continuous_const_smul q).comp (UpperHalfPlane.isEmbedding_coe.continuous_iff.2 ?_)
    have e : (UpperHalfPlane.coe ∘ fun s : ℝ => radialPoint ⟨Real.exp (L * s), Real.exp_pos _⟩ 0) =
        fun s : ℝ => ((Real.exp (L * s) : ℝ) : ℂ) * Complex.I := funext fun s =>
      Complex.ext (by simp [radialPoint, -Complex.ofReal_exp])
        (by simp [radialPoint, -Complex.ofReal_exp])
    rw [e]
    fun_prop⟩
  have hrad : ∀ R : {r : ℝ // 0 < r}, radialPoint R 0 = R • I := fun R =>
    UpperHalfPlane.ext (Complex.ext (by simp [radialPoint]) (by simp [radialPoint]))
  have hm : ∀ s : ℝ, (p ∘ Φ.symm) (m s) = c (Circle.exp (2 * Real.pi * s)) := fun s => by
    rw [hc, ← hrad]
    rfl
  let l : C(ℝ, E) := (Φ.symm : C(ℍ, E)).comp m
  have hl : ∀ s : ℝ, p (l s) = c (Circle.exp (2 * Real.pi * s)) := hm
  obtain ⟨a, ha⟩ : ∃ a : G, a • l 0 = l 1 :=
    hq.apply_eq_iff_mem_orbit.1 (show p (l 1) = p (l 0) by simp [hl])
  have ha' : slHolonomy hdet y a • m 0 = m 1 := by
    have e := hM.map_smul a (l 0)
    rw [ha] at e
    simpa [l] using e.symm
  set N := q⁻¹ * slHolonomy hdet y a * q with hN
  have hturn : ∀ s : ℝ, N • radialPoint ⟨Real.exp (L * s), Real.exp_pos _⟩ 0 =
      radialPoint ⟨Real.exp (L * (s + 1)), Real.exp_pos _⟩ 0 := fun s => by
    rw [hN, mul_smul, mul_smul, inv_smul_eq_iff]
    exact (hp.lift_add_one hm (hM.mem a) ha' s).symm
  have him : ∀ s : ℝ, (N • radialPoint ⟨Real.exp (L * s), Real.exp_pos _⟩ 0).im =
      Real.exp (L * (s + 1)) := fun s => by rw [hturn, radialPoint_im, Real.cosh_zero, div_one]
  have hdil : ∀ w : ℍ, N • w = dil (L / 2) • w := by
    obtain ⟨t, ht | ht⟩ := exists_dil_of_axis (g := N) (R := ⟨Real.exp (L * 0), Real.exp_pos _⟩)
      (R' := ⟨Real.exp (L * 1), Real.exp_pos _⟩)
      (fun e => hL0.ne (by simpa using Real.exp_injective (congrArg Subtype.val e)))
      (by rw [hturn, radialPoint_re]; simp) (by rw [hturn, radialPoint_re]; simp)
    · have h0 := him 0
      rw [ht, dil_smul_im, radialPoint_im, Real.cosh_zero, div_one, ← Real.exp_add] at h0
      have h1 := Real.exp_injective h0
      rwa [show L / 2 = t by linarith]
    · exfalso
      have h0 := him 0
      have h1 := him 1
      rw [ht, dil_smul_radialPoint, axisFlip_smul_radialPoint, radialPoint_im, neg_zero,
        Real.cosh_zero, div_one] at h0 h1
      simp only [← Real.exp_add, ← Real.exp_neg] at h0 h1
      have e0 := Real.exp_injective h0
      have e1 := Real.exp_injective h1
      linarith
  have hhyp : 2 < |ρ a y 0 0 + ρ a y 1 1| := two_lt_abs_trace_of_dil (γ := slHolonomy hdet y a)
    (g := q) (t := L / 2) (by linarith) fun w => by
      rw [← hdil, hN, mul_smul, mul_smul, smul_inv_smul]
  have hyp : ∀ y, 2 < |ρ a y 0 0 + ρ a y 1 1| := fun y' =>
    (two_lt_abs_trace_iff hdet hsgn hS hπ hL y').2
      ((two_lt_abs_trace_iff hdet hsgn hS hπ hL y).1 hhyp)
  refine ⟨a, fun w => by rw [← hdil, hN, mul_smul, mul_smul, smul_inv_smul], hyp,
    fun y' x hx => ?_⟩
  obtain ⟨Φ', x', hx', hxe⟩ := exists_isVectorModel_pennerVec (j := j) hS T hπ hL B
    (lam := fun i => Real.exp (y' i)) fun i => Real.exp_pos _
  obtain rfl : x = x' := eq_of_signedLength_eq hS T hπ hL fun e => by
    linarith [Real.exp_injective ((hx e).trans (hxe e).symm)]
  rw [hx'.lengthFunction_eq hl ha (mobVec_holonomy hdet hsgn a y'), axisLength,
    max_eq_right (by
      show 1 ≤ |ρ a y' 0 0 + ρ a y' 1 1| / 2
      linarith [hyp y'])]

end FurtherNotions.WeilPetersson
