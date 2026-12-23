/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Knot.CobordismCylinder
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Patching.Surface
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Surfaces that are cylinders over a link

Over an open set of space-time a surface is the cylinder over a link when it has its points and the
pair (velocity of the link, direction of the time) is positive.  The second condition need only be
checked at one time for every point.

## Main definitions

* `FurtherTheorems.TangleCobordism.ofCobordism X`: the surface of the link cobordism `X`.

## Main results

* `FurtherTheorems.TangleCobordism.agreeOn_cylinder`: the two conditions.
* `FurtherTheorems.TangleCobordism.agreeOn_cylinder_of_still`: one time is enough.
* `FurtherTheorems.TangleCobordism.exists_linkCobordism`: a compact surface that is a cylinder near
  both ends is that of a link cobordism.
-/

open Set
open scoped ContDiff Manifold Topology

namespace FurtherTheorems.TangleCobordism

open Knot (IsPositiveChart wedge Link LinkCobordism collarCoframe wedge_collarCoframe_pos)

/-- Three-space. -/
abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {n n₀ n₁ : ℕ} {L : Link 𝓘(ℝ, R3) R3 n} {L₀ : Link 𝓘(ℝ, R3) R3 n₀}
  {L₁ : Link 𝓘(ℝ, R3) R3 n₁} {A : Surface (R3 × ℝ)} {U : Set (R3 × ℝ)}

/-- The surface of a link cobordism, with its orientation. -/
abbrev ofCobordism (X : LinkCobordism L₀ L₁) : Surface (R3 × ℝ) := (X.carrier, X.coframe)

/-- The cylinder over a link, with its orientation. -/
noncomputable abbrev cylinderOver (L : Link 𝓘(ℝ, R3) R3 n) : Surface (R3 × ℝ) :=
  ofCobordism (LinkCobordism.cylinder L)

/-- The criterion for a surface to be the cylinder over a link. -/
theorem agreeOn_cylinder (hU : IsOpen U) (hm : ∀ p ∈ U, p ∈ A.1 ↔ p.1 ∈ L.carrier)
    (hpos : ∀ i s t, (L i s, t) ∈ U → 0 < wedge (A.2 (L i s, t)) (deriv (L i) s, 0) (0, 1)) :
    AgreeOn U A (cylinderOver L) := by
  classical
  refine .of_forall_exists_chart hU hm fun p hp hpA => ?_
  obtain ⟨i, s₀, hs₀⟩ := mem_iUnion.1 ((hm p hp).1 hpA)
  have hcyl : ∀ c : R3 × ℝ → ((R3 × ℝ) →L[ℝ] ℝ) × ((R3 × ℝ) →L[ℝ] ℝ),
      (∀ i s t, 0 < wedge (c (L i s, t)) (deriv (L i) s, 0) (0, 1)) →
      IsPositiveChart {p : R3 × ℝ | p.1 ∈ L.carrier} c
        (Ioo (s₀ - Real.pi) (s₀ + Real.pi) ×ˢ univ) (fun q : ℝ × ℝ => (L i q.1, q.2)) :=
    fun c hc => Knot.isPositiveChart_cylinderMap L c i isOpen_univ s₀ le_rfl fun τ _ s => hc i s τ
  have h1 := hcyl (cylinderOver L).2 fun i s t => by
    show 0 < wedge (collarCoframe (L.velocityAt (L i s))) _ _
    rw [L.velocityAt_apply]
    exact wedge_collarCoframe_pos (L.deriv_ne_zero i s)
  have h2 := hcyl (fun p => if p ∈ U then A.2 p else (cylinderOver L).2 p) fun i s t => by
    show 0 < wedge (if (L i s, t) ∈ U then A.2 (L i s, t) else (cylinderOver L).2 (L i s, t)) _ _
    split_ifs with h
    · exact hpos i s t h
    · show 0 < wedge (collarCoframe (L.velocityAt (L i s))) _ _
      rw [L.velocityAt_apply]
      exact wedge_collarCoframe_pos (L.deriv_ne_zero i s)
  refine ⟨_, _, ?_, isPositiveChart_inter_preimage (A := cylinderOver L) h1 hU, (s₀, p.2),
    ⟨⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, mem_univ _⟩, ?_⟩, Prod.ext hs₀ rfl⟩
  · refine (isPositiveChart_inter_preimage (A := (_, _)) h2 hU).of_inter_eq hU
      (Set.ext fun q => and_congr_left fun hq => (hm q hq).symm) (fun q hq => hq.2)
      fun q hq => (if_pos hq.2).symm
  · show (L i s₀, p.2) ∈ U
    rwa [hs₀]

/-- The orientation of a surface that is a cylinder. -/
theorem AgreeOn.wedge_pos (h : AgreeOn U A (cylinderOver L)) (hU : IsOpen U) (i : Fin n) (s t : ℝ)
    (hp : (L i s, t) ∈ U) : 0 < wedge (A.2 (L i s, t)) (deriv (L i) s, 0) (0, 1) := by
  have h1 : IsPositiveChart (cylinderOver L).1 (cylinderOver L).2
      (Ioo (s - Real.pi) (s + Real.pi) ×ˢ univ) (fun q : ℝ × ℝ => (L i q.1, q.2)) :=
    Knot.isPositiveChart_cylinderMap L _ i isOpen_univ s le_rfl fun τ _ s => by
      show 0 < wedge (collarCoframe (L.velocityAt (L i s))) _ _
      rw [L.velocityAt_apply]
      exact wedge_collarCoframe_pos (L.deriv_ne_zero i s)
  have h2 := ((h.chart_iff _ _ fun _ hq => hq.2).2 (isPositiveChart_inter_preimage h1 hU)).wedge_pos
    (q := (s, t)) ⟨⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, mem_univ _⟩, hp⟩
  rwa [L.fderiv_cylinderMap_fst, L.fderiv_cylinderMap_snd] at h2

/-- Where a surface does not depend on the time, its orientation does not either: if the pair
(velocity of a curve, direction of the time) is positive at one time, so it is at every time. -/
theorem wedge_pos_of_still {γ : ℝ → R3} {s t₀ : ℝ} (hγ : deriv γ s ≠ 0)
    (hA : ∀ᶠ s' in 𝓝 s, ∀ t, (γ s', t) ∈ A.1)
    (hch : ∀ t, ∃ V φ, IsPositiveChart A.1 A.2 V φ ∧ (γ s, t) ∈ φ '' V)
    (h : 0 < wedge (A.2 (γ s, t₀)) (deriv γ s, 0) (0, 1)) (t : ℝ) :
    0 < wedge (A.2 (γ s, t)) (deriv γ s, 0) (0, 1) := by
  have hloc : IsLocallyConstant fun t =>
      decide (0 < wedge (A.2 (γ s, t)) (deriv γ s, 0) (0, 1)) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun t₁ => ?_
    obtain ⟨W, ξ, hξ, r, hr, hrt⟩ := hch t₁
    -- the orientation is given by the sign of a continuous function on the parametrization
    let B : ℝ × ℝ → ℝ := fun w =>
      wedge (collarCoframe (deriv γ s)) (fderiv ℝ ξ w (1, 0)) (fderiv ℝ ξ w (0, 1))
    have key : ∀ w ∈ W, ∀ t, ξ w = (γ s, t) →
        B w ≠ 0 ∧ (0 < wedge (A.2 (γ s, t)) (deriv γ s, 0) (0, 1) ↔ 0 < B w) := by
      intro w hw t hwt
      have hd : HasFDerivAt (fun q : ℝ × ℝ => (γ q.1, q.2))
          ((((1 : ℝ →L[ℝ] ℝ).smulRight (deriv γ s)).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
            (ContinuousLinearMap.snd ℝ ℝ ℝ)) (s, t) :=
        ((differentiableAt_of_deriv_ne_zero hγ).hasDerivAt.hasFDerivAt.comp (s, t)
          hasFDerivAt_fst).prodMk hasFDerivAt_snd
      obtain ⟨m, hm⟩ := hξ.exists_wedge_eq_mul hd.differentiableAt
        ((continuous_fst.tendsto (s, t)).eventually hA |>.mono fun q hq => hq q.2) hw hwt.symm
      have e : ∀ ab, wedge ab (deriv γ s, 0) (0, 1) =
          m * wedge ab (fderiv ℝ ξ w (1, 0)) (fderiv ℝ ξ w (0, 1)) := fun ab => by
        rw [← hm ab, hd.fderiv]
        simp
      have h1 : 0 < m * B w := (e _) ▸ wedge_collarCoframe_pos hγ
      have hp := hξ.wedge_pos hw
      rw [hwt] at hp
      rw [e, mul_pos_iff_of_pos_right hp]
      exact ⟨right_ne_zero_of_mul h1.ne', pos_iff_pos_of_mul_pos h1⟩
    have hB : ContinuousAt B r := by
      have hdξ : ∀ v, ContinuousAt (fun x => fderiv ℝ ξ x v) r := fun v =>
        ((hξ.contDiffOn.continuousOn_fderiv_of_isOpen hξ.isOpen (by simp)).continuousAt
          (hξ.isOpen.mem_nhds hr)).clm_apply continuousAt_const
      have hc : ∀ (a : (R3 × ℝ) →L[ℝ] ℝ) v, ContinuousAt (fun x => a (fderiv ℝ ξ x v)) r :=
        fun a v => a.continuous.continuousAt.comp (hdξ v)
      exact ((hc _ _).mul (hc _ _)).sub ((hc _ _).mul (hc _ _))
    obtain ⟨hBr, hr1⟩ := key r hr t₁ hrt
    obtain ⟨N, hN, hNo, hrN⟩ := mem_nhds_iff.1 (Filter.inter_mem (hξ.isOpen.mem_nhds hr)
      ((hB.mul_const (B r)).eventually_const_lt (mul_self_pos.2 hBr)))
    obtain ⟨U, hU, hNU⟩ := hξ.exists_isOpen_image (fun w hw => (hN hw).1) hNo
    have hrU : (γ s, t₁) ∈ U := (hNU.subset ⟨r, hrN, hrt⟩).2
    have hγ : Continuous fun t : ℝ => (γ s, t) := by fun_prop
    filter_upwards [(hγ.tendsto t₁).eventually (hU.mem_nhds hrU)] with t ht
    obtain ⟨w, hw, hwt⟩ := hNU.superset ⟨hA.self_of_nhds t, ht⟩
    refine decide_eq_decide.2 ((key w (hN hw).1 t hwt).2.trans (Iff.trans ?_ hr1.symm))
    exact pos_iff_pos_of_mul_pos (hN hw).2
  exact (decide_eq_decide.1 (hloc.apply_eq_of_preconnectedSpace t t₀)).2 h

/-- Over an open region of space, a surface that has at all times the points of a link is the
cylinder over the link if it has the right orientation at one time. -/
theorem agreeOn_cylinder_of_still {N : Set R3} (hN : IsOpen N)
    (hch : ∀ p ∈ A.1, p.1 ∈ N → ∃ V φ, IsPositiveChart A.1 A.2 V φ ∧ p ∈ φ '' V)
    (hm : ∀ p : R3 × ℝ, p.1 ∈ N → (p ∈ A.1 ↔ p.1 ∈ L.carrier)) {t₀ : ℝ}
    (h : ∀ i s, L i s ∈ N → 0 < wedge (A.2 (L i s, t₀)) (deriv (L i) s, 0) (0, 1)) :
    AgreeOn (Prod.fst ⁻¹' N) A (cylinderOver L) := by
  refine agreeOn_cylinder (hN.preimage continuous_fst) hm fun i s t hp => ?_
  have hL : ∀ s', L i s' ∈ L.carrier := fun s' => mem_iUnion.2 ⟨i, s', rfl⟩
  refine wedge_pos_of_still (L.deriv_ne_zero i s) ?_
    (fun t => hch _ ((hm (L i s, t) hp).2 (hL s)) hp) (h i s hp) t
  filter_upwards [(L.contDiff i).continuous.continuousAt.preimage_mem_nhds (hN.mem_nhds hp)]
    with s' hs' t
  exact (hm (L i s', t) hs').2 (hL s')

/-- A surface that is compact between the times `0` and `1`, and the cylinder over a link near and
before the time `0` and near and after the time `1`, is that of a link cobordism. -/
theorem exists_linkCobordism
    (hch : ∀ p ∈ A.1, ∃ V φ, IsPositiveChart A.1 A.2 V φ ∧ p ∈ φ '' V)
    (hc : IsCompact (A.1 ∩ {p | 0 ≤ p.2 ∧ p.2 ≤ 1})) {ε : ℝ} (hε : 0 < ε)
    (h₀ : AgreeOn (Prod.snd ⁻¹' Iio ε) A (cylinderOver L₀))
    (h₁ : AgreeOn (Prod.snd ⁻¹' Ioi (1 - ε)) A (cylinderOver L₁)) :
    ∃ X : LinkCobordism L₀ L₁, AgreeOn univ (ofCobordism X) A := by
  have hδ : 0 < min ε (1 / 2) := lt_min hε (by norm_num)
  have hδε := min_le_left ε (1 / 2)
  have hδ2 := min_le_right ε (1 / 2)
  obtain ⟨B, -, hB, hB1, -⟩ := exists_glue (isOpen_Iio.preimage continuous_snd) isOpen_univ
    (h₀.symm.mono inter_subset_left)
  have h₁' : AgreeOn (Prod.snd ⁻¹' Ioi (1 - min ε (1 / 2))) A (cylinderOver L₁) :=
    h₁.mono (preimage_mono (Ioi_subset_Ioi (by linarith)))
  obtain ⟨C, -, hC, hC1, hC2⟩ := exists_glue (isOpen_Ioi.preimage continuous_snd) isOpen_univ
    ((h₁'.symm.trans (hB.symm.mono (subset_univ _))).mono inter_subset_left)
  have hCA := hC.trans hB
  have hm : C.1 = A.1 := Set.ext fun p => hCA.mem_iff p (mem_univ p)
  refine ⟨{ carrier := C.1
            coframe := C.2
            exists_chart' := fun p hp => ?_
            isCompact' := hm ▸ hc
            bottom' := ⟨min ε (1 / 2), hδ, fun t ht => ⟨fun x => ?_, fun i s => ?_⟩⟩
            top' := ⟨min ε (1 / 2), hδ, fun t ht => ⟨fun x => ?_, fun i s => ?_⟩⟩ }, hCA⟩
  · obtain ⟨V, φ, hφ, hp⟩ := hch p (hm ▸ hp)
    exact ⟨V, φ, (hCA.chart_iff V φ (mapsTo_univ _ _)).2 hφ, hp⟩
  · rw [hm]
    exact h₀.mem_iff (x, t) (ht.trans_le hδε)
  · rw [hC2 _ (not_lt.2 (show t ≤ 1 - min ε (1 / 2) by linarith)), hB1 _ (ht.trans_le hδε)]
    exact congrArg collarCoframe (L₀.velocityAt_apply i s)
  · rw [hm]
    exact h₁.mem_iff (x, t) (lt_of_le_of_lt (by linarith) ht)
  · rw [hC1 _ ht]
    exact congrArg collarCoframe (L₁.velocityAt_apply i s)

/-- A collar over a link is a cylinder. -/
theorem agreeOn_of_isCollarOn {I : Set ℝ} (hI : IsOpen I) (h : Knot.IsCollarOn A.1 A.2 I L) :
    AgreeOn (Prod.snd ⁻¹' I) A (cylinderOver L) :=
  agreeOn_cylinder (hI.preimage continuous_snd) (fun p hp => (h p.2 hp).1 p.1) fun i s t ht => by
    rw [(h t ht).2 i s]
    exact wedge_collarCoframe_pos (L.deriv_ne_zero i s)

/-- A link cobordism is the cylinder over its first link near and before the time `0`. -/
theorem exists_agreeOn_bottom (X : LinkCobordism L₀ L₁) :
    ∃ ε > 0, AgreeOn (Prod.snd ⁻¹' Iio ε) (ofCobordism X) (cylinderOver L₀) :=
  X.exists_isCollarOn_bottom.imp fun _ h => ⟨h.1, agreeOn_of_isCollarOn isOpen_Iio h.2⟩

/-- A link cobordism is the cylinder over its second link near and after the time `1`. -/
theorem exists_agreeOn_top (X : LinkCobordism L₀ L₁) :
    ∃ ε > 0, AgreeOn (Prod.snd ⁻¹' Ioi (1 - ε)) (ofCobordism X) (cylinderOver L₁) :=
  X.exists_isCollarOn_top.imp fun _ h => ⟨h.1, agreeOn_of_isCollarOn isOpen_Ioi h.2⟩

end FurtherTheorems.TangleCobordism
