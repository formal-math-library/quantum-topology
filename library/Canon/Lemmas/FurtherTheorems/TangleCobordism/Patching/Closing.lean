/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.TangleCobordism.ClosedSteps.Box
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Patching.Part
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Patching.Region

/-!
# Closed tangle cobordisms

A tangle cobordism from `T₀` to `T₁` is closed, outside the box, by the product of the mirror image
of `T₀` with the times.

## Main definitions

* `FurtherTheorems.TangleCobordism.IsClosing`: a surface is the closed surface of a tangle cobordism.

## Main results

* `FurtherTheorems.TangleCobordism.exists_isClosing`: there is one.
-/

open Set Filter
open scoped ContDiff Topology Manifold

namespace FurtherTheorems.TangleCobordism

open Knot (wedge)
open TangleB (toDiagramSpace toDiagramSpaceL)
open FurtherTheorems.TangleMovie (IsLevel)

variable {k l k₀ l₀ k₁ l₁ : ℕ} {T₀ : TangleB k₀ l₀} {T₁ : TangleB k₁ l₁} {T : TangleB k l}
  {a b : Fin k ≃ Fin k₀} {A : Surface ((ℝ × ℝ × ℝ) × ℝ)}

/-- In the surroundings of the box, a surface that shows a tangle is the cylinder over the closed
tangle. -/
theorem agreeOn_push_of_isLevel {I : Set ℝ} (hI : IsOpen I) (h₀ : HasRays T₀) (hT : HasRays T)
    (he : EndsAgree T₀ T a b) (h : ∀ t ∈ I, IsLevel T₀.width T₀.height A.1 A.2 T t) :
    AgreeOn (insideRegion T₀ ∩ Prod.snd ⁻¹' I) (push timeEquiv A)
      (cylinderOver (closeLink h₀ hT he)) := by
  refine agreeOn_cylinder ((isOpen_insideRegion T₀).inter (hI.preimage continuous_snd))
    (fun q hq => ?_) fun i s t hq => ?_
  · have h1 := mem_carrier_closeLink_iff h₀ hT he hq.1
    rw [toDiagramSpace_diagramEquiv_symm] at h1
    rw [h1, mem_push_iff]
    exact ((h q.2 hq.2).2.2.2.1 _).trans mem_iUnion
  · obtain ⟨x, s', e, r, hr, h1⟩ := exists_curve_of_closeLink h₀ hT he hq.1
      (toDiagramSpace_diagramEquiv_symm (closeLink h₀ hT he i s)).symm
    have h2 := (h t hq.2).2.2.2.2 x s'
    rw [e, ← wedge_push_timeEquiv, toDiagramSpace_diagramEquiv_symm] at h2
    rw [h1, wedge_smul_prodMk]
    exact mul_pos hr h2

/-- The surface `C` is the surface `A`, closed outside the box by the product of the mirror image of
`T₀` with the times. -/
structure IsClosing (h₀ : HasRays T₀) (A : Surface ((ℝ × ℝ × ℝ) × ℝ)) (C : Surface (R3 × ℝ)) :
    Prop where
  inside : AgreeOn (insideRegion T₀) C (push timeEquiv A)
  outside : AgreeOn (outsideRegion T₀) C (cylinderOver (closeLink h₀ h₀ (.refl T₀)))

/-- Every tangle cobordism has a closed surface. -/
theorem exists_isClosing (h₀ : HasRays T₀) (S : TangleMovie.TangleCobordism T₀ T₁) :
    ∃ C, IsClosing h₀ (S.carrier, S.coframe) C := by
  obtain ⟨K, hK, hKc, hS⟩ := S.side'
  obtain ⟨δ, hδ, hb⟩ := S.bottom'
  have hc : Continuous diagramEquiv.symm := diagramEquiv.symm.continuous
  have hN : IsOpen {x : R3 | diagramEquiv.symm x ∈ surroundings T₀} :=
    (isOpen_surroundings T₀).preimage hc
  have hN' : IsOpen {x : R3 | diagramEquiv.symm x ∉ K} := hKc.isClosed.isOpen_compl.preimage hc
  have key : AgreeOn (Prod.fst ⁻¹' ({x : R3 | diagramEquiv.symm x ∈ surroundings T₀} ∩
      {x : R3 | diagramEquiv.symm x ∉ K})) (push timeEquiv (S.carrier, S.coframe))
      (cylinderOver (closeLink h₀ h₀ (.refl T₀))) := by
    refine agreeOn_cylinder_of_still (t₀ := 0) (hN.inter hN') (fun p hp _ =>
      exists_chart_push timeEquiv S.exists_chart' hp) (fun p hp => ?_) fun i s hp => ?_
    · have h1 := mem_carrier_closeLink_iff h₀ h₀ (.refl T₀) hp.1
      rw [toDiagramSpace_diagramEquiv_symm] at h1
      rw [h1, mem_push_iff]
      exact (hS _ hp.2 p.2).trans mem_iUnion
    · have h1 := agreeOn_push_of_isLevel (A := (S.carrier, S.coframe)) isOpen_Iio h₀ h₀ (.refl T₀)
        hb
      exact h1.wedge_pos ((isOpen_insideRegion T₀).inter (isOpen_Iio.preimage continuous_snd)) i s 0
        ⟨hp.1, hδ⟩
  obtain ⟨C, h1, h2, -⟩ := exists_glue (isOpen_insideRegion T₀) (hN'.preimage continuous_fst) key
  exact ⟨C, h1, h2.mono fun q hq hqK => hq (subset_closure (hK hqK))⟩

namespace IsClosing

variable {h₀ : HasRays T₀} {C : Surface (R3 × ℝ)} (hC : IsClosing h₀ A C)

include hC

/-- While a surface shows a tangle, the closed surface is the cylinder over the closed tangle. -/
theorem agreeOn_cylinder {I : Set ℝ} (hI : IsOpen I) (hT : HasRays T) (he : EndsAgree T₀ T a b)
    (h : ∀ t ∈ I, IsLevel T₀.width T₀.height A.1 A.2 T t) :
    AgreeOn (Prod.snd ⁻¹' I) C (cylinderOver (closeLink h₀ hT he)) := by
  rcases I.eq_empty_or_nonempty with rfl | ⟨t, ht⟩
  · exact .of_forall_exists (by simp) fun _ h => h.elim
  refine .of_regions h₀ (hI.preimage continuous_snd) ((hC.inside.mono inter_subset_left).trans
    (agreeOn_push_of_isLevel hI h₀ hT he h)) ((hC.outside.trans ?_).mono inter_subset_left)
  exact agreeOn_closeLink h₀ h₀ (.refl T₀) hT he rfl (h t ht).1

/-- A closed surface is a smooth oriented surface. -/
theorem exists_chart (hA : ∀ p ∈ A.1, ∃ V φ, Knot.IsPositiveChart A.1 A.2 V φ ∧ p ∈ φ '' V)
    {p : R3 × ℝ} (hp : p ∈ C.1) : ∃ V φ, Knot.IsPositiveChart C.1 C.2 V φ ∧ p ∈ φ '' V := by
  rcases mem_insideRegion_or h₀ p with h | h
  · exact hC.inside.exists_chart (isOpen_insideRegion T₀) h
      (exists_chart_push timeEquiv hA ((hC.inside.mem_iff p h).1 hp))
  · exact hC.outside.exists_chart (isOpen_outsideRegion T₀) h
      ((Knot.LinkCobordism.cylinder _).exists_chart' p ((hC.outside.mem_iff p h).1 hp))

/-- A closed surface is compact between two times. -/
theorem isCompact (hA : IsClosed A.1) (r t : ℝ) : IsCompact (C.1 ∩ Prod.snd ⁻¹' Icc r t) := by
  set L := closeLink h₀ h₀ (.refl T₀)
  have h1 : IsClosed C.1 := by
    refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun q hq => ?_)
    rcases mem_insideRegion_or h₀ q with h | h
    · filter_upwards [(isOpen_insideRegion T₀).mem_nhds h,
        (timeEquiv.toHomeomorph.isClosedMap _ hA).isOpen_compl.mem_nhds
          fun h1 => hq ((hC.inside.mem_iff q h).2 h1)] with p hp hpA hpC
      exact hpA ((hC.inside.mem_iff p hp).1 hpC)
    · filter_upwards [(isOpen_outsideRegion T₀).mem_nhds h,
        (L.isCompact_carrier.isClosed.preimage continuous_fst).isOpen_compl.mem_nhds
          fun h1 => hq ((hC.outside.mem_iff q h).2 h1)] with p hp hpA hpC
      exact hpA ((hC.outside.mem_iff p hp).1 hpC)
  have h2 : TangleB.openBox T₀.width T₀.height ⊆ Icc (0, -1, 0) (T₀.width, 1, T₀.height) :=
    fun p ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨⟨h1.le, h3.le, h5.le⟩, h2.le, h4.le, h6.le⟩
  have h3 : IsCompact (closure (TangleB.openBox T₀.width T₀.height)) :=
    isCompact_Icc.closure_of_subset h2
  refine (((h3.image diagramEquiv.continuous).union L.isCompact_carrier).prod
    (isCompact_Icc (a := r) (b := t))).of_isClosed_subset
    (h1.inter (isClosed_Icc.preimage continuous_snd)) fun q hq => ⟨?_, hq.2⟩
  by_cases h : q ∈ outsideRegion T₀
  · exact Or.inr ((hC.outside.mem_iff q h).1 hq.1)
  · exact Or.inl ⟨_, not_not.1 h, diagramEquiv.apply_symm_apply q.1⟩

end IsClosing

/-- An isotopy of tangle cobordisms takes the first oriented surface to the second one. -/
theorem agreeOn_push_of_isotopy {S S' : TangleMovie.TangleCobordism T₀ T₁}
    {ψ : ((ℝ × ℝ × ℝ) × ℝ) ≃ₘ⟮𝓘(ℝ, (ℝ × ℝ × ℝ) × ℝ), 𝓘(ℝ, (ℝ × ℝ × ℝ) × ℝ)⟯ ((ℝ × ℝ × ℝ) × ℝ)}
    (h : ψ '' S.carrier = S'.carrier) (h' : ∀ V φ, Knot.IsPositiveChart S.carrier S.coframe V φ →
      Knot.IsPositiveChart S'.carrier S'.coframe V (ψ ∘ φ)) :
    AgreeOn univ (push ψ (S.carrier, S.coframe)) (S'.carrier, S'.coframe) := by
  refine .of_forall_exists_chart isOpen_univ (fun p _ => by rw [← h]; rfl) fun p _ hp => ?_
  obtain ⟨V, φ, hφ, q, hq, e⟩ := S.exists_chart' _ ((mem_push_iff ψ).1 hp)
  exact ⟨V, _, isPositiveChart_push ψ hφ, h' V φ hφ, q, hq, by
    rw [Function.comp, e, ψ.apply_symm_apply]⟩

/-- The closed surfaces of isotopic tangle cobordisms are isotopic link cobordisms. -/
theorem isotopicB_of_isClosing {S S' : TangleMovie.TangleCobordism T₀ T₁} (h : S.IsotopicB S')
    {h₀ : HasRays T₀} {C C' : Surface (R3 × ℝ)} (hC : IsClosing h₀ (S.carrier, S.coframe) C)
    (hC' : IsClosing h₀ (S'.carrier, S'.coframe) C') {n₀ n₁ : ℕ} {L₀ : Knot.Link 𝓘(ℝ, R3) R3 n₀}
    {L₁ : Knot.Link 𝓘(ℝ, R3) R3 n₁} {X X' : Knot.LinkCobordism L₀ L₁}
    (hX : AgreeOn univ (ofCobordism X) C) (hX' : AgreeOn univ (ofCobordism X') C') :
    X.IsotopicB X' := by
  obtain ⟨ψ, hψ, hψ0, hfix, him, hch⟩ := h
  let Ψ (u : ℝ) : (R3 × ℝ) ≃ₘ⟮𝓘(ℝ, R3 × ℝ), 𝓘(ℝ, R3 × ℝ)⟯ (R3 × ℝ) :=
    (timeEquiv.symm.trans (ψ u)).trans timeEquiv
  have hΨ : ∀ u p, Ψ u (timeEquiv p) = timeEquiv (ψ u p) := fun u p =>
    congrArg (fun p => timeEquiv (ψ u p)) (timeEquiv.symm_apply_apply p)
  have hΨ' : ∀ u q, timeEquiv.symm q ∉ TangleB.openBox T₀.width T₀.height ×ˢ Ioo 0 1 → Ψ u q = q :=
    fun u q hq => (congrArg timeEquiv (hfix u _ hq)).trans (timeEquiv.apply_symm_apply q)
  have key : AgreeOn univ (push (Ψ 1) C) C' := by
    have h1 : AgreeOn univ (push timeEquiv (S'.carrier, S'.coframe))
        (push ((ψ 1).trans timeEquiv) (S.carrier, S.coframe)) :=
      (agreeOn_push_of_isotopy him hch).push_of_eqOn fun _ _ => rfl
    have h2 : AgreeOn ((Ψ 1).symm ⁻¹' insideRegion T₀) (push (Ψ 1) C)
        (push ((ψ 1).trans timeEquiv) (S.carrier, S.coframe)) :=
      hC.inside.symm.push_of_eqOn fun p _ => hΨ 1 p
    have hout : ∀ q ∈ outsideRegion T₀, Ψ 1 q = q := fun q hq =>
      hΨ' 1 q fun h => hq (subset_closure h.1)
    have h3 : AgreeOn ((Ψ 1).symm ⁻¹' outsideRegion T₀) (push (Ψ 1) C) C := by
      have h4 : AgreeOn (outsideRegion T₀)
          (push (Diffeomorph.refl 𝓘(ℝ, R3 × ℝ) (R3 × ℝ) ∞) C) C := by
        rw [push_refl]
        exact .refl _ _
      have h5 := h4.push_of_eqOn (Φ := Ψ 1) (Φ' := Diffeomorph.refl 𝓘(ℝ, R3 × ℝ) (R3 × ℝ) ∞) hout
      rwa [push_refl] at h5
    refine .of_forall_exists isOpen_univ fun q _ => ?_
    by_cases hq : q ∈ outsideRegion T₀
    · have e : (Ψ 1).symm q = q :=
        (Ψ 1).injective (((Ψ 1).apply_symm_apply q).trans (hout q hq).symm)
      exact ⟨_, ((isOpen_outsideRegion T₀).preimage (Ψ 1).symm.continuous).inter
        (isOpen_outsideRegion T₀), ⟨by rwa [mem_preimage, e], hq⟩, (h3.mono inter_subset_left).trans
          ((hC.outside.trans hC'.outside.symm).mono inter_subset_right)⟩
    · have hq' : (Ψ 1).symm q ∉ outsideRegion T₀ := fun h => hq (by
        have e := hout _ h
        rw [(Ψ 1).apply_symm_apply] at e
        rwa [e])
      exact ⟨_, ((isOpen_insideRegion T₀).preimage (Ψ 1).symm.continuous).inter
        (isOpen_insideRegion T₀), ⟨(mem_insideRegion_or h₀ _).resolve_right hq',
          (mem_insideRegion_or h₀ _).resolve_right hq⟩, (h2.mono inter_subset_left).trans
          ((h1.symm.mono (subset_univ _)).trans (hC'.inside.symm.mono inter_subset_right))⟩
  have hXX : AgreeOn univ (push (Ψ 1) (ofCobordism X)) (ofCobordism X') :=
    hX.push.trans (key.trans hX'.symm)
  refine ⟨Ψ, timeEquiv.contMDiff.contDiff.comp (hψ.comp (contDiff_fst.prodMk
    (timeEquiv.symm.contMDiff.contDiff.comp contDiff_snd))), fun q => ?_, fun u q hq => hΨ' u q ?_,
      Set.ext fun q => hXX.mem_iff q (mem_univ q), fun V φ hφ =>
        (hXX.chart_iff V _ (mapsTo_univ _ _)).1 (isPositiveChart_push (Ψ 1) hφ)⟩
  · exact (congrArg timeEquiv (hψ0 _)).trans (timeEquiv.apply_symm_apply q)
  · rintro ⟨-, h1, h2⟩
    exact hq.elim (not_le.2 h1) (not_le.2 h2)

end FurtherTheorems.TangleCobordism
