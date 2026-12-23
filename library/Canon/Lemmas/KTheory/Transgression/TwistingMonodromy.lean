/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.ConjugationTwisting
import Canon.Lemmas.KTheory.FHT.Splitting
import Canon.Lemmas.KTheory.Transgression.CircleRestriction
import Canon.Lemmas.KTheory.Transgression.LiftingClass
import Canon.Lemmas.KTheory.Transgression.LoopWinding

/-!
# The monodromy of a twisting whose class is a transgression

A circle in a group that acts on itself by conjugation fixes its own points.  When the class of a
twisting is the transgression of a level, which is `m c²` on the circle, the monodromy of the
twisting along the circle is `2 m`.

## Main results

* `Supplements.exists_winding`: the monodromy along a loop is a character of the circle.
* `Supplements.monodromy_of_hasTwistingClass`: its weight.
-/

open AlgebraicTopology CategoryTheory KTheory TopGSpace TopGSpace.CircleUniversalSphere

noncomputable section

namespace Supplements

variable {G K P : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K]
  [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G (Conjugation G) K P}
  {EG : TopGSpace G}

/-- **The difference of the ends of a splitting** along a loop is a character with an integral
weight. -/
theorem exists_winding (σ : Circle →* G) {γ : ℝ → Conjugation G}
    (S : CompactOperatorBundle.LoopSplitting τ (circleTorus σ) γ) {w : unitary (K →L[ℂ] K)}
    (hw : S.frame 1 = τ.act (S.frame 0) w) :
    ∃ N : ℤ, ∀ y : Unit → ℝ, (w : K →L[ℂ] K) * S.rep 1 y =
      (Circle.exp (2 * Real.pi * (N * y ())) : ℂ) • ((S.rep 0 y : K →L[ℂ] K) * w) := by
  have h₀ : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h₁ : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hc : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ v : K, Continuous fun y => (S.rep s y : K →L[ℂ] K) v :=
    fun s hs v => continuousOn_univ.1 ((S.continuous_rep v).comp
      (continuousOn_const.prodMk continuousOn_id) fun y _ => ⟨hs, Set.mem_univ y⟩)
  let T : ∀ s ∈ Set.Icc (0 : ℝ) 1, τ.TorusSplitting (circleTorus σ) := fun s hs =>
    { frame := S.frame s
      rep := S.rep s
      continuous_rep := hc s hs
      rep_add := S.rep_add s hs
      rep_int := S.rep_int s hs
      smul_frame := S.smul_frame s hs }
  obtain ⟨μ, hμ⟩ := CompactOperatorBundle.TorusSplitting.exists_shift_eq (S := T 0 h₀)
    (T := (T 1 h₁).move w⁻¹) (by
      change τ.act (S.frame 1) w⁻¹ = S.frame 0
      rw [hw, τ.act_mul, mul_inv_cancel, τ.act_one])
  refine ⟨-μ (), fun y => ?_⟩
  have h₂ : w * S.rep 1 y * w⁻¹ = weightUnitary μ y * S.rep 0 y := by
    have h := congrArg (fun R : τ.TorusSplitting (circleTorus σ) => R.rep y) hμ
    simpa using h
  have h₃ : w * S.rep 1 y = weightUnitary μ y * (S.rep 0 y * w) := by
    rw [← mul_assoc, ← h₂, inv_mul_cancel_right]
  have h₄ := congrArg (fun u : unitary (K →L[ℂ] K) => (u : K →L[ℂ] K)) h₃
  refine h₄.trans ?_
  simp [coe_weightUnitary, weightExp, LieStrata.weightForm, mul_comm]

/-- **The monodromy of a twisting whose class is the transgression of a level** that is `m c²` on a
circle subgroup: along that circle it is `2 m`. -/
theorem monodromy_of_hasTwistingClass [LocallyCompactSpace G] (hEG : IsUniversalFree G EG)
    {lam : singularCohomologyB ℤ (Action.orbitSpace.obj EG.obj) ℤ 4}
    (h : HasTwistingClass τ EG (transgression EG hEG 3 lam)) {σ : Circle →* G} (hσ : Continuous σ)
    {m : ℤ} (hm : IsCircleLevel σ EG lam m)
    (S : CompactOperatorBundle.LoopSplitting τ (circleTorus σ)
      (fun s => Conjugation.mk (σ (Circle.exp (2 * Real.pi * s))))) {w : unitary (K →L[ℂ] K)}
    (hw : S.frame 1 = τ.act (S.frame 0) w) (y : Unit → ℝ) :
    (w : K →L[ℂ] K) * S.rep 1 y =
      (Circle.exp (2 * Real.pi * (2 * m * y ())) : ℂ) • ((S.rep 0 y : K →L[ℂ] K) * w) := by
  obtain ⟨ω, β, α, hω, hβ, hα⟩ := h.isLiftingClass.exists_isLiftingCochain
    (isFrameAction_borelAct τ EG)
  -- a map of the universal spaces over the homomorphism
  have : ContractibleSpace (restrictAlong σ hσ EG).obj.V := hEG.2
  obtain ⟨f⟩ := (isUniversalFree.1).nonempty_hom (restrictAlong σ hσ EG)
  let f' : C(space.obj.V, EG.obj.V) := f.hom.hom.hom
  have hf : ∀ z x, f' ((space.obj.ρ z).hom x) = (EG.obj.ρ (σ z)).hom (f' x) := fun z x =>
    Action.hom_apply_smul f z x
  let g : C(Action.orbitSpace.obj space.obj, Action.orbitSpace.obj EG.obj) :=
    ⟨Quot.map f' fun x y ⟨z, hz⟩ => ⟨σ z, by rw [← hz]; exact (hf z x).symm⟩,
      isQuotientMap_quot_mk.continuous_iff.2 (continuous_quot_mk.comp f'.continuous)⟩
  let C := conjugationMap σ hσ f' hf
  -- the slant of the class along the circle
  let D := productMap.comp (circleSweep (Action.orbitSpace.obj space.obj))
  have hD : homotopySlice D 1 = homotopySlice D 0 :=
    congrArg productMap.comp (homotopySlice_circleSweep _)
  have hF : homotopySlice (C.comp D) 1 = homotopySlice (C.comp D) 0 := congrArg C.comp hD
  have h₁ : prismCohomology (C.comp D) hF 2 (transgression EG hEG 3 lam) = (2 * m) • chern := by
    rw [prismCohomology_comp C hD hF 2, map_transgression σ hσ f' hf isUniversalFree hEG g
      (fun _ => rfl), hm space isUniversalFree f' g hf (fun _ => rfl) chern exists_eq_zsmul_chern]
    refine (prismCohomology_comp productMap (homotopySlice_circleSweep _) hD 2 _).trans ?_
    rw [map_zsmul, map_zsmul, map_zsmul]
    refine (congrArg (m • ·) slantCircle_transgression_chern_sq).trans ?_
    rw [smul_smul, mul_comm]
  obtain ⟨N, hN⟩ := exists_winding σ S hw
  have h₂ := slant_eq_zsmul_chern hf S hw (fun _ _ => rfl) hF hβ hα hN
  have h₃ : N = 2 * m := by
    refine sub_eq_zero.1 ((zsmul_chern_eq_zero_iff _).1 ?_)
    rw [sub_zsmul, ← h₂, hω]
    exact add_neg_eq_zero.2 h₁
  rw [hN, h₃, Int.cast_mul, Int.cast_ofNat]

end Supplements
