/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Goldman.Diagram.SmoothingValue
import Canon.Lemmas.Goldman.Loops.FreeClass
import Canon.Lemmas.Goldman.Turaev.CoreHomotopy
import Canon.Lemmas.Skein.Homotopy.TraceTriple

/-!
# The class of the oriented smoothing of two curves

At a positive crossing of two oriented curves the oriented smoothing is one curve, and its free
class is that of the first curve followed by the second.  The cycle made of the two outer arcs and
the two branches of the smoothing is a simple closed path with the points of the new core, and
the directions agree because they agree on an outer arc.

## Main results

* `Goldman.exists_coreLoop_smoothing_eq`: the free class of the smoothing.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Goldman

open Skein Skein.Homotopy FundamentalGroup Path.Homotopic.Quotient
open Skein.KauffmanSphere (smoothingArcs zeroArcs E3)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  {κ : Fin 2 → C(ℝ, M)} {φ : C(E3, M)} {i₁ i₂ : Fin 2} {t₁ c₁ t₂ c₂ : ℝ}

omit [ChartedSpace H M] [T2Space M] in
/-- The free class of the cycle of the smoothing is that of the two loops at the crossing, one
after the other. -/
theorem freeClassOf_cycle (h : IsCrossingCores κ φ i₁ i₂ t₁ c₁ t₂ c₂)
    (hp₁ : κ i₁ (t₁ + c₁ * 3) = φ (overCore 3))
    (hq₁ : κ i₁ (t₁ + c₁ * (-3) + 1) = φ (overCore (-3)))
    (hp₃ : κ i₂ (t₂ + c₂ * 3) = φ (underCore 3))
    (hq₃ : κ i₂ (t₂ + c₂ * (-3) + 1) = φ (underCore (-3))) :
    freeClassOf ((((track (κ i₁) (t₁ + c₁ * 3) (t₁ + c₁ * (-3) + 1) hp₁ hq₁).trans
        (track φ (overCore (-3)) (underCore 3) rfl rfl)).trans
        (track (κ i₂) (t₂ + c₂ * 3) (t₂ + c₂ * (-3) + 1) hp₃ hq₃)).trans
        (track φ (underCore (-3)) (overCore 3) rfl rfl)) =
      freeClassOf (h.overLoop.trans h.underLoop) := by
  have m3 : (3 : ℝ) ∈ Icc (-3 : ℝ) 3 := by norm_num
  have m3' : (-3 : ℝ) ∈ Icc (-3 : ℝ) 3 := by norm_num
  have m0 : (0 : ℝ) ∈ Icc (-3 : ℝ) 3 := by norm_num
  have hO0 : φ (overCore 0) = κ i₁ t₁ := by rw [← h.over 0 m0, mul_zero, add_zero]
  have hU0 : κ i₂ t₂ = φ (underCore 0) := by rw [← h.under 0 m0, mul_zero, add_zero]
  have e0 : κ i₁ (t₁ + c₁ * 0) = κ i₁ t₁ := by rw [mul_zero, add_zero]
  have e0' : κ i₂ (t₂ + c₂ * 0) = φ (underCore 0) := h.under 0 m0
  have hA : h.overLoop = (track φ (overCore 0) (overCore 3) hO0 rfl).trans
      ((track (κ i₁) (t₁ + c₁ * 3) (t₁ + c₁ * (-3) + 1) hp₁ hq₁).trans
        (track φ (overCore (-3)) (overCore 0) rfl hO0)) := by
    rw [← IsCrossingCores.track_strand (core := overCore) h.over m0 m3 e0 hp₁,
      ← IsCrossingCores.track_strand (core := overCore) h.over m3' m0 (h.over _ m3') e0,
      ← IsCrossingCores.track_add_one (h.periodic i₁) (h.over _ m3') e0, track_trans, track_trans]
    simp only [mul_zero, add_zero]
    rfl
  have hB : h.underLoop = (track φ (overCore 0) (underCore 3) hO0 rfl).trans
      ((track (κ i₂) (t₂ + c₂ * 3) (t₂ + c₂ * (-3) + 1) hp₃ hq₃).trans
        (track φ (underCore (-3)) (overCore 0) rfl hO0)) := by
    have e : track (κ i₂) t₂ (t₂ + 1) hU0 ((h.periodic _ _).trans hU0) =
        (track φ (underCore 0) (underCore 3) rfl rfl).trans
          ((track (κ i₂) (t₂ + c₂ * 3) (t₂ + c₂ * (-3) + 1) hp₃ hq₃).trans
            (track φ (underCore (-3)) (underCore 0) rfl rfl)) := by
      rw [← IsCrossingCores.track_strand (core := underCore) h.under m0 m3 e0' hp₃,
        ← IsCrossingCores.track_strand (core := underCore) h.under m3' m0 (h.under _ m3') e0',
        ← IsCrossingCores.track_add_one (h.periodic i₂) (h.under _ m3') e0', track_trans,
        track_trans]
      simp only [mul_zero, add_zero]
    rw [IsCrossingCores.underLoop, e]
    simp only [trans_assoc, track_trans_assoc, track_trans]
  rw [hA, hB]
  simp only [trans_assoc, track_trans_assoc]
  rw [freeClassOf_trans_comm (track φ (overCore 0) (overCore 3) hO0 rfl)]
  simp only [trans_assoc, track_trans]

/-- **The class of the oriented smoothing.**  Let the cores `κ` of two bands be in standard
position at a positive crossing of one with the other, and let a band family have the smoothed
cores, run in the directions of the old ones outside the ball.  It is one band and the class of
its core is that of the upper loop followed by the lower one. -/
theorem exists_coreLoop_smoothing_eq [IsManifold I ∞ M] {b : Fin 2 → ℝ × ℝ → M} {m : ℕ} {bz : Fin m → ℝ × ℝ → M}
    (hz : IsBandFamily I bz) (h : IsCrossingCores κ φ i₁ i₂ t₁ c₁ t₂ c₂) (hne : i₁ ≠ i₂)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hκ : ∀ j s, κ j s = b j (s, 0))
    (hcore : ∀ x, (∃ i s, bz i (s, 0) = x) ↔
      ((∃ i s, b i (s, 0) = x) ∧ x ∉ φ '' standardBall) ∨ x ∈ φ '' (zeroArcs ∩ standardBall))
    (hrun : Homfly.RunsAlong (φ '' standardBall) b bz) :
    ∃ k : Fin m, (∀ i, i = k) ∧
      FreeLoopClass.mk (hz.coreLoop k) = freeClassOf (h.overLoop.trans h.underLoop) := by
  have m3 : (3 : ℝ) ∈ Icc (-3 : ℝ) 3 := by norm_num
  have m3' : (-3 : ℝ) ∈ Icc (-3 : ℝ) 3 := by norm_num
  have ha₁ := abs_of_pos hc₁
  have ha₂ := abs_of_pos hc₂
  have hp₁ : κ i₁ (t₁ + c₁ * 3) = φ (overCore 3) := h.over 3 m3
  have hq₁ : κ i₁ (t₁ + c₁ * (-3) + 1) = φ (overCore (-3)) :=
    (h.periodic _ _).trans (h.over _ m3')
  have hp₃ : κ i₂ (t₂ + c₂ * 3) = φ (underCore 3) := h.under 3 m3
  have hq₃ : κ i₂ (t₂ + c₂ * (-3) + 1) = φ (underCore (-3)) :=
    (h.periodic _ _).trans (h.under _ m3')
  have e₁ : κ i₁ (t₁ + 3 * |c₁|) = φ (overCore 3) := by rw [ha₁, mul_comm 3 c₁]; exact hp₁
  have e₁' : κ i₁ (t₁ - 3 * |c₁| + 1) = φ (overCore (-3)) := by
    rw [ha₁, ← hq₁]; congr 1; ring
  have e₃ : κ i₂ (t₂ + 3 * |c₂|) = φ (underCore 3) := by rw [ha₂, mul_comm 3 c₂]; exact hp₃
  have e₃' : κ i₂ (t₂ - 3 * |c₂| + 1) = φ (underCore (-3)) := by
    rw [ha₂, ← hq₃]; congr 1; ring
  have hO := h.isOuterPair_of_ne hne e₁ e₁' e₃ e₃'
  set u₁ := (Path.segment (t₁ + 3 * |c₁|) (t₁ - 3 * |c₁| + 1)).push (κ i₁) e₁ e₁' with hu₁
  set u₃ := (Path.segment (t₂ + 3 * |c₂|) (t₂ - 3 * |c₂| + 1)).push (κ i₂) e₃ e₃' with hu₃
  set v := (branchPath 1 1 branch_one_one_neg_three branch_one_one_three).push φ
    (rfl : φ (overCore (-3)) = _) (rfl : φ (underCore 3) = _) with hv
  set v' := (branchPath 1 (-1) branch_one_neg_one_neg_three branch_one_neg_one_three).push φ
    (rfl : φ (underCore (-3)) = _) (rfl : φ (overCore 3) = _) with hv'
  have hquad : Path.IsArcQuad (φ '' standardBall) u₁ v u₃ v' :=
    isArcQuad h.injOn hO isInnerPair_zero rfl rfl rfl rfl
  set P := (((u₁.trans v).trans u₃).trans v') with hP
  set Z := circleMapOfLoop P with hZdef
  have hZ : ∀ t : unitInterval, Z (Circle.exp (2 * Real.pi * t)) = P t := circleMapOfLoop_exp P
  have hZinj : Injective Z := hquad.isSimpleClosed_cycle.injective hZ
  have hall : ∀ j, j = i₁ ∨ j = i₂ := fun j => by
    revert hne
    fin_cases j <;> fin_cases i₁ <;> fin_cases i₂ <;> simp
  have hrange : range Z = ⋃ i, range (hz.coreLoop i) := by
    have : IsEmpty {j : Fin 2 // j ≠ i₁ ∧ j ≠ i₂} :=
      ⟨fun j => (hall j.1).elim j.2.1 j.2.2⟩
    have hun := h.eq_union_of_state hO (v := v) (v' := v') (V := smoothingArcs 1 ∩ standardBall)
      (by rw [hv, hv', Path.range_push, Path.range_push, ← image_union,
        isInnerPair_zero.union_eq])
      (Or.inr ⟨1, Path.target _⟩) (Or.inl ⟨0, Path.source _⟩) (Or.inl ⟨1, Path.target _⟩)
      (Or.inr ⟨0, Path.source _⟩)
    rw [iUnion_of_empty (fun j : {j : Fin 2 // j ≠ i₁ ∧ j ≠ i₂} => range (κ j)), empty_union] at hun
    rw [hZdef, Path.range_eq_of_circleMap hZ, hP, Path.trans_range, Path.trans_range,
      Path.trans_range, ← hun]
    ext x
    rw [IsBandFamily.mem_iUnion_range_coreLoop hz, hcore, ← KauffmanSphere.zeroArcs_eq_smoothingArcs,
      mem_union, mem_sdiff, mem_iUnion]
    exact or_congr_left (and_congr_left fun _ =>
      ⟨fun ⟨j, s, hs⟩ => ⟨j, s, (hκ j s).symm.trans hs⟩,
        fun ⟨j, s, hs⟩ => ⟨j, s, (hκ j s).trans hs⟩⟩)
  have hcores := Skein.FramedLink.hasCores_coreLoop hz (L := ⟨_, m, bz, hz, rfl⟩) rfl
  obtain ⟨e, -⟩ := FundamentalGroup.exists_equiv_homotopic_of_iUnion_range_eq
    (c := fun i => hz.coreLoop i) (D := fun _ : Fin 1 => Z) (fun i => hcores.injective i)
    (fun i j hij => hcores.disjoint_range hij) (fun _ => hZinj)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)
    (by rw [iUnion_const, hrange])
  refine ⟨e.symm 0, fun i => e.injective (Subsingleton.elim _ _), ?_⟩
  set k := e.symm 0
  have hk : range Z = range (hz.coreLoop k) := by
    rw [hrange]
    refine Subset.antisymm (iUnion_subset fun i => ?_) (subset_iUnion (fun i => range (hz.coreLoop i)) k)
    rw [show i = k from e.injective (Subsingleton.elim _ _)]
  obtain ⟨F, hF, hmono, hhom⟩ := exists_lift_reparam hZinj (hcores.injective k)
    fun z => hk ▸ mem_range_self z
  have hup : StrictMono F := by
    refine hmono.resolve_right fun hanti => ?_
    -- compare the directions at the middle of the first outer arc
    have hpi := Real.pi_pos
    set A : ℝ → ℝ := fun τ => t₁ + c₁ * 3 + 8 * τ * (1 - 6 * c₁) with hA
    have hc16 : 0 < 1 - 6 * c₁ := by
      have := h.six_mul_abs_lt₁
      rw [ha₁] at this
      linarith
    have hZA : ∀ τ ∈ Icc (0 : ℝ) (1 / 8), Z (Circle.exp (2 * Real.pi * τ)) = κ i₁ (A τ) := by
      intro τ hτ
      have := hZ ⟨τ, hτ.1, by linarith [hτ.2]⟩
      rw [this, hP, Path.trans_apply, dif_pos (show τ ≤ 1 / 2 by linarith [hτ.2]),
        Path.trans_apply, dif_pos (show 2 * τ ≤ 1 / 2 by linarith [hτ.2]), Path.trans_apply,
        dif_pos (show 2 * (2 * τ) ≤ 1 / 2 by linarith [hτ.2]), hu₁, Path.push_apply]
      congr 1
      simp only [Path.segment_apply, AffineMap.lineMap_apply_ring', hA, ha₁]
      ring
    set s₀ := A (1 / 16) with hs₀
    have hout : b i₁ (s₀, 0) ∉ φ '' standardBall := by
      rw [← hκ]
      intro hin
      have h1 := hquad.outer₁ ⟨1 / 2, by norm_num, by norm_num⟩ (by
        rw [hu₁, Path.push_apply]
        convert hin using 2
        simp only [Path.segment_apply, AffineMap.lineMap_apply_ring', hs₀, hA, ha₁]
        ring)
      rcases h1 with h1 | h1 <;> simpa using congrArg Subtype.val h1
    obtain ⟨j, ε, ρ, hε, hρ, hρb⟩ := hrun i₁ s₀ hout
    have h8 : 8 * (1 - 6 * c₁) ≠ 0 := by positivity
    set T : ℝ → ℝ := fun u => (u - (t₁ + c₁ * 3)) / (8 * (1 - 6 * c₁)) with hT
    have hTA : ∀ u, A (T u) = u := fun u => by
      simp only [hA, hT]
      linear_combination mul_div_cancel₀ (u - (t₁ + c₁ * 3)) h8
    have hT₀ : T s₀ = 1 / 16 := by
      simp only [hT, hs₀, hA]
      rw [div_eq_iff h8]
      ring
    set d := min ε ((1 - 6 * c₁) / 4) with hd
    have hd0 : 0 < d := lt_min hε (by linarith)
    have hTI : ∀ u ∈ Ioo (s₀ - d) (s₀ + d), T u ∈ Icc (0 : ℝ) (1 / 8) := by
      intro u hu
      have hd4 := min_le_right ε ((1 - 6 * c₁) / 4)
      have : T u = 1 / 16 + (u - s₀) / (8 * (1 - 6 * c₁)) := by
        rw [← hT₀]
        simp only [hT]
        ring
      rw [this]
      constructor
      · have : -(1 / 16 : ℝ) ≤ (u - s₀) / (8 * (1 - 6 * c₁)) := by
          rw [le_div_iff₀ (by linarith)]
          nlinarith [hu.1]
        linarith
      · have : (u - s₀) / (8 * (1 - 6 * c₁)) ≤ 1 / 16 := by
          rw [div_le_iff₀ (by linarith)]
          nlinarith [hu.2]
        linarith
    refine not_strictMonoOn_Ioo_of_forall_exists_int
      (g := fun u => T u - F (2 * Real.pi * ρ u) / (2 * Real.pi)) (show s₀ - d < s₀ + d by linarith)
      (fun u hu => ?_) fun u hu w hw huw => ?_
    · have hu' : u ∈ Ioo (s₀ - ε) (s₀ + ε) :=
        Ioo_subset_Ioo (by linarith [min_le_left ε ((1 - 6 * c₁) / 4)])
          (by linarith [min_le_left ε ((1 - 6 * c₁) / 4)]) hu
      have h1 : Z (Circle.exp (F (2 * Real.pi * ρ u))) =
          Z (Circle.exp (2 * Real.pi * T u)) := by
        rw [hF, hZA _ (hTI u hu), hTA, hκ, ← hρb u hu',
          show j = k from e.injective (Subsingleton.elim _ _), IsBandFamily.coreLoop_exp]
      obtain ⟨q, hq⟩ := Circle.exp_eq_exp.1 (hZinj h1).symm
      refine ⟨q, ?_⟩
      field_simp
      linarith
    · have h1 : F (2 * Real.pi * ρ w) < F (2 * Real.pi * ρ u) := hanti (by
        have := hρ (Ioo_subset_Ioo (by linarith [min_le_left ε ((1 - 6 * c₁) / 4)])
          (by linarith [min_le_left ε ((1 - 6 * c₁) / 4)]) hu) (Ioo_subset_Ioo
          (by linarith [min_le_left ε ((1 - 6 * c₁) / 4)])
          (by linarith [min_le_left ε ((1 - 6 * c₁) / 4)]) hw) huw
        nlinarith [hpi])
      have h2 : T u < T w := by
        simp only [hT]
        exact div_lt_div_of_pos_right (by linarith) (by linarith)
      have h3 : F (2 * Real.pi * ρ w) / (2 * Real.pi) < F (2 * Real.pi * ρ u) / (2 * Real.pi) :=
        div_lt_div_of_pos_right h1 (by linarith)
      show T u - _ < T w - _
      linarith
  have hclass : FreeLoopClass.mk (hz.coreLoop k) = FreeLoopClass.mk Z := Quotient.sound (hhom hup)
  rw [hclass, hZdef, mk_eq_freeClassOf P _ (circleMapOfLoop_exp P), ← freeClassOf_cycle h hp₁ hq₁ hp₃ hq₃,
    hP, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_trans, hu₁, hu₃, hv, hv', mk_push, mk_push, mk_push, mk_push]
  have ek : ∀ (j : Fin 2) {x y x' y' : ℝ} {R Q : M} (hx : κ j x = R) (hy : κ j y = Q)
      (hx' : κ j x' = R) (hy' : κ j y' = Q), x = x' → y = y' →
      track (κ j) x y hx hy = track (κ j) x' y' hx' hy' := by
    rintro j x y x' y' R Q hx hy hx' hy' rfl rfl
    rfl
  rw [ek i₁ e₁ e₁' hp₁ hq₁ (by rw [ha₁, mul_comm 3 c₁]) (by rw [ha₁]; ring),
    ek i₂ e₃ e₃' hp₃ hq₃ (by rw [ha₂, mul_comm 3 c₂]) (by rw [ha₂]; ring)]

end Goldman
