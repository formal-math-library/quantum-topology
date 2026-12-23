/-
The generator of the twisted three-torus has a framing without unknowns and equations.
-/
import Canon.Lemmas.GaugeAnalysis.TorusFraming.Framing
import Canon.Lemmas.GaugeAnalysis.WebIndexValue.Index
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.EndOperators
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# A framing of a generator of the twisted three-torus

The connection with zero components on the twisted bundle of the flat torus is a non-degenerate
flat connection, marked along the dual circle.  In each component of `so(3)` its operator on
weighted sections is `cylinderOp + switch J` on tame quadruples twisted by a sign character.  The
dilation by two makes these periodic, so the operator is bijective, and the border without
unknowns and equations orients the generator.

## Main results

* `GaugeAnalysis.TorusFraming.existsUnique_endOperator_twisted`: the operator is bijective.
* `GaugeAnalysis.TorusFraming.isFraming_circleConnection`: the empty border is a framing of the
  generator.
-/

open Set
open scoped ContDiff
open InstantonWeb InstantonWeb.FlatModel
open InstantonFloer.Admissible hiding valueAt
open GaugeAnalysis.WebIndexValue
open InstantonFloer.Admissible.TorusModel (Torus atlas metric)
open GaugeAnalysis.TwistedTorus (bundle circleConnection dualCircle)
open GaugeAnalysis.TorusParity (axisField)
open FurtherProofs.InstantonKnot.Official (isFraming_endOperator_iff)

noncomputable section

namespace GaugeAnalysis.TorusFraming

variable {f : WebIndexValue.SpaceTime → ℝ} {F : Fin 4 → WebIndexValue.SpaceTime → ℝ} {s : SignTwist}

/-- Translates of dilates of tame functions are tame. -/
theorem IsTame.comp_dilation (hf : IsTame f) {c : ℝ} (hc : 0 < c) {a : WebIndexValue.SpaceTime}
    (ha : a.1 = 0) : IsTame fun q => f (dilation c (q + a)) := by
  obtain ⟨hs, ⟨δ, hδ, hdec⟩, hgr⟩ := hf
  have h1 : ∀ q : WebIndexValue.SpaceTime, (dilation c (q + a)).1 = c * q.1 := fun q => by
    simp [dilation, ha]
  have h2 : ∀ k q, ‖iteratedFDeriv ℝ k (fun q => f (dilation c (q + a))) q‖ ≤
      ‖iteratedFDeriv ℝ k f (dilation c (q + a))‖ * ‖dilation c‖ ^ k := fun k q => by
    rw [show (fun q => f (dilation c (q + a))) = fun q => (f ∘ dilation c) (q + a) from rfl,
      iteratedFDeriv_comp_add_right,
      (dilation c).iteratedFDeriv_comp_right hs _ (by exact_mod_cast le_top)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine ⟨hs.comp ((dilation c).contDiff.comp (contDiff_id.add contDiff_const)),
    ⟨δ * c, mul_pos hδ hc, fun k => ?_⟩, fun η hη k => ?_⟩
  · obtain ⟨C, hC⟩ := hdec k
    refine ⟨C * ‖dilation c‖ ^ k, fun q hq => (h2 k q).trans ?_⟩
    have h := hC (dilation c (q + a)) (by rw [h1]; exact mul_nonneg hc.le hq)
    rw [h1, abs_mul, abs_of_pos hc, show -δ * (c * |q.1|) = -(δ * c) * |q.1| by ring] at h
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right h (pow_nonneg (norm_nonneg _) _)
  · obtain ⟨C, hC⟩ := hgr (η / c) (div_pos hη hc) k
    refine ⟨C * ‖dilation c‖ ^ k, fun q hq => (h2 k q).trans ?_⟩
    have h := hC (dilation c (q + a)) (by
      rw [h1]; exact mul_nonpos_of_nonneg_of_nonpos hc.le hq)
    rw [h1, abs_mul, abs_of_pos hc, ← mul_assoc, div_mul_cancel₀ η hc.ne'] at h
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right h (pow_nonneg (norm_nonneg _) _)

/-- Multiples of tame functions are tame. -/
theorem IsTame.const_mul (hf : IsTame f) (r : ℝ) : IsTame fun q => r * f q :=
  hf.timeMul (φ := fun _ => r) contDiff_const fun j => ⟨|r|, fun t => by
    cases j <;> simp [iteratedDeriv_const]⟩

/-- The quadruple is tame and twisted by the signs. -/
def IsTameTwisted (s : SignTwist) (F : Fin 4 → WebIndexValue.SpaceTime → ℝ) : Prop :=
  (∀ k, IsTame (F k)) ∧ IsTwisted s F

/-- A rescaled tame twisted quadruple is tame and periodic. -/
theorem IsTameTwisted.dilation (hF : IsTameTwisted s F) :
    IsTamePeriodic fun k p => F k (WebIndexValue.dilation 2 p) := fun k => by
  refine ⟨by simpa using (hF.1 k).comp_dilation (c := 2) two_pos (a := 0) rfl, fun t x n => ?_⟩
  have h := hF.2 k (2 * t) ((2 : ℝ) • x) (n + n)
  rw [s.sign_double, one_mul] at h
  change F k (WebIndexValue.dilation 2 (t, x + fun i => (n i : ℝ))) =
    F k (WebIndexValue.dilation 2 (t, x))
  simp only [WebIndexValue.dilation, smul_apply, ContinuousLinearMap.id_apply, Prod.smul_mk,
    smul_eq_mul] at h ⊢
  rw [← h]
  congr 2
  funext i
  simp
  ring

/-- Only zero among the tame twisted quadruples is sent to zero. -/
theorem eq_zero_of_cylinderOp_eq_zero_twisted (hF : IsTameTwisted s F)
    (h : ∀ k p, cylinderOp F k p = 0) : F = 0 := by
  have e := eq_zero_of_cylinderOp_eq_zero hF.dilation fun k p => by
    rw [cylinderOp_dilation fun k => (hF.1 k).1, h, mul_zero]
  funext k p
  have := congrFun (congrFun e k) (WebIndexValue.dilation (1 / 2) p)
  simpa [WebIndexValue.dilation, smul_smul] using this

/-- The operator is onto the tame twisted quadruples. -/
theorem exists_cylinderOp_eq_twisted {g : Fin 4 → WebIndexValue.SpaceTime → ℝ}
    (hg : IsTameTwisted s g) :
    ∃ F, IsTameTwisted s F ∧ ∀ k p, cylinderOp F k p = g k p := by
  obtain ⟨H, hH, he⟩ := exists_cylinderOp_eq
    (g := fun k p => 2 * g k (WebIndexValue.dilation 2 p)) fun k =>
      ⟨(hg.dilation k).1.const_mul 2, (hg.dilation k).2.comp (2 * ·)⟩
  have hs : ∀ k, ContDiff ℝ ∞ (H k) := fun k => (hH k).1.1
  refine ⟨fun k p => H k (WebIndexValue.dilation (1 / 2) p), ⟨fun k => ?_, fun k t x n => ?_⟩,
    fun k p => ?_⟩
  · simpa using (hH k).1.comp_dilation (c := 1 / 2) (by norm_num) (a := 0) rfl
  · let a : WebIndexValue.SpaceTime := (0, fun i => (n i : ℝ) / 2)
    have hD : IsTamePeriodic fun j q => H j (q + a) - s.sign n * H j q := fun j => by
      have h1 : IsTame fun q => H j (q + a) := by
        simpa [WebIndexValue.dilation] using
          (hH j).1.comp_dilation (c := 1) one_pos (a := a) rfl
      refine ⟨by simpa [sub_eq_add_neg] using h1.add ((hH j).1.const_mul (s.sign n)).neg,
        fun t x m => ?_⟩
      have h1 := (hH j).2 t (x + fun i => (n i : ℝ) / 2) m
      have h2 := (hH j).2 t x m
      simp only [a, Prod.mk_add_mk, add_zero] at h1 h2 ⊢
      rw [add_right_comm] at h1
      rw [h1, h2]
    have hz := eq_zero_of_cylinderOp_eq_zero hD fun j q => by
      rw [cylinderOp_translate hs, he, he]
      have h := hg.2 j (2 * q.1) ((2 : ℝ) • q.2) n
      have e : WebIndexValue.dilation 2 (q + a) =
          (2 * q.1, ((2 : ℝ) • q.2 + fun i => (n i : ℝ))) := by
        refine Prod.ext (by simp [WebIndexValue.dilation, a]) (funext fun i => ?_)
        simp [WebIndexValue.dilation, a]
        ring
      rw [e, h, show WebIndexValue.dilation 2 q = (2 * q.1, (2 : ℝ) • q.2) by
        simp [WebIndexValue.dilation, Prod.ext_iff]]
      ring
    have h := congrFun (congrFun hz k) (WebIndexValue.dilation (1 / 2) (t, x))
    simp only [Pi.zero_apply, sub_eq_zero] at h
    refine (congrArg (H k) ?_).trans h
    refine Prod.ext (by simp [WebIndexValue.dilation, a]) (funext fun i => ?_)
    simp [WebIndexValue.dilation, a]
    ring
  · rw [cylinderOp_dilation hs, he]
    simp only [WebIndexValue.dilation, smul_apply, ContinuousLinearMap.id_apply, smul_smul]
    norm_num
    ring

/-- The complex structure keeps the twist. -/
theorem isTwisted_quadTurn (hF : IsTwisted s F) : IsTwisted s (quadTurn F) := fun k t x n => by
  fin_cases k <;> simp [quadTurn, hF _ t x n]

/-- The rotations preserve tame twisted quadruples. -/
theorem IsTameTwisted.rotate (hF : IsTameTwisted s F) (r : ℝ) :
    IsTameTwisted s (rotate r F) := by
  refine ⟨fun k => ?_, fun k t x n => ?_⟩
  · have hJ : IsTame (TorusFraming.quadTurn F k) := by
      fin_cases k
      exacts [(hF.1 1).neg, hF.1 0, (hF.1 3).neg, hF.1 2]
    refine ((hF.1 k).timeMul (φ := fun t => Real.cos (angle t))
        (Real.contDiff_cos.comp contDiff_angle) fun j => ?_).add
      (hJ.timeMul (φ := fun t => r * Real.sin (angle t))
        (contDiff_const.mul (Real.contDiff_sin.comp contDiff_angle)) fun j => ?_)
    · exact (exists_bound_trig j).imp fun C hC t => (hC t).1
    · obtain ⟨C, hC⟩ := exists_bound_trig j
      refine ⟨|r| * C, fun t => ?_⟩
      rw [iteratedDeriv_const_mul_field, abs_mul]
      exact mul_le_mul_of_nonneg_left (hC t).2 (abs_nonneg r)
  · simp only [TorusFraming.rotate, hF.2 k t x n, isTwisted_quadTurn hF.2 k t x n]
    ring

/-- **The switched operator is bijective on tame twisted quadruples.** -/
theorem existsUnique_switchedOp_twisted {g : Fin 4 → WebIndexValue.SpaceTime → ℝ}
    (hg : IsTameTwisted s g) :
    ∃! F, IsTameTwisted s F ∧ switchedOp F = g := by
  obtain ⟨G, hG, he⟩ := exists_cylinderOp_eq_twisted (hg.rotate 1)
  have hsG := switchedOp_rotate fun k => (hG.1 k).1
  rw [funext fun k => funext (he k)] at hsG
  have hinv : ∀ H, rotate (-1) (rotate 1 H) = H := fun H => by
    simpa using rotate_rotate (-1) (by norm_num) H
  refine ⟨rotate (-1) G, ⟨hG.rotate _, hsG.trans (hinv g)⟩, fun F ⟨hF, hFe⟩ => ?_⟩
  have hF' := hF.rotate 1
  have e : switchedOp (rotate (-1) (rotate 1 F)) = g := by rw [hinv, hFe]
  rw [switchedOp_rotate fun k => (hF'.1 k).1] at e
  have e1 : cylinderOp (rotate 1 F) = rotate 1 g := by rw [← e, rotate_rotate 1 (one_mul 1)]
  have hd : IsTameTwisted s fun k p => rotate 1 F k p - G k p :=
    ⟨fun k => by simpa [sub_eq_add_neg] using (hF'.1 k).add (hG.1 k).neg, fun k t x n => by
      simp only [hF'.2 k t x n, hG.2 k t x n]
      ring⟩
  have hz := eq_zero_of_cylinderOp_eq_zero_twisted hd fun k p => by
    rw [cylinderOp_sub (fun j => (hF'.1 j).1) (fun j => (hG.1 j).1), e1, he, sub_self]
  rw [← hinv F, show rotate 1 F = G from funext fun k => funext fun p =>
    sub_eq_zero.1 (congrFun (congrFun hz k) p)]

/-- The components of weighted sections of the twisted bundle are tame and twisted. -/
theorem isTameTwisted_component {u : FramePairPath atlas} (hu : u ∈ weightedSections bundle)
    (l : Fin 3) : IsTameTwisted (periodSign l) fun k => component (slot u k) l := by
  obtain ⟨hform, hsm, ⟨δ, hδ, hdec⟩, hgr⟩ := hu
  refine ⟨fun k => ?_, fun k => component_translate (isZeroForm_slot hform k) l⟩
  have he : ∀ i, ∀ x ∈ atlas.domain i, ∀ t, slot u k t i x = unfoldPath (slot u k) (t, x) :=
    fun i x hx t => apply_eq_unfoldPath (isZeroForm_slot hform k) hx t
  have hs : ∀ i, ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => slot u k p.1 i p.2)
      (univ ×ˢ atlas.domain i) := fun i => by
    refine Fin.cases ?_ (fun μ => ?_) k
    exacts [(hsm i).1, (hsm i).2 μ]
  have hb : ∀ (S : Set ℝ) (β : ℝ → ℝ), (∀ t, 0 ≤ β t) → ∀ j,
      (∀ i (C : Set (Coord 3)), IsCompact C → C ⊆ atlas.domain i → ∃ c : ℝ, ∀ t ∈ S, ∀ x ∈ C,
        ‖iteratedFDeriv ℝ j (fun p : ℝ × Coord 3 => (u p.1).1 i p.2) (t, x)‖ ≤ c * β t ∧
          ∀ μ, ‖iteratedFDeriv ℝ j (fun p : ℝ × Coord 3 => (u p.1).2 i p.2 μ) (t, x)‖ ≤
            c * β t) →
      ∃ C, ∀ p : WebIndexValue.SpaceTime, p.1 ∈ S →
        ‖iteratedFDeriv ℝ j (component (slot u k) l) p‖ ≤ C * β p.1 := fun S β hβ j hb =>
    exists_bound_component he hs (ε := (periodSign l).sign) (fun n => by
        fin_cases l <;> simp [periodSign, TwistedTorus.signs, TwistedTorus.parity, norm_zpow])
      (component_translate (isZeroForm_slot hform k) l) hβ fun i C hC hCi =>
        (hb i C hC hCi).imp fun c hc t ht x hx => by
          refine Fin.cases ?_ (fun μ => ?_) k
          exacts [(hc t ht x hx).1, (hc t ht x hx).2 μ]
  exact ⟨contDiff_component he hs l,
    ⟨δ, hδ, fun j => hb _ _ (fun _ => (Real.exp_pos _).le) j fun i C hC hCi => hdec i C hC hCi j⟩,
    fun η hη j => hb _ _ (fun _ => (Real.exp_pos _).le) j fun i C hC hCi => hgr η hη i C hC hCi j⟩

/-- Tame twisted components give weighted sections of the twisted bundle. -/
theorem pairOf_mem_weightedSections_twisted {F : Quadruples}
    (hF : ∀ l, IsTameTwisted (periodSign l) fun k => F k l) :
    pairOf F ∈ weightedSections bundle := by
  have hs : ∀ k l, ContDiff ℝ ∞ (F k l) := fun k l => ((hF l).1 k).1
  have hz : ∀ k t, bundle.IsZeroForm (fieldOf (F k) t) := fun k t =>
    isZeroForm_fieldOf (hs k) (fun l => (hF l).2 k) t
  have hb : ∀ (S : Set ℝ) (β : ℝ → ℝ), (∀ t, 0 ≤ β t) → ∀ j,
      (∀ k l, ∃ C, ∀ p : WebIndexValue.SpaceTime, p.1 ∈ S →
        ‖iteratedFDeriv ℝ j (F k l) p‖ ≤ C * β p.1) →
      ∀ i (C : Set (Coord 3)), C ⊆ atlas.domain i → ∃ c : ℝ, ∀ t ∈ S, ∀ x ∈ C,
        ‖iteratedFDeriv ℝ j (fun p : ℝ × Coord 3 => (pairOf F p.1).1 i p.2) (t, x)‖ ≤ c * β t ∧
          ∀ μ, ‖iteratedFDeriv ℝ j (fun p : ℝ × Coord 3 => (pairOf F p.1).2 i p.2 μ) (t, x)‖ ≤
            c * β t := fun S β hβ j hb i C hC => by
    choose c hc using fun k => exists_bound_fieldOf (hs k) hβ (hb k)
    have hle : ∀ k t, c k * β t ≤ (∑ k, |c k|) * β t := fun k t =>
      mul_le_mul_of_nonneg_right ((le_abs_self _).trans
        (Finset.single_le_sum (fun b _ => abs_nonneg (c b)) (Finset.mem_univ k))) (hβ t)
    exact ⟨∑ k, |c k|, fun t ht x hx => ⟨(hc 0 i t ht x (hC hx)).trans (hle 0 t),
      fun μ => (hc μ.succ i t ht x (hC hx)).trans (hle μ.succ t)⟩⟩
  refine ⟨fun t => ⟨hz 0 t, isOneForm_iff.2 fun μ => hz μ.succ t⟩,
    fun i => ⟨contDiffOn_fieldOf (hs 0) i, fun μ => contDiffOn_fieldOf (hs μ.succ) i⟩, ?_,
    fun η hη i C _ hCi j => ?_⟩
  · choose δ hδ hd using fun k l => ((hF l).1 k).2.1
    obtain ⟨m, hm, hle⟩ : ∃ m > 0, ∀ k l, m ≤ δ k l :=
      ⟨Finset.univ.inf' Finset.univ_nonempty fun q : Fin 4 × Fin 3 => δ q.1 q.2,
        (Finset.lt_inf'_iff _).2 fun q _ => hδ _ _,
        fun k l => Finset.inf'_le (fun q : Fin 4 × Fin 3 => δ q.1 q.2)
          (Finset.mem_univ (k, l))⟩
    refine ⟨m, hm, fun i C _ hCi j =>
      hb _ _ (fun _ => (Real.exp_pos _).le) j (fun k l => ?_) i C hCi⟩
    obtain ⟨c, hc⟩ := hd k l j
    refine ⟨|c|, fun p hp => (hc p hp).trans (mul_le_mul (le_abs_self _) (Real.exp_le_exp.2 ?_)
      (Real.exp_pos _).le (abs_nonneg _))⟩
    nlinarith [hle k l, abs_nonneg p.1]
  · exact hb _ _ (fun _ => (Real.exp_pos _).le) j (fun k l => ((hF l).1 k).2.2 η hη j) i C hCi

/-- **The operator of the zero connection on the twisted bundle is bijective on the weighted
sections.** -/
theorem existsUnique_endOperator_twisted {w : Set Torus} (L : SpinLift bundle (univ \ (∅ ∪ w)))
    {v : FramePairPath atlas} (hv : v ∈ weightedSections bundle) :
    ∃! u, u ∈ weightedSections bundle ∧
      endOperator axisField ([] : Perturbation atlas univ w) L 0 u = v := by
  choose F hF hu using fun l => existsUnique_switchedOp_twisted (isTameTwisted_component hv l)
  let G : Quadruples := fun k l => F l k
  have hG : ∀ l, IsTameTwisted (periodSign l) fun k => G k l := fun l => (hF l).1
  have e : switchedOf G = fun k => component (slot v k) :=
    funext fun k => funext fun l => congrFun (hF l).2 k
  refine ⟨pairOf G, ⟨pairOf_mem_weightedSections_twisted hG, ?_⟩, fun u ⟨hu', hue⟩ => ?_⟩
  · rw [endOperator_pairOf L fun k l => ((hG l).1 k).1, e, WebIndexValue.pairOf_component hv.1]
  · let U : Quadruples := fun k => component (slot u k)
    have hU : ∀ l, IsTameTwisted (periodSign l) fun k => U k l := isTameTwisted_component hu'
    have hUu : pairOf U = u := WebIndexValue.pairOf_component hu'.1
    have he := endOperator_pairOf L (F := U) fun k l => ((hU l).1 k).1
    rw [hUu, hue, ← WebIndexValue.pairOf_component hv.1] at he
    have hop : (fun k => component (slot v k)) = switchedOf U :=
      eq_of_agreeOnCharts fun t i x _ => by rw [he]; exact ⟨rfl, rfl⟩
    rw [← hUu]
    refine congrArg pairOf (funext fun k => funext fun l => ?_)
    exact congrFun (hu l (fun j => U j l)
      ⟨hU l, funext fun j => (congrFun (congrFun hop j) l).symm⟩) k

set_option maxRecDepth 1024 in
/-- **The empty border orients the generator of the twisted torus**: it frames the operator of
the connection with zero components. -/
theorem isFraming_circleConnection : IsFraming circleConnection.bundle
    (endOperator axisField ([] : Perturbation atlas univ dualCircle) circleConnection.spin
      circleConnection.form) ⟨0, 0, fun j => j.elim0, fun _ i => i.elim0, 0⟩ := by
  refine (isFraming_endOperator_iff (α := 0) TwistedTorus.isOriented_atlas
    (fun _ => convex_ball _ _) axisField circleConnection.isConnection).2
      ⟨⟨fun j => j.elim0, fun i => i.elim0⟩, fun j => j.elim0, fun i => i.elim0,
        fun _ _ _ _ => funext fun i => i.elim0, fun _ _ _ => funext fun i => i.elim0,
          fun f hf y => ?_⟩
  obtain ⟨u, ⟨hu, he⟩, huniq⟩ := existsUnique_endOperator_twisted circleConnection.spin hf
  refine ⟨(u, Fin.elim0), ⟨hu, Prod.ext ?_ (funext fun i => i.elim0)⟩, fun q ⟨hq, hqe⟩ => ?_⟩
  · exact (add_eq_left.2 (Fintype.sum_empty _)).trans he
  · exact Prod.ext (huniq q.1 ⟨hq, (add_eq_left.2 (Fintype.sum_empty _)).symm.trans
      (congrArg Prod.fst hqe)⟩) (funext fun i => i.elim0)

end GaugeAnalysis.TorusFraming

end
