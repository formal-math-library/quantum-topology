/-
Framed graphs whose coupons have disjoint boxes.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.FramedGraph.Boxes
import Canon.Lemmas.FurtherTheory.GraphHQFT.FramedGraph.CouponBoxes
import Canon.Lemmas.Manifold.TangentSection
import Mathlib.Geometry.Manifold.IntegralCurve.Transform

/-!
# Boxes around the coupons of a framed graph

If the framing of a framed graph in standard position is multiplied by a small number, the unit
boxes around the coupons are embedded and disjoint, and the arcs meet them only in their ends.

## Main definitions and results

* `FurtherTheory.GraphHQFT.FramedGraph.scale`: the graph with another length of the framing.
* `FurtherTheory.GraphHQFT.FramedGraph.IsThickNormal`: graphs with boxes around the coupons.
* `FurtherTheory.GraphHQFT.FramedGraph.IsNormal.exists_isThickNormal`: every graph in standard
  position is isotopic to one.
-/

open Set Filter RibbonGraphB
open FieldTheoryResults.SurgeryHQFT (box)
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {W : HQFT.Cobordism.{0} 2} {ι κ : Type}

theorem IsPositiveFrame.smul {x : W.W} {u v w : TangentSpace (𝓡∂ (2 + 1)) x}
    (h : IsPositiveFrame ![u, v, w]) {a : ℝ} (ha : 0 < a) : IsPositiveFrame ![u, v, a • w] := by
  let D : TangentSpace (𝓡∂ (2 + 1)) x → ℝ := fun w =>
    (Matrix.of fun i j => chartCoords (![u, v, w] i) j).det
  have h1 : D (a • w) = a * D w := by
    have h1 : ∀ j, chartCoords (a • w) j = a * chartCoords w j := fun j => rfl
    simp only [D, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, h1]
    ring
  exact (mul_pos ha h).trans_eq ((mul_left_comm _ _ _).trans (congrArg _ h1.symm))

/-- The place of an attached end on the coupon. -/
theorem exists_couponSquare_eq_joint {n : ℕ} (i : Fin n) (e top : Bool) :
    ∃ q ∈ couponSquare, joint n i e top (1 / 2) 0 0 = (q.1, q.2, 0) := by
  have h := RibbonGraph.joint_mem i e top (s := 1 / 2) (z := 0) (by norm_num) (by norm_num)
  refine ⟨((joint n i e top (1 / 2) 0 0).1, (joint n i e top (1 / 2) 0 0).2.1), ⟨h.1, h.2.1⟩, ?_⟩
  unfold joint
  split_ifs <;> rfl

/-- The coordinates of the box of height `ε`. -/
def squash (ε : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1, p.2.1, ε * p.2.2)

theorem continuous_squash : Continuous fun x : ℝ × ℝ × ℝ × ℝ => squash x.1 x.2 := by
  unfold squash
  fun_prop

theorem contDiff_squash (ε : ℝ) : ContDiff ℝ ∞ (squash ε) := by
  unfold squash
  fun_prop

theorem squash_zero_mem {p : ℝ × ℝ × ℝ} (hp : p ∈ box) :
    squash 0 p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ)} :=
  ⟨hp.1, hp.2.1, zero_mul _⟩

/-- Low boxes are near the coupon. -/
theorem eventually_squash_mem {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U)
    (hs : Icc 0 1 ×ˢ Icc 0 1 ×ˢ {0} ⊆ U) : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ p ∈ box, squash ε p ∈ U := by
  have hb : IsCompact box := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  exact hb.eventually_forall_of_forall_eventually fun p hp =>
    continuous_squash.continuousAt.eventually (hU.mem_nhds (hs (squash_zero_mem hp)))

/-- The derivative of the coordinates of a low box. -/
theorem hasMFDerivAt_comp_squash {f : ℝ × ℝ × ℝ → W.W}
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ f) (ε : ℝ) (p : ℝ × ℝ × ℝ) :
    HasMFDerivAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (fun p => f (squash ε p)) p
      ((mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) f (squash ε p)).comp
        ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
          (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
            (ε • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))))) :=
  (hf.mdifferentiable (by simp) (squash ε p)).hasMFDerivAt.comp p
    (hasFDerivAt_fst.prodMk ((hasFDerivAt_fst.comp p hasFDerivAt_snd).prodMk
      ((hasFDerivAt_snd.comp p hasFDerivAt_snd).const_mul ε))).hasMFDerivAt

/-- The box of height `ε` is thick if it is in a set where the coordinates are good. -/
theorem isThick_comp_squash {f : ℝ × ℝ × ℝ → W.W}
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ f) {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U)
    (hi : InjOn f U) (hp : ∀ p ∈ U, f p ∉ (𝓡∂ (2 + 1)).boundary W.W ∧
      IsPositiveFrame fun i => spaceVelocity f p (coordVector i)) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ p ∈ box, squash ε p ∈ U) : IsThick W ∅ fun p => f (squash ε p) := by
  have hw : within ∅ = univ := by simp [within]
  simp only [IsThick, hw, inter_univ, mfderivWithin_univ]
  refine ⟨squash ε ⁻¹' U, hU.preimage (contDiff_squash ε).continuous, h,
    (hf.comp (contDiff_squash ε).contMDiff).contMDiffOn, fun p hp q hq he => ?_, fun p hq => ?_⟩
  · have h1 := hi hp hq he
    simp only [squash, Prod.mk.injEq, mul_eq_mul_left_iff, hε.ne', or_false] at h1
    exact Prod.ext h1.1 (Prod.ext h1.2.1 h1.2.2)
  · have h1 : ∀ v, spaceVelocity (fun p => f (squash ε p)) p v =
        spaceVelocity f (squash ε p) (v.1, v.2.1, ε * v.2.2) := fun v =>
      DFunLike.congr_fun (hasMFDerivAt_comp_squash hf ε p).mfderiv v
    have h2 : IsPositiveFrame fun i =>
        spaceVelocity (fun p => f (squash ε p)) p (coordVector i) := by
      have h3 : IsPositiveFrame ![spaceVelocity f (squash ε p) (1, 0, 0),
          spaceVelocity f (squash ε p) (0, 1, 0), spaceVelocity f (squash ε p) (0, 0, 1)] := by
        convert (hp _ hq).2 using 2 with i
        fin_cases i <;> rfl
      convert h3.smul hε using 2 with i
      rw [h1]
      fin_cases i
      · simp [coordVector]
      · simp [coordVector]
      · refine (congrArg (spaceVelocity f (squash ε p)) ?_).trans
          ((mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) f (squash ε p)).map_smul ε (0, 0, 1))
        exact Prod.ext (mul_zero _).symm (Prod.ext (mul_zero _).symm rfl)
    refine ⟨IsPositiveFrame.injective h2, iff_of_false (hp _ hq).1 (by simp),
      fun _ => isPositiveFrame_iff_preservesAt.1 ?_⟩
    convert h2 using 2 with i
    fin_cases i <;> rfl

namespace FramedGraph

variable (Ω : FramedGraph W ι κ)

/-- The framed graph with its framing multiplied by a positive number. -/
def scale {a : ℝ} (ha : 0 < a) : FramedGraph W ι κ :=
  { Ω with
    framing := fun x => a • Ω.framing x
    continuousOn_framing := by
      have h := Manifold.continuousOn_tangent_smul_add_smul Ω.continuousOn_framing
        Ω.continuousOn_framing (a := fun _ => a) (b := fun _ => (0 : ℝ)) continuousOn_const
        continuousOn_const
      simpa only [zero_smul, add_zero] using h
    linearIndependent_arc := fun r τ hτ => by
      have h := (Ω.linearIndependent_arc r τ hτ).units_smul ![1, Units.mk0 a ha.ne']
      convert h using 1
      ext i : 1
      fin_cases i
      · exact (one_smul ℝ _).symm
      · rfl
    isPositiveFrame_coupon := fun c q hq => (Ω.isPositiveFrame_coupon c q hq).smul ha
    framing_tangent := fun r τ hτ hb => by
      change a * chartCoords (Ω.framing (Ω.arc r τ)) 0 = 0
      rw [Ω.framing_tangent r τ hτ hb, mul_zero] }

/-- The length of the framing can be changed by an isotopy. -/
theorem isotopic_scale {a : ℝ} (ha : 0 < a) : Ω.Isotopic (Ω.scale ha) := by
  let u : ℝ → ℝ := fun s => projIcc 0 1 zero_le_one s
  have hu : ∀ s, 0 < 1 - u s + u s * a := fun s => by
    have h := (projIcc 0 1 zero_le_one s).2
    rcases h.1.eq_or_lt with h0 | h0
    · simp [u, ← h0]
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.2 h.2) (mul_pos h0 ha)
  have huc : Continuous u := continuous_subtype_val.comp continuous_projIcc
  have h0 : u 0 = 0 := congrArg Subtype.val (projIcc_left zero_le_one)
  have h1 : u 1 = 1 := congrArg Subtype.val (projIcc_right zero_le_one)
  have hc : ContinuousOn (fun p : ℝ × W.W => (⟨p.2, (1 - u p.1 + u p.1 * a) • Ω.framing p.2⟩ :
      TangentBundle (𝓡∂ (2 + 1)) W.W)) {p | p.2 ∈ Ω.support} := by
    have h2 : ContinuousOn (fun p : ℝ × W.W => (⟨p.2, Ω.framing p.2⟩ :
        TangentBundle (𝓡∂ (2 + 1)) W.W)) {p | p.2 ∈ Ω.support} :=
      Ω.continuousOn_framing.comp continuousOn_snd fun _ hp => hp
    have h := Manifold.continuousOn_tangent_smul_add_smul h2 h2
      (a := fun p => 1 - u p.1 + u p.1 * a) (b := fun _ => (0 : ℝ)) (by fun_prop) continuousOn_const
    simpa only [zero_smul, add_zero] using h
  refine .single ⟨fun s => Ω.scale (hu s), ⟨fun r => ?_, fun c => ?_, hc.mono fun _ hp => hp.2⟩,
    ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun x _ => ?_⟩, fun _ _ _ => rfl, fun _ _ _ => rfl,
    fun x _ => ?_⟩
  · exact (Ω.contMDiffOn_arc r).comp contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2
  · exact (Ω.contMDiffOn_coupon c).comp contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2
  · change Ω.framing x = (1 - u 0 + u 0 * a) • Ω.framing x
    rw [h0, sub_zero, zero_mul, add_zero, one_smul]
  · change (1 - u 1 + u 1 * a) • Ω.framing x = a • Ω.framing x
    rw [h1, sub_self, zero_add, one_mul]

/-- A framed graph in standard position with disjoint unit boxes around its coupons, which the arcs
meet only in their attached ends. -/
structure IsThickNormal (F : κ → ℝ × ℝ × ℝ → W.W) (legs : κ → Bool → List (ι × Bool)) : Prop
    extends IsNormal Ω F legs where
  isThick : ∀ c, IsThick W ∅ (F c)
  disjoint : ∀ c c', c ≠ c' → Disjoint (F c '' box) (F c' '' box)
  arc_mem : ∀ r, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ c, ∀ q ∈ box, Ω.arc r τ = F c q →
    ∃ e top, (r, e) ∈ legs c top ∧ τ = 1 - level e

variable {Ω} {F : κ → ℝ × ℝ × ℝ → W.W} {legs : κ → Bool → List (ι × Bool)}

theorem HasBoxes.apply_squash_zero (h : Ω.HasBoxes F) (c : κ) {p : ℝ × ℝ × ℝ} (hp : p ∈ box) :
    F c (squash 0 p) = Ω.coupon c (p.1, p.2.1) := by
  rw [← h.apply_zero c (p.1, p.2.1) ⟨hp.1, hp.2.1⟩, squash, zero_mul]

namespace IsNormal

/-- An end of an arc on a coupon is in one of its lists. -/
theorem exists_get_eq (h : Ω.IsNormal F legs) {r : ι} {e : Bool} {c : κ} {q : ℝ × ℝ}
    (hq : q ∈ couponSquare) (he : Ω.arc r (1 - level e) = Ω.coupon c q) :
    ∃ top, ∃ i : Fin (legs c top).length, (legs c top).get i = (r, e) := by
  by_cases hm : ∀ c top, (r, e) ∉ legs c top
  · exact (Ω.coupon_notMem_boundary c q hq (he ▸ (h.transversal r e hm).1)).elim
  · push Not at hm
    obtain ⟨c', top, hm⟩ := hm
    obtain ⟨i, hi⟩ := List.get_of_mem hm
    have h1 := (h.arc_eq c' top i).self_of_nhds (by
      rw [add_zero]
      exact RibbonGraph.level_mem _)
    rw [hi, add_zero, he] at h1
    obtain ⟨q', hq', h2⟩ := exists_couponSquare_eq_joint i e top
    rw [h2, h.hasBoxes.apply_zero c' q' hq'] at h1
    obtain rfl := (Ω.coupon_injective c c' q hq q' hq' h1).1
    exact ⟨top, i, hi⟩

/-- Low boxes around different coupons are disjoint. -/
theorem eventually_disjoint (h : Ω.IsNormal F legs) {c c' : κ} (hc : c ≠ c') :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ x ∈ box ×ˢ box, F c (squash ε x.1) ≠ F c' (squash ε x.2) := by
  have hb : IsCompact box := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  refine (hb.prod hb).eventually_forall_of_forall_eventually fun x hx => ?_
  have h1 : ∀ c, Continuous (F c) := fun c => (h.hasBoxes.contMDiff c).continuous
  have h2 : Continuous fun y : ℝ × (ℝ × ℝ × ℝ) × ℝ × ℝ × ℝ => F c (squash y.1 y.2.1) :=
    (h1 c).comp (continuous_squash.comp (continuous_fst.prodMk continuous_snd.fst))
  have h3 : Continuous fun y : ℝ × (ℝ × ℝ × ℝ) × ℝ × ℝ × ℝ => F c' (squash y.1 y.2.2) :=
    (h1 c').comp (continuous_squash.comp (continuous_fst.prodMk continuous_snd.snd))
  refine (isClosed_eq h2 h3).isOpen_compl.mem_nhds fun he => hc ?_
  change F c (squash 0 x.1) = F c' (squash 0 x.2) at he
  rw [h.hasBoxes.apply_squash_zero c hx.1, h.hasBoxes.apply_squash_zero c' hx.2] at he
  exact (Ω.coupon_injective c c' _ ⟨hx.1.1, hx.1.2.1⟩ _ ⟨hx.2.1, hx.2.2.1⟩ he).1

/-- The arcs meet low boxes around a coupon only in their attached ends. -/
theorem eventually_arc (h : Ω.IsNormal F legs) (r : ι) (c : κ) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ box, Ω.arc r x.1 = F c (squash ε x.2) →
      ∃ e top, (r, e) ∈ legs c top ∧ x.1 = 1 - level e := by
  have key : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ box, x ∈ Icc (0 : ℝ) 1 ×ˢ box →
      Ω.arc r x.1 = F c (squash ε x.2) → ∃ e top, (r, e) ∈ legs c top ∧ x.1 = 1 - level e := by
    have hb : IsCompact box := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
    refine (isCompact_Icc.prod hb).eventually_forall_of_forall_eventually fun x hx => ?_
    have h1 : Continuous fun y : ℝ × ℝ × ℝ × ℝ × ℝ => F c (squash y.1 y.2.2) :=
      (h.hasBoxes.contMDiff c).continuous.comp
        (continuous_squash.comp (continuous_fst.prodMk continuous_snd.snd))
    have hτ : Tendsto (fun y : ℝ × ℝ × ℝ × ℝ × ℝ => y.2.1) (𝓝 (0, x)) (𝓝 x.1) :=
      (by fun_prop : Continuous fun y : ℝ × ℝ × ℝ × ℝ × ℝ => y.2.1).continuousAt
    by_cases he : Ω.arc r x.1 = F c (squash 0 x.2)
    · have hq : (x.2.1, x.2.2.1) ∈ couponSquare := ⟨hx.2.1, hx.2.2.1⟩
      rw [h.hasBoxes.apply_squash_zero c hx.2] at he
      obtain ⟨e, hxe⟩ : ∃ e, x.1 = 1 - level e := by
        rcases (Ω.arc_coupon r c x.1 hx.1 _ hq he).1 with h0 | h0
        · exact ⟨true, by simp [h0, level]⟩
        · exact ⟨false, by simp [h0, level]⟩
      obtain ⟨top, i, hi⟩ := h.exists_get_eq hq (hxe ▸ he)
      obtain ⟨U, hU, hKU, hUi, -⟩ := h.hasBoxes.exists_injOn c
      have ht : Tendsto (fun y : ℝ × ℝ × ℝ × ℝ × ℝ => 1 - level e - y.2.1) (𝓝 (0, x)) (𝓝 0) := by
        have := (tendsto_const_nhds (x := 1 - level e)).sub hτ
        rwa [hxe, sub_self] at this
      have h2 := h.arc_eq c top i
      rw [hi] at h2
      have h3 : ∀ᶠ t in 𝓝 (0 : ℝ), joint (legs c top).length i e top (1 / 2) t 0 ∈ U := by
        have h4 : Continuous fun t => joint (legs c top).length i e top (1 / 2) t 0 := by
          unfold joint
          split_ifs <;> fun_prop
        obtain ⟨q, hq, h5⟩ := exists_couponSquare_eq_joint i e top
        refine h4.continuousAt.eventually (hU.mem_nhds ?_)
        show joint (legs c top).length i e top (1 / 2) 0 0 ∈ U
        rw [h5]
        exact hKU ⟨hq.1, hq.2, rfl⟩
      have h4 : ∀ᶠ y : ℝ × ℝ × ℝ × ℝ × ℝ in 𝓝 (0, x), squash y.1 y.2.2 ∈ U :=
        (continuous_squash.comp (continuous_fst.prodMk continuous_snd.snd)).continuousAt.eventually
          (hU.mem_nhds (hKU (squash_zero_mem hx.2)))
      filter_upwards [ht.eventually h2, ht.eventually h3, h4] with y hy hy' hy'' hym he'
      rw [show 1 - (level e + (1 - level e - y.2.1)) = y.2.1 by ring,
        show level e + (1 - level e - y.2.1) = 1 - y.2.1 by ring] at hy
      have h5 := hUi hy' hy'' ((hy ⟨by linarith [hym.1.2], by linarith [hym.1.1]⟩).symm.trans he')
      have h6 : (joint (legs c top).length i e top (1 / 2) (1 - level e - y.2.1) 0).2.1 =
        y.2.2.2.1 := congrArg (fun p => p.2.1) h5
      refine ⟨e, top, hi ▸ List.get_mem _ _, ?_⟩
      obtain ⟨⟨h7, h8⟩, -, ⟨h9, h10⟩, -⟩ := hym
      cases e <;> cases top <;> simp [joint, level] at h6 ⊢ <;> linarith
    · obtain ⟨U, V, hU, hV, hxU, hxV, hUV⟩ := t2_separation he
      filter_upwards [hτ.eventually (eventually_nhdsWithin_iff.1
        ((Ω.contMDiffOn_arc r).continuousOn x.1 hx.1 (hU.mem_nhds hxU))),
        h1.continuousAt.eventually (hV.mem_nhds hxV)] with y hy hy' hym he'
      exact (hUV.ne_of_mem (hy hym.1) hy' he').elim
  exact key.mono fun ε hε x hx => hε x hx hx

/-- Small boxes around the coupons are disjoint and meet the arcs only in their attached ends. -/
theorem exists_isThickNormal [Finite ι] [Finite κ] (h : Ω.IsNormal F legs) :
    ∃ (Ω' : FramedGraph W ι κ) (F' : κ → ℝ × ℝ × ℝ → W.W), Ω.Isotopic Ω' ∧
      Ω'.IsThickNormal F' legs := by
  choose U hU hKU hUi hUp using h.hasBoxes.exists_injOn
  have h1 := eventually_all.2 fun c => eventually_squash_mem (hU c) (hKU c)
  have h2 := eventually_all.2 fun c => eventually_all.2 fun c' =>
    eventually_imp_distrib_left.2 fun hc : c ≠ c' => h.eventually_disjoint hc
  have h3 := eventually_all.2 fun r => eventually_all.2 fun c => h.eventually_arc r c
  obtain ⟨ε, ⟨h1, h2, h3⟩, hε : 0 < ε⟩ := (((h1.and (h2.and h3)).filter_mono
    nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  refine ⟨Ω.scale hε, fun c p => F c (squash ε p), Ω.isotopic_scale hε, ⟨⟨?_, ?_⟩, ⟨fun c => ?_,
    fun c s t => ?_, fun c q hq => ?_⟩, fun c top i => ?_, h.transversal⟩, fun c =>
      isThick_comp_squash (h.hasBoxes.contMDiff c) (hU c) (hUi c) (hUp c) hε (h1 c),
    fun c c' hc => ?_, fun r τ hτ c q hq he => h3 r c (τ, q) ⟨hτ, hq⟩ he⟩
  · exact h.isTangentField.contMDiff.const_smul_section (a := ε)
  · intro x hx
    change ε * chartCoords (Ω.framing x) 0 = 0
    rw [h.isTangentField.apply_zero x hx, mul_zero]
  · exact (h.hasBoxes.contMDiff c).comp (contDiff_squash ε).contMDiff
  · have h4 := (h.hasBoxes.isMIntegralCurve c s t).comp_mul ε
    convert h4 using 2 with z
    · exact congrArg (fun z => F c (s, t, z)) (mul_comm ε z)
    · rfl
  · change F c (q.1, q.2, ε * 0) = _
    rw [mul_zero]
    exact h.hasBoxes.apply_zero c q hq
  · filter_upwards [h.arc_eq c top i] with t ht ht'
    refine (ht ht').trans (congrArg (F c) ?_)
    unfold joint
    split_ifs <;> simp [squash]
  · rw [disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, he⟩
    exact h2 c c' hc (p, q) ⟨hp, hq⟩ he.symm

end IsNormal

end FramedGraph

end FurtherTheory.GraphHQFT
