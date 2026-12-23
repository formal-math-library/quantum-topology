/-
The Euler characteristic of a turned sheet, in three pieces.
-/
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.EdgeGraph
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.EdgeRaise
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.TurnDiscs

/-!
# A raised turn and the sheet it turns

A free turn is `-c` near the edge; raised there to `c` it is zero on a level of the height and
inside. Both the sheet and the turned sheet are cut there into the parts on which the raised turn is
not positive, the free turn is not negative, and a collar of the rim.

## Main results

* `FurtherTheorems.ZeroSurgery.exists_surjective_edgeRaise`
* `FurtherTheorems.ZeroSurgery.IsFreeTurn.hasEulerChar_sheet`
* `FurtherTheorems.ZeroSurgery.exists_hasEulerChar_collar`
-/

noncomputable section

open Set Metric Function Filter Topology
open Canon Canon.Sutured
open scoped Manifold ContDiff Real

namespace FurtherTheorems.ZeroSurgery

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {P : Piece N} {φ : N → ℂ} {u : N → ℝ} {c r : ℝ}

omit [IsManifold (𝓡 3) ∞ N] in
/-- Far from the edge nothing is raised. -/
theorem edgeRaise_eq_self (hr : 0 < r) {x : N} (hx : 2 * r / 3 ≤ P.height x) :
    edgeRaise P u c r x = u x := by
  have : 2 / 3 ≤ P.height x / r := by rw [le_div_iff₀ hr]; linarith
  rw [edgeRaise, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, add_zero]

omit [IsManifold (𝓡 3) ∞ N] in
/-- Near the edge a raised free turn depends on the height. -/
theorem IsFreeTurn.edgeRaise_eq (hu : IsFreeTurn P φ u c r) {x : N} (hx : P.height x ≤ r) :
    edgeRaise P u c r x = -c + 2 * c * Real.smoothTransition (2 - 3 * (P.height x / r)) := by
  rw [edgeRaise, hu.eq_neg x hx]

omit [IsManifold (𝓡 3) ∞ N] in
theorem IsFreeTurn.contMDiff_edgeRaise (hu : IsFreeTurn P φ u c r) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (edgeRaise P u c r) :=
  hu.contMDiff.add (ContDiff.comp_contMDiff (g := fun b => 2 * c * Real.smoothTransition
    (2 - 3 * (b / r))) (contDiff_const.mul (Real.smoothTransition.contDiff.comp
      (contDiff_const.sub (contDiff_const.mul (contDiff_id.div_const r)))))
    P.isCompactSide.contMDiff)

/-- Where a free turn raised near the edge is whole on the sheet, it is transversal to it. -/
theorem exists_surjective_edgeRaise (hφ : P.IsSheet φ) :
    ∃ κ > (0 : ℝ), ∀ c ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ioo 0 κ, ∀ u, IsFreeTurn P φ u c r →
      ∀ x ∈ P.sheet φ, ∀ k : ℤ, edgeRaise P u c r x = k →
        Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => ((φ y).im, edgeRaise P u c r y)) x) := by
  have hh := P.isCompactSide.contMDiff
  set S : Set N := {x | Surjective
    (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, (φ y).im)) x)}
  have hS : P.rim φ ⊆ interior S := fun x hx => mem_interior_iff_mem_nhds.2
    (eventually_surjective_mfderiv_of_contMDiffOn isOpen_univ
      (hh.prodMk_space hφ.contMDiff_im).contMDiffOn (mem_univ x) (hφ.transverse x hx.1 hx.2))
  have hK : IsCompact (P.sheet φ \ interior S) := hφ.isCompact_sheet.diff isOpen_interior
  have h0 : (0 : ℝ) ∉ P.height '' (P.sheet φ \ interior S) := by
    rintro ⟨x, hx, hx0⟩
    exact hx.2 (hS ⟨hx0, hx.1.2⟩)
  obtain ⟨κ, hκ, hκS⟩ := Metric.isOpen_iff.1
    (hK.image P.continuous_height).isClosed.isOpen_compl 0 h0
  refine ⟨κ, hκ, fun c hc r hr u hu x hx k hk => ?_⟩
  rcases lt_or_ge (P.height x) r with hlt | hge
  · have hxS : x ∈ S := interior_subset (by_contra fun h => hκS (by
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_nonneg hx.1]
      exact hlt.trans hr.2) (mem_image_of_mem P.height ⟨hx, h⟩))
    set t := 2 - 3 * (P.height x / r) with ht
    have h1 := Real.smoothTransition.nonneg t
    have h2 := Real.smoothTransition.le_one t
    rw [hu.edgeRaise_eq hlt.le] at hk
    obtain rfl : k = 0 := by
      have h3 : (k : ℝ) < 1 := by nlinarith [hc.1, hc.2]
      have h4 : (-1 : ℝ) < k := by nlinarith [hc.1, hc.2]
      norm_cast at h3 h4
      omega
    have hhalf : Real.smoothTransition t = 1 / 2 := by
      rw [Int.cast_zero] at hk
      refine mul_left_cancel₀ (mul_pos two_pos hc.1).ne' ?_
      linarith
    have ht0 : 0 < t := by
      by_contra! h
      norm_num [Real.smoothTransition.zero_of_nonpos h] at hhalf
    have ht1 : t < 1 := by
      by_contra! h
      norm_num [Real.smoothTransition.one_of_one_le h] at hhalf
    have hev : (fun y => ((φ y).im, edgeRaise P u c r y)) =ᶠ[𝓝 x] fun y =>
        ((φ y).im, -c + 2 * c * Real.smoothTransition (2 - 3 * (P.height y / r))) :=
      (P.continuous_height.continuousAt.eventually (gt_mem_nhds hlt)).mono fun y hy =>
        Prod.ext rfl (hu.edgeRaise_eq (le_of_lt hy))
    rw [hev.mfderiv_eq]
    have hd := (((hasDerivAt_smoothTransition t).comp (P.height x)
      ((((hasDerivAt_id (P.height x)).div_const r).const_mul 3).const_sub 2)).const_mul
        (2 * c)).const_add (-c)
    refine surjective_mfderiv_pair_comp ((hφ.contMDiff_im x).mdifferentiableAt (by simp))
      ((hh x).mdifferentiableAt (by simp)) (surjective_mfderiv_swap_pair
        ((hφ.contMDiff_im x).mdifferentiableAt (by simp)) ((hh x).mdifferentiableAt (by simp)) hxS)
      hd ?_
    have h3 := deriv_smoothTransition_pos ht0 ht1
    have h4 := hr.1
    have h5 := hc.1
    exact (mul_neg_of_pos_of_neg (by positivity)
      (mul_neg_of_pos_of_neg h3 (neg_neg_of_pos (by positivity)))).ne
  · have hev : (fun y => ((φ y).im, edgeRaise P u c r y)) =ᶠ[𝓝 x] fun y => ((φ y).im, u y) :=
      (P.continuous_height.continuousAt.eventually (lt_mem_nhds (show 2 * r / 3 < P.height x by
        linarith [hr.1]))).mono fun y hy => Prod.ext rfl (edgeRaise_eq_self hr.1 (le_of_lt hy))
    rw [hev.mfderiv_eq]
    exact hu.crosses x hx k ((congrArg Prod.snd hev.self_of_nhds).symm.trans hk)

omit [IsManifold (𝓡 3) ∞ N] in
/-- A turn transversal to the sheet is transversal to the turned one where they cross. -/
theorem surjective_turn (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ)
    (hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u) {x : N} (hx : φ x = 1) {k : ℤ} (hk : u x = k)
    (hs : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => ((φ y).im, u y)) x)) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (u y, (Sutured.turn φ u y).im)) x) := by
  have hd {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : N → V}
      (hf : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ f) : MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) f x :=
    (hf x).mdifferentiableAt (by simp)
  have him : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (φ y).im :=
    Complex.imCLM.contDiff.contMDiff.comp hφ
  let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) x
  let B : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u x
  have hT := hasMFDerivAt_turn_im (A := A) (B := B) (hd hφ) hx hk (hd him).hasMFDerivAt
    (hd hu).hasMFDerivAt
  intro w
  obtain ⟨z, hz⟩ := hs (((show ℝ × ℝ from w).2 - 2 * π * (show ℝ × ℝ from w).1,
    (show ℝ × ℝ from w).1) : ℝ × ℝ)
  have e := (mfderiv_pair_apply (hd him) (hd hu) z).symm.trans hz
  have eA : A z = (show ℝ × ℝ from w).2 - 2 * π * (show ℝ × ℝ from w).1 := congrArg Prod.fst e
  have eB : B z = (show ℝ × ℝ from w).1 := congrArg Prod.snd e
  refine ⟨z, (mfderiv_pair_apply (hd hu) hT.mdifferentiableAt z).trans (Prod.ext eB ?_)⟩
  refine (congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L z) hT.mfderiv).trans ?_
  show A z + 2 * π * B z = _
  rw [eA, eB, sub_add_cancel]

omit [IsManifold (𝓡 3) ∞ N] in
/-- Near the edge the raised turn is not negative up to the height `r / 2`. -/
theorem IsFreeTurn.edgeRaise_nonneg_iff (hu : IsFreeTurn P φ u c r) (hc : 0 < c) (hr : 0 < r)
    {x : N} (hx : P.height x ≤ r) : 0 ≤ edgeRaise P u c r x ↔ P.height x ≤ r / 2 := by
  set t := 2 - 3 * (P.height x / r) with ht
  have h : P.height x ≤ r / 2 ↔ 1 / 2 ≤ t := by
    rw [ht, ← div_le_div_iff_of_pos_right hr, show r / 2 / r = 1 / 2 by field_simp]
    constructor <;> intro h <;> linarith
  rw [hu.edgeRaise_eq hx, h]
  constructor
  · intro h1
    by_contra! h2
    nlinarith [smoothTransition_lt_half h2]
  · intro h1
    have := Real.smoothTransition.monotone h1
    rw [smoothTransition_half] at this
    nlinarith

variable [T2Space N] [SigmaCompactSpace N]

/-- A sheet has the Euler characteristic of its parts where a raised turn is not positive and where
the free turn is not negative, as what is left is a collar. -/
theorem IsFreeTurn.hasEulerChar_sheet (hu : IsFreeTurn P φ u c r) (hc : 0 < c) (hr : 0 < r)
    {f : N → ℂ} (hf : P.IsSheet f)
    (htr : ∀ x ∈ P.sheet f, edgeRaise P u c r x = 0 → Surjective
      (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (edgeRaise P u c r y, (f y).im)) x))
    (h0 : HasEulerChar ↥(P.sheet f ∩ {x | P.height x ≤ r / 2}) 0) {a b : ℤ}
    (ha : HasEulerChar ↥(P.sheet f ∩ {x | edgeRaise P u c r x ≤ 0}) a)
    (hb : HasEulerChar ↥(P.sheet f ∩ {x | 0 ≤ u x}) b) : HasEulerChar (P.sheet f) (a + b) := by
  have hraise := hu.contMDiff_edgeRaise
  have hneg : ∀ x, P.height x ≤ r → u x < 0 := fun x hx => by linarith [hu.eq_neg x hx]
  have hsplit : P.sheet f ∩ {x | 0 ≤ edgeRaise P u c r x} =
      (P.sheet f ∩ {x | P.height x ≤ r / 2}) ∪ (P.sheet f ∩ {x | 0 ≤ u x}) := by
    rw [← inter_union_distrib_left]
    refine Set.ext fun x => and_congr_right fun _ => ?_
    show 0 ≤ edgeRaise P u c r x ↔ P.height x ≤ r / 2 ∨ 0 ≤ u x
    rcases le_or_gt (P.height x) r with h | h
    · rw [hu.edgeRaise_nonneg_iff hc hr h, or_iff_left (hneg x h).not_ge]
    · rw [edgeRaise_eq_self hr (by linarith), or_iff_right (by linarith)]
  have hB : HasEulerChar ↥(P.sheet f ∩ {x | 0 ≤ edgeRaise P u c r x}) b := by
    rw [hsplit, ← zero_add b]
    refine IsLevelSplit.hasEulerChar_of_disjoint
      (hf.isCompact_sheet.inter_right (isClosed_le P.continuous_height continuous_const))
      (hf.isCompact_sheet.inter_right (isClosed_le continuous_const hu.contMDiff.continuous))
      (disjoint_left.2 fun x hx hx' => (hneg x ?_).not_ge hx'.2) h0 hb
    linarith [show P.height x ≤ r / 2 from hx.2]
  refine IsLevelSplit.hasEulerChar (O := {x | 0 < P.height x} ∩ {x | 0 < (f x).re})
    (G := fun x => (f x).im) (s := edgeRaise P u c r)
    ⟨(isOpen_lt continuous_const P.continuous_height).inter
      (isOpen_lt continuous_const (Complex.continuous_re.comp hf.contMDiff.continuous)),
      hf.contMDiff_im, hraise, hf.isCompact_sheet,
      hf.isCompact_sheet.isClosed.inter (isClosed_le hraise.continuous continuous_const),
      hf.isCompact_sheet.isClosed.inter (isClosed_le continuous_const hraise.continuous), ?_,
      fun x hx => ⟨hx.1.1.1.lt_of_ne fun h => ?_, by simp [hx.1.1.2]⟩,
      fun x hx => ⟨fun h => by simp [h.2], fun h =>
        ⟨le_of_lt hx.1, hf.eq_one_of_im_eq_zero (le_of_lt hx.1) h (le_of_lt hx.2)⟩⟩,
      fun x _ hx => ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩,
      fun x _ hx => ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩,
      fun x hx => htr x hx.1.1 (le_antisymm hx.1.2 hx.2.2)⟩ ha hB
  · rw [← inter_union_distrib_left]
    exact inter_eq_left.2 fun x _ => le_total (edgeRaise P u c r x) 0
  · have h1 : edgeRaise P u c r x = 0 := le_antisymm hx.1.2 hx.2.2
    rw [hu.edgeRaise_eq (h.symm.trans_le hr.le), ← h, zero_div, mul_zero, sub_zero,
      Real.smoothTransition.one_of_one_le one_le_two] at h1
    linarith

omit [SigmaCompactSpace N] in
/-- The collars of a sheet and of the sheet turned by a raised free turn have Euler characteristic
zero. -/
theorem exists_hasEulerChar_collar (hφ : P.IsSheet φ) :
    ∃ s₀ > (0 : ℝ), ∀ c ∈ Ioo 0 s₀, ∀ r ∈ Ioo 0 s₀, ∀ u, IsFreeTurn P φ u c r →
      HasEulerChar ↥(P.sheet φ ∩ {x | P.height x ≤ r / 2}) 0 ∧
      HasEulerChar
        ↥(P.sheet (Sutured.turn φ (edgeRaise P u c r)) ∩ {x | P.height x ≤ r / 2}) 0 := by
  obtain ⟨s, hs, hgraph⟩ := exists_hasEulerChar_edgeGraph hφ
  refine ⟨min (s / (2 * π)) (1 / 4), lt_min (by positivity) (by norm_num), fun c hc r hr u hu => ?_⟩
  have hrs : r / 2 < s := by
    have h1 : s / (2 * π) ≤ s := div_le_self hs.le (by linarith [Real.pi_gt_three])
    linarith [hr.1, hr.2.trans_le (min_le_left _ _)]
  have hr0 := hr.1
  constructor
  · rw [show P.sheet φ ∩ {x | P.height x ≤ r / 2} =
      {x | 0 < (φ x).re ∧ P.height x ∈ Icc 0 (r / 2) ∧ (φ x).im = 0} from Set.ext fun x =>
        ⟨fun h => ⟨by simp [h.1.2], ⟨h.1.1, h.2⟩, by simp [h.1.2]⟩, fun h =>
          ⟨⟨h.2.1.1, hφ.eq_one_of_im_eq_zero h.2.1.1 h.2.2 h.1.le⟩, h.2.1.2⟩⟩]
    exact hgraph (fun _ => 0) 0 (r / 2) continuousOn_const le_rfl (by linarith) hrs
      fun _ _ => by simpa using hs
  set g : ℝ → ℝ := fun t => 2 * π * (-c + 2 * c * Real.smoothTransition (2 - 3 * (t / r)))
  have hg : Continuous g := by
    have := Real.smoothTransition.continuous
    fun_prop
  have hgc : ∀ t, |g t| ≤ 2 * π * c := fun t => by
    have h1 := Real.smoothTransition.nonneg (2 - 3 * (t / r))
    have h2 := Real.smoothTransition.le_one (2 - 3 * (t / r))
    rw [abs_mul, abs_of_pos Real.two_pi_pos]
    refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) Real.two_pi_pos.le <;> nlinarith [hc.1]
  have hcos : ∀ t, 0 < Real.cos (g t) := fun t => by
    have h1 := abs_le.1 (hgc t)
    have h2 := hc.2.trans_le (min_le_right _ _)
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩ <;> nlinarith [Real.pi_pos]
  rw [show P.sheet (Sutured.turn φ (edgeRaise P u c r)) ∩ {x | P.height x ≤ r / 2} =
      {x | 0 < (φ x).re ∧ P.height x ∈ Icc 0 (r / 2) ∧ (φ x).im = -Real.sin (g (P.height x))} from
        Set.ext fun x => ?_]
  · refine hgraph (fun t => -Real.sin (g t)) 0 (r / 2)
      (Real.continuous_sin.comp hg).neg.continuousOn le_rfl (by linarith) hrs fun t _ => ?_
    rw [abs_neg]
    refine (Real.abs_sin_le_abs.trans (hgc t)).trans_lt ?_
    rw [mul_comm, ← lt_div_iff₀ Real.two_pi_pos]
    exact hc.2.trans_le (min_le_left _ _)
  · have hexp : ∀ θ : ℝ, (Circle.exp (-θ) : ℂ).re = Real.cos θ ∧
        (Circle.exp (-θ) : ℂ).im = -Real.sin θ := fun θ => by
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg,
        Real.sin_neg]
      exact ⟨rfl, rfl⟩
    have hone : P.height x ≤ r / 2 → (Sutured.turn φ (edgeRaise P u c r) x = 1 ↔
        φ x = (Circle.exp (-g (P.height x)) : ℂ)) := fun hx => by
      rw [Sutured.turn, hu.edgeRaise_eq (by linarith), Circle.exp_neg, Circle.coe_inv]
      exact mul_eq_one_iff_eq_inv₀ (Circle.coe_ne_zero _)
    constructor
    · rintro ⟨⟨h0, h1⟩, hx⟩
      have h2 := (hone hx).1 h1
      exact ⟨by rw [h2, (hexp _).1]; exact hcos _, ⟨h0, hx⟩, by rw [h2, (hexp _).2]⟩
    · rintro ⟨h0, h1, h2⟩
      refine ⟨⟨h1.1, (hone h1.2).2 (Complex.ext ?_ (h2.trans (hexp _).2.symm))⟩, h1.2⟩
      rw [(hexp _).1]
      have h3 := Complex.normSq_apply (φ x)
      rw [Complex.normSq_eq_norm_sq, hφ.norm_eq_one x h1.1, h2] at h3
      have h4 := hcos (P.height x)
      nlinarith [Real.sin_sq_add_cos_sq (g (P.height x))]

end FurtherTheorems.ZeroSurgery

end
