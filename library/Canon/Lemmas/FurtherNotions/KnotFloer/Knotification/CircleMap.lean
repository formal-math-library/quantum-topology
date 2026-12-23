/-
Circle-valued maps on the complement of a link with two components joined.
-/
import Canon.Lemmas.Knot.SmallMeridian
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.LinkNeck
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.TubeFeet
import Canon.Lemmas.Topology.CircleAxis
import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# Circle-valued maps and joined components

A map to the circle off an oriented link that has degree one on the meridians gives such a map when
two components of the link are joined through a one-handle: in the two balls where the handle is
attached the map is the angle about the link, up to a factor with a logarithm, and the two angles
agree through the handle.

## Main results

* `FurtherNotions.KnotFloer.JoinsComponents.exists_turnsOnce`: the map off the link with two components
  joined.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter Function Manifold
open Jordan (dir)

noncomputable section

namespace FurtherNotions.KnotFloer

open FurtherProofs.RibbonDiagrams

private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The point of three-space with given coordinates of a solid torus. -/
def footPoint (j : Bool) : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => !₂[(bif j then 1 else -1) * p.1, p.2.re, -p.2.im]
      map_add' := fun p q => by
        ext k
        fin_cases k <;> simp <;> ring
      map_smul' := fun r p => by
        ext k
        fin_cases k <;> simp
        ring }

theorem footPoint_apply (j : Bool) (p : ℝ × ℂ) :
    footPoint j p = !₂[(bif j then 1 else -1) * p.1, p.2.re, -p.2.im] := rfl

theorem footCoord_footPoint (j : Bool) (p : ℝ × ℂ) : footCoord j (footPoint j p) = p := by
  rw [footCoord_apply, footPoint_apply]
  cases j <;> exact Prod.ext (by simp) (Complex.ext (by simp) (by simp))

/-- The coordinates are positive if the first axis runs against the core, and negative otherwise. -/
theorem preservesAt_footPoint (j : Bool) (p : ℝ × ℂ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).PreservesAt
      (bif j then -Manifold.Orientation.euclidean 3 else Manifold.Orientation.euclidean 3)
      (footPoint j) p := by
  have h := preservesAt_footCoord j (footPoint j p)
  have h1 : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)
      (footCoord j ∘ footPoint j) p := by
    rw [show footCoord j ∘ footPoint j = id from funext (footCoord_footPoint j)]
    exact Manifold.Orientation.preservesAt_id _ _
  refine Manifold.Orientation.PreservesAt.of_comp_left (g := footCoord j) ?_ h1
    (footCoord j).mdifferentiableAt (footPoint j).mdifferentiableAt
  cases j
  · exact h
  · exact Manifold.Orientation.preservesAt_neg_left_iff.2 h

variable {M N : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {l : ℕ}
  {i : N → M} {G : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → N}
  {b : Bool → EuclideanSpace ℝ (Fin 3) → M} {a : Bool → Fin (l + 1)}
  {L : Knot.Link (𝓡 3) M (l + 1)} {L' : Knot.Link (𝓡 3) N l} {o : Manifold.Orientation (𝓡 3) M}

/-- Small loops about the axis of a ball are meridians of the link. -/
theorem IsLinkNeck.eventually_winding_eq (h : IsLinkNeck i G b a L L')
    (ho : ∀ j, ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (Manifold.Orientation.euclidean 3).PreservesAt (bif j then -o else o) (b j) y)
    {T : Knot.Tube L} (hT : T.PreservesOrientation o) {u : M → Circle} (hu : T.TurnsOnce u)
    (j : Bool) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), Circle.winding (fun w => u (b j (footPoint true (0, w)))) 0 r = 1 := by
  obtain ⟨s, hs, hdir⟩ := h.centre j
  have h0 : (0 : E3) ∈ ball (0 : E3) 1 := mem_ball_self one_pos
  have hp0 : footPoint j 0 = 0 := map_zero _
  have hbs : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (b j) (footPoint j 0) := by
    rw [hp0]
    exact (h.contMDiffOn_ball j).contMDiffAt (isOpen_ball.mem_nhds h0)
  have hps : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (footPoint j) 0 := (footPoint j).contMDiff.contMDiffAt
  have hΦ : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (b j ∘ footPoint j) 0 := hbs.comp 0 hps
  have hor : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).PreservesAt o (b j ∘ footPoint j) 0 := by
    have h1 := preservesAt_footPoint j 0
    have h2 := ho j 0 h0
    rw [← hp0] at h2
    refine Manifold.Orientation.PreservesAt.comp ?_ h1 (hbs.mdifferentiableAt (by simp))
      (hps.mdifferentiableAt (by simp))
    cases j
    · exact h2
    · exact Manifold.Orientation.preservesAt_neg_left_iff.2 h2
  have hball : ∀ᶠ p : ℝ × ℂ in 𝓝 0, footPoint j p ∈ ball (0 : E3) 1 :=
    (footPoint j).continuous.continuousAt.eventually_mem (by
      rw [hp0]
      exact ball_mem_nhds _ one_pos)
  have hax : Tendsto (fun t : ℝ => ((t, 0) : ℝ × ℂ)) (𝓝 0) (𝓝 0) :=
    (show Continuous fun t : ℝ => ((t, 0) : ℝ × ℂ) by fun_prop).tendsto 0
  obtain ⟨φ, rfl, hφ1, hφ⟩ := T.exists_parameter hΦ (by
    obtain ⟨A, hA, -⟩ := hor
    exact funext hA ▸ A.injective) (c := a j) (s := s)
    (by rw [comp_apply, hp0, hs]) (by
      filter_upwards [hax.eventually hball] with t ht
      exact (h.ball_mem_link j _ ht).2 (by simp [footPoint_apply]))
  -- the link runs along the axis in its direction
  have hpos : 0 < deriv φ 0 := by
    refine lt_of_le_of_ne (not_lt.1 fun hneg => ?_) hφ1.symm
    have h1 : Tendsto φ (𝓝[<] 0) (𝓝[>] (φ 0)) := by
      refine tendsto_nhdsWithin_iff.2
        ⟨(differentiableAt_of_deriv_ne_zero hφ1).continuousAt.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [nhdsWithin_le_nhds (eventually_nhdsWithin_sign_eq_of_deriv_neg
        (f := fun t => φ t - φ 0) (x₀ := 0) (by rwa [deriv_sub_const]) (sub_self _)),
        self_mem_nhdsWithin] with t ht ht0
      rw [sign_pos (sub_pos.2 ht0 : (0 : ℝ) < 0 - t), sign_eq_one_iff, sub_pos] at ht
      exact ht
    refine (?_ : ∀ᶠ t : ℝ in 𝓝[<] 0, False).exists.elim fun _ => id
    filter_upwards [h1.eventually hdir, nhdsWithin_le_nhds hφ, self_mem_nhdsWithin,
      nhdsWithin_le_nhds (hax.eventually hball)] with t ⟨y, hy, hyL, hy0⟩ ht ht0 htb
    obtain rfl := h.injOn_ball j htb hy (ht.trans hyL)
    rw [footPoint_apply] at hy0
    cases j <;> simp at hy0 <;> linarith [mem_Iio.1 ht0]
  filter_upwards [T.eventually_winding_eq hT hu.continuousOn hΦ hor hpos hφ] with r hr
  rw [hu.winding_eq_one] at hr
  refine Eq.trans ?_ hr
  congr 1
  ext1 w
  simp [footPoint_apply]

variable [T2Space N]

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] in
/-- The middle part of a neck is closed. -/
private theorem isClosed_image_Icc (h : IsNeck i G b) {δ : ℝ} (hδ : δ < 1) :
    IsClosed (G '' (Icc (-δ) δ ×ˢ univ)) :=
  ((isCompact_Icc.prod isCompact_univ).image_of_continuousOn (h.contMDiffOn_neck.continuousOn.mono
    (Set.prod_mono (Icc_subset_Ioo (neg_lt_neg hδ) hδ) le_rfl))).isClosed

variable [IsManifold (𝓡 3) ∞ N]

omit [IsManifold (𝓡 3) ∞ M] in
/-- A map to the circle off the link `L` which is in both balls the angle about the axis, up to a
factor with a logarithm, extends over the neck to a map off the link `L'`. -/
theorem IsLinkNeck.exists_extension (h : IsLinkNeck i G b a L L') {u : M → Circle}
    (hu : ContinuousOn u L.carrierᶜ) {ζ : E3 →L[ℝ] ℂ} (hζ : ∀ y, ζ y = 0 → y 1 = 0 ∧ y 2 = 0)
    {f : Bool → E3 → ℝ} (hf : ∀ j, ContinuousOn (f j) {y ∈ ball 0 1 | ζ y ≠ 0})
    (hfu : ∀ j, ∀ y ∈ ball 0 1, ζ y ≠ 0 → u (b j y) = dir (ζ y) * Circle.exp (f j y)) {δ : ℝ}
    (hδ : δ ∈ Ioo (0 : ℝ) 1) : ∃ u' : N → Circle, ContinuousOn u' L'.carrierᶜ ∧
      ∀ x ∉ L'.carrier, x ∉ G '' (Icc (-δ) δ ×ˢ univ) → u' x = u (i x) := by
  classical
  let A : Set (ℝ × sphere (0 : E3) 1) := Ioo (-1) 1 ×ˢ univ
  let χ : ℝ → ℝ := fun s => min 1 (max 0 (2 * |s| / δ - 1))
  let g : ℝ × sphere (0 : E3) 1 → Circle := fun p =>
    dir (ζ p.2) * Circle.exp (χ p.1 * f (decide (0 < p.1)) (|p.1| • (p.2 : E3)))
  have : Nonempty (ℝ × sphere (0 : E3) 1) := ⟨(0, ⟨EuclideanSpace.single 0 1, by simp⟩)⟩
  let u' : N → Circle := fun x => if x ∈ G '' A then g (invFunOn G A x) else u (i x)
  have hG (p : ℝ × sphere (0 : E3) 1) (hp : p ∈ A) : u' (G p) = g p := by
    rw [show u' (G p) = g (invFunOn G A (G p)) from if_pos (mem_image_of_mem _ hp),
      h.injOn_neck.leftInvOn_invFunOn hp]
  have hmem (s : ℝ) (hs : |s| < 1) (hs0 : s ≠ 0) (v : sphere (0 : E3) 1) (hv : ζ v ≠ 0) :
      |s| • (v : E3) ∈ {y ∈ ball (0 : E3) 1 | ζ y ≠ 0} := by
    constructor
    · rwa [mem_ball_zero_iff, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs, abs_abs]
    · rw [map_smul]
      exact smul_ne_zero (abs_ne_zero.2 hs0) hv
  have hζv (s : ℝ) (hs : s ∈ Ioo (-1 : ℝ) 1) (v : sphere (0 : E3) 1) (hx : G (s, v) ∉ L'.carrier) :
      ζ v ≠ 0 := fun hv => hx ((h.neck_mem_carrier_iff hs v).2 (hζ _ hv))
  -- off the middle part of the neck nothing has changed
  have hout (x : N) (hx : x ∉ L'.carrier) (hx' : x ∉ G '' (Icc (-δ) δ ×ˢ univ)) :
      u' x = u (i x) := by
    by_cases hxA : x ∈ G '' A
    · obtain ⟨⟨s, v⟩, hs, rfl⟩ := hxA
      have hsδ : δ < |s| := by
        by_contra! hle
        exact hx' ⟨(s, v), ⟨abs_le.1 hle, mem_univ _⟩, rfl⟩
      have hv := hζv s hs.1 v hx
      have hs0 : s ≠ 0 := fun h0 => by
        rw [h0, abs_zero] at hsδ
        exact hsδ.not_gt hδ.1
      have hχ : χ s = 1 := by
        have : 1 ≤ |s| / δ := (one_le_div hδ.1).2 hsδ.le
        refine min_eq_left (le_max_of_le_right ?_)
        rw [mul_div_assoc]
        linarith
      have hi : i (G (s, v)) = b (decide (0 < s)) (|s| • (v : E3)) := by
        rcases hs0.lt_or_gt with h0 | h0
        · rw [decide_eq_false h0.not_gt, abs_of_neg h0,
            ← (h.apply_neck (-s) ⟨by linarith, by linarith [hs.1.1]⟩ v).2, neg_neg]
        · rw [decide_eq_true h0, abs_of_pos h0, (h.apply_neck s ⟨h0, hs.1.2⟩ v).1]
      have hm := hmem s (abs_lt.2 hs.1) hs0 v hv
      rw [hG _ hs, hi, hfu _ _ hm.1 hm.2]
      show dir (ζ v) * Circle.exp (χ s * _) = _
      rw [hχ, one_mul, map_smul, Complex.real_smul]
      congr 1
      conv_rhs => rw [← Jordan.norm_mul_dir hv, ← mul_assoc, ← Complex.ofReal_mul]
      exact (Jordan.dir_ofReal_mul (mul_pos (abs_pos.2 hs0) (norm_pos_iff.2 hv)) _).symm
    · exact if_neg hxA
  refine ⟨u', fun x hx => ContinuousAt.continuousWithinAt ?_, hout⟩
  by_cases hxA : x ∈ G '' A
  · obtain ⟨⟨s, v⟩, hs, rfl⟩ := hxA
    have hv := hζv s hs.1 v hx
    rw [ContinuousAt, ← (h.isLocalDiffeomorphAt hs.1 v).map_nhds_eq', tendsto_map'_iff, hG _ hs]
    refine Tendsto.congr' (f₁ := g) ?_ ?_
    · filter_upwards [prod_mem_nhds (isOpen_Ioo.mem_nhds hs.1) univ_mem] with p hp
      exact (hG p hp).symm
    have hdir : Tendsto (fun p : ℝ × sphere (0 : E3) 1 => dir (ζ p.2)) (𝓝 (s, v)) (𝓝 (dir (ζ v))) :=
      (Jordan.continuousOn_dir.continuousAt (isOpen_compl_singleton.mem_nhds hv)).tendsto.comp
        ((by fun_prop : Continuous fun p : ℝ × sphere (0 : E3) 1 => ζ p.2).tendsto (s, v))
    by_cases hs0 : s = 0
    · subst hs0
      have h0 : ∀ᶠ p : ℝ × sphere (0 : E3) 1 in 𝓝 (0, v), g p = dir (ζ p.2) := by
        have h1 : Continuous fun p : ℝ × sphere (0 : E3) 1 => |p.1| := by fun_prop
        filter_upwards [(h1.tendsto (0, v)).eventually_lt_const (u := δ / 2) (by
          simpa using hδ.1)] with p hp
        have hχ : χ p.1 = 0 := by
          have : |p.1| / δ < 1 / 2 := by
            rw [div_lt_iff₀ hδ.1]
            linarith
          have h2 : max 0 (2 * |p.1| / δ - 1) = 0 := max_eq_left (by
            rw [mul_div_assoc]
            linarith)
          show min 1 (max 0 (2 * |p.1| / δ - 1)) = 0
          rw [h2, min_eq_right zero_le_one]
        show dir (ζ p.2) * Circle.exp (χ p.1 * _) = _
        rw [hχ, zero_mul, Circle.exp_zero, mul_one]
      rw [h0.self_of_nhds]
      exact hdir.congr' (h0.mono fun _ h => h.symm)
    · have hm := hmem s (abs_lt.2 hs.1) hs0 v hv
      have hfc := (hf (decide (0 < s))).continuousAt
        ((isOpen_ball.inter (isOpen_ne_fun ζ.continuous continuous_const)).mem_nhds hm)
      have h1 : Tendsto (fun p : ℝ × sphere (0 : E3) 1 => f (decide (0 < s)) (|p.1| • (p.2 : E3)))
          (𝓝 (s, v)) (𝓝 (f (decide (0 < s)) (|s| • (v : E3)))) :=
        hfc.tendsto.comp ((by fun_prop : Continuous fun p : ℝ × sphere (0 : E3) 1 =>
          |p.1| • (p.2 : E3)).tendsto (s, v))
      have h2 : Tendsto (fun p : ℝ × sphere (0 : E3) 1 => χ p.1) (𝓝 (s, v)) (𝓝 (χ s)) :=
        (by fun_prop : Continuous fun p : ℝ × sphere (0 : E3) 1 => χ p.1).tendsto (s, v)
      refine (hdir.mul ((Circle.exp.continuous.tendsto _).comp (h2.mul h1))).congr' ?_
      have h3 : ∀ᶠ p : ℝ × sphere (0 : E3) 1 in 𝓝 (s, v), decide (0 < p.1) = decide (0 < s) := by
        rcases lt_or_gt_of_ne hs0 with h0 | h0
        · filter_upwards [continuousAt_fst.eventually_lt_const h0] with p hp
          simp [h0.not_gt, hp.not_gt]
        · filter_upwards [continuousAt_fst.eventually_const_lt h0] with p hp
          simp [h0, hp]
      filter_upwards [h3] with p hp
      simp only [g, hp, comp_apply]
  · have hx' : x ∉ G '' (Icc (-δ) δ ×ˢ univ) := fun hx' => hxA (image_mono (Set.prod_mono
      (Icc_subset_Ioo (neg_lt_neg hδ.2) hδ.2) le_rfl) hx')
    have hc := isClosed_image_Icc h.toIsNeck hδ.2
    have hm : x ∉ G '' ({0} ×ˢ univ) := fun hm => hx' (image_mono (Set.prod_mono
      (singleton_subset_iff.2 (mem_Icc.2 ⟨by linarith [hδ.1], hδ.1.le⟩)) le_rfl) hm)
    have hix : i x ∉ L.carrier := fun hi => hx (h.carrier_eq ▸ subset_closure ⟨hi, hm⟩)
    have hic : ContinuousAt i x := (h.isLocalDiffeomorphOn ⟨x, hm⟩).contMDiffAt.continuousAt
    rw [ContinuousAt, hout x hx hx']
    refine ((hu.continuousAt (L.isClosed_carrier.isOpen_compl.mem_nhds hix)).tendsto.comp
      hic.tendsto).congr' ?_
    filter_upwards [L'.isClosed_carrier.isOpen_compl.mem_nhds hx, hc.isOpen_compl.mem_nhds hx'] with
      y hy hy'
    exact (hout y hy hy').symm

/-- **Joined components.**  If a map to the circle turns once about an oriented link, so does one
about the link with two components joined through a one-handle. -/
theorem JoinsComponents.exists_turnsOnce {o' : Manifold.Orientation (𝓡 3) N}
    (h : JoinsComponents o L o' L') {T : Knot.Tube L} (hT : T.PreservesOrientation o)
    {u : M → Circle} (hu : T.TurnsOnce u) {T' : Knot.Tube L'} (hT' : T'.PreservesOrientation o') :
    ∃ u', T'.TurnsOnce u' := by
  obtain ⟨i, G, b, a, hn, hi, hb⟩ := h.exists_isLinkNeck_preservesAt
  let ζ : E3 →L[ℝ] ℂ := (ContinuousLinearMap.snd ℝ ℝ ℂ).comp (footCoord true)
  let σ : ℂ →L[ℝ] E3 := (footPoint true).comp (ContinuousLinearMap.inr ℝ ℝ ℂ)
  have hζ (y : E3) : ζ y = 0 ↔ y 1 = 0 ∧ y 2 = 0 := by
    show (⟨y 1, -y 2⟩ : ℂ) = 0 ↔ _
    simp [Complex.ext_iff]
  have hζσ (w : ℂ) : ζ (σ w) = w := congrArg Prod.snd (footCoord_footPoint true (0, w))
  have hσ (w : ℂ) : ‖σ w‖ ≤ ‖w‖ := by
    show ‖footPoint true (0, w)‖ ≤ ‖w‖
    rw [footPoint_apply, EuclideanSpace.norm_eq, Fin.sum_univ_three, Complex.norm_eq_sqrt_sq_add_sq]
    simp
  have hf (j : Bool) : ∃ f : E3 → ℝ, ContinuousOn f {y ∈ ball 0 1 | ζ y ≠ 0} ∧
      ∀ y ∈ ball 0 1, ζ y ≠ 0 → u (b j y) = dir (ζ y) * Circle.exp (f y) := by
    obtain ⟨r, hr1, hr⟩ := ((hn.eventually_winding_eq hb hT hu j).and
      (Ioo_mem_nhdsGT one_pos)).exists
    refine Circle.exists_eq_dir_mul_exp ζ σ hζσ hσ hr (hu.continuousOn.comp
      ((hn.contMDiffOn_ball j).continuousOn.mono fun y hy => hy.1) fun y hy hy' => hy.2 ?_) hr1
    exact (hζ y).2 ((hn.ball_mem_link j y hy.1).1 hy')
  choose f hfc hfu using hf
  -- a point on each component off the middle sphere
  have hc (c : Fin l) : ∃ t, L' c t ∉ G '' ({0} ×ˢ univ) := by
    have h1 : L' c 0 ∈ closure (i ⁻¹' L.carrier \ G '' ({0} ×ˢ univ)) :=
      hn.carrier_eq ▸ mem_iUnion.2 ⟨c, 0, rfl⟩
    have h2 : IsClosed (⋃ j ∈ ({c}ᶜ : Set (Fin l)), range (L' j)) :=
      (toFinite _).isClosed_biUnion fun j _ => (L'.range_eq_image_Icc j ▸
        isCompact_Icc.image (L'.contMDiff j).continuous).isClosed
    obtain ⟨x, hx, hx'⟩ := mem_closure_iff.1 h1 _ h2.isOpen_compl fun h3 => by
      obtain ⟨j, hj, t, ht⟩ := mem_iUnion₂.1 h3
      exact hj (L'.injective ht).1
    obtain ⟨j, t, rfl⟩ := mem_iUnion.1 (hn.carrier_eq.ge (subset_closure hx'))
    obtain rfl : j = c := by_contra fun hj => hx (mem_biUnion hj (mem_range_self t))
    exact ⟨t, hx'.2⟩
  choose t ht using hc
  obtain ⟨δ, hδ, hδ1⟩ : ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ c, L' c (t c) ∉ G '' (Icc (-δ) δ ×ˢ univ) := by
    have h1 (c : Fin l) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), L' c (t c) ∉ G '' (Icc (-δ) δ ×ˢ univ) := by
      by_cases hG : L' c (t c) ∈ G '' (Ioo (-1) 1 ×ˢ univ)
      · obtain ⟨⟨s, v⟩, hs, hsv⟩ := hG
        have hs0 : s ≠ 0 := fun h0 => ht c ⟨(s, v), ⟨h0, mem_univ _⟩, hsv⟩
        filter_upwards [Ioo_mem_nhdsGT (lt_min (abs_pos.2 hs0) one_pos)] with δ hδ
        rintro ⟨q, hq, hqc⟩
        have hδ1 : δ < 1 := hδ.2.trans_le (min_le_right _ _)
        obtain rfl := hn.injOn_neck ⟨⟨by linarith [hq.1.1], hq.1.2.trans_lt hδ1⟩, mem_univ _⟩ hs
          (hqc.trans hsv.symm)
        exact (abs_le.2 hq.1).not_gt (hδ.2.trans_le (min_le_left _ _))
      · filter_upwards [Ioo_mem_nhdsGT one_pos] with δ hδ hq
        exact hG (image_mono (Set.prod_mono (Icc_subset_Ioo (neg_lt_neg hδ.2) hδ.2) le_rfl) hq)
    obtain ⟨δ, h2, h3⟩ := ((eventually_all.2 h1).and (Ioo_mem_nhdsGT one_pos)).exists
    exact ⟨δ, h3, h2⟩
  obtain ⟨u', hu', hu'i⟩ := hn.exists_extension hu.continuousOn (fun y => (hζ y).1) hfc hfu hδ
  refine ⟨u', hu', fun c s => ?_⟩
  obtain ⟨c', φ, hφ, hφL⟩ := hn.direction c (t c) (ht c)
  let P : ℝ × ℂ → ℝ × ℂ := fun p => (t c, 0) + p
  have hPs : ContMDiff 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ P :=
    (by fun_prop : ContDiff ℝ ∞ P).contMDiff
  have hPt (x : ℝ) : T' c (P (x, 0)) = L' c (t c + x) := by
    rw [← T'.core]
    simp [P]
  have hx : T' c (P 0) ∉ G '' ({0} ×ˢ univ) := by
    rw [show P 0 = P (0, 0) from rfl, hPt, add_zero]
    exact ht c
  have his : ContMDiffAt (𝓡 3) (𝓡 3) ∞ i (T' c (P 0)) :=
    (hn.isLocalDiffeomorphOn ⟨_, hx⟩).contMDiffAt
  have hTs := (T'.contMDiff_self c).comp hPs
  have hor : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).PreservesAt o (i ∘ T' c ∘ P) 0 := by
    refine Manifold.Orientation.PreservesAt.comp (f := T' c ∘ P) (hi _ hx) ((hT' c _).comp ?_
      ((T'.contMDiff_self c _).mdifferentiableAt (by simp)) (hPs.mdifferentiableAt (by simp)))
      (his.mdifferentiableAt (by simp)) (hTs.mdifferentiableAt (by simp))
    have hP : fderiv ℝ P 0 = .id ℝ _ := ((hasFDerivAt_id (0 : ℝ × ℂ)).const_add _).fderiv
    exact (Manifold.exists_linearEquiv_mfderiv_map_eq_iff P 0 _ _).2 (Or.inl ⟨by simp [hP], rfl⟩)
  have h1 := T.eventually_winding_eq hT hu.continuousOn (his.comp 0 (hTs 0)) hor (c := c')
    (φ := fun x => φ (t c + x)) (by simpa [deriv_comp_const_add] using hφ) (by
      have h2 : Tendsto (fun x => t c + x) (𝓝 0) (𝓝 (t c)) :=
        (by fun_prop : Continuous fun x => t c + x).tendsto' _ _ (add_zero _)
      filter_upwards [h2.eventually hφL] with x hx
      rw [← hx, ← hPt]
      rfl)
  have hcl := isClosed_image_Icc hn.toIsNeck hδ.2
  have h3 : ∀ᶠ w : ℂ in 𝓝 0, T' c (t c, w) ∉ G '' (Icc (-δ) δ ×ˢ univ) := by
    refine (((T'.continuous c).comp (by fun_prop : Continuous fun w : ℂ => (t c, w))).tendsto
      0).eventually (hcl.isOpen_compl.mem_nhds ?_)
    rw [comp_apply, T'.core]
    exact hδ1 c
  obtain ⟨ε, hε, hεw⟩ := Metric.eventually_nhds_iff.1 h3
  obtain ⟨r, hr1, hr⟩ := (h1.and (Ioo_mem_nhdsGT hε)).exists
  rw [hu.winding_eq_one] at hr1
  rw [T'.winding_eq hu' c s (t c) one_pos hr.1, ← hr1]
  refine Circle.winding_congr hr.1.le fun w hw => ?_
  rw [hu'i _ (fun h4 => ?_) (hεw (by rw [mem_sphere.1 hw]; exact hr.2))]
  · simp [P]
  · exact T'.mem_complement c (t c) (ne_of_mem_sphere hw hr.1.ne') h4

end FurtherNotions.KnotFloer
