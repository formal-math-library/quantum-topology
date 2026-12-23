/-
The relative two-cocycle of a loop of the surface of a branched double cover.
-/
import Canon.Lemmas.GordonLitherland.Branched.CutCocycle
import Canon.Lemmas.GordonLitherland.Branched.DiscClass
import Canon.Lemmas.GordonLitherland.Branched.PushedCochainMap
import Canon.Lemmas.GordonLitherland.Branched.SheetChains
import Canon.Lemmas.GordonLitherland.Branched.ShellCycles

/-!
# The pushed cochain

For a loop `b` of the open surface the winding cochain of the solid angle of `b`, read through
the push along the normals, is a cocycle on the part of the cover beyond a radius `r` outside the
sheet `0` over the core.  So it gives a two-cocycle of the cover relative to the part beyond `r`,
whose value on the lift to the sheet `1` of a disc over a curve off the surface is the linking
number of `b` with the curve.

## Main results

* `Knot.GordonLitherland.BranchFrame.exists_relativeCocycle_linkingNumber`.
-/

open scoped Topology InnerProductSpace ContDiff
open Set Metric Filter AlgebraicTopology SingularSimplex

noncomputable section

namespace Knot.GordonLitherland

namespace BranchFrame

variable {M : Type} [TopologicalSpace M] {F C : Set E3} {f : E3 → ℝ} {π : M → E4}
  (D : BranchFrame F C f π)

/-- The radial bound of the tube and of the outside of the ball of radius `r`. -/
def shellBound (c r : ℝ) (u : E4) : ℝ :=
  if u 3 = 1 then r else min r (c + (1 - c) * (infDist (stereoProj u) F / D.δ))

/-- The bound lies in `[0, r]`. -/
theorem shellBound_mem {c r : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) (hr : 0 ≤ r) (u : E4) :
    D.shellBound c r u ∈ Icc 0 r := by
  rw [shellBound]
  split_ifs
  · exact ⟨hr, le_rfl⟩
  · exact ⟨le_min hr (add_nonneg hc (mul_nonneg (sub_nonneg.2 hc1)
      (div_nonneg infDist_nonneg D.retraction.pos.le))), min_le_left _ _⟩

/-- Far from the surface the bound is `r`. -/
theorem shellBound_eq_of_le {c r : ℝ} (hc1 : c ≤ 1) (hr : r ≤ 1) {u : E4}
    (h : D.δ ≤ infDist (stereoProj u) F) : D.shellBound c r u = r := by
  have h1 : 1 ≤ infDist (stereoProj u) F / D.δ := (one_le_div D.retraction.pos).2 h
  rw [shellBound]
  split_ifs
  · rfl
  · exact min_eq_left (by nlinarith)

/-- The bound is continuous on the sphere. -/
theorem continuousOn_shellBound {c r : ℝ} (hc1 : c ≤ 1) (hr : r ≤ 1) :
    ContinuousOn (D.shellBound c r) (sphere 0 1) := by
  intro u hu
  by_cases h : u 3 = 1
  · -- near the pole the bound is constant
    set K : Set E4 := (fun x : E3 => (stereoInv x : E4)) '' cthickening D.δ F
    have hK : IsCompact K := D.isCompact.cthickening.image
      (continuous_subtype_val.comp continuous_stereoInv)
    have huK : u ∉ K := by
      rintro ⟨x, -, rfl⟩
      exact stereoInv_apply_three_ne_one x h
    refine (continuousWithinAt_const (b := r)).congr_of_eventuallyEq ?_ (if_pos h)
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (hK.isClosed.isOpen_compl.mem_nhds huK)] with v hv hvK
    by_cases hv3 : v 3 = 1
    · exact if_pos hv3
    refine D.shellBound_eq_of_le hc1 hr (not_lt.1 fun hlt => hvK ⟨stereoProj v, ?_, ?_⟩)
    · exact thickening_subset_cthickening _ _
        ((mem_thickening_iff_infDist_lt D.nonempty).2 hlt)
    · exact stereoInv_stereoProj (mem_sphere_zero_iff_norm.1 hv) hv3
  · have hc : ContinuousAt
        (fun v : E4 => min r (c + (1 - c) * (infDist (stereoProj v) F / D.δ))) u :=
      (continuousAt_const (y := r)).min (continuousAt_const.add (continuousAt_const.mul
        (((continuous_infDist_pt F).continuousAt.comp
          (differentiableAt_stereoProj h).continuousAt).div_const D.δ)))
    refine (hc.congr ?_).continuousWithinAt
    filter_upwards [((PiLp.continuous_apply 2 _ (3 : Fin 4)).continuousAt
      (x := u)).eventually_ne h] with v hv
    exact (if_neg hv).symm

/-- The shell of the bound is the part of the cut ball in the tube or beyond `r`. -/
theorem mem_shell_shellBound_iff {c r : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) (hr0 : 0 ≤ r) (hr : r ≤ 1)
    {y : E4} : y ∈ shell F f (D.shellBound c r) ↔
      y ∈ cutBall F f ∧ (y ∈ D.tube c ∨ r < ‖y‖) := by
  constructor
  · rintro ⟨hy, h0, hk⟩
    have hpos : 0 < ‖y‖ := norm_pos_iff.2 h0
    refine ⟨hy, or_iff_not_imp_right.2 fun hrn => ?_⟩
    rw [not_lt] at hrn
    have hk' : D.shellBound c r (‖y‖⁻¹ • y) < r := hk.trans_le hrn
    rw [shellBound] at hk hk'
    split_ifs at hk hk' with h3
    · exact absurd hk' (lt_irrefl r)
    rw [min_lt_iff] at hk
    have hlt := hk.resolve_left hrn.not_gt
    have hd : infDist (radialPoint y) F < D.δ := by
      by_contra hge
      have : 1 ≤ infDist (radialPoint y) F / D.δ :=
        (one_le_div D.retraction.pos).2 (not_lt.1 hge)
      have h1 : c + (1 - c) * (infDist (radialPoint y) F / D.δ) < ‖y‖ := hlt
      nlinarith [mem_closedBall_zero_iff.1 hy.1]
    have hth : radialPoint y ∈ thickening D.δ F :=
      (mem_thickening_iff_infDist_lt D.nonempty).2 hd
    refine ⟨hpos, fun e => h3 ?_, hth, ?_⟩
    · rw [PiLp.smul_apply, smul_eq_mul, e, inv_mul_cancel₀ hpos.ne']
    · rw [D.retraction.dist_eq _ hth]
      exact hlt
  · rintro ⟨hy, hy'⟩
    rcases hy' with ⟨hpos, h3, hth, hlt⟩ | hlt
    · refine ⟨hy, norm_pos_iff.1 hpos, ?_⟩
      have hne : (‖y‖⁻¹ • y) 3 ≠ 1 := fun e => h3 (by
        rw [PiLp.smul_apply, smul_eq_mul] at e
        field_simp at e
        linarith)
      rw [D.retraction.dist_eq _ hth] at hlt
      rw [shellBound, if_neg hne]
      exact (min_le_right _ _).trans_lt hlt
    · exact ⟨hy, norm_pos_iff.1 (hr0.trans_lt hlt),
        (D.shellBound_mem hc hc1 hr0 _).2.trans_lt hlt⟩

include D in
/-- A point of the sphere over a point off the surface lies in the cut ball. -/
theorem stereoInv_mem_cutBall {x : E3} (hx : x ∉ F) :
    (1 : ℝ) • (stereoInv x : E4) ∈ cutBall F f :=
  ⟨mem_closedBall_zero_iff.2 (norm_smul_stereoInv zero_le_one x).le,
    fun h => hx ((D.depth.smul_mem_cutSet_iff one_pos).1 h).1⟩

/-- The push of the point of the sheet `1` over a point of the sphere off the surface lies on the
sphere, and the segment to it from the point of `ℝ³` under the latter misses the surface. -/
theorem exists_pushOut_sheet_eq (hr : IsNearestRetraction F (2 * D.δ) D.p) {x : E3}
    (hx : x ∉ F) :
    ∃ w : E3, D.pushOut (D.s 1 ((1 : ℝ) • (stereoInv x : E4))) = (1 : ℝ) • (stereoInv w : E4) ∧
      ∀ a ∈ Icc (0 : ℝ) 1, (1 - a) • x + a • w ∉ F := by
  set y : E4 := (1 : ℝ) • (stereoInv x : E4)
  have hy := D.stereoInv_mem_cutBall hx
  set q := D.s 1 y
  have hq : π q = y := D.sheets.proj 1 y (Or.inl hy)
  have hq1 : q ∈ D.sheetSet 1 := ⟨by rw [hq]; exact hy, by rw [hq]⟩
  have hn : ‖y‖ = 1 := norm_smul_stereoInv zero_le_one x
  have hX : radialPoint y = x := radialPoint_smul one_pos x
  have htriv : ∀ a : ℝ, (1 - a) • x + a • x = x := fun a => by module
  by_cases hT : y ∈ D.overNhd
  · refine ⟨D.pushPoint q, by rw [pushOut, hq, if_pos hT, hn], fun a ha => ?_⟩
    by_cases hs : y ∈ sideRegion F f D.δ D.p
    · set d := dist (radialPoint y) (D.p (radialPoint y)) with hd
      have hd0 : 0 < d := by
        refine dist_pos.2 fun e => hx ?_
        rw [← hX, e]
        exact D.retraction.mem _ hT.2
      have he : d • D.e q = D.p x - x := by
        have h := D.dist_smul_e hq1 (by rw [hq]; exact hs)
        rw [hq, hX] at h
        rw [hd, hX, h]
        simp
      have hw : (1 - a) • x + a • D.pushPoint q =
          D.p (radialPoint (π q)) - ((1 - a) * d + a * D.offset y) • D.e q := by
        rw [pushPoint, if_pos (show π q ∈ _ by rwa [hq]), hq, hX, add_smul, mul_smul, mul_smul, he]
        module
      rw [hw]
      refine D.sub_smul_e_notMem hr (by rwa [hq]) ?_ ?_
      · nlinarith [D.dist_le_offset y, ha.1, ha.2]
      · have hd1 : d < D.δ := D.retraction.dist_lt hT.2
        rcases ha.2.eq_or_lt with rfl | ha1
        · simpa using D.offset_lt hT hn.le
        · nlinarith [mul_lt_mul_of_pos_left hd1 (sub_pos.2 ha1),
            mul_le_mul_of_nonneg_left (D.offset_lt hT hn.le).le ha.1, D.retraction.pos]
    · have hle := D.le_of_notMem_sideRegion hT hn.le hs
      have hw : D.pushPoint q = x := by
        refine sub_eq_zero.1 (norm_le_zero_iff.1 ?_)
        have h := D.norm_pushPoint_sub_sheet_le hq1
        rw [hq, D.offset_eq_dist_of_le hle, hX] at h
        simpa using h
      rw [hw, htriv]
      exact hx
  · exact ⟨x, by rw [pushOut, hq, if_neg hT], fun a _ => by rw [htriv]; exact hx⟩

/-- **The pushed cochain**, for a frame whose radius is small against the loop `b`: the radius
`r` is above a level `c` below the pushed surface and the points of the surface of depth at most
`1 - r` are far from `b`. -/
theorem exists_relativeCocycle_linkingNumber_of_small [T2Space M] [CompactSpace M]
    (hr : IsNearestRetraction F (2 * D.δ) D.p) {b : ℝ → E3} (hb : IsLoopIn F b) {c r : ℝ}
    (hc : 0 < c) (hcF : ∀ x ∈ F, c < 1 - f x) (hcr : c ≤ r) (hr1 : r < 1)
    (hsep : ∀ t, ∀ x ∈ F, f x ≤ 1 - r → 2 * D.δ ≤ dist (b t) x) :
    ∃ α ∈ relativeCocycles ℤ M ℤ (π ⁻¹' {y | r < ‖y‖}) 2,
      ∀ z : C(ℝ, E3), ContDiff ℝ 1 z → Function.Periodic z (2 * Real.pi) → (∀ t, z t ∉ F) →
        ∀ a : singularChain (coneDomain F f) 2, IsDisc F f z a →
            Finsupp.linearCombination ℤ α (singularChainPush 2 (D.sheetMap 1) a) =
              curveLinkingNumber b z := by
  have hc1 : c ≤ 1 := hcr.trans hr1.le
  have hr0 : 0 ≤ r := hc.le.trans hcr
  have hb1 : ContDiff ℝ 1 b := hb.contDiff.of_le (by norm_num)
  have hπ := D.cover.continuous
  have hcore : D.core c ⊆ cutBall F f := fun y hy =>
    ⟨hy.1, fun h => hy.2 (D.cutSet_subset_tube hc.le hcF h)⟩
  set U := D.sheetSet 0
  set O : Set M := (D.s 0 '' D.core c)ᶜ
  set V : Set M := π ⁻¹' {y | r < ‖y‖}
  have hU : IsOpen U := D.isOpen_sheetSet 0
  have hO : IsOpen O := ((D.isCompact_core c).image_of_continuousOn
    ((D.sheets.continuousOn 0).mono fun y hy => Or.inl (hcore hy))).isClosed.isOpen_compl
  have hV : IsOpen V := (isOpen_lt continuous_const continuous_norm).preimage hπ
  have hmemU : ∀ y ∈ cutBall F f, D.s 0 y ∈ U := fun y hy => by
    have h := D.sheets.proj 0 y (Or.inl hy)
    exact ⟨by rw [h]; exact hy, by rw [h]⟩
  have hcov : U ∪ (O ∪ V) = univ := eq_univ_of_forall fun q => by
    by_cases h : q ∈ O
    · exact Or.inr (Or.inl h)
    · obtain ⟨y, hy, rfl⟩ := not_not.1 h
      exact Or.inl (hmemU y (hcore hy))
  -- over the shell
  set k := D.shellBound c r
  have hUW : U ∩ (O ∪ V) = U ∩ π ⁻¹' shell F f k := by
    ext q
    simp only [mem_inter_iff, mem_preimage, k, D.mem_shell_shellBound_iff hc.le hc1 hr0 hr1.le]
    refine and_congr_right fun hq => ?_
    have hOiff : q ∈ O ↔ π q ∈ D.tube c := by
      refine ⟨fun h => ?_, fun h => ?_⟩
      · by_contra ht
        exact h ⟨π q, ⟨hq.1.1, ht⟩, hq.2.symm⟩
      · rintro ⟨y, hy, he⟩
        rw [← he, D.sheets.proj 0 y (Or.inl (hcore hy))] at h
        exact hy.2 h
    exact ⟨fun h => ⟨hq.1, h.imp hOiff.1 fun hv => hv⟩, fun h => h.2.imp hOiff.2 fun hv => hv⟩
  have hshell : shell F f k ⊆ cutBall F f := fun y hy => hy.1
  have hbd : ∀ d : ℕ, d ≠ 0 → d ≠ 3 → ∀ z ∈ singularChainsIn E4 (shell F f k) d,
      singularChainBoundary E4 d z = 0 → ∃ w ∈ singularChainsIn E4 (shell F f k) (d + 1),
        singularChainBoundary E4 (d + 1) w = z := fun d h0 h3 _ =>
    D.depth.exists_boundary_eq_of_shell D.isCompact (D.continuousOn_shellBound hc1 hr1.le)
      (fun u _ => (D.shellBound_mem hc.le hc1 hr0 u).1)
      (fun u _ => (D.shellBound_mem hc.le hc1 hr0 u).2.trans_lt hr1)
      (fun x hx => by
        rw [shellBound, if_neg (stereoInv_apply_three_ne_one x), stereoProj_stereoInv,
          infDist_zero_of_mem hx, zero_div, mul_zero, add_zero]
        exact (min_le_right _ _).trans_lt (hcF x hx)) h0 h3
  -- the cochain on the cut
  have hne : (4 * Real.pi : ℝ) ≠ 0 := by positivity
  obtain ⟨sec, hsec⟩ : ∃ s : AddCircle (4 * Real.pi) → ℝ,
      ∀ a, (s a : AddCircle (4 * Real.pi)) = a :=
    ⟨Function.surjInv QuotientAddGroup.mk_surjective, Function.surjInv_eq _⟩
  have hS : ∀ q ∈ O ∩ V, π q ≠ 0 ∧ (π q ∈ D.overNhd ∨ q ∈ D.sheetSet 1) := by
    rintro q ⟨hqO, hqV⟩
    refine ⟨norm_pos_iff.1 (hr0.trans_lt hqV), or_iff_not_imp_left.2 fun hT => ?_⟩
    have hy : π q ∈ D.core c :=
      ⟨D.cover.mem_closedBall q, fun ht => hT (D.tube_subset_overNhd c ht)⟩
    obtain ⟨i, hi⟩ := D.sheets.exists_eq q (hcore hy)
    fin_cases i
    · exact absurd ⟨π q, hy, hi.symm⟩ hqO
    · exact ⟨hcore hy, hi⟩
  set Φ : M → AddCircle (4 * Real.pi) := fun q => coneAngle b (D.pushOut q) with hΦdef
  have hΦ : ContinuousOn Φ (O ∩ V) :=
    (continuousOn_coneAngle hb1 hb.periodic).comp (D.continuousOn_pushOut.mono hS)
      fun q hq => D.pushOut_notMem_loopCone hr hb.mem hsep (hS q hq).1
        (by rw [sub_sub_cancel]; exact hq.2)
  obtain ⟨α, hα, hval⟩ := exists_relativeCocycle_of_cut hU hO hV hcov
    (fun z hz hz0 => by
      rw [hUW] at hz ⊢
      exact D.exists_boundary_eq_sheet_inter 0 hshell (hbd 1 one_ne_zero (by decide)) hz hz0)
    (fun z hz hz0 => by
      rw [hUW] at hz ⊢
      exact D.exists_boundary_eq_sheet_inter 0 hshell (hbd 2 two_ne_zero (by decide)) hz hz0)
    (fun z hz hz0 => (D.exists_boundary_eq_sheet 0 hz hz0).imp fun _ h => h.2)
    (u := AddCircle.windingCochain Φ sec)
    (mem_relativeCochains_iff_forall.2
      (AddCircle.isVanishingOn_coboundary_windingCochain hne hsec hΦ))
  refine ⟨α, hα, fun z hz hzp hzF a ha => ?_⟩
  -- the boundary of the lift is the lift of the loop
  let γ₀ : Path (⟨(1 : ℝ) • (stereoInv (z 0) : E4), Or.inl (D.stereoInv_mem_cutBall (hzF 0))⟩ :
      coneDomain F f) ⟨_, Or.inl (D.stereoInv_mem_cutBall (hzF 0))⟩ :=
    { toFun := fun s => ⟨loopPath 1 hzp s,
        Or.inl (D.stereoInv_mem_cutBall (hzF (2 * Real.pi * s)))⟩
      continuous_toFun := (loopPath 1 hzp).continuous.subtype_mk _
      source' := Subtype.ext (loopPath 1 hzp).source
      target' := Subtype.ext (loopPath 1 hzp).target }
  have ha0 : singularChainBoundary (coneDomain F f) 2 a = Finsupp.single (ofPath γ₀) 1 := by
    refine singularChainPush_injective 1
      (f := (ContinuousMap.id E4).restrict (coneDomain F f)) Subtype.val_injective ?_
    rw [show _ = loopChain 1 z from ha, singularChainPush_single,
      loopChain_eq_single_ofPath 1 hzp, singularSimplexMap, toSSet_map_ofPath]
    congr 1
  set γ := γ₀.map (D.sheetMap 1).continuous
  have hda : singularChainBoundary M 2 (singularChainPush 2 (D.sheetMap 1) a) =
      Finsupp.single (ofPath γ) 1 := by
    rw [singularChainBoundary_singularChainPush, ha0, singularChainPush_single, singularSimplexMap,
      toSSet_map_ofPath]
  have hγval : ∀ s, γ s = D.s 1 ((1 : ℝ) • (stereoInv (z (2 * Real.pi * s)) : E4)) := fun _ => rfl
  have hO1 : ∀ y : coneDomain F f, D.sheetMap 1 y ∈ O := by
    rintro y ⟨y', hy', he⟩
    have h := congrArg π he
    rw [D.sheets.proj 0 y' (Or.inl (hcore hy'))] at h
    rw [show π (D.sheetMap 1 y) = y from D.sheets.proj 1 y y.2] at h
    exact D.sheets.ne_of_mem y' (hcore hy') (he.trans (show D.s 1 y = D.s 1 y' by rw [h]))
  have hγV : ∀ s, γ s ∈ V := fun s => by
    show r < ‖π (γ s)‖
    rw [hγval, D.sheets.proj 1 _ (Or.inl (D.stereoInv_mem_cutBall (hzF _))),
      norm_smul_stereoInv zero_le_one]
    exact hr1
  rw [hval _ (singularChainPush_mem_singularChainsIn_of_forall 2 _ hO1 a) (by
      rw [hda]
      exact (mem_singularChainsIn_iff _).2 fun σ hσ t => by
        obtain rfl : σ = ofPath γ := by simpa using Finsupp.support_single_subset hσ
        rw [toMap_ofPath]
        exact hγV _),
    hda, Finsupp.linearCombination_single, one_smul]
  -- the value
  have hγS : ∀ s, γ s ∈ O ∩ V := fun s => ⟨hO1 _, hγV s⟩
  choose w hw hwa using fun s : unitInterval =>
    D.exists_pushOut_sheet_eq hr (hzF (2 * Real.pi * s))
  have hwc : Continuous w := by
    have h1 : Continuous fun s => D.pushOut (γ s) :=
      (D.continuousOn_pushOut.mono hS).comp_continuous γ.continuous hγS
    have h2 : ∀ s, D.pushOut (γ s) ∈ {y : E4 | 0 < ‖y‖ ∧ y 3 ≠ ‖y‖} := fun s => by
      rw [hγval, hw]
      exact ⟨by rw [norm_smul_stereoInv zero_le_one]; exact one_pos,
        apply_three_smul_stereoInv_ne one_pos _⟩
    refine (continuousOn_radialPoint.2.comp_continuous h1 h2).congr fun s => ?_
    show radialPoint (D.pushOut (γ s)) = w s
    rw [hγval, hw, radialPoint_smul one_pos]
  set w' : ℝ → E3 := IccExtend zero_le_one w with hw'
  set H : ℝ → ℝ → AddCircle (4 * Real.pi) := fun m t =>
    coneAngle b ((1 : ℝ) • (stereoInv ((1 - m) • z (2 * Real.pi * t) + m • w' t) : E4)) with hHdef
  have hends : w' 0 = w' 1 := by
    rw [hw', IccExtend_left, IccExtend_right]
    refine stereoInv_injective (Subtype.ext ?_)
    have h0 := hw (⟨0, left_mem_Icc.2 zero_le_one⟩ : unitInterval)
    have h1 := hw (⟨1, right_mem_Icc.2 zero_le_one⟩ : unitInterval)
    have h2 : z (2 * Real.pi * 1) = z (2 * Real.pi * 0) := by
      simpa using hzp 0
    simp only at h0 h1
    rw [h2] at h1
    simpa using h0.symm.trans h1
  have hHc : ContinuousOn (fun q : ℝ × ℝ => H q.1 q.2) (Icc 0 1 ×ˢ uIcc 0 1) := by
    refine (continuousOn_coneAngle hb1 hb.periodic).comp
      (((continuous_subtype_val.comp continuous_stereoInv).comp
        (((continuous_const.sub continuous_fst).smul (z.continuous.comp
          (continuous_const.mul continuous_snd))).add (continuous_fst.smul
            (hwc.Icc_extend'.comp continuous_snd)))).const_smul (1 : ℝ)).continuousOn ?_
    rintro ⟨m, t⟩ ⟨hm, ht⟩
    rw [uIcc_of_le zero_le_one] at ht
    simp only [mem_compl_iff, smul_stereoInv_mem_loopCone_iff one_pos, hw',
      IccExtend_of_mem _ _ ht]
    rintro ⟨u, hu⟩
    exact hwa ⟨t, ht⟩ m hm (hu ▸ hb.mem u)
  have hhom := AddCircle.liftIncrease_eq_of_homotopy hHc fun m _ => by
    simp only [hHdef, hends, mul_zero, mul_one]
    rw [show z (2 * Real.pi) = z 0 by simpa using hzp 0]
  have hbz : ∀ u t, b u ≠ z t := fun u t e => hzF t (e ▸ hb.mem u)
  have hstart : AddCircle.liftIncrease (H 0) 0 1 = 4 * Real.pi * curveLinkingNumber b z := by
    rw [← liftIncrease_solidAngleAt_eq_mul hb1 hb.periodic hz hzp hbz]
    obtain ⟨θ, hθc, hθ⟩ := AddCircle.exists_lift_uIcc
      (((continuousOn_solidAngleAt hb1 hb.periodic).comp_continuous z.continuous
        fun t ⟨u, hu⟩ => hbz u t hu).continuousOn (s := uIcc 0 (2 * Real.pi)))
    have hmaps : MapsTo (fun t : ℝ => 2 * Real.pi * t) (uIcc 0 1) (uIcc 0 (2 * Real.pi)) := by
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      rw [uIcc_of_le Real.two_pi_pos.le]
      exact ⟨mul_nonneg Real.two_pi_pos.le ht.1,
        mul_le_of_le_one_right Real.two_pi_pos.le ht.2⟩
    rw [AddCircle.liftIncrease_eq (c := 0) hθc fun t ht => by rw [hθ t ht, add_zero]; rfl,
      AddCircle.liftIncrease_eq (c := 0) (θ := fun t => θ (2 * Real.pi * t))
        (hθc.comp (by fun_prop) hmaps) fun t ht => by
          simp only [hHdef, sub_zero, zero_smul, one_smul ℝ (z (2 * Real.pi * t)), add_zero]
          rw [coneAngle_smul_stereoInv b one_pos, hθ _ (hmaps ht)]
          rfl]
    rw [mul_one, mul_zero]
  have hend : AddCircle.liftIncrease (H 1) 0 1 =
      AddCircle.liftIncrease (fun t => Φ (γ.extend t)) 0 1 := by
    refine AddCircle.liftIncrease_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    simp only [hΦdef, hHdef, sub_self, zero_smul, zero_add, hw', IccExtend_of_mem _ _ ht,
      Path.extend_apply _ ht, hγval, one_smul ℝ (w ⟨t, ht⟩)]
    rw [hw ⟨t, ht⟩]
  have h := AddCircle.mul_windingCochain_ofPath_loop hne hsec hΦ γ hγS
  rw [← hend, ← hhom, hstart] at h
  exact_mod_cast mul_left_cancel₀ hne h

/-- **The pushed cochain.**  A loop `b` of the open surface has a radius `r < 1` and a two-cocycle
of the cover relative to the part beyond `r` whose value on the lift to the sheet `1` of a
chain bounded by a curve off the surface on the sphere is the linking number of `b` with the
curve. -/
theorem exists_relativeCocycle_linkingNumber [T2Space M] [CompactSpace M] {b : ℝ → E3}
    (hb : IsLoopIn (F \ C) b) :
    ∃ r ∈ Ioo (0 : ℝ) 1, ∃ α ∈ relativeCocycles ℤ M ℤ (π ⁻¹' {y | r < ‖y‖}) 2,
      ∀ z : C(ℝ, E3), ContDiff ℝ 1 z → Function.Periodic z (2 * Real.pi) → (∀ t, z t ∉ F) →
        ∀ a : singularChain (coneDomain F f) 2, IsDisc F f z a →
            Finsupp.linearCombination ℤ α (singularChainPush 2 (D.sheetMap 1) a) =
              curveLinkingNumber b z := by
  have hbF : IsLoopIn F b := ⟨hb.contDiff, hb.periodic, fun t => (hb.mem t).1⟩
  have hB : IsCompact (range b) := by
    rw [← hb.periodic.image_Icc Real.two_pi_pos 0]
    exact isCompact_Icc.image hb.contDiff.continuous
  obtain ⟨η₀, hη₀, hfb⟩ := hB.exists_forall_le' D.depth.continuous.continuousOn (a := 0) (by
    rintro _ ⟨t, rfl⟩
    exact (D.depth.mem_Ioo _ (hb.mem t)).1)
  obtain ⟨c, hc, hcF⟩ := D.exists_level
  set r := max (1 - η₀ / 2) c
  have hr1 : r < 1 := max_lt (by linarith) hc.2
  set K : Set E3 := F ∩ {x | f x ≤ 1 - r}
  have hK : IsCompact K :=
    D.isCompact.inter_right (isClosed_le D.depth.continuous continuous_const)
  obtain ⟨m, hm, hmK⟩ := (hB.prod hK).exists_forall_le'
    (f := fun q : E3 × E3 => dist q.1 q.2) continuous_dist.continuousOn (a := 0) (by
    rintro ⟨_, x⟩ ⟨⟨t, rfl⟩, -, hx⟩
    refine dist_pos.2 ?_
    rintro (rfl : b t = x)
    have := hfb _ ⟨t, rfl⟩
    have hx' : f (b t) ≤ 1 - r := hx
    linarith [le_max_left (1 - η₀ / 2) c, show r = max (1 - η₀ / 2) c from rfl])
  set δ' := min (D.δ / 2) (m / 2)
  have hδ' : 0 < δ' := lt_min (half_pos D.retraction.pos) (half_pos hm)
  have hδ2 : 2 * δ' ≤ D.δ := by linarith [min_le_left (D.δ / 2) (m / 2)]
  have hside : sideRegion F f δ' D.p ⊆ sideRegion F f D.δ D.p :=
    fun y ⟨x, hx, h⟩ => ⟨x, thickening_mono (by linarith) F hx, h⟩
  let D' : BranchFrame F C f π :=
    { D with
      δ := δ'
      retraction := D.retraction.of_le hδ' (by linarith)
      odd :=
        ⟨D.odd.continuousOn.mono (preimage_mono hside),
          fun i y hy => D.odd.eq_smul i y ⟨hy.1, hside hy.2⟩,
          fun q hq => D.odd.norm_eq q (hside hq), fun q hq => D.odd.inner_eq q (hside hq),
          fun q q' hq => D.odd.eq_neg q q' (hside hq)⟩ }
  obtain ⟨α, hα, hval⟩ := D'.exists_relativeCocycle_linkingNumber_of_small
    (D.retraction.of_le (by positivity) hδ2) hbF hc.1 hcF (le_max_right _ c) hr1
    fun t x hx hfx => by
      have := hmK (b t, x) ⟨⟨t, rfl⟩, hx, hfx⟩
      show 2 * δ' ≤ dist (b t) x
      linarith [min_le_right (D.δ / 2) (m / 2)]
  exact ⟨r, ⟨hc.1.trans_le (le_max_right _ _), hr1⟩, α, hα, hval⟩

end BranchFrame

end Knot.GordonLitherland
