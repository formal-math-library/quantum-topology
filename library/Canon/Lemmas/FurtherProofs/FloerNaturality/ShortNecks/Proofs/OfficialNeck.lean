/-
The path of an official connected sum is a short neck over the surface of the model.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.JoinedPaths
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.PlumbingMarking
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.TripleNeck

/-!
# Official connected sums are short necks

The connected sum of a stabilisation with parameter `l / 48` is a marked surface of the surface of
the model of a neck of size `l`, when the marking is the identity of the old piece and a marking of
the torus on the new one.  The path built from the interpolation is then a short neck: it is `i`
where a point is in the band `l < ‖ζ‖ < 1`, and a product where one point is inside the circle
`‖ζ‖ = √l` and the others are outside.

## Main results

* `FurtherProofs.FloerNaturality.apply_newMap_of_official`: the marking on the new piece.
* `FurtherProofs.FloerNaturality.isNeckMarking_official`: the marked surface.
* `FurtherProofs.FloerNaturality.isShortNeck_official`: the path.
-/

open Set Metric Function Filter FloerAnalysis FloerAnalysis.Stab HeegaardFloer SymmetricProductSpace
open FloerAnalysis.PairBlend FurtherTheory.FloerNaturality
open scoped Manifold ContDiff Topology NNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {X : BasedThreeManifold} {n : AnalyticDiagram X.orientation} {hd : 0 < n.genus + 1 - 1}
  {J : n.StructurePath} (M : StabilisationDatum n J) (N : NeckPlace (AnalyticBridge.pointed n hd))
  (hN : (N.coord.coord 0).source = M.chart.symm '' ball 0 1 ∧
    ∀ x ∈ (N.coord.coord 0).source, N.coord.coord 0 x = 4 * M.chart x)
  {K : ℝ≥0} {l : ℝ} {c : BoundaryCoordinates n.Surface 1} (hc : IsShrunkCoordinate c N.coord l)
  {A' : AnalyticData (N.model hc)} {ε : Ioo (0 : ℝ) (1 / 4)}
  {ψ : AngleTorus ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M.Torus}
  (hψw : ∀ ζ ∈ closedBall (0 : ℂ) 1, ψ (centredProj ((3 : ℝ) * ζ)) = M.torusChart.symm ζ)
  {h : ModelSurface c ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M.ConnectedSum ε}
  (ho : IsOrientationPreservingOn h univ)

include hψw in
/-- The coordinate of the two angles is three times the chart of the torus. -/
theorem centredLift_of_official {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) {y : AngleTorus}
    (hy : ψ y = M.torusChart.symm ζ) : centredLift y = 3 * ζ := by
  have h3 : ‖3 * ζ‖ < Real.pi := by
    rw [norm_mul, show ‖(3 : ℂ)‖ = 3 by norm_num]
    linarith [Real.pi_gt_three]
  rw [← hψw _ (mem_closedBall_zero_iff.2 hζ), Complex.ofReal_ofNat] at hy
  rw [ψ.injective hy, centredLift_centredProj h3]

include hN hc hψw in
/-- **The marking on the new piece** is the marking of the torus. -/
theorem apply_newMap_of_official (hl : 64 * l ≤ 1) (hε : (ε : ℝ) = l / 48)
    (hold : ∀ x ∈ (oldMap c).source,
      x ∈ (M.oldPart ε).source ∧ h (oldMap c x) = M.oldPart ε x)
    (hnew : ∀ y, 3 / 4 < ‖centredLift y‖ →
      ψ y ∈ (M.newPart ε).source ∧ h (newMap c y) = M.newPart ε (ψ y))
    {y : AngleTorus} (hy : y ∈ (newMap c).source) :
    ψ y ∈ (M.newPart ε).source ∧ h (newMap c y) = M.newPart ε (ψ y) := by
  by_cases hy' : 3 / 4 < ‖centredLift y‖
  · exact hnew y hy'
  have hl0 := hc.pos
  have hz := M.closedBall_subset
  have hw := M.closedBall_subset_torusChart
  have hy16 : 1 / 16 < ‖centredLift y‖ := by
    rw [newMap_source c hc.target, mem_compl_iff, mem_torusDisc_iff (by norm_num), not_le] at hy
    linarith
  have hζ : ‖centredLift y / 3‖ = ‖centredLift y‖ / 3 := by
    rw [norm_div, show ‖(3 : ℂ)‖ = 3 by norm_num]
  have hψ : ψ y = M.torusChart.symm (centredLift y / 3) := by
    rw [← hψw _ (mem_closedBall_zero_iff.2 (by rw [hζ]; linarith)), Complex.ofReal_ofNat,
      mul_div_cancel₀ _ three_ne_zero, centredProj_centredLift]
  have hζt : centredLift y / 3 ∈ M.torusChart.target :=
    hw (mem_closedBall_zero_iff.2 (by rw [hζ]; linarith))
  have hys : ψ y ∈ (M.newPart ε).source := by
    rw [(M.isPlumbing ε).2.1]
    rintro ⟨u, hu, he⟩
    have hu' := mem_closedBall_zero_iff.1 hu
    rw [hε] at hu'
    rw [centredLift_of_official M hψw (by linarith) he.symm, norm_mul,
      show ‖(3 : ℂ)‖ = 3 by norm_num] at hy16
    linarith
  refine ⟨hys, ?_⟩
  have hy0 : centredLift y ≠ 0 := norm_pos_iff.1 (by linarith)
  have hv : l / 16 / centredLift y * centredLift y = (l / 16 : ℂ) := div_mul_cancel₀ _ hy0
  have hvn := congrArg norm hv
  rw [norm_mul, norm_div (l : ℂ), Complex.norm_real, Real.norm_of_nonneg hl0.le,
    show ‖(16 : ℂ)‖ = 16 by norm_num] at hvn
  have hvl : ‖l / 16 / centredLift y‖ < l := by nlinarith
  have hvt : l / 16 / centredLift y ∈ M.chart.target :=
    hz (mem_closedBall_zero_iff.2 (hvl.le.trans hc.le_one))
  have hxs : M.chart.symm (l / 16 / centredLift y) ∈ (oldMap c).source := by
    rw [oldMap_source_of_shrunk hz hc hN.1 hN.2]
    rintro ⟨u, hu, he⟩
    have hu' := mem_closedBall_zero_iff.1 hu
    rw [M.chart.symm.injOn (hz (mem_closedBall_zero_iff.2 (by linarith))) hvt he] at hu'
    nlinarith
  have he := (oldMap_eq_newMap_iff_of_shrunk hz hc hN.1 hN.2 hxs hy).2
    ⟨by linarith, _, hvl, rfl, hv⟩
  rw [← he, (hold _ hxs).2]
  refine ((M.isPlumbing ε).2.2.2.2.2 _ (hold _ hxs).1 _ hys).2 ?_
  rw [hψ, M.chart.right_inv hvt, M.torusChart.right_inv hζt]
  refine ⟨M.chart.map_target hvt, M.torusChart.map_target hζt, by linarith, ?_⟩
  rw [hε]
  push_cast
  linear_combination hv / 3

include hN hc hψw in
/-- **The marked surface**: the connected sum has the complex structure of the diagram on the old
piece and that of the torus on the new one. -/
theorem isNeckMarking_official (hl : 64 * l ≤ 1) (hε : (ε : ℝ) = l / 48)
    {P : EndomorphismField 𝓘(ℝ, ℂ) AngleTorus}
    (hP : ∀ (y : AngleTorus) (u : ℂ), (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ y (P y u)) =
      Complex.I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ y u))
    (hold : ∀ x ∈ (oldMap c).source,
      x ∈ (M.oldPart ε).source ∧ h (oldMap c x) = M.oldPart ε x)
    (hnew : ∀ y, 3 / 4 < ‖centredLift y‖ →
      ψ y ∈ (M.newPart ε).source ∧ h (newMap c y) = M.newPart ε (ψ y)) :
    IsNeckMarking (D := AnalyticBridge.pointed n hd) c P ⟨M.ConnectedSum ε, h, ho⟩ := by
  have hp := M.isPlumbing ε
  refine ⟨fun x hx u => ?_, fun y hy u => ?_⟩
  · have hev : h ∘ oldMap c =ᶠ[𝓝 x] M.oldPart ε := by
      filter_upwards [(oldMap c).open_source.mem_nhds hx] with a ha using (hold a ha).2
    have key := ModuliTransport.mfderiv_real_smul_I
      (hp.2.2.1.mdifferentiableAt ((M.oldPart ε).open_source.mem_nhds (hold x hx).1)) u
    show (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h ∘ oldMap c) x (Complex.I * u : ℂ)) =
      Complex.I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h ∘ oldMap c) x u)
    rw [hev.mfderiv_eq]
    exact key
  · have hnewMap := fun {a} ha => apply_newMap_of_official M N hN hc hψw hl hε hold hnew (y := a) ha
    have hev : h ∘ newMap c =ᶠ[𝓝 y] M.newPart ε ∘ ψ := by
      filter_upwards [(newMap c).open_source.mem_nhds hy] with a ha using (hnewMap ha).2
    have hd := hp.2.2.2.1.mdifferentiableAt ((M.newPart ε).open_source.mem_nhds (hnewMap hy).1)
    have hdr : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (M.newPart ε) (ψ y) :=
      ((StableMappingClass.Moduli.contMDiffOn_real_of_mdifferentiableOn (M.newPart ε).open_source
        hp.2.2.2.1).contMDiffAt
          ((M.newPart ε).open_source.mem_nhds (hnewMap hy).1)).mdifferentiableAt (by simp)
    have hcomp := hev.mfderiv_eq.trans
      (mfderiv_comp y hdr (ψ.mdifferentiable (by simp) y))
    have key := ModuliTransport.mfderiv_real_smul_I hd
      (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ y u)
    show (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h ∘ newMap c) y (P y u)) =
      Complex.I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h ∘ newMap c) y u)
    rw [hcomp]
    exact (congrArg (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (M.newPart ε) (ψ y)) (hP y u)).trans key

include hN hc hψw in
/-- The points inside the circle `‖ζ‖ = √l / 2` are in the torus off the disc of radius `√ε`. -/
theorem exists_newPart_eq_of_innerSide (hl : 64 * l ≤ 1) (hε : (ε : ℝ) = l / 48)
    (hold : ∀ x ∈ (oldMap c).source,
      x ∈ (M.oldPart ε).source ∧ h (oldMap c x) = M.oldPart ε x)
    (hnew : ∀ y, 3 / 4 < ‖centredLift y‖ →
      ψ y ∈ (M.newPart ε).source ∧ h (newMap c y) = M.newPart ε (ψ y))
    {q : ModelSurface c} (hq : q ∈ innerSide c N.coord (√l / 2)) :
    ∃ y ∉ M.torusChart.symm '' closedBall 0 √(ε : ℝ), M.newPart ε y = h q := by
  have hp := M.isPlumbing ε
  have hz := M.closedBall_subset
  have hw := M.closedBall_subset_torusChart
  have hl0 := hc.pos
  set r := √l with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hl0
  have hlr : l = r ^ 2 := (Real.sq_sqrt hl0.le).symm
  have hr8 : r ≤ 1 / 8 := by nlinarith
  have hεr : √(ε : ℝ) < 7 / 48 * r := by
    rw [hε, Real.sqrt_lt' (by positivity), hlr]
    nlinarith
  rcases hq with hq | ⟨x, ⟨hx, hxs, hxr⟩, rfl⟩
  · have hy := (newMap c).map_target hq
    have hy' := apply_newMap_of_official M N hN hc hψw hl hε hold hnew hy
    rw [(newMap c).right_inv hq] at hy'
    refine ⟨_, ?_, hy'.2.symm⟩
    rintro ⟨u, hu, he⟩
    have hu' := mem_closedBall_zero_iff.1 hu
    rw [newMap_source c hc.target, mem_compl_iff, mem_torusDisc_iff (by norm_num), not_le,
      centredLift_of_official M hψw (by linarith) he.symm, norm_mul,
      show ‖(3 : ℂ)‖ = 3 by norm_num] at hy
    linarith
  · obtain ⟨v, hv, rfl⟩ := hN.1 ▸ hxs
    have hv1 := mem_ball_zero_iff.1 hv
    have hvt := hz (ball_subset_closedBall hv)
    rw [mem_preimage, hN.2 _ hxs, M.chart.right_inv hvt, mem_ball_zero_iff, norm_mul,
      show ‖(4 : ℂ)‖ = 4 by norm_num] at hxr
    have hv16 : l / 16 < ‖v‖ := by
      rw [oldMap_source_of_shrunk hz hc hN.1 hN.2] at hx
      exact not_le.1 fun hle => hx ⟨v, mem_closedBall_zero_iff.2 hle, rfl⟩
    obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, v * ζ = ((ε : ℝ) : ℂ) :=
      ⟨_, mul_div_cancel₀ _ (norm_pos_iff.1 (by linarith))⟩
    have hn := congrArg norm hζ
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ε.2.1.le, hε] at hn
    have hζ1 : ‖ζ‖ < 1 := by
      by_contra! hle
      nlinarith
    have hζt := hw (mem_closedBall_zero_iff.2 hζ1.le)
    have hy : M.torusChart.symm ζ ∉ M.torusChart.symm '' closedBall 0 √(ε : ℝ) := by
      rintro ⟨u, hu, he⟩
      have hu' := mem_closedBall_zero_iff.1 hu
      rw [M.torusChart.symm.injOn (hw (mem_closedBall_zero_iff.2 (by linarith))) hζt he] at hu'
      nlinarith
    refine ⟨_, hy, ?_⟩
    rw [(hold _ hx).2]
    refine ((hp.2.2.2.2.2 _ (hold _ hx).1 _
      ((FloerTheory.StageEdges.mem_source_of_notMem ε.2 hp).2 hy)).2 ?_).symm
    rw [M.chart.right_inv hvt, M.torusChart.right_inv hζt]
    exact ⟨M.chart.map_target hvt, M.torusChart.map_target hζt, hv1, hζ⟩

include hN hψw in
/-- **The path of an official connected sum is a short neck** over the surface of the model. -/
theorem isShortNeck_official (hl : 64 * l ≤ 1)
    (hA' : IsNeckData N hc (AnalyticBridge.data n hd) K A') (hε : (ε : ℝ) = l / 48)
    {U : Set AngleTorus} (hU : ∀ y ∈ U, 3 ≤ ‖centredLift y‖)
    {P : EndomorphismField 𝓘(ℝ, ℂ) AngleTorus}
    (hP : ∀ (y : AngleTorus) (u : ℂ), (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ y (P y u)) =
      Complex.I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ y u))
    (hold : ∀ x ∈ (oldMap c).source,
      x ∈ (M.oldPart ε).source ∧ h (oldMap c x) = M.oldPart ε x)
    (hnew : ∀ y, 3 / 4 < ‖centredLift y‖ →
      ψ y ∈ (M.newPart ε).source ∧ h (newMap c y) = M.newPart ε (ψ y))
    (hpath : (markedData (D := N.model hc) ⟨M.ConnectedSum ε, h, ho⟩ A').IsPath (M.path ε)) :
    IsShortNeck N hc (AnalyticBridge.data n hd) J U K l P ⟨M.ConnectedSum ε, h, ho⟩ A'
      (M.path ε) := by
  have hp := M.isPlumbing ε
  have hz := M.closedBall_subset
  have hw := M.closedBall_subset_torusChart
  have hl0 := hc.pos
  refine ⟨isNeckMarking_official M N hN hc hψw ho hl hε hP hold hnew, hA', hpath, ?_, ?_⟩
  · rintro s hs q ⟨a, ha, _, ⟨x, ⟨hx, hxs, hx1, hx2⟩, rfl⟩, rfl⟩ v
    refine joinedPath_apply_of_notMem hz hw ε.2 hp (M.isJoinedPath ε) M.isNearlySymmetric_interp
      M.interp_of_le_half hs (fun ⟨⟨u, y⟩, ⟨hu, hy⟩, hq⟩ => ?_) v
    have hxz := hN.1 ▸ hxs
    have hx' : (h (oldMap c x) : M.ConnectedSum ε) = M.oldPart ε x := (hold x hx).2
    have hsqrt := FloerTheory.StageEdges.sqrt_lt_half ε.2
    have hsrc := FloerTheory.StageEdges.mem_source_of_notMem ε.2 hp
    rw [← hq, points_appendPoint, Multiset.mem_cons, points_map, Multiset.mem_map] at ha
    rcases ha with ha | ⟨b, hb, ha⟩
    · have hys := hsrc.2 fun hy' => hy (image_mono (closedBall_subset_ball hsqrt) hy')
      obtain ⟨-, hyw, -, hprod⟩ :=
        (hp.2.2.2.2.2 x (hold x hx).1 y hys).1 (hx'.symm.trans ha)
      have hy2 : 1 / 2 ≤ ‖M.torusChart y‖ := not_lt.1 fun hlt =>
        hy ⟨_, mem_ball_zero_iff.2 hlt, M.torusChart.left_inv hyw⟩
      have hn := congrArg norm hprod
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ε.2.1.le, hε] at hn
      rw [hN.2 x hxs, norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num] at hx1
      nlinarith
    · obtain ⟨t, rfl⟩ := mk_surjective u
      obtain ⟨k, rfl⟩ := mem_points_mk.1 hb
      have hbz : t k ∉ M.chart.symm '' closedBall 0 1 := fun h' =>
        hu (M.mem_nearDiagonal t ⟨k, h'⟩)
      refine hbz ?_
      rw [(M.oldPart ε).injOn (hsrc.1 fun h' => hbz (image_mono (closedBall_subset_closedBall
        (by linarith)) h')) (hold x hx).1 (ha.trans hx')]
      exact image_mono ball_subset_closedBall hxz
  · rintro s hs ⟨x, e⟩ hps
    obtain ⟨hp1, q, hq, hqe⟩ := (mem_splitChart_source _ _ _).1 hps
    obtain ⟨y, hy, hyq⟩ := exists_newPart_eq_of_innerSide M N hN hc hψw hl hε hold hnew hq
    obtain rfl : M.newPart ε y = e := hyq.trans hqe
    refine ⟨M.interp (neckRadius M.torusChart y), M.isNearlySymmetric_interp _, ?_, fun ξ τ => ?_⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, hup⟩
      have hu3 := hU u hu
      obtain ⟨hus, hun⟩ := hnew u (by linarith)
      have hyu : y = ψ u := (M.newPart ε).injOn
        ((FloerTheory.StageEdges.mem_source_of_notMem ε.2 hp).2 hy) hus
        (hup.symm.trans hun)
      refine congrFun (M.interp_of_one_le _ ?_ s hs) x
      rw [neckRadius]
      split_ifs with hyd
      · obtain ⟨ζ, hζ, he⟩ := hyd
        have hζ1 := mem_closedBall_zero_iff.1 hζ
        rw [centredLift_of_official M hψw hζ1 (hyu.symm.trans he.symm), norm_mul,
          show ‖(3 : ℂ)‖ = 3 by norm_num] at hu3
        rw [← he, M.torusChart.right_inv (hw hζ)]
        linarith
      · exact le_rfl
    · have hfix : EqOn (neckOuter N.coord h.toHomeomorph (2 * √l))
          (FloerTheory.StageEdges.outerPart (M.oldPart ε) hz ε.2)
          (neckOuter N.coord h.toHomeomorph (2 * √l)).source := fun a ha => (hold a ha.1.1).2
      have hmap := map_eq_map_of_eqOn fun a ha => hfix (hp1 a ha)
      have hder := splitDeriv_congr (isOpen_neckInner h.toHomeomorph (√l / 2))
        (FloerTheory.StageEdges.isOpen_torusSide hw ε.2 hp)
        (disjoint_neckOuter_neckInner h.toHomeomorph (by linarith [Real.sqrt_nonneg l]))
        (FloerTheory.StageEdges.disjoint_outerPart_torusSide hz ε.2 hp) hfix hps
      rw [hder, hmap]
      refine joinedPath_apply hz hw ε.2 hp (M.isJoinedPath ε)
        (fun r => (M.isNearlySymmetric_interp r).1) hs (fun a ha => ?_) hy ξ τ
      rintro ⟨v, hv, rfl⟩
      have hv' := mem_closedBall_zero_iff.1 hv
      have hε' : √(ε : ℝ) < √l / 2 := by
        rw [hε, Real.sqrt_lt' (by positivity), div_pow, Real.sq_sqrt hl0.le]
        linarith
      have hl1 : √l ≤ 1 := Real.sqrt_le_one.2 hc.le_one
      have hv1 : v ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (by linarith)
      have hvs : M.chart.symm v ∈ (N.coord.coord 0).source := hN.1 ▸ mem_image_of_mem _ hv1
      refine (hp1 _ ha).1.2 (subset_closure (Or.inr ⟨_, ⟨(hp1 _ ha).1.1, hvs, ?_⟩, rfl⟩))
      rw [mem_preimage, hN.2 _ hvs, M.chart.right_inv (hz (ball_subset_closedBall hv1)),
        mem_ball_zero_iff, norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num]
      linarith

end FurtherProofs.FloerNaturality

end
