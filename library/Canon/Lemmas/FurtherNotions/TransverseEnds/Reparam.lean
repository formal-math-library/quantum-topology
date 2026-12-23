/-
Whether a relative framed link is transverse to the boundary does not depend on its parametrisation.
-/
import Canon.Lemmas.Skein.Relative.SameSide
import Canon.Lemmas.Skein.HalfPlaneBand

/-!
# Two parametrisations of a relative framed link near its ends

A relative framed link is a subset of a manifold, which can be swept out by many systems of annuli
and rectangles.  This file compares two such systems near the ends of the rectangles.  The
rectangles of the one are obtained from those of the other by a change of the parameters that is
differentiable up to the boundary.  So the velocities that point from an end into the rectangle are
the same in both, and whether the link is transverse to the boundary of the region does not depend
on the parametrisation.  The links and the regions need agree only near the end.

## Main results

* `FurtherNotions.TransverseEnds.exists_transition`: near a common point, one rectangle is obtained
  from the other by a differentiable change of the parameters.
* `FurtherNotions.TransverseEnds.exists_smul_mfderivWithin_eq`: the velocities that point from an end
  into the rectangle are the same in both systems.
* `Skein.IsTransverseToBoundary.of_inter_subset`: transversality to the boundary depends on the link
  near its ends only, and is inherited by smaller links.
* `Skein.IsTransverseToBoundary.of_union_eq`: it does not depend on the parametrisation.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.TransverseEnds

open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W]

/-- **Local transition up to the boundary.**  Let `f` and `f'` be smooth maps of the rectangle
`[0, 1] × [-1, 1]` to a manifold, `f` being an embedding, with `f p = f' q`, and let `f'` take its
values in the image of `f` near `q`.  Then `f'` is near `q` the composition of `f` with a map of the
rectangle which is differentiable at `q`. -/
theorem exists_transition {f f' : ℝ × ℝ → W} (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ f bandRect)
    (hf' : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ f' bandRect) (hinj : InjOn f bandRect) {p q : ℝ × ℝ}
    (hp : p ∈ bandRect) (hq : q ∈ bandRect)
    (himm : Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I f bandRect p)) (h : f p = f' q)
    (hloc : ∀ᶠ x in 𝓝[bandRect] q, f' x ∈ f '' bandRect) :
    ∃ θ : ℝ × ℝ → ℝ × ℝ, θ q = p ∧ DifferentiableWithinAt ℝ θ bandRect q ∧
      ∀ᶠ x in 𝓝[bandRect] q, θ x ∈ bandRect ∧ f (θ x) = f' x := by
  classical
  have hcomp : IsCompact (bandRect : Set (ℝ × ℝ)) := isCompact_Icc.prod isCompact_Icc
  let θ : ℝ × ℝ → ℝ × ℝ := fun x => Function.invFunOn f bandRect (f' x)
  have hθ : ∀ x, f' x ∈ f '' bandRect → θ x ∈ bandRect ∧ f (θ x) = f' x := fun x hx =>
    ⟨Function.invFunOn_mem hx, Function.invFunOn_eq hx⟩
  have hθq : θ q = p := by
    have h1 := hθ q ⟨p, hp, h⟩
    exact hinj h1.1 hp (h1.2.trans h.symm)
  have hev : ∀ᶠ x in 𝓝[bandRect] q, θ x ∈ bandRect ∧ f (θ x) = f' x := hloc.mono hθ
  -- the change of parameters is continuous at `q`
  have hcont : Tendsto θ (𝓝[bandRect] q) (𝓝[bandRect] (θ q)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hev.mono fun _ hx => hx.1⟩
    rw [hθq, tendsto_def]
    intro U hU
    obtain ⟨V, hVU, hVo, hpV⟩ := mem_nhds_iff.1 hU
    have hK : IsCompact (f '' (bandRect \ V)) :=
      (hcomp.diff hVo).image_of_continuousOn (hf.continuousOn.mono sdiff_subset)
    have hx : f' q ∉ f '' (bandRect \ V) := by
      rintro ⟨r, hr, hrq⟩
      exact hr.2 (hinj hr.1 hp (hrq.trans h.symm) ▸ hpV)
    filter_upwards [(hf'.continuousOn q hq) (hK.isClosed.isOpen_compl.mem_nhds hx), hev]
      with x hx1 hx2
    by_contra hxU
    exact hx1 ⟨θ x, ⟨hx2.1, fun hxV => hxU (hVU hxV)⟩, hx2.2⟩
  -- read in a chart
  have hφ : MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I (f' q)) (f' q) :=
    mdifferentiableAt_extChartAt (mem_chart_source H (f' q))
  have hfd : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) I f bandRect p :=
    (hf p hp).mdifferentiableWithinAt (by simp)
  have hfd' : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) I f' bandRect q :=
    (hf' q hq).mdifferentiableWithinAt (by simp)
  have hF' :=
    (hφ.hasMFDerivAt.comp_hasMFDerivWithinAt q hfd'.hasMFDerivWithinAt).hasFDerivWithinAt
  have hinv := isInvertible_mfderiv_extChartAt (I := I) (mem_extChartAt_source (I := I) (f' q))
  rw [← h] at hφ hinv
  let A : ℝ × ℝ →L[ℝ] E := (mfderiv I 𝓘(ℝ, E) (extChartAt I (f p)) (f p)).comp
    (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I f bandRect p)
  have hF : HasFDerivWithinAt (extChartAt I (f p) ∘ f) A bandRect p :=
    (hφ.hasMFDerivAt.comp_hasMFDerivWithinAt p hfd.hasMFDerivWithinAt).hasFDerivWithinAt
  obtain ⟨L, hL⟩ := exists_continuousLinearMap_leftInverse A (hinv.injective.comp himm)
  have hd := HasFDerivWithinAt.of_comp_of_leftInverse (g := θ) (t := bandRect) hcont
    (by rw [hθq]; exact hF) hF' ?_ hL hq
  · exact ⟨θ, hθq, hd.differentiableWithinAt, hev⟩
  · filter_upwards [hev] with x hx
    simp only [Function.comp_apply]
    rw [hx.2, h]

/-- A number that is nonnegative at the left end of an interval and nonpositive at its right end
points from `x` into the interval. -/
theorem exists_pos_forall_add_mul_mem {a b x v : ℝ} (hx : x ∈ Icc a b) (ha : x = a → 0 ≤ v)
    (hb : x = b → v ≤ 0) : ∃ r > 0, ∀ s ∈ Ioc 0 r, x + s * v ∈ Icc a b := by
  rcases le_total 0 v with hv | hv
  · rcases hx.2.eq_or_lt with h | h
    · have h0 : v = 0 := le_antisymm (hb h) hv
      exact ⟨1, one_pos, fun s _ => by simpa [h0] using hx⟩
    · refine ⟨(b - x) / (v + 1), div_pos (sub_pos.2 h) (by linarith), fun s hs => ⟨?_, ?_⟩⟩
      · linarith [hx.1, mul_nonneg hs.1.le hv]
      · have h1 := (le_div_iff₀ (by linarith)).1 hs.2
        linarith [hs.1]
  · rcases hx.1.eq_or_lt with h | h
    · have h0 : v = 0 := le_antisymm hv (ha h.symm)
      exact ⟨1, one_pos, fun s _ => by simpa [h0] using hx⟩
    · refine ⟨(x - a) / (1 - v), div_pos (sub_pos.2 h) (by linarith), fun s hs => ⟨?_, ?_⟩⟩
      · have h1 := (le_div_iff₀ (by linarith)).1 hs.2
        linarith [hs.1]
      · linarith [hx.2, mul_nonpos_of_nonneg_of_nonpos hs.1.le hv]

/-- A vector of the plane on which every linear form is nonnegative that takes its least value on
the rectangle `[0, 1] × [-1, 1]` at the point `p` points from `p` into the rectangle. -/
theorem exists_smul_add_mem {p v : ℝ × ℝ} (hp : p ∈ bandRect)
    (hv : ∀ L : ℝ × ℝ →L[ℝ] ℝ, (∀ x ∈ bandRect, L p ≤ L x) → 0 ≤ L v) :
    ∃ r > (0 : ℝ), p + r • v ∈ bandRect := by
  obtain ⟨r, hr, h1⟩ := exists_pos_forall_add_mul_mem (v := v.1) hp.1
    (fun h => hv (ContinuousLinearMap.fst ℝ ℝ ℝ) fun x hx => h.trans_le hx.1.1)
    (fun h => neg_nonneg.1 (hv (-ContinuousLinearMap.fst ℝ ℝ ℝ) fun x hx =>
      neg_le_neg (hx.1.2.trans_eq h.symm)))
  obtain ⟨r', hr', h2⟩ := exists_pos_forall_add_mul_mem (v := v.2) hp.2
    (fun h => hv (ContinuousLinearMap.snd ℝ ℝ ℝ) fun x hx => h.trans_le hx.2.1)
    (fun h => neg_nonneg.1 (hv (-ContinuousLinearMap.snd ℝ ℝ ℝ) fun x hx =>
      neg_le_neg (hx.2.2.trans_eq h.symm)))
  exact ⟨min r r', lt_min hr hr', h1 _ ⟨lt_min hr hr', min_le_left _ _⟩,
    h2 _ ⟨lt_min hr hr', min_le_right _ _⟩⟩

omit [T2Space W] [IsManifold I ∞ W] in
/-- The boundary of a region is determined locally by the region. -/
theorem mem_regionBoundary_iff_of_inter_eq {N N' V : Set W} (hV : IsOpen V)
    (hN : N ∩ V = N' ∩ V) {x : W} (hx : x ∈ V) :
    x ∈ regionBoundary I N ↔ x ∈ regionBoundary I N' := by
  have h1 : x ∈ frontier N ↔ x ∈ frontier N' := by
    have h2 := congrArg (fun s => x ∈ frontier s ∩ V) hN
    simpa only [frontier_inter_open_inter hV, mem_inter_iff, hx, and_true, eq_iff_iff] using h2
  have h3 : x ∈ N ↔ x ∈ N' := by
    simpa only [mem_inter_iff, hx, and_true, eq_iff_iff] using congrArg (x ∈ ·) hN
  exact or_congr h1 (and_congr_left fun _ => h3)

/-- **The velocities with which a link leaves its ends.**  Let `b`, `a` and `b'`, `a'` parametrise
relative framed links of the regions `N` and `N'`.  Let the regions agree in an open set `V`, where
the second link lies in the first.  A point of `V` on an end of a rectangle `a' j'` lies on an end
of a rectangle `a j`.
Every velocity with which a segment of the parameters leaves the end in `a' j'` is, up to a positive
factor, such a velocity in `a j`. -/
theorem exists_smul_mfderivWithin_eq {N N' V : Set W} {k n m k' n' m' : ℕ} {ξ : Fin k → ℝ → W}
    {ξ' : Fin k' → ℝ → W} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}
    {b' : Fin n' → ℝ × ℝ → W} {a' : Fin m' → ℝ × ℝ → W} (h : IsRelLinkParam I N ξ b a)
    (h' : IsRelLinkParam I N' ξ' b' a') (hV : IsOpen V) (hN : N ∩ V = N' ∩ V)
    (hL : (bandSet b' ∪ arcSet a') ∩ V ⊆ bandSet b ∪ arcSet a) (j' : Fin m')
    {q : ℝ × ℝ} (hq : q ∈ bandRect) (hq1 : q.1 = 0 ∨ q.1 = 1) (hqV : a' j' q ∈ V) :
    ∃ j, ∃ p ∈ bandRect, (p.1 = 0 ∨ p.1 = 1) ∧ a j p = a' j' q ∧
      ∀ q' ∈ bandRect, q'.1 ≠ q.1 → ∃ p' ∈ bandRect, p'.1 ≠ p.1 ∧ ∃ r > (0 : ℝ),
        (r • mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (a' j') bandRect q (q' - q) : E) =
          mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (a j) bandRect p (p' - p) := by
  have hcomp : IsCompact (bandRect : Set (ℝ × ℝ)) := isCompact_Icc.prod isCompact_Icc
  have hbd : ∀ y ∈ bandRect, y.1 = 0 ∨ y.1 = 1 → a' j' y ∈ V → a' j' y ∈ regionBoundary I N :=
    fun y hy h1 hyV => (mem_regionBoundary_iff_of_inter_eq hV hN hyV).2
      ((h'.2.2.2.2.2.2.1 j' y hy).2.2 h1)
  have hmem : ∀ y ∈ bandRect, a' j' y ∈ V → a' j' y ∈ bandSet b ∪ arcSet a := fun y hy hyV =>
    hL ⟨Or.inr ⟨j', y.1, y.2, hy.1.1, hy.1.2, abs_le.2 hy.2, rfl⟩, hyV⟩
  -- the point lies on a rectangle of the other parametrisation
  have hxb : a' j' q ∉ bandSet b := by
    rintro ⟨i, s, t, ht, hx⟩
    have h1 := hbd q hq hq1 hqV
    rw [← hx] at h1
    rcases h1 with hf | hb
    · exact hf.2 (h.2.1 i s t ht)
    · exact (I.isBoundaryPoint_iff_not_isInteriorPoint _).1 hb.2 (h.1.2.2.2.2 i s t ht)
  obtain ⟨j, s, t, hs0, hs1, ht, hpq⟩ := (hmem q hq hqV).resolve_left hxb
  obtain ⟨p, hp, hpq⟩ : ∃ p ∈ bandRect, a j p = a' j' q :=
    ⟨(s, t), ⟨⟨hs0, hs1⟩, abs_le.1 ht⟩, hpq⟩
  have hend : ∀ x ∈ bandRect, ∀ y ∈ bandRect, a j x = a' j' y → a' j' y ∈ V →
      (y.1 = 0 ∨ y.1 = 1) → x.1 = 0 ∨ x.1 = 1 := fun x hx y hy hxy hyV h1 =>
    (h.2.2.2.2.2.2.1 j x hx).2.1 (hxy ▸ hbd y hy h1 hyV)
  have hp1 := hend p hp q hq hpq hqV hq1
  -- near the point the link is this rectangle
  have hclosed : IsClosed (bandSet b ∪ ⋃ l ∈ {l : Fin m | l ≠ j}, a l '' bandRect) := by
    refine IsClosed.union ?_ (Set.toFinite _ |>.isClosed_biUnion fun l _ =>
      (hcomp.image_of_continuousOn (h.2.2.1 l).continuousOn).isClosed)
    rw [bandSet_eq_iUnion]
    exact isClosed_iUnion_of_finite fun i => (h.1.isCompact_band i).isClosed
  have hxC : a' j' q ∉ bandSet b ∪ ⋃ l ∈ {l : Fin m | l ≠ j}, a l '' bandRect := by
    rintro (hx | hx)
    · exact hxb hx
    · obtain ⟨l, hl, r, hr, hrx⟩ := mem_iUnion₂.1 hx
      exact hl (h.2.2.2.2.1 l j r hr p hp (hrx.trans hpq.symm)).1
  have hVev : ∀ᶠ y in 𝓝[bandRect] q, a' j' y ∈ V :=
    ((h'.2.2.1 j').continuousOn q hq) (hV.mem_nhds hqV)
  have hloc : ∀ᶠ y in 𝓝[bandRect] q, a' j' y ∈ a j '' bandRect := by
    filter_upwards [((h'.2.2.1 j').continuousOn q hq) (hclosed.isOpen_compl.mem_nhds hxC), hVev,
      eventually_mem_nhdsWithin] with y hyC hyV hy
    rcases hmem y hy hyV with h1 | ⟨l, s, t, hs0, hs1, ht, hy1⟩
    · exact absurd (Or.inl h1) hyC
    · have hst : (s, t) ∈ bandRect := ⟨⟨hs0, hs1⟩, abs_le.1 ht⟩
      by_cases hl : l = j
      · exact hl ▸ ⟨(s, t), hst, hy1⟩
      · exact (hyC (Or.inr (mem_iUnion₂.2 ⟨l, hl, (s, t), hst, hy1⟩))).elim
  obtain ⟨θ, hθ, hθd, hθe⟩ := exists_transition (h.2.2.1 j) (h'.2.2.1 j')
    (fun x hx y hy hxy => (h.2.2.2.2.1 j j x hx y hy hxy).2) hp hq (h.2.2.2.1 j p hp) hpq hloc
  have hu : UniqueDiffWithinAt ℝ bandRect q := HalfPlaneBand.uniqueDiffOn_bandRect q hq
  set Φ := fderivWithin ℝ θ bandRect q with hΦ
  -- the chain rule
  have hchain : ∀ v : ℝ × ℝ, (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (a' j') bandRect q v : E) =
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (a j) bandRect p (Φ v) := fun v => by
    have h1 : mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (a' j') bandRect q =
        mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (a j ∘ θ) bandRect q :=
      Filter.EventuallyEq.mfderivWithin_eq_of_mem (hθe.mono fun x hx => hx.2.symm) hq
    rw [h1, mfderivWithin_comp_of_preimage_mem_nhdsWithin_of_eq q
      (((h.2.2.1 j) p hp).mdifferentiableWithinAt (by simp)) hθd.mdifferentiableWithinAt
      (hθe.mono fun x hx => hx.1) hu.uniqueMDiffWithinAt hθ, mfderivWithin_eq_fderivWithin]
    rfl
  -- the end goes to an end
  have h01 : (Φ (0, 1)).1 = 0 := by
    have hin : Tendsto (fun t : ℝ => (q.1, t)) (𝓝[Icc (-1) 1] q.2) (𝓝[bandRect] q) :=
      tendsto_nhdsWithin_iff.2 ⟨((continuous_const.prodMk continuous_id).tendsto q.2).mono_left
        nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun t ht => ⟨hq.1, ht⟩⟩
    have hev : ∀ᶠ t in 𝓝[Icc (-1) 1] q.2, (θ (q.1, t)).1 = p.1 := by
      have hc : ∀ᶠ x in 𝓝[bandRect] q, |(θ x).1 - p.1| < 1 := by
        have h1 := (continuous_fst.continuousAt.comp_continuousWithinAt hθd.continuousWithinAt)
          (Metric.ball_mem_nhds (θ q).1 one_pos)
        rwa [hθ] at h1
      filter_upwards [hin ((hθe.and hc).and hVev), eventually_mem_nhdsWithin] with t ht ht1
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := ht
      have h5 := hend _ h1 (q.1, t) ⟨hq.1, ht1⟩ h2 h4 hq1
      rcases hp1 with h6 | h6 <;> rcases h5 with h7 | h7 <;> rw [h6, h7] at h3 ⊢ <;> norm_num at h3
    have hm : MapsTo (fun t : ℝ => (q.1, t)) (Icc (-1) 1) bandRect := fun t ht => ⟨hq.1, ht⟩
    have h1 : HasDerivWithinAt (fun t : ℝ => ((q.1, t) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ))
        (Icc (-1) 1) q.2 := (hasDerivWithinAt_const q.2 _ q.1).prodMk (hasDerivWithinAt_id q.2 _)
    have h2 := hθd.hasFDerivWithinAt.fst
    have hd := h2.comp_hasDerivWithinAt q.2 h1 hm
    exact (uniqueDiffOn_Icc (by norm_num) q.2 hq.2).eq_deriv _ hd
      ((hasDerivWithinAt_const q.2 _ p.1).congr_of_eventuallyEq_of_mem hev hq.2)
  have hlin : ∀ v, (Φ v).1 = (Φ (1, 0)).1 * v.1 := fun v => by
    have h2 : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    conv_lhs => rw [h2, map_add, map_smul, map_smul, Prod.fst_add, Prod.smul_fst, Prod.smul_fst,
      h01]
    simp [mul_comm]
  have hne : (Φ (1, 0)).1 ≠ 0 := by
    intro h0
    have hinj : Function.Injective Φ := fun v w hvw => h'.2.2.2.1 j' q hq (by
      have h1 := hchain v
      rw [hvw, ← hchain w] at h1
      exact h1)
    have h1 : Φ ((Φ (0, 1)).2 • ((1 : ℝ), (0 : ℝ)) - (Φ (1, 0)).2 • ((0 : ℝ), (1 : ℝ))) = 0 := by
      rw [map_sub, map_smul, map_smul]
      ext <;> simp [h0, h01, mul_comm]
    have h2 := hinj (h1.trans (map_zero Φ).symm)
    have h3 : (Φ (0, 1)).2 = 0 := by simpa using congrArg Prod.fst h2
    have h4 : ((0 : ℝ), (1 : ℝ)) = 0 := hinj ((Prod.ext h01 h3).trans (map_zero Φ).symm)
    simp at h4
  -- vectors that point into the rectangle go to such vectors
  refine ⟨j, p, hp, hp1, hpq, fun q' hq' hqq => ?_⟩
  have hcone : q' - q ∈ posTangentConeAt bandRect q :=
    sub_mem_posTangentConeAt_of_segment_subset (HalfPlaneBand.convex_bandRect.segment_subset hq hq')
  have hd := hθd.hasFDerivWithinAt
  have hpos : ∀ (L : ℝ × ℝ →L[ℝ] ℝ), (∀ x ∈ bandRect, L p ≤ L x) → 0 ≤ L (Φ (q' - q)) :=
    fun L hL => IsLocalMinOn.hasFDerivWithinAt_nonneg (f := L ∘ θ) (f' := L.comp Φ)
      (hθe.mono fun x hx => by simpa only [Function.comp_apply, hθ] using hL _ hx.1)
      (L.hasFDerivAt.comp_hasFDerivWithinAt q hd) hcone
  have hne1 : (Φ (q' - q)).1 ≠ 0 := by
    rw [hlin]
    exact mul_ne_zero hne (sub_ne_zero.2 hqq)
  obtain ⟨r, hr, hrp⟩ := exists_smul_add_mem hp hpos
  refine ⟨p + r • Φ (q' - q), hrp, ?_, r, hr, ?_⟩
  · exact fun h1 => hne1 ((mul_eq_zero.1 (left_eq_add.1 h1.symm)).resolve_left hr.ne')
  · rw [hchain, add_sub_cancel_left]
    exact (map_smul (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (a j) bandRect p : ℝ × ℝ →L[ℝ] E) r _).symm

/-- **Transversality is a property of the link near its ends.**  Let `b`, `a` and `b'`, `a'`
parametrise relative framed links of the regions `N` and `N'`.  Let the regions agree in an open set
`V` which contains the ends of the second link, and let the second link lie in the first one there.
If the first link is transverse to the boundary, then so is the second. -/
theorem _root_.Skein.IsTransverseToBoundary.of_inter_subset_of_ends {N N' V : Set W}
    {k n m k' n' m' : ℕ} {ξ : Fin k → ℝ → W} {ξ' : Fin k' → ℝ → W} {b : Fin n → ℝ × ℝ → W}
    {a : Fin m → ℝ × ℝ → W} {b' : Fin n' → ℝ × ℝ → W} {a' : Fin m' → ℝ × ℝ → W}
    (ht : IsTransverseToBoundary I N a) (h : IsRelLinkParam I N ξ b a)
    (h' : IsRelLinkParam I N' ξ' b' a') (hV : IsOpen V) (hN : N ∩ V = N' ∩ V)
    (ha' : ∀ j, ∀ q ∈ bandRect, q.1 = 0 ∨ q.1 = 1 → a' j q ∈ V)
    (hL : (bandSet b' ∪ arcSet a') ∩ V ⊆ bandSet b ∪ arcSet a) :
    IsTransverseToBoundary I N' a' := by
  intro j' q hq hq1 q' hq' hne γ hγ hγN hγ0 heq
  have hqV : a' j' q ∈ V := ha' j' q hq hq1
  obtain ⟨j, p, hp, hp1, hpq, hdir⟩ := exists_smul_mfderivWithin_eq h h' hV hN hL j' hq hq1 hqV
  obtain ⟨p', hp', hpp, r, hr, hrq⟩ := hdir q' hq' hne
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  -- the path stays in `V` for a short time
  obtain ⟨δ, hδ, hδV⟩ : ∃ δ > 0, ∀ u ∈ Icc (0 : ℝ) 1, u < δ → γ u ∈ V := by
    have h1 : γ ⁻¹' V ∈ 𝓝[Icc 0 1] (0 : ℝ) :=
      (hγ.continuousOn 0 h0) (hV.mem_nhds (hγ0 ▸ hqV))
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 h1
    refine ⟨δ, hδ, fun u hu hud => hsub ⟨?_, hu⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
    exact hud
  -- run through it more slowly
  set ε : ℝ := min 1 (min (δ / 2) r) with hε
  have hε0 : 0 < ε := lt_min one_pos (lt_min (by positivity) hr)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεδ : ε < δ := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  have hεr : ε ≤ r := (min_le_right _ _).trans (min_le_right _ _)
  have hmaps : MapsTo (fun u : ℝ => ε * u) (Icc 0 1) (Icc 0 1) := fun u hu =>
    ⟨mul_nonneg hε0.le hu.1, mul_le_one₀ hε1 hu.1 hu.2⟩
  have hmul : HasDerivWithinAt (fun u : ℝ => ε * u) ε (Icc 0 1) 0 := by
    simpa using (hasDerivWithinAt_id (0 : ℝ) (Icc 0 1)).const_mul ε
  have hu : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) 0 := uniqueDiffOn_Icc zero_lt_one 0 h0
  refine ht j p hp hp1 (p + (ε / r) • (p' - p)) ?_ ?_ (γ ∘ fun u => ε * u)
    (hγ.comp (contDiff_const.mul contDiff_id).contMDiff.contMDiffOn hmaps) (fun u hu => ?_) ?_ ?_
  · exact HalfPlaneBand.convex_bandRect.add_smul_sub_mem hp hp'
      ⟨div_nonneg hε0.le hr.le, (div_le_one hr).2 hεr⟩
  · exact fun h1 => hpp (sub_eq_zero.1 ((mul_eq_zero.1 (left_eq_add.1 h1.symm)).resolve_left
      (div_pos hε0 hr).ne'))
  · have h1 : ε * u < δ := (mul_le_of_le_one_right hε0.le hu.2).trans_lt hεδ
    exact (mem_regionBoundary_iff_of_inter_eq hV hN (hδV _ (hmaps hu) h1)).2 (hγN _ (hmaps hu))
  · simp [hγ0, hpq]
  · rw [mfderivWithin_comp_of_eq (y := 0) ((hγ 0 h0).mdifferentiableWithinAt (by simp))
      hmul.differentiableWithinAt.mdifferentiableWithinAt hmaps hu.uniqueMDiffWithinAt (by simp),
      mfderivWithin_eq_fderivWithin]
    let A : ℝ →L[ℝ] E := mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc 0 1) 0
    let B : ℝ × ℝ →L[ℝ] E := mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (a j) bandRect p
    let B' : ℝ × ℝ →L[ℝ] E := mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (a' j') bandRect q
    have h1 : A 1 = B' (q' - q) := heq
    have h2 : r • B' (q' - q) = B (p' - p) := hrq
    change A (fderivWithin ℝ (fun u => ε * u) (Icc 0 1) 0 1) = B (p + (ε / r) • (p' - p) - p)
    rw [fderivWithin_derivWithin, hmul.derivWithin hu, add_sub_cancel_left, map_smul,
      ← h2, ← h1, smul_smul, div_mul_cancel₀ _ hr.ne', ← map_smul, smul_eq_mul, mul_one]

/-- **Transversality is a property of the link near the framed points**: the case of an open set `V`
which contains the framed points of the second link. -/
theorem _root_.Skein.IsTransverseToBoundary.of_inter_subset {N N' V : Set W} {k n m k' n' m' : ℕ}
    {ξ : Fin k → ℝ → W} {ξ' : Fin k' → ℝ → W} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}
    {b' : Fin n' → ℝ × ℝ → W} {a' : Fin m' → ℝ × ℝ → W} (ht : IsTransverseToBoundary I N a)
    (h : IsRelLinkParam I N ξ b a) (h' : IsRelLinkParam I N' ξ' b' a') (hV : IsOpen V)
    (hN : N ∩ V = N' ∩ V) (hξ' : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ' i t ∈ V)
    (hL : (bandSet b' ∪ arcSet a') ∩ V ⊆ bandSet b ∪ arcSet a) :
    IsTransverseToBoundary I N' a' := by
  refine ht.of_inter_subset_of_ends h h' hV hN (fun j q hq hq1 => ?_) hL
  obtain ⟨i, i', hi⟩ := h'.2.2.2.2.2.2.2.1 j
  rcases hq1 with h0 | h0
  · rw [show q = (0, q.2) from Prod.ext h0 rfl, (hi q.2 hq.2).1]
    exact hξ' i _ ⟨neg_le_neg hq.2.2, neg_le.1 hq.2.1⟩
  · rw [show q = (1, q.2) from Prod.ext h0 rfl, (hi q.2 hq.2).2]
    exact hξ' i' _ hq.2

/-- **Transversality does not depend on the parametrisation** of a relative framed link. -/
theorem _root_.Skein.IsTransverseToBoundary.of_union_eq {N : Set W} {k n m k' n' m' : ℕ}
    {ξ : Fin k → ℝ → W} {ξ' : Fin k' → ℝ → W} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}
    {b' : Fin n' → ℝ × ℝ → W} {a' : Fin m' → ℝ × ℝ → W} (ha : IsTransverseToBoundary I N a)
    (h : IsRelLinkParam I N ξ b a) (h' : IsRelLinkParam I N ξ' b' a')
    (hL : bandSet b ∪ arcSet a = bandSet b' ∪ arcSet a') : IsTransverseToBoundary I N a' :=
  ha.of_inter_subset h h' isOpen_univ rfl (fun _ _ _ => mem_univ _) (hL ▸ inter_subset_left)

end FurtherNotions.TransverseEnds
