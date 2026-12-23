import Canon.Bridge.Proofs.Surface.CutSystem.Reduce
import Canon.Bridge.Proofs.Surface.DehnLickorish.BandArc
import Canon.Lemmas.Surface.NormalCurve
import Canon.Surface.Wajnryb.Proofs.Stabiliser.Separation.StandardModel
import Mathlib.AlgebraicGeometry.EllipticCurve.Jacobian.Basic
import Mathlib.Combinatorics.SimpleGraph.Regularity.Bound

/-!
# A lower bound for crossings

Let a lift of a curve `b` to a simply connected covering meet the components over a curve `a`
that is transverse to it.  Either every loop freely homotopic to `b` meets `a` at least as often as
`b` does, or two crossings consecutive along `b` lie on one component.

## Main results

* `FurtherProofs.DInvariant.Canon.exists_periodic_lift`: loops lift to paths moved by a deck
  transformation.
* `FurtherProofs.DInvariant.Canon.ncard_le_encard_preimage_or_exists_return`,
  `FurtherProofs.DInvariant.Canon.ncard_le_or_exists_return`: the bound, or the two crossings. -/

noncomputable section

open Set Function Filter Surface Topology

open scoped Manifold ContDiff Topology

namespace FurtherProofs.DInvariant.Canon

open _root_.Canon

variable {F : Type} [TopologicalSpace F] {E : Type} [TopologicalSpace E] [SimplyConnectedSpace E]
  [LocallyPathConnectedSpace E] {p : E → F}

/-- A loop lifts through each point over its start to a path which one deck transformation moves
by a period. -/
theorem exists_periodic_lift (hp : IsCoveringMap p) {f : ℝ → F} (hf : Continuous f)
    (hfp : Periodic f 1) {e₀ : E} (he₀ : p e₀ = f 0) :
    ∃ (L : C(ℝ, E)) (g : deckTransformations p), L 0 = e₀ ∧ (∀ s, p (L s) = f s) ∧
      ∀ s, L (s + 1) = g • L s := by
  obtain ⟨L, ⟨hL0, hL⟩, -⟩ := hp.existsUnique_continuousMap_lifts ⟨f, hf⟩ (0 : ℝ) e₀ he₀
  have hLf : ∀ s, p (L s) = f s := congrFun hL
  obtain ⟨g, hg⟩ := exists_deckTransformation_apply_eq hp
    (show p (L 1) = p (L 0) by rw [hLf, hLf, ← zero_add (1 : ℝ), hfp])
  refine ⟨L, g, hL0, hLf, congrFun (hp.eq_of_comp_eq (L.continuous.comp (continuous_add_const 1))
    (g.1.continuous.comp L.continuous) (funext fun s => ?_) (0 : ℝ) ?_)⟩
  · show p (L (s + 1)) = p (g • L s)
    rw [show p (g • L s) = p (L s) from g.2 _, hLf, hLf, hfp]
  · show L (0 + 1) = g • L 0
    rw [zero_add, hg]

variable [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F]

omit [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] [IsManifold (𝓡 2) ∞ F] in
/-- The two-sided set of the core of a band and a covering, with heights those of the band. -/
theorem exists_twoSidedFamily (hp : IsCoveringMap p) {e : ℝ × ℝ → F}
    (he : IsAnnularBand (𝓡 2) e) :
    ∃ W : TwoSidedFamily Unit F E, W.proj = p ∧ (∀ i, W.set i = (he.parallel 0).range) ∧
      ∀ q : ℝ × ℝ, |q.2| < 1 → TwoSidedLift.height (W.collar ()) (e q) = q.2 := by
  obtain ⟨b, hb, hbe⟩ := he.exists_isOpenEmbedding_circle
  set C := (he.parallel 0).range
  have hbC : ∀ z, b (z, 0) ∈ C := fun z => ⟨Complex.arg (z : ℂ) / (2 * Real.pi), by
    show e (_, 0) = _
    rw [← hbe, mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg]⟩
  let j : Circle → C := fun z => ⟨b (z, 0), hbC z⟩
  have hj : Continuous j := (hb.continuous.comp (Continuous.prodMk_left 0)).subtype_mk _
  have hjb : Bijective j := ⟨fun z w h => congrArg Prod.fst
    (hb.injective (congrArg Subtype.val h : b (z, 0) = b (w, 0))), fun x => by
      obtain ⟨t, ht⟩ := x.2
      exact ⟨Circle.exp (2 * Real.pi * t), Subtype.ext ((hbe t 0).trans ht)⟩⟩
  let θ : Circle ≃ₜ C := hj.homeoOfEquivCompactToT2 (f := Equiv.ofBijective j hjb)
  let c : C × Ioo (-1 : ℝ) 1 → F := fun x => b (θ.symm x.1, (x.2 : ℝ))
  have hc : IsOpenEmbedding c :=
    hb.comp (θ.symm.isOpenEmbedding.prodMap isOpen_Ioo.isOpenEmbedding_subtypeVal)
  have hc0 : ∀ x : C, c (x, ⟨0, by simp⟩) = x := fun x =>
    congrArg Subtype.val (θ.apply_symm_apply x)
  refine ⟨⟨fun _ => C, fun _ => (he.parallel 0).isCompact_range, fun _ => c, fun _ => hc,
    fun _ => hc0, fun h => absurd (Subsingleton.elim _ _) h, p, hp⟩, rfl, fun _ => rfl, ?_⟩
  intro q hq
  have : e q = c (θ (Circle.exp (2 * Real.pi * q.1)), ⟨q.2, abs_lt.1 hq⟩) := by
    show e q = b (θ.symm (θ _), q.2)
    rw [θ.symm_apply_apply, hbe]
  rw [this, TwoSidedLift.height_apply hc.injective]

/-- Either a lift of the second curve meets each component over the first at most once, and then
every loop freely homotopic to the second curve has, in one period, at least as many parameters
on the first as there are crossings, or the lift has two consecutive crossings, less than a
period apart, on one component over the first. -/
theorem ncard_le_encard_preimage_or_exists_return (o : ManifoldOrientation (𝓡 2) F)
    {a b : SimpleClosedCurve (𝓡 2) F} (ht : a.IsTransverse b) (hp : IsCoveringMap p) {β : C(ℝ, E)}
    {g : deckTransformations p} (hβ : ∀ s, p (β s) = b s) (hg : ∀ s, β (s + 1) = g • β s)
    {ψ : ℝ → F} (hψ : LoopHomotopic b.toFun ψ) :
    (∀ t t', b t ∈ a.range → β t' ∈ connectedComponentIn (p ⁻¹' a.range) (β t) → t = t') ∧
        ((a.range ∩ b.range).ncard : ℕ∞) ≤ (Ico (0 : ℝ) 1 ∩ ψ ⁻¹' a.range).encard ∨
      ∃ t₀ t₁, t₀ < t₁ ∧ t₁ < t₀ + 1 ∧ b t₀ ∈ a.range ∧ b t₁ ∈ a.range ∧
        (∀ t ∈ Ioo t₀ t₁, b t ∉ a.range) ∧
        β t₁ ∈ connectedComponentIn (p ⁻¹' a.range) (β t₀) := by
  classical
  obtain ⟨e, he, hcore⟩ := exists_annularBand o a
  have hea : (he.parallel 0).range = a.range := congrArg range (funext hcore)
  have htb : (he.parallel 0).IsTransverse b := by
    rwa [show he.parallel 0 = a from SimpleClosedCurve.ext_toFun (funext hcore)]
  obtain ⟨W, hWp, hWset, hheight⟩ := exists_twoSidedFamily hp he
  subst hWp
  set Z := b.toFun ⁻¹' a.range with hZ
  -- the components through the crossings
  have hwall : ∀ t ∈ Z, ∃ D : W.Wall, β t ∈ D.1.2 := fun t htZ =>
    (TwoSidedFamily.exists_wall (F := W) (i := ()) (y := β t)
      (by rw [hWset, hea, hβ]; exact htZ)).imp fun D h => h.2
  have hZmem : ∀ {t} {D : W.Wall}, β t ∈ D.1.2 → t ∈ Z := fun {t D} h => by
    show b t ∈ a.range
    rw [← hβ, ← hea, ← hWset D.1.1]
    exact D.proj_mem h
  have hZint : ∀ t, ∀ m : ℤ, t ∈ Z → t + m ∈ Z := fun t m h => by
    show b (t + m) ∈ a.range
    rw [show t + (m : ℝ) = t + m * 1 by ring, b.periodic.int_mul m t]
    exact h
  -- at a crossing the side changes as the height does
  set dir : ℝ → Bool := fun t => decide (0 < deriv (fun u => bandHeight e (b u)) t) with hdir
  have hflip : ∀ {t} {D : W.Wall}, β t ∈ D.1.2 →
      (∀ᶠ s in 𝓝[<] t, W.configuration.side D (β s) = !dir t) ∧
        ∀ᶠ s in 𝓝[>] t, W.configuration.side D (β s) = !!dir t := by
    intro t D htD
    obtain ⟨htr, hy0⟩ := he.mem_range_parallel_iff.1 (show b t ∈ (he.parallel 0).range by
      rw [hea]
      exact hZmem htD)
    set y := fun u => bandHeight e (b u) with hy
    have hd : deriv y t ≠ 0 := (he.isTransverse_parallel_iff b 0).1 htb t htr hy0
    have hyd : HasDerivAt y (deriv y t) t :=
      ((he.contDiffAt_height_comp b htr).differentiableAt (by simp)).hasDerivAt
    have hsgn : ∀ᶠ s in 𝓝 t, (0 < y s ↔ W.configuration.side D (β s) = true) := by
      have h1 := β.continuous.continuousAt.eventually (D.eventually_sign_sideFun htD)
      have h2 : ∀ᶠ s in 𝓝 t, b s ∈ range e := b.contMDiff_toFun.continuous.continuousAt.eventually
        (he.isOpen_range.mem_nhds htr)
      have h3 : ∀ᶠ s in 𝓝 t, |y s| < 1 := hyd.continuousAt.abs.eventually
        (gt_mem_nhds (by simp [hy, hy0]))
      filter_upwards [h1, h2, h3] with s hs1 hs2 hs3
      obtain ⟨q, hq⟩ := hs2
      have hyq : y s = q.2 := by rw [hy]; dsimp only; rw [← hq, he.bandHeight_apply]
      have hh : TwoSidedLift.height (W.collar D.1.1) (W.proj (β s)) = y s := by
        rw [hβ, ← hq, hyq]
        exact hheight q (hyq ▸ hs3)
      rw [hh] at hs1
      show 0 < y s ↔ decide (0 < D.sideFun (β s)) = true
      rw [decide_eq_true_iff, ← sign_eq_one_iff, ← hs1, sign_eq_one_iff]
    have hslope := hasDerivAt_iff_tendsto_slope.1 hyd
    have hyt : y t = 0 := hy0
    rcases hd.lt_or_gt with hneg | hpos
    · have hev := hslope.eventually (gt_mem_nhds hneg)
      rw [show dir t = false from decide_eq_false (not_lt.2 hneg.le)]
      refine ⟨?_, ?_⟩
      · filter_upwards [hsgn.filter_mono nhdsWithin_le_nhds,
          hev.filter_mono (nhdsWithin_mono _ fun s (hs : s < t) => hs.ne), self_mem_nhdsWithin]
          with s hs hs' (hlt : s < t)
        rw [slope_def_field, hyt, sub_zero, div_neg_iff] at hs'
        exact hs.1 (by rcases hs' with ⟨h1, -⟩ | ⟨-, h2⟩ <;> linarith)
      · filter_upwards [hsgn.filter_mono nhdsWithin_le_nhds,
          hev.filter_mono (nhdsWithin_mono _ fun s (hs : t < s) => hs.ne'), self_mem_nhdsWithin]
          with s hs hs' (hlt : t < s)
        rw [slope_def_field, hyt, sub_zero, div_neg_iff] at hs'
        exact Bool.eq_false_iff.2 fun h => by
          have := hs.2 h; rcases hs' with ⟨-, h2⟩ | ⟨h1, -⟩ <;> linarith
    · have hev := hslope.eventually (lt_mem_nhds hpos)
      rw [show dir t = true from decide_eq_true hpos]
      refine ⟨?_, ?_⟩
      · filter_upwards [hsgn.filter_mono nhdsWithin_le_nhds,
          hev.filter_mono (nhdsWithin_mono _ fun s (hs : s < t) => hs.ne), self_mem_nhdsWithin]
          with s hs hs' (hlt : s < t)
        rw [slope_def_field, hyt, sub_zero, div_pos_iff] at hs'
        exact Bool.eq_false_iff.2 fun h => by
          have := hs.2 h; rcases hs' with ⟨-, h2⟩ | ⟨h1, -⟩ <;> linarith
      · filter_upwards [hsgn.filter_mono nhdsWithin_le_nhds,
          hev.filter_mono (nhdsWithin_mono _ fun s (hs : t < s) => hs.ne'), self_mem_nhdsWithin]
          with s hs hs' (hlt : t < s)
        rw [slope_def_field, hyt, sub_zero, div_pos_iff] at hs'
        exact hs.1 (by rcases hs' with ⟨h1, -⟩ | ⟨-, h2⟩ <;> linarith)
  -- a component crossed once in an interval separates its ends
  have hsingle : ∀ {D : W.Wall} {u t v : ℝ}, u < t → t < v → β t ∈ D.1.2 →
      (∀ s ∈ Icc u v, β s ∈ D.1.2 → s = t) →
      W.configuration.side D (β u) ≠ W.configuration.side D (β v) := fun {D u t v} h1 h2 h3 h4 =>
    TwoSidedFamily.side_ne_of_flip β.continuous h1 h2 h4 (hflip h3).1 (hflip h3).2
  have hsame : ∀ {D V : W.Wall}, D ≠ V → ∀ {y}, y ∈ D.1.2 → y ∉ V.1.2 := fun {D V} hne {y} hy hy' =>
    hne (TwoSidedFamily.Wall.eq_of_mem (Subsingleton.elim _ _) hy hy')
  have hmove : ∀ {D V : W.Wall} (m : ℤ) {t s : ℝ}, β t ∈ D.1.2 → β (t + m) ∈ V.1.2 →
      β s ∈ D.1.2 → β (s + m) ∈ V.1.2 := fun {D V} m {t s} h1 h2 h3 => by
    rw [deckTransformations_apply_add_int g hg] at h2 ⊢
    exact TwoSidedFamily.smul_mem _ (Subsingleton.elim _ _) h1 h2 h3
  by_cases hret : ∃ t t', t < t' ∧ ∃ D : W.Wall, β t ∈ D.1.2 ∧ β t' ∈ D.1.2
  · right
    obtain ⟨t, t', htt, D, htD, ht'D⟩ := hret
    -- move the pair to the first period and take the shortest
    set m : ℤ := -⌊t⌋
    set D₀ : ℝ := t' + m + 1 with hD₀
    set P : Set (ℝ × ℝ) := {q | q ∈ (Icc 0 1 ∩ Z) ×ˢ (Icc 0 D₀ ∩ Z) ∧ q.1 < q.2 ∧
      ∃ D : W.Wall, β q.1 ∈ D.1.2 ∧ β q.2 ∈ D.1.2}
    have hfin : P.Finite :=
      ((finite_crossings o ht 0 1).prod (finite_crossings o ht 0 D₀)).subset fun q hq => hq.1
    obtain ⟨V, hV⟩ := hwall (t + m) (hZint t m (hZmem htD))
    have h0 : (0 : ℝ) ≤ t + m ∧ t + m < 1 := by
      simp only [m, Int.cast_neg]
      exact ⟨by linarith [Int.floor_le t], by linarith [Int.lt_floor_add_one t]⟩
    obtain ⟨q, hqP, hmin⟩ := P.exists_min_image (fun q => q.2 - q.1) hfin
      ⟨(t + m, t' + m), ⟨⟨⟨h0.1, h0.2.le⟩, hZint t m (hZmem htD)⟩,
        ⟨by linarith, by linarith⟩, hZint t' m (hZmem ht'D)⟩, by linarith, V, hV,
        hmove m htD hV ht'D⟩
    obtain ⟨⟨⟨h0', -⟩, hqD₀, -⟩, hlt, D, hq₀, hq₁⟩ := hqP
    -- no shorter pair anywhere below the end
    have hshort : ∀ u v, q.1 ≤ u → u < v → v ≤ q.2 → v - u < q.2 - q.1 →
        ∀ D : W.Wall, β u ∈ D.1.2 → β v ∉ D.1.2 := by
      intro u v hu huv hv hlen D huD hvD
      set k : ℤ := -⌊u⌋ with hk
      obtain ⟨V, hV⟩ := hwall (u + k) (hZint u k (hZmem huD))
      have hk0 : (k : ℝ) = -(⌊u⌋ : ℝ) := by simp [k]
      have hk1 : (k : ℝ) ≤ 0 := by
        rw [hk0, neg_nonpos, Int.cast_nonneg_iff]
        exact Int.floor_nonneg.2 (h0'.1.trans hu)
      have := hmin (u + k, v + k) ⟨⟨⟨⟨by linarith [Int.floor_le u],
        by linarith [Int.lt_floor_add_one u]⟩, hZint u k (hZmem huD)⟩,
          ⟨by linarith [Int.floor_le u], by linarith [hqD₀.2]⟩, hZint v k (hZmem hvD)⟩,
          by linarith, V, hV, hmove k huD hV hvD⟩
      simp only at this
      linarith
    have hfree : ∀ s ∈ Ioo q.1 q.2, b s ∉ a.range := by
      intro s hs hsZ
      obtain ⟨V, hV⟩ := hwall s hsZ
      have hne : D ≠ V := fun e =>
        hshort q.1 s le_rfl hs.1 hs.2.le (by linarith [hs.2]) D hq₀ (e ▸ hV)
      refine hsingle hs.1 hs.2 hV (fun u hu huV => ?_) (W.configuration.side_eq
        (fun hm => ?_) hne.symm hq₀ hq₁)
      · rcases hu.1.eq_or_lt with rfl | hu1
        · exact absurd huV (hsame hne hq₀)
        rcases hu.2.eq_or_lt with rfl | hu2
        · exact absurd huV (hsame hne hq₁)
        by_contra hus
        rcases lt_or_gt_of_ne hus with h | h
        · exact hshort u s hu1.le h hs.2.le (by linarith [hs.2]) V huV hV
        · exact hshort s u hs.1.le h hu2.le (by linarith [hs.1]) V hV huV
      · obtain ⟨-, y, hy, hy'⟩ := hm
        exact hsame hne.symm hy hy'
    have hle : q.2 ≤ q.1 + 1 := not_lt.1 fun h =>
      hfree (q.1 + 1) ⟨by linarith, h⟩ (show q.1 + 1 ∈ Z by simpa using hZint q.1 1 (hZmem hq₀))
    refine ⟨q.1, q.2, hlt, lt_of_le_of_ne hle fun h => ?_, hZmem hq₀, hZmem hq₁, hfree, ?_⟩
    · -- a component cannot be crossed twice in one direction only
      have hdir1 : dir q.2 = dir q.1 := by
        simp only [hdir, h]
        rw [← deriv_comp_add_const]
        congr 3
        exact funext fun u => congrArg _ (b.periodic u)
      obtain ⟨u, hu, hu'⟩ := ((hflip hq₀).2.and (Ioo_mem_nhdsGT hlt)).exists
      obtain ⟨v, hv, hv'⟩ := ((hflip hq₁).1.and (Ioo_mem_nhdsLT hu'.2)).exists
      have : W.configuration.side D (β u) = W.configuration.side D (β v) :=
        TwoSidedFamily.side_eq_of_isPreconnected β.continuous isPreconnected_Ioo
          (fun s hs hsD => hfree s hs (hZmem hsD)) hu' ⟨hu'.1.trans hv'.1, hv'.2⟩
      rw [hu, hv, hdir1] at this
      cases hd : dir q.1 <;> simp [hd] at this
    · have hD : D.1.2 = connectedComponentIn (W.proj ⁻¹' a.range) (β q.1) := by
        rw [D.eq_connectedComponentIn hq₀, hWset, hea]
      exact hD ▸ hq₁
  · left
    push Not at hret
    have honce : ∀ {t s : ℝ} {D : W.Wall}, β t ∈ D.1.2 → β s ∈ D.1.2 → t = s :=
      fun {t s D} h1 h2 => by
        rcases lt_trichotomy t s with h | h | h
        exacts [absurd h2 (hret t s h D h1), h, absurd h1 (hret s t h D h2)]
    refine ⟨fun t t' h h' => ?_, ?_⟩
    · obtain ⟨D, hD⟩ := hwall t h
      refine honce hD ?_
      rwa [D.eq_connectedComponentIn hD, hWset, hea]
    -- the homotopy in the covering
    obtain ⟨H, hH, hH0, hH1, hHp⟩ := hψ
    have hψp : Periodic ψ 1 := fun t => by rw [← hH1, ← hH1, hHp]
    obtain ⟨Ĥ, ⟨hĤ0, hĤ⟩, -⟩ := hp.existsUnique_continuousMap_lifts
      (⟨H, hH⟩ : C(ℝ × ℝ, F)) ((0 : ℝ), (0 : ℝ)) (β 0) (by simp [hβ, hH0])
    have hĤp : ∀ q, W.proj (Ĥ q) = H q := congrFun hĤ
    have hshift : ∀ u t, Ĥ (u, t + 1) = g • Ĥ (u, t) := fun u t => congrFun
      (hp.eq_of_comp_eq (g₁ := fun q : ℝ × ℝ => Ĥ (q.1, q.2 + 1)) (g₂ := fun q => g • Ĥ q)
        (by fun_prop) (g.1.continuous.comp Ĥ.continuous) (funext fun q => by
          show W.proj (Ĥ (q.1, q.2 + 1)) = W.proj (g • Ĥ q)
          rw [show W.proj (g • Ĥ q) = W.proj (Ĥ q) from g.2 _, hĤp, hĤp, hHp])
        ((0 : ℝ), (0 : ℝ)) (by
          show Ĥ (0, 0 + 1) = g • Ĥ (0, 0)
          rw [hĤ0, ← hg, zero_add]
          have := congrFun (hp.eq_of_comp_eq (g₁ := fun t : ℝ => Ĥ (0, t)) (g₂ := β)
            (by fun_prop) β.continuous (funext fun t => by
              show W.proj (Ĥ (0, t)) = W.proj (β t)
              rw [hĤp, hH0, hβ]) 0 hĤ0) 1
          exact this)) (u, t)
    set δ : ℝ → E := fun t => Ĥ (1, t)
    have hδc : Continuous δ := Ĥ.continuous.comp (Continuous.prodMk_right 1)
    have hδψ : ∀ t, W.proj (δ t) = ψ t := fun t => (hĤp _).trans (hH1 t)
    -- each crossing forces one of the loop
    have hfar : ∀ t ∈ Ico (0 : ℝ) 1 ∩ Z, ∃ s, ∀ D : W.Wall, β t ∈ D.1.2 → δ s ∈ D.1.2 := by
      intro t htI
      obtain ⟨D, hD⟩ := hwall t htI.2
      have hinv : ∀ j : ℤ, j ≠ 0 → g ^ j • β t ∉ D.1.2 := fun j hj h => hj <| by
        rw [← deckTransformations_apply_add_int g hg] at h
        exact_mod_cast (by linarith [honce hD h] : (j : ℝ) = 0)
      obtain ⟨M, hM⟩ := TwoSidedFamily.exists_bound_side_eq (δ := δ) g D hD hinv hg (hshift 1)
      set N : ℤ := M + 2 with hN
      have hN' : (t : ℝ) < N := by
        push_cast [hN]; linarith [htI.1.2, (Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
      have hN'' : ((-N : ℤ) : ℝ) < t := by
        push_cast [hN]; linarith [htI.1.1, (Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
      have hne := hsingle hN'' hN' hD fun s _ hs => honce hs hD
      rw [hM (-N) (by omega), hM N (by omega)] at hne
      obtain ⟨s, -, hs⟩ := TwoSidedFamily.exists_mem_of_side_ne (γ := δ) hδc
        (by linarith) hne
      exact ⟨s, fun V hV => TwoSidedFamily.Wall.eq_of_mem (Subsingleton.elim _ _) hD hV ▸ hs⟩
    choose! s hs using hfar
    have hinj : InjOn (fun t => Int.fract (s t)) (Ico (0 : ℝ) 1 ∩ Z) := by
      intro t htI t' htI' he'
      obtain ⟨j, hj⟩ : ∃ j : ℤ, s t' = s t + j :=
        ⟨⌊s t'⌋ - ⌊s t⌋, by
          have h1 := Int.fract_add_floor (s t)
          have h2 := Int.fract_add_floor (s t')
          simp only at he'
          push_cast
          linarith⟩
      obtain ⟨D, hD⟩ := hwall t htI.2
      obtain ⟨D', hD'⟩ := hwall t' htI'.2
      have h1 : δ (s t + j) ∈ D'.1.2 := hj ▸ hs t' htI' D' hD'
      rw [deckTransformations_apply_add_int (f := δ) g (hshift 1)] at h1
      have h2 := TwoSidedFamily.smul_mem _ (Subsingleton.elim _ _) (hs t htI D hD) h1 hD
      rw [← deckTransformations_apply_add_int g hg] at h2
      have h3 := honce h2 hD'
      have hj0 : j = 0 := by
        have : |(j : ℝ)| < 1 := abs_lt.2
          ⟨by linarith [htI.1.2, htI'.1.1], by linarith [htI.1.1, htI'.1.2]⟩
        exact int_eq_zero_of_abs_lt this
      simpa [hj0] using h3
    have hk : (a.range ∩ b.range).ncard = (Ico (0 : ℝ) 1 ∩ Z).ncard := by
      rw [b.ncard_inter_range a.range 0, zero_add]
    rw [hk, (((finite_crossings o ht 0 1).subset
      (inter_subset_inter_left _ Ico_subset_Icc_self)) : (Ico (0 : ℝ) 1 ∩ Z).Finite).cast_ncard_eq,
      ← hinj.encard_image]
    refine encard_le_encard ?_
    rintro _ ⟨t, htI, rfl⟩
    refine ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_⟩
    obtain ⟨D, hD⟩ := hwall t htI.2
    show ψ (Int.fract (s t)) ∈ a.range
    have hfr : ψ (Int.fract (s t)) = ψ (s t) := by
      rw [← Int.self_sub_floor, ← mul_one (⌊s t⌋ : ℝ)]
      exact hψp.sub_int_mul_eq _
    rw [hfr, ← hδψ, ← hea, ← hWset D.1.1]
    exact D.proj_mem (hs t htI D hD)

/-- Either every loop freely homotopic to the second curve meets the first as often as that curve
does, or a lift of it has two consecutive crossings, less than a period apart, on one component
over the first. -/
theorem ncard_le_or_exists_return (o : ManifoldOrientation (𝓡 2) F)
    {a b : SimpleClosedCurve (𝓡 2) F} (ht : a.IsTransverse b) (hp : IsCoveringMap p) {β : C(ℝ, E)}
    {g : deckTransformations p} (hβ : ∀ s, p (β s) = b s) (hg : ∀ s, β (s + 1) = g • β s)
    {ψ : ℝ → F} (hψi : ∀ s t, ψ s = ψ t → ∃ m : ℤ, t = s + m)
    (hψ : LoopHomotopic b.toFun ψ) :
    ((a.range ∩ b.range).ncard : ℕ∞) ≤ (a.range ∩ range ψ).encard ∨
      ∃ t₀ t₁, t₀ < t₁ ∧ t₁ < t₀ + 1 ∧ b t₀ ∈ a.range ∧ b t₁ ∈ a.range ∧
        (∀ t ∈ Ioo t₀ t₁, b t ∉ a.range) ∧
        β t₁ ∈ connectedComponentIn (p ⁻¹' a.range) (β t₀) := by
  refine (ncard_le_encard_preimage_or_exists_return o ht hp hβ hg hψ).imp_left fun h =>
    h.2.trans ?_
  rw [← (show InjOn ψ (Ico (0 : ℝ) 1 ∩ ψ ⁻¹' a.range) from fun s hs t ht e => by
    obtain ⟨m, hm⟩ := hψi s t e
    rw [int_eq_zero_of_abs_lt (m := m)
      (abs_lt.2 ⟨by linarith [hs.1.2, ht.1.1], by linarith [hs.1.1, ht.1.2]⟩), Int.cast_zero,
      add_zero] at hm
    exact hm.symm).encard_image]
  exact encard_le_encard (image_subset_iff.2 fun t ht => ⟨ht.2, mem_range_self t⟩)

end FurtherProofs.DInvariant.Canon
