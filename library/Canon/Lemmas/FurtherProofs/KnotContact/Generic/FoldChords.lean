/-
Chords of families of knots at simple folds.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.ChordEquations
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.Folds
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.IsolatedZeros
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.Multijets
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.NearbyChords
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.Submersions

/-!
# Chords at simple folds

At a time at which all degenerate chords of a family of knots and points are simple folds there are
finitely many chords, and at the other times near it all chords are nondegenerate.

## Main results

* `KnotContact.HasSimpleFolds.finite_linkChord`
* `KnotContact.HasSimpleFolds.eventually_hasMorseLinkChords`
-/

open Set Filter Topology Function
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KnotContact

/-- A map whose derivative is injective at its zero has no other zeros nearby. -/
theorem eventually_ne_zero_of_injective {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] {f : E → V} {x : E}
    (hf : DifferentiableAt ℝ f x) (h : f x = 0 → Injective (fderiv ℝ f x)) :
    ∀ᶠ y in 𝓝[≠] x, f y ≠ 0 := by
  by_cases h0 : f x = 0
  · obtain ⟨C, -, hC⟩ := (fderiv ℝ f x).toLinearMap.injective_iff_antilipschitz.1 (h h0)
    exact hf.hasFDerivAt.eventually_ne ⟨C, hC⟩
  · exact nhdsWithin_le_nhds (hf.continuousAt.eventually_ne h0)

/-- A zero of a function of one variable is isolated if one of the first two derivatives there is
not zero. -/
theorem eventually_ne_zero_of_deriv {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) {s : ℝ}
    (h2 : h s = 0 → deriv h s = 0 → deriv (deriv h) s ≠ 0) : ∀ᶠ y in 𝓝[≠] s, h y ≠ 0 := by
  by_cases h0 : h s = 0
  swap
  · exact nhdsWithin_le_nhds (hh.continuous.continuousAt.eventually_ne h0)
  by_cases h1 : deriv h s = 0
  swap
  · exact (hh.differentiable (by simp) s).hasDerivAt.eventually_ne h1
  have hd := ((hh.iterate_deriv 1).differentiable (by simp) s).hasDerivAt.eventually_ne
    (c := 0) (h2 h0 h1)
  obtain ⟨ε, hε, hd⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1 hd)
  have key : ∀ a ∈ Metric.ball s ε, ∀ b ∈ Metric.ball s ε, a < b → h a = h b → s ∈ Ioo a b :=
    fun a ha b hb hab he => by
      by_contra hs
      obtain ⟨c, hc, hc0⟩ := exists_deriv_eq_zero hab hh.continuous.continuousOn he
      exact hd c ((convex_ball s ε).ordConnected.out ha hb (Ioo_subset_Icc_self hc))
        (fun e => hs (e ▸ hc)) hc0
  refine eventually_nhdsWithin_iff.2 (mem_of_superset (Metric.ball_mem_nhds s hε)
    fun y hy hys h' => ?_)
  have hs := Metric.mem_ball_self hε (x := s)
  rcases lt_or_gt_of_ne hys with hlt | hlt
  · exact (key y hy s hs hlt (h'.trans h0.symm)).2.false
  · exact (key s hs y hy hlt (h0.trans h'.symm)).1.false

/-- A set without accumulation points in a compact set has finitely many points there. -/
theorem finite_of_forall_eventually_notMem {X : Type*} [TopologicalSpace X] {K S : Set X}
    (hK : IsCompact K) (hSK : S ⊆ K) (h : ∀ x ∈ K, ∀ᶠ y in 𝓝[≠] x, y ∉ S) : S.Finite := by
  by_contra hS
  obtain ⟨x, hx, hxS⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hS hK hSK
  obtain ⟨y, ⟨hy, hyS⟩, hy'⟩ := ((accPt_iff_frequently.1 hxS).and_eventually
    (eventually_nhdsWithin_iff.1 (h x hx))).exists
  exact hy' hy hyS

variable {F : ℝ → SpaceKnot} {P : ℝ → Space} {t : ℝ}

/-- At the times near a simple fold the chords are nondegenerate. -/
theorem HasSimpleFolds.eventually_hasMorseLinkChords
    (hF : ContDiff ℝ ∞ fun x : ℝ × ℝ => F x.1 0 x.2) (hP : ContDiff ℝ ∞ P)
    (h : HasSimpleFolds F P t) : ∀ᶠ u in 𝓝[≠] t, HasMorseLinkChords (F u) (P u) := by
  have hj := contDiff_jet hF
  refine KnotContact.eventually_hasMorseLinkChords hF hP.continuous h.notMem
    (fun s s' hne => ?_) fun s => ?_
  · have h1 := eventually_ne_zero_of_injective (((contDiff_chordMap.comp ((hj.comp
      (contDiff_fst.prodMk contDiff_snd.fst)).prodMk (hj.comp (contDiff_fst.prodMk
        contDiff_snd.snd)))).differentiable (by simp)) (t, s, s')) (h.injective_chord s s' hne)
    filter_upwards [eventually_nhdsWithin_iff.1 h1] with x hx hxt
    exact hx fun e => hxt (congrArg Prod.fst e)
  · have h1 := eventually_ne_zero_of_injective (((contDiff_footMap.comp (hj.prodMk
      (hP.comp contDiff_fst))).differentiable (by simp)) (t, s)) (h.injective_foot s)
    filter_upwards [eventually_nhdsWithin_iff.1 h1] with x hx hxt
    exact hx fun e => hxt (congrArg Prod.fst e)

/-- Where all degenerate chords are simple folds there are finitely many chords. -/
theorem HasSimpleFolds.finite_linkChord (hF : ContDiff ℝ ∞ fun x : ℝ × ℝ => F x.1 0 x.2)
    (hP : ContDiff ℝ ∞ P) (h : HasSimpleFolds F P t) : Finite (LinkChord (F t) (P t)) := by
  have hj := contDiff_jet hF
  have hc := contDiff_chordMap.comp ((hj.comp
    (contDiff_fst.prodMk contDiff_snd.fst)).prodMk (hj.comp (contDiff_fst.prodMk
      contDiff_snd.snd)) : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => _)
  have hf := contDiff_footMap.comp (hj.prodMk (hP.comp contDiff_fst))
  have hγ : ContDiff ℝ ∞ (F t 0) := hF.comp (contDiff_prodMk_right t)
  have hγ2 : ContDiff ℝ 2 (F t 0) := contDiff_infty.1 hγ 2
  have hI : IsCompact (Icc 0 (2 * Real.pi)) := isCompact_Icc
  refine finite_linkChord_of_finite (finite_of_forall_eventually_notMem (hI.prod hI)
    (fun x hx => ⟨Ico_subset_Icc_self hx.1.1, Ico_subset_Icc_self hx.1.2⟩) fun x _ => ?_)
    (finite_of_forall_eventually_notMem hI (fun s hs => Ico_subset_Icc_self hs.1) fun s _ => ?_)
  · have ht : ContDiff ℝ ∞ fun y : ℝ × ℝ => (t, y) := by fun_prop
    have hg : ContDiff ℝ ∞ (chordEquations (F t 0)) :=
      (hc.comp ht).fst.prodMk (hc.comp ht).snd.fst.neg
    have hD : ContDiff ℝ ∞ fun y : ℝ × ℝ => chordDet (F t 0) y.1 y.2 := (hc.comp ht).snd.snd
    have hne : ∀ y ∈ Ico 0 (2 * Real.pi) ×ˢ Ico 0 (2 * Real.pi), y.1 ≠ y.2 →
        F t 0 y.1 ≠ F t 0 y.2 := fun y hy hne e => by
      obtain ⟨-, k, hk⟩ := (F t).injective e
      have h1 : |(k : ℝ)| < 1 := by
        rw [abs_lt]
        constructor <;> nlinarith [hy.1.1, hy.1.2, hy.2.1, hy.2.2, Real.two_pi_pos]
      have h2 : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
      rw [h2, Int.cast_zero, zero_mul] at hk
      exact hne (by linarith)
    by_cases hx : F t 0 x.1 = F t 0 x.2
    · filter_upwards [nhdsWithin_le_nhds ((Continuous.tendsto (by fun_prop) x).eventually
        (eventually_inner_ne_zero_of_eq hF hx))] with y hy hyS
      exact hy (hne y hyS.1 hyS.2.1) (congrArg Prod.fst hyS.2.2)
    · have h1 : ∀ᶠ y in 𝓝[≠] x, chordEquations (F t 0) y ≠ 0 := by
        by_cases h0 : chordEquations (F t 0) x = 0
        swap
        · exact nhdsWithin_le_nhds (hg.continuous.continuousAt.eventually_ne h0)
        refine eventually_ne_zero_of_det hg h0 (D := fun y => chordDet (F t 0) y.1 y.2)
          (fun y => ?_) fun v hv hv' => ?_
        · obtain ⟨L, hL, hLv⟩ := hasFDerivAt_chordEquations hγ2 y
          rw [hL.fderiv, hLv, hLv, chordDet]
          ring
        · by_cases hD0 : chordDet (F t 0) x.1 x.2 = 0
          · have hm := (hc.differentiable (by simp) (t, x)).hasFDerivAt.comp x
              (hasFDerivAt_prodMk_right t x)
            obtain ⟨h1, h2⟩ := Prod.ext_iff.1
              ((DFunLike.congr_fun (hm.fst.prodMk hm.snd.fst.neg).fderiv v).symm.trans hv)
            have h3 := (DFunLike.congr_fun hm.snd.snd.fderiv v).symm.trans hv'
            obtain ⟨h4, h5⟩ := Prod.ext_iff.1 h0
            refine congrArg Prod.snd (h.injective_chord x.1 x.2 hx
              (Prod.ext h4 (Prod.ext (neg_eq_zero.1 h5) hD0)) (a₁ := (0, v)) (a₂ := 0) ?_)
            rw [map_zero]
            exact Prod.ext h1 (Prod.ext (neg_eq_zero.1 h2) h3)
          · exact injective_fderiv_chordEquations hγ2 hD0 (hv.trans (map_zero _).symm)
      filter_upwards [h1] with y hy hyS
      obtain ⟨h2, h3⟩ := Prod.ext_iff.1 hyS.2.2
      exact hy (Prod.ext h2 (neg_eq_zero.2 h3))
  · have hh : ContDiff ℝ ∞ fun s => ⟪F t 0 s - P t, deriv (F t 0) s⟫ :=
      (hγ.sub contDiff_const).inner ℝ (hγ.iterate_deriv 1)
    have h1 : deriv (fun s => ⟪F t 0 s - P t, deriv (F t 0) s⟫) =
        fun s => (footMap (jet (F t 0) s, P t)).2 := funext fun s => by
      have h1 := ((hγ.differentiable (by simp) s).hasDerivAt.sub_const (P t)).inner ℝ
        ((hγ.iterate_deriv 1).differentiable (by simp) s).hasDerivAt
      exact h1.deriv.trans (add_comm _ _)
    refine (eventually_ne_zero_of_deriv hh fun h0 h0' h0'' => ?_).mono fun r hr hrS => hr hrS.2
    have hm := (hf.differentiable (by simp) (t, s)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_const s t).prodMk (hasDerivAt_id s))
    have h2 := h.injective_foot s (Prod.ext h0 ((congrFun h1 s).symm.trans h0')) (a₁ := (0, 1))
      (a₂ := 0) ?_
    · exact one_ne_zero (congrArg Prod.snd h2)
    · have h3 := (hh.differentiable (by simp) s).hasDerivAt.prodMk
        ((hh.iterate_deriv 1).differentiable (by simp) s).hasDerivAt
      rw [map_zero]
      refine (hm.unique (h3.congr_of_eventuallyEq (.of_forall fun r => ?_))).trans
        (Prod.ext h0' h0'')
      exact Prod.ext rfl (congrFun h1 r).symm

end KnotContact
