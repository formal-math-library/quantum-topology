/-
Frames for winding all periodic domains exist.
-/
import Canon.Lemmas.FloerTheory.GradingAgreement.Proofs.DualSystem
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Frame
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.FrameExists.CoreBands
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.FrameExists.CoreParam
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.FrameExists.DualBands
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.FrameExists.SideJump
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.FrameExists.StraightHeights
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.FrameExists.Tips
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Joined
import Canon.Lemmas.FloerAnalysis.HAT.Generators

/-!
# The frame exists

Let two transverse systems `a` and `b` of attaching circles have periodic domains at the
basepoint, one jumping by one on each of some circles of `b` and not on the others, which span
all.  Then there is a frame for winding all periodic domains whose lower circles are those of `a`
and whose upper circles run along those of `b`.

See more: Ozsváth and Szabó, *Holomorphic disks and three-manifold invariants: properties and
applications*, Section 10.

## Main results

* `FloerTheory.TorsionNonvanishing.exists_windFrame_of_dual`: the frame about given dual circles.
* `FloerTheory.TorsionNonvanishing.exists_windFrame`: the frame.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter HeegaardFloer Manifold3

noncomputable section

namespace FloerTheory.TorsionNonvanishing

open FloerAnalysis FloerAnalysis.Surgery FloerTheory.GradingAgreement
open FloerAnalysis.Isotopy (IsBand isBandSystem)

/-- Small numbers are less than the distance of a closed periodic set from the whole turns it
avoids. -/
theorem eventually_gap {X : Set ℝ} (hX : IsClosed X)
    (hper : ∀ x ∈ X, ∀ l : ℤ, x - l * (2 * π) ∈ X) (h0 : (0 : ℝ) ∉ X) :
    ∀ᶠ r in 𝓝 (0 : ℝ), ∀ x ∈ X, ∀ l : ℤ, r < |x - l * (2 * π)| := by
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.1 (hX.isOpen_compl.mem_nhds h0)
  filter_upwards [eventually_lt_nhds hR] with r hr x hx l
  by_contra hle
  push Not at hle
  exact hball (by rw [Metric.mem_ball, Real.dist_eq, sub_zero]; linarith) (hper x hx l)

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

omit [RiemannSurface S] in
/-- The levels of a radial family are closed and periodic. -/
theorem isClosed_level [T2Space S] {ι : Type*} {G : ℝ × ℝ → S} {c : ι → Circle → S}
    {L : ι → Set ℝ} (hG : IsBand G) (h : IsRadialFamily G c L) (i : ι) :
    IsClosed (L i) ∧ ∀ x ∈ L i, ∀ l : ℤ, x - l * (2 * π) ∈ L i := by
  have e : L i = (fun x => G (x, 0)) ⁻¹' range (c i) := by
    ext x
    exact (h.mem_iff i (x, 0) (by simp)).symm
  refine ⟨e ▸ (isCompact_range (h.isSmoothEmbedding i).isEmbedding.continuous).isClosed.preimage
    (hG.contMDiff.continuous.comp (by fun_prop)), fun x hx l => ?_⟩
  rw [e, mem_preimage] at hx ⊢
  rwa [← hG.periodic_int l, sub_add_cancel]

variable {d k : ℕ}

omit [RiemannSurface S] in
/-- A periodic domain is constant near each point off the curves. -/
theorem eventually_eq_of_isPeriodicDomain {A B P : Set S} {f : S → ℤ}
    (hf : IsPeriodicDomain univ A B P f) (hA : IsClosed A) (hB : IsClosed B) {y : S}
    (hy : y ∉ A ∪ B) : ∀ᶠ w in 𝓝 y, f w = f y := by
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  have hmem : y ∈ univ \ (A ∪ B) := ⟨trivial, hy⟩
  filter_upwards [((isOpen_univ.sdiff (hA.union hB)).connectedComponentIn).mem_nhds
    (mem_connectedComponentIn hmem)] with w hw
  exact hf.1 y hmem w hw

omit [ChartedSpace ℂ S] [RiemannSurface S] in
/-- A periodic domain times an integer is a periodic domain. -/
theorem isPeriodicDomain_mul {A B P : Set S} {f : S → ℤ} (hf : IsPeriodicDomain univ A B P f)
    (s : ℤ) : IsPeriodicDomain univ A B P fun x => s * f x := by
  refine ⟨fun x hx y hy => congrArg (s * ·) (hf.1 x hx y hy),
    fun y hy => by simp [hf.2.1 y hy], fun p hp c hc q hq => ?_⟩
  have e : ∑ j : ZMod 4, (-1 : ℤ) ^ j.val * (s * f (q j)) =
      s * ∑ j : ZMod 4, (-1 : ℤ) ^ j.val * f (q j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e, hf.2.2 p hp c hc q hq, mul_zero]

/-- **Frames for winding all periodic domains** exist about given circles dual to those that are
wound: the parallels of their dual bands are isotopic to these circles.  A given point can be joined
to the basepoint off all bands. -/
theorem exists_windFrame_of_dual (hS : _root_.Surface.IsOfType S d 0 0)
    {a b : Fin d → Circle → S} {z : S} (ha : IsAttachingFamily a z) (hb : IsAttachingFamily b z)
    (hab : IsTransversePair a b) (idx : Fin k ↪ Fin d) {P : Fin k → S → ℤ}
    (hP : ∀ q, IsPeriodicDomain univ (circleSet a) (circleSet b) {z} (P q))
    (hjump : ∀ p q θ, b (idx p) (Circle.exp θ) ∉ circleSet a →
      HasJump (P q) (b (idx p)) θ (if p = q then 1 else 0))
    (hspan : ∀ f : S → ℤ, IsPeriodicDomain univ (circleSet a) (circleSet b) {z} f →
      ∃ c : Fin k → ℤ, ∀ x ∉ circleSet a ∪ circleSet b, f x = ∑ q, c q * P q x)
    {μ : Fin k → Circle → S} (hμ : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (μ i))
    (hμd : Pairwise (onFun Disjoint (range ∘ μ))) (hd : IsDualPair (b ∘ idx) μ)
    (hbμ : ∀ i, ∀ j ∉ range idx, Disjoint (range (b j)) (range (μ i))) (hμz : z ∉ circleSet μ)
    (hμab : Disjoint (circleSet a ∩ circleSet b) (circleSet μ)) {w : S} (hwa : w ∉ circleSet a)
    (hwb : w ∉ circleSet b) (hwμ : w ∉ circleSet μ) :
    ∃ F : WindFrame S d k, F.lower = a ∧ F.z = z ∧ F.idx = idx ∧
      (∀ j, range (F.core j) = range (b j)) ∧ F.IsJoined w ∧ ∀ i (t : ℝ), |t| < 1 →
        ∃ f : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S, Manifold.IsSmoothlyIsotopicRefl f ∧
          f '' range (μ i) = range fun s => F.dual i (s, t) := by
  classical
  have := hS.connectedSpace
  have := hS.compactSpace
  have hcl : ∀ {c : Fin d → Circle → S}, IsAttachingFamily c z → IsClosed (circleSet c) :=
    fun hc => isClosed_iUnion_of_finite fun i =>
      (isCompact_range (hc.1 i).isEmbedding.continuous).isClosed
  have hcl1 : ∀ j, IsClosed (range (b j)) := fun j =>
    (isCompact_range (hb.1 j).isEmbedding.continuous).isClosed
  -- the dual bands
  obtain ⟨G₁, hG₁, hG₁w, hconn, hμG⟩ :=
    exists_crossingBands ha hb idx hμ hμd hd hbμ hμz hμab hwb hwμ
  obtain ⟨Φ, hΦ, hG₂, ⟨C₀, hC₀c, hC₀p, hzC₀, hwC₀, hC₀b, hC₀G⟩, htip⟩ :=
    exists_tipBands ha hb hG₁ hconn hwb hG₁w
  obtain ⟨D, hD, hDG, hDpos, hDb, hDT, hout⟩ := exists_straightBands ha hb hG₂ htip
  choose Ln Lf hLn hLf hL0 s hsL hs C hCc hCp hzC hsC hCa hCb hCD using hout
  have hnb := fun i => isBand_subBand (e := (-3 / 4 : ℝ)) (c := (1 / 4 : ℝ)) (hD.isBand i)
    (by norm_num) (by norm_num)
  have hfb := fun i => isBand_subBand (e := (3 / 4 : ℝ)) (c := (1 / 4 : ℝ)) (hD.isBand i)
    (by norm_num) (by norm_num)
  have hDC₀ : ∀ i (p : ℝ × ℝ), |p.2| < 1 → D i p ∉ C₀ := fun i p hp h => by
    obtain ⟨t', ht', e⟩ := hDG i p.2 hp
    obtain ⟨s, hs⟩ := e.subset (mem_range_self p.1)
    exact hC₀G i (s, t') ht'.le (mem_of_eq_of_mem hs h)
  -- the free angles
  obtain ⟨r, hr, hrπ, hrn, hrf, hrs⟩ : ∃ r : ℝ, 0 < r ∧ r < π ∧
      (∀ i j, ∀ x ∈ Ln i j, ∀ l : ℤ, r < |x - l * (2 * π)|) ∧
      (∀ i j, ∀ x ∈ Lf i j, ∀ l : ℤ, r < |x - l * (2 * π)|) ∧
      ∀ i, ∀ x ∈ {x | Circle.exp x = Circle.exp (s i)}, ∀ l : ℤ, r < |x - l * (2 * π)| := by
    have hev : ∀ᶠ r in 𝓝 (0 : ℝ), r < π ∧
        (∀ i j, ∀ x ∈ Ln i j, ∀ l : ℤ, r < |x - l * (2 * π)|) ∧
        (∀ i j, ∀ x ∈ Lf i j, ∀ l : ℤ, r < |x - l * (2 * π)|) ∧
        ∀ i, ∀ x ∈ {x | Circle.exp x = Circle.exp (s i)}, ∀ l : ℤ, r < |x - l * (2 * π)| := by
      refine (eventually_lt_nhds Real.pi_pos).and ((eventually_all.2 fun i => eventually_all.2
        fun j => ?_).and ((eventually_all.2 fun i => eventually_all.2 fun j => ?_).and
          (eventually_all.2 fun i => ?_)))
      · exact eventually_gap (isClosed_level (hnb i) (hLn i) j).1
          (isClosed_level (hnb i) (hLn i) j).2 (hL0 i j).1
      · exact eventually_gap (isClosed_level (hfb i) (hLf i) j).1
          (isClosed_level (hfb i) (hLf i) j).2 (hL0 i j).2
      · refine eventually_gap (isClosed_eq (by fun_prop) continuous_const) (fun x hx l => ?_) ?_
        · exact (Circle.periodic_exp.sub_int_mul_eq l (x := x)).trans hx
        · intro h
          obtain ⟨l, hl⟩ := Circle.exp_eq_exp.1 (h : Circle.exp 0 = Circle.exp (s i)).symm
          exact hs i l (by simpa using hl)
    exact ((hev.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists.imp fun r h => ⟨h.2, h.1⟩
  -- the parameters of the upper circles
  have hpar : ∀ j, ∃ γ : ℝ → S, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ γ ∧ Periodic γ (2 * π) ∧
      (∀ x y, γ x = γ y → ∃ l : ℤ, x - y = l * (2 * π)) ∧ range γ = range (b j) ∧
      (∀ θ, ∃ (u : Circle) (c : ℝ), c ≠ 0 ∧ γ θ = b j u ∧
        curveVelocity γ θ = c • velocity (b j) u) ∧
      ∀ i, idx i = j → ∀ t : ℝ, |t| ≤ 1 → γ t = D i (0, t) := by
    intro j
    by_cases hj : j ∈ range idx
    · obtain ⟨i, rfl⟩ := hj
      obtain ⟨H, T, hH, hHr, hT, hT', hT1, hDH⟩ := hDT i
      obtain ⟨γ, h₁, h₂, h₃, h₄, h₅, h₆⟩ := exists_coreParam hb hH hHr hT hT' hT1
      exact ⟨γ, h₁, h₂, h₃, h₄, h₆, fun l hl t ht => by
        rw [idx.injective hl, h₅ t ht, hDH t ht]⟩
    · refine ⟨fun θ => b j (Circle.exp θ), (hb.1 j).contMDiff.comp contMDiff_circleExp,
        fun θ => by simp only [Circle.periodic_exp θ], fun x y e => ?_,
        Circle.exp_surjective.range_comp _,
        fun θ => ⟨Circle.exp θ, 1, one_ne_zero, rfl, ?_⟩, fun i hi => (hj ⟨i, hi⟩).elim⟩
      · obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hb.isCurveFamily.injective j e)
        exact ⟨m, by linarith⟩
      · rw [one_smul]
        exact RegionIndex.curveVelocity_comp_exp (hb.isCurveFamily.contMDiff j) θ
  choose γ hγ hγp hγi hγr hγv hγD using hpar
  -- what the bands about the upper circles avoid
  set full : Fin k → Set S := fun i => D i '' (Icc 0 (2 * π) ×ˢ Icc (-1) 1)
  set away : Fin k → Set S := fun i => D i '' (Icc r (2 * π - r) ×ˢ Icc (-1) 1)
  set O : Fin k → Set S := fun i => D i '' (univ ×ˢ Ioo (-(1 / 2)) (1 / 2))
  have hO : ∀ i, IsOpen (O i) := fun i =>
    (isBandSystem (n := Fin k) (G := D) hD.isBand hD.disjoint).isOpen_image i _
      (isOpen_univ.prod isOpen_Ioo) fun p hp =>
        ⟨trivial, by linarith [hp.2.1], by linarith [hp.2.2]⟩
  set K : Fin d → Set S := fun j => C₀ ∪
    ⋃ i, C i ∪ away i ∪ if idx i = j then circleSet a \ O i else full i with hK
  have hDc : ∀ i, Continuous (D i) := fun i => (hD.isBand i).contMDiff.continuous
  have hKc : ∀ j, IsClosed (K j) := fun j => hC₀c.isClosed.union
    (isClosed_iUnion_of_finite fun i => ((hCc i).isClosed.union
      ((isCompact_Icc.prod isCompact_Icc).image (hDc i)).isClosed).union (by
        split_ifs
        · exact (hcl ha).sdiff (hO i)
        · exact ((isCompact_Icc.prod isCompact_Icc).image (hDc i)).isClosed))
  have hbK : ∀ j, Disjoint (range (b j)) (K j) := fun j => by
    rw [disjoint_left]
    intro x hx hxK
    rcases hxK with hxK | hxK
    · exact disjoint_left.1 hC₀b hxK (mem_iUnion_of_mem j hx)
    obtain ⟨i, (hC' | ⟨p, ⟨hp1, hp2⟩, rfl⟩) | h⟩ := mem_iUnion.1 hxK
    · exact disjoint_left.1 (hCb i) hC' (mem_iUnion_of_mem j hx)
    · obtain ⟨-, l, hl⟩ := hDb i p j (abs_le.2 hp2) hx
      rw [hl] at hp1
      have h1 : (0 : ℝ) < l := pos_of_mul_pos_left (hr.trans_le hp1.1) Real.two_pi_pos.le
      have h2 : (l : ℝ) < 1 := lt_of_mul_lt_mul_right
        (show (l : ℝ) * (2 * π) < 1 * (2 * π) by linarith [hp1.2]) Real.two_pi_pos.le
      norm_cast at h1 h2
      omega
    · split_ifs at h with hij
      · subst hij
        obtain ⟨t, ht, rfl⟩ := hD.middle i x ⟨hx, h.1⟩
        exact h.2 ⟨(0, t), ⟨mem_univ _, abs_lt.1 ht⟩, rfl⟩
      · obtain ⟨p, ⟨-, hp2⟩, rfl⟩ := h
        exact hij (hDb i p j (abs_le.2 hp2) hx).1.symm
  obtain ⟨B, level, hB, hBpos, hBd, hB0, hBrad, hBK⟩ :=
    exists_coreBands ha hb hab hγ hγp hγi hγr hγv hKc hbK
  have hBcore : ∀ j, range (graphCircle (B j) 0) = range (b j) := fun j => by
    rw [← Circle.exp_surjective.range_comp, ← hγr j]
    refine congrArg range (funext fun θ => ?_)
    rw [comp_apply, graphCircle_zero_exp (hB j), hB0]
  have hcs : circleSet (fun j => graphCircle (B j) 0) = circleSet b := iUnion_congr hBcore
  have hturn : |(-17 / 20 : ℝ)| < 1 := by norm_num
  have hDg : ∀ i (x : ℝ), x ≠ 0 → |x| ≤ r → D i (x, -17 / 20) ∉ circleSet a ∪ circleSet b := by
    intro i x hx0 hx
    rintro (h | h)
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h
      have h1 : subBand (D i) (-3 / 4) (1 / 4) (x, -2 / 5) ∈ range (a j) := by
        simpa only [subBand, show (1 / 4 : ℝ) * (-2 / 5) + -3 / 4 = -17 / 20 by norm_num] using hj
      have h2 := hrn i j x (((hLn i).mem_iff j (x, -2 / 5) (by norm_num)).1 h1) 0
      simp only [Int.cast_zero, zero_mul, sub_zero] at h2
      linarith
    · obtain ⟨l, hl⟩ := (hD.mem_circleSet_iff (p := (x, -17 / 20)) hturn).1 h
      simp only at hl
      rcases eq_or_ne l 0 with rfl | hl0
      · exact hx0 (by simpa using hl)
      · have h1 : (1 : ℝ) ≤ |(l : ℝ)| := by
          rw [← Int.cast_abs]
          exact_mod_cast Int.one_le_abs hl0
        rw [hl, abs_mul, abs_of_pos Real.two_pi_pos] at hx
        nlinarith [Real.pi_pos]
  -- the signs of the radii
  have hsign : ∀ p, ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ ∀ q,
      P q (D p (r, -17 / 20)) - P q (D p (-r, -17 / 20)) = σ * if p = q then 1 else 0 := by
    intro p
    obtain ⟨w, hw⟩ := hD.radius_mem p hturn
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective w
    have ha' : b (idx p) (Circle.exp θ) ∉ circleSet a := by
      rw [hw]
      intro h
      obtain ⟨j, hj⟩ := mem_iUnion.1 h
      have h1 : subBand (D p) (-3 / 4) (1 / 4) (0, -2 / 5) ∈ range (a j) := by
        simpa only [subBand, show (1 / 4 : ℝ) * (-2 / 5) + -3 / 4 = -17 / 20 by norm_num] using hj
      exact (hL0 p j).1 (((hLn p).mem_iff j (0, -2 / 5) (by norm_num)).1 h1)
    obtain ⟨σ, hσ, hσf⟩ := exists_sideSign (hb.1 (idx p))
      (hb.isCurveFamily.velocity_ne_zero _) (hD.isBand p) (hD.mem_iff p) hturn hw
    refine ⟨σ, hσ, fun q => ?_⟩
    have hloc : ∀ᶠ y in 𝓝 (b (idx p) (Circle.exp θ)), y ∉ range (b (idx p)) →
        ∀ᶠ v in 𝓝 y, P q v = P q y := by
      have hrest : IsClosed (circleSet a ∪ ⋃ l ∈ {l | l ≠ idx p}, range (b l)) :=
        (hcl ha).union ((Set.toFinite _).isClosed_biUnion fun l _ => hcl1 l)
      filter_upwards [hrest.isOpen_compl.mem_nhds (show b (idx p) (Circle.exp θ) ∉ _ from by
        rintro (h | h)
        · exact ha' h
        · obtain ⟨l, hl, hl'⟩ := mem_iUnion₂.1 h
          exact disjoint_left.1 (hb.2.1 hl) hl' (mem_range_self _))] with y hy hyc
      refine eventually_eq_of_isPeriodicDomain (hP q) (hcl ha) (hcl hb) ?_
      rintro (h | h)
      · exact hy (Or.inl h)
      · obtain ⟨l, hl⟩ := mem_iUnion.1 h
        rcases eq_or_ne l (idx p) with rfl | hl'
        exacts [hyc hl, hy (Or.inr (mem_biUnion hl' hl))]
    obtain ⟨ε, hε, hε0, hεr⟩ := ((hσf (P q) hloc _ (hjump p q θ ha')).and
      (Ioo_mem_nhdsGT hr)).exists
    have hconst : ∀ {x y : ℝ}, x ≠ 0 → y ≠ 0 → |x| ≤ r → |y| ≤ r → 0 < x * y →
        P q (D p (x, -17 / 20)) = P q (D p (y, -17 / 20)) := by
      intro x y hx hy hxr hyr hxy
      have hseg : (fun u => D p (u, -17 / 20)) '' uIcc x y ⊆
          univ \ (circleSet a ∪ circleSet b) := by
        rintro _ ⟨u, hu, rfl⟩
        have h1 := abs_le.1 hxr
        have h2 := abs_le.1 hyr
        refine ⟨trivial, hDg p u ?_ (abs_le.2 ?_)⟩
        · rintro rfl
          rcases mem_uIcc.1 hu with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> nlinarith
        · rcases mem_uIcc.1 hu with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> constructor <;> linarith
      exact ((hP q).1 _ (hseg ⟨x, left_mem_uIcc, rfl⟩) _
        (IsPreconnected.subset_connectedComponentIn
          (isPreconnected_uIcc.image _ ((hDc p).comp (by fun_prop)).continuousOn)
          ⟨x, left_mem_uIcc, rfl⟩ hseg ⟨y, right_mem_uIcc, rfl⟩)).symm
    rw [hconst (x := r) (y := ε) hr.ne' hε0.ne' (abs_of_pos hr).le
      ((abs_of_pos hε0).le.trans hεr.le) (mul_pos hr hε0),
      hconst (x := -r) (y := -ε) (neg_ne_zero.2 hr.ne') (neg_ne_zero.2 hε0.ne')
        (by rw [abs_neg, abs_of_pos hr]) (by rw [abs_neg, abs_of_pos hε0]; exact hεr.le)
        (by rw [neg_mul_neg]; exact mul_pos hr hε0)]
    exact hε
  choose σ hσ hσP using hsign
  have hσσ : ∀ q, σ q * σ q = 1 := fun q => by rcases hσ q with h | h <;> simp [h]
  refine ⟨{
    lower := a
    band := B
    dual := D
    idx := idx
    level := level
    nearLevel := Ln
    farLevel := Lf
    z := z
    tip := s
    gap := r
    periodic := fun q x => σ q * P q x
    isOfType := hS
    lower_isSmoothEmbedding := ha.1
    lower_disjoint := ha.2.1
    lower_isPreconnected := ha.2.2.1
    core_isPreconnected := by rw [hcs]; exact hb.2.2.1
    isBand_band := hB
    band_pos := hBpos
    band_disjoint := hBd
    isRadial_band := hBrad
    isBand_dual := hD.isBand
    dual_pos := hDpos
    dual_disjoint := hD.disjoint
    isRadial_near := hLn
    isRadial_far := hLf
    isRadius := fun i => ?_
    band_dual := fun i j p q hp hq e => ?_
    level_middle := fun i j x hx y hy => ?_
    gap_pos := hr
    gap_lt := hrπ
    near_gap := hrn
    far_gap := hrf
    tip_gap := fun i l => hrs i (s i) rfl l
    tip_notMem := hsL
    z_notMem_lower := ha.2.2.2
    z_notMem_band := fun j p hp e => hBK j p hp (Or.inl (e ▸ hzC₀))
    z_notMem_dual := hD.ne_base
    tip_joined := fun i => ⟨C i, hCp i, hzC i, hsC i, hCa i,
      fun j p hp h => hBK j p hp (Or.inr (mem_iUnion_of_mem i (Or.inl (Or.inl h)))), hCD i⟩
    isPeriodicDomain := fun q => hcs ▸ isPeriodicDomain_mul (hP q) (σ q)
    periodic_jump := fun p q => ?_
    periodic_span := fun f hf => ?_ }, rfl, rfl, rfl, hBcore,
    ⟨hwa, fun i p hp e => hDC₀ i p hp (mem_of_eq_of_mem e hwC₀), C₀, hC₀p, hzC₀, hwC₀,
      fun j p hp h => hBK j p hp (Or.inl h), fun i p hp => hDC₀ i p (hp.trans (by norm_num))⟩,
    fun i t ht => ?_⟩
  · have hci : ∀ θ, graphCircle (B (idx i)) 0 (Circle.exp θ) = γ (idx i) θ := fun θ => by
      rw [graphCircle_zero_exp (hB _), hB0]
    have hemb := (hB (idx i)).isSmoothEmbedding_graph (h := 0) contDiff_const
      (fun _ => rfl) fun _ => by simp
    refine ⟨hemb, fun θ hθ => by rw [hci, hγD (idx i) i rfl θ hθ.le], fun u p hp e => ?_⟩
    obtain ⟨l, hl⟩ := (hD.mem_iff i p hp).1 (hBcore (idx i) ▸ ⟨u, e⟩)
    refine ⟨p.2, hp, hemb.isEmbedding.injective (e.trans ?_)⟩
    rw [hci, hγD (idx i) i rfl p.2 hp.le, ← (hD.isBand i).periodic_int l 0 p.2, zero_add, ← hl]
  · obtain ⟨n, hn⟩ : ∃ n : ℤ, q.1 - n * (2 * π) ∈ Ico 0 (2 * π) :=
      ⟨toIcoDiv Real.two_pi_pos 0 q.1, by
        have := toIcoMod_mem_Ico Real.two_pi_pos 0 q.1
        rwa [zero_add, ← self_sub_toIcoDiv_zsmul, zsmul_eq_mul] at this⟩
    have hq' : D i (q.1 - n * (2 * π), q.2) = B j p := by
      rw [← (hD.isBand i).periodic_int n, sub_add_cancel, e]
    have hq2 : q.2 ∈ Icc (-1 : ℝ) 1 := ⟨(abs_lt.1 hq).1.le, (abs_lt.1 hq).2.le⟩
    have hj : j = idx i := by
      by_contra hne
      refine hBK j p hp (Or.inr (mem_iUnion_of_mem i (Or.inr ?_)))
      rw [if_neg (Ne.symm hne)]
      exact ⟨(q.1 - n * (2 * π), q.2), ⟨⟨hn.1, hn.2.le⟩, hq2⟩, hq'⟩
    refine ⟨hj, ?_⟩
    rcases lt_or_ge (q.1 - n * (2 * π)) r with h | h
    · exact ⟨n, by rw [abs_of_nonneg hn.1]; exact h⟩
    rcases lt_or_ge (2 * π - r) (q.1 - n * (2 * π)) with h' | h'
    · refine ⟨n + 1, ?_⟩
      push_cast
      rw [abs_lt]
      constructor <;> linarith [hn.2]
    · exact (hBK j p hp (Or.inr (mem_iUnion_of_mem i (Or.inl (Or.inr
        ⟨(q.1 - n * (2 * π), q.2), ⟨⟨h, h'⟩, hq2⟩, hq'⟩))))).elim
  · have hmem : B (idx i) (x, y) ∈ circleSet a :=
      mem_iUnion_of_mem j (((hBrad (idx i)).mem_iff j (x, y) hy).2 hx)
    by_contra hne
    push Not at hne
    refine hBK (idx i) (x, y) hy (Or.inr (mem_iUnion_of_mem i (Or.inr ?_)))
    rw [if_pos rfl]
    refine ⟨hmem, ?_⟩
    rintro ⟨p, ⟨-, hp⟩, e⟩
    exact hne p (abs_lt.2 hp) e.symm
  · rw [← mul_sub, hσP]
    split_ifs with h
    · subst h
      rw [mul_one, hσσ]
    · rw [mul_zero, mul_zero]
  · rw [hcs] at hf ⊢
    obtain ⟨c, hc⟩ := hspan f hf
    refine ⟨fun q => c q * σ q, fun x hx => (hc x hx).trans ?_⟩
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [mul_assoc, ← mul_assoc (σ q), hσσ, one_mul]
  · obtain ⟨t', ht', e⟩ := hDG i t ht
    obtain ⟨f, hf, hfμ⟩ := hμG i
    obtain ⟨g, hg, hgG⟩ := exists_isotopy_parallel (hG₁.isBand i) (ht'.trans (by norm_num))
    refine ⟨(f.trans g).trans Φ, (hf.trans hg).trans hΦ, ?_⟩
    refine (image_image (Φ ∘ g) f _).symm.trans (.trans ?_ e.symm)
    rw [hfμ, ← range_comp]
    exact congrArg range (funext fun s => congrArg Φ (hgG s))

/-- **Frames for winding all periodic domains exist.** -/
theorem exists_windFrame (hS : _root_.Surface.IsOfType S d 0 0) {a b : Fin d → Circle → S} {z : S}
    (ha : IsAttachingFamily a z) (hb : IsAttachingFamily b z) (hab : IsTransversePair a b)
    (idx : Fin k ↪ Fin d) {P : Fin k → S → ℤ}
    (hP : ∀ q, IsPeriodicDomain univ (circleSet a) (circleSet b) {z} (P q))
    (hjump : ∀ p q θ, b (idx p) (Circle.exp θ) ∉ circleSet a →
      HasJump (P q) (b (idx p)) θ (if p = q then 1 else 0))
    (hspan : ∀ f : S → ℤ, IsPeriodicDomain univ (circleSet a) (circleSet b) {z} f →
      ∃ c : Fin k → ℤ, ∀ x ∉ circleSet a ∪ circleSet b, f x = ∑ q, c q * P q x) :
    ∃ F : WindFrame S d k, F.lower = a ∧ F.z = z ∧ F.idx = idx ∧
      ∀ j, range (F.core j) = range (b j) := by
  have := hS.compactSpace
  obtain ⟨μ₀, hμ₀, hbμ₀⟩ := exists_dual_system hS hb
  have hfin : (circleSet a ∩ circleSet b).Finite :=
    finite_curves_inter ha.isCurveFamily hb.isCurveFamily hab.crosses
  obtain ⟨μ, hμ, -, hPμ, hμb, -⟩ := exists_generalPosition hμ₀ z (F := fun _ : Unit => a)
    (fun _ => ha.1) hfin (x := fun _ : Unit => b) (fun _ => hb.1) fun _ => hbμ₀.symm
  have hd := (hμb ()).symm
  have hsub : circleSet (μ ∘ idx) ⊆ circleSet μ := iUnion_subset fun i =>
    subset_iUnion (fun l => range (μ l)) (idx i)
  have hμz : z ∉ circleSet (μ ∘ idx) := fun h => hμ.2.2.2 (hsub h)
  obtain ⟨F, h₁, h₂, h₃, h₄, -⟩ := exists_windFrame_of_dual hS ha hb hab idx hP hjump hspan
    (μ := μ ∘ idx) (fun i => hμ.1 (idx i)) (fun i j h => hμ.2.1 (idx.injective.ne h))
    ⟨fun i j h => hd.disjoint _ _ (idx.injective.ne h), fun i => hd.meet_once (idx i),
      fun i j => hd.transverse (idx i) (idx j)⟩
    (fun i j hj => hd.disjoint j (idx i) fun h => hj ⟨i, h.symm⟩) hμz (hPμ.mono_right hsub)
    ha.2.2.2 hb.2.2.2 hμz
  exact ⟨F, h₁, h₂, h₃, h₄⟩

end FloerTheory.TorsionNonvanishing

end
