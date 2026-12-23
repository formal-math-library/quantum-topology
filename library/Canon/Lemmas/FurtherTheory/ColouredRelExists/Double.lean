/-
The double of a system of arcs of a surface along its ends, a closed system in the thickened
surface.
-/
import Canon.Lemmas.Skein.StripGraph.SmoothLoops

/-!
# The double of a system of arcs

A compact set of the surface is a system of arcs with given coordinates at its ends when it is a
regular arc near each other point and the left half of the axis near each end.  A function `g`
which is positive on it and `-re` near the ends lifts it to the closed system of the thickened
surface of the points `(x, t)` with `t ^ 2 = g x`: two copies glued along the ends.

## Main definitions and results

* `FurtherTheory.ColouredRelExists.IsArcSystem`: systems of arcs with coordinates at the ends.
* `FurtherTheory.ColouredRelExists.exists_double`: the function and the double.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter Skein

noncomputable section

namespace FurtherTheory.ColouredRelExists

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {ι : Type*}

/-- The set `C` is a **system of arcs with the ends** `(E i).symm 0`: compact, a regular arc near
each point which is no end, and near each end the left half of the axis of its coordinates. -/
structure IsArcSystem (C : Set F) (E : ι → OpenPartialHomeomorph F ℂ) : Prop where
  /-- The set is compact. -/
  isCompact : IsCompact C
  /-- The coordinates are smooth. -/
  contMDiffOn : ∀ i, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ (E i) (E i).source
  /-- The inverses of the coordinates are smooth. -/
  contMDiffOn_symm : ∀ i, ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ (E i).symm (E i).target
  /-- The ends are points of the coordinates. -/
  zero_mem : ∀ i, (0 : ℂ) ∈ (E i).target
  /-- The ends are distinct. -/
  injective : Function.Injective fun i => (E i).symm 0
  /-- Near an end the set is the left half of the axis. -/
  axis : ∀ i, ∃ d > 0, ball (0 : ℂ) d ⊆ (E i).target ∧
    C ∩ (E i).symm '' ball 0 d = (E i).symm '' ((fun x : ℝ => (x : ℂ)) '' Ioc (-d) 0)
  /-- Near any other point the set is a regular arc. -/
  arc : ∀ y ∈ C, (∀ i, y ≠ (E i).symm 0) → IsLocalArc (𝓡 2) C y

/-- A real number of small absolute value lies in the ball of the plane. -/
theorem ofReal_mem_ball {t r : ℝ} (h : |t| < r) : (t : ℂ) ∈ ball (0 : ℂ) r := by
  rwa [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] in
/-- The left half of the axis stays so in a smaller ball. -/
theorem axis_mono {C : Set F} {E : OpenPartialHomeomorph F ℂ} {d r : ℝ} (hr : 0 < r) (hrd : r ≤ d)
    (hd : ball (0 : ℂ) d ⊆ E.target)
    (h : C ∩ E.symm '' ball 0 d = E.symm '' ((fun x : ℝ => (x : ℂ)) '' Ioc (-d) 0)) :
    C ∩ E.symm '' ball 0 r = E.symm '' ((fun x : ℝ => (x : ℂ)) '' Ioc (-r) 0) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨hxC, z, hz, rfl⟩
    obtain ⟨_, ⟨s, hs, rfl⟩, hsz⟩ :=
      h.subset ⟨hxC, mem_image_of_mem _ (ball_subset_ball hrd hz)⟩
    obtain rfl := E.symm.injOn (hd (ofReal_mem_ball (abs_lt.2 ⟨hs.1, by linarith [hs.2]⟩)))
      (hd (ball_subset_ball hrd hz)) hsz
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt] at hz
    exact ⟨_, ⟨s, ⟨hz.1, hs.2⟩, rfl⟩, rfl⟩
  · rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    exact ⟨(h.superset ⟨_, ⟨s, ⟨by linarith [hs.1], hs.2⟩, rfl⟩, rfl⟩).1,
      mem_image_of_mem _ (ofReal_mem_ball (abs_lt.2 ⟨hs.1, by linarith [hs.2]⟩))⟩

variable {C : Set F} {E : ι → OpenPartialHomeomorph F ℂ}

/-- An end belongs to the system. -/
theorem IsArcSystem.tip_mem (h : IsArcSystem C E) (i : ι) : (E i).symm 0 ∈ C := by
  obtain ⟨d, hd, -, hax⟩ := h.axis i
  exact (hax.superset ⟨0, ⟨0, ⟨by linarith, le_rfl⟩, by simp⟩, rfl⟩).1

variable [IsManifold (𝓡 2) ∞ F] [T2Space F]

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- The real axis of coordinates is a regular curve. -/
theorem mfderiv_axis_ne_zero {E : OpenPartialHomeomorph F ℂ}
    (hE : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ E E.source)
    (hE' : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ E.symm E.target) {t : ℝ} (ht : (t : ℂ) ∈ E.target) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun s : ℝ => E.symm (s : ℂ)) t ≠ 0 := by
  intro h
  have hof : HasFDerivAt (fun s : ℝ => (s : ℂ)) Complex.ofRealCLM t :=
    Complex.ofRealCLM.hasFDerivAt
  have hem : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) E (E.symm (t : ℂ)) :=
    (hE.contMDiffAt (E.open_source.mem_nhds (E.map_target ht))).mdifferentiableAt (by simp)
  have hcd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) (fun s : ℝ => E.symm (s : ℂ)) t :=
    ((hE'.contMDiffAt (E.open_target.mem_nhds ht)).mdifferentiableAt (by simp)).comp t
      hof.differentiableAt.mdifferentiableAt
  have hpre : (fun s : ℝ => (s : ℂ)) ⁻¹' E.target ∈ 𝓝 t :=
    Complex.continuous_ofReal.continuousAt.preimage_mem_nhds (E.open_target.mem_nhds ht)
  have heq : (E ∘ fun s : ℝ => E.symm (s : ℂ)) =ᶠ[𝓝 t] fun s : ℝ => (s : ℂ) := by
    filter_upwards [hpre] with s hs
    exact E.right_inv hs
  have h1 := mfderiv_comp t hem hcd
  rw [h, heq.mfderiv_eq, mfderiv_eq_fderiv, hof.fderiv] at h1
  have h4 : Complex.ofRealCLM (1 : ℝ) = (0 : ℂ) := by
    have h3 := DFunLike.congr_fun h1 (1 : ℝ)
    simp at h3
    exact h3
  simp at h4

/-- **The double.**  For a system of arcs with finitely many ends there is a smooth function `g`
which is nonnegative on it, vanishes on it at the ends only and is `-re` near them, and the set
of the `(x, t)` with `x` in the system and `t ^ 2 = g x` is compact and everywhere a regular
arc. -/
theorem exists_double [Finite ι] (h : IsArcSystem C E) :
    ∃ (g : F → ℝ) (r : ℝ), 0 < r ∧ ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ g ∧
      (∀ i, ball (0 : ℂ) r ⊆ (E i).target ∧
        C ∩ (E i).symm '' ball 0 r = (E i).symm '' ((fun x : ℝ => (x : ℂ)) '' Ioc (-r) 0) ∧
        ∀ z ∈ ball (0 : ℂ) r, g ((E i).symm z) = -z.re) ∧
      (∀ y ∈ C, 0 ≤ g y) ∧ (∀ y ∈ C, g y = 0 → ∃ i, y = (E i).symm 0) ∧
      IsCompact {p : F × ℝ | p.1 ∈ C ∧ p.2 ^ 2 = g p.1} ∧
      ∀ p ∈ {p : F × ℝ | p.1 ∈ C ∧ p.2 ^ 2 = g p.1},
        IsLocalArc ((𝓡 2).prod 𝓘(ℝ, ℝ)) {p : F × ℝ | p.1 ∈ C ∧ p.2 ^ 2 = g p.1} p := by
  classical
  cases nonempty_fintype ι
  set P : ι → F := fun i => (E i).symm 0
  choose d hd hdt hax using h.axis
  have hd1 : ∀ i, 0 < min (d i) 1 := fun i => lt_min (hd i) one_pos
  obtain ⟨U, hU, hUd⟩ := (Set.finite_range P).t2_separation
  set W : ι → Set F := fun i => U (P i) ∩ (E i).symm '' ball 0 (min (d i) 1)
  have hWo : ∀ i, IsOpen (W i) := fun i => (hU (P i)).2.inter
    ((E i).symm.isOpen_image_of_subset_source isOpen_ball
      ((ball_subset_ball (min_le_left _ _)).trans (hdt i)))
  have hPW : ∀ i, P i ∈ W i := fun i => ⟨(hU _).1, 0, mem_ball_self (hd1 i), rfl⟩
  have hWs : ∀ i, W i ⊆ (E i).source := by
    rintro i _ ⟨-, z, hz, rfl⟩
    exact (E i).map_target (hdt i (ball_subset_ball (min_le_left _ _) hz))
  have hWdisj : ∀ i j, i ≠ j → Disjoint (W i) (W j) := fun i j hij =>
    (hUd (mem_range_self i) (mem_range_self j) fun he => hij (h.injective he)).mono
      inter_subset_left inter_subset_left
  choose f _ hfW using fun i => (SmoothBumpFunction.nhds_basis_tsupport
    (I := 𝓡 2) (P i)).mem_iff.1 ((hWo i).mem_nhds (hPW i))
  set u : ι → F → ℝ := fun i x => -((E i) x).re - 1
  have hterm : ∀ i, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ fun x => f i x * u i x := fun i =>
    contMDiff_of_tsupport fun x hx => by
      have hxs : x ∈ (E i).source := hWs i (hfW i (tsupport_mul_subset_left hx))
      have h1 : ContDiff ℝ ∞ fun z : ℂ => -z.re - 1 :=
        Complex.reCLM.contDiff.neg.sub contDiff_const
      exact (f i).contMDiffAt.mul (h1.contMDiff.contMDiffAt.comp x
        ((h.contMDiffOn i).contMDiffAt ((E i).open_source.mem_nhds hxs)))
  set g : F → ℝ := fun x => 1 + ∑ i, f i x * u i x with hg
  have hgs : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ g :=
    contMDiff_const.add (contMDiff_finsetSum fun i _ => hterm i)
  have hone : ∀ i, ∀ x ∈ W i, g x = 1 + f i x * u i x := fun i x hx => by
    rw [hg]
    simp only [add_right_inj]
    refine Finset.sum_eq_single i (fun j _ hji => ?_) (by simp)
    rw [image_eq_zero_of_notMem_tsupport fun hx' =>
      Set.disjoint_left.1 (hWdisj j i hji) (hfW j hx') hx, zero_mul]
  have hzero : ∀ x, (∀ i, x ∉ tsupport (f i)) → g x = 1 := fun x hx => by
    rw [hg]
    simp only [add_eq_left]
    exact Finset.sum_eq_zero fun i _ => by
      rw [image_eq_zero_of_notMem_tsupport (hx i), zero_mul]
  -- the values on the system
  have hval : ∀ y ∈ C, 0 ≤ g y ∧ (g y = 0 → ∃ i, y = P i) := by
    intro y hy
    by_cases hy' : ∃ i, y ∈ tsupport (f i)
    · obtain ⟨i, hi⟩ := hy'
      have hW' := hfW i hi
      rw [hone i y hW']
      obtain ⟨-, z, hz, rfl⟩ := hW'
      have hzd := ball_subset_ball (min_le_left _ _) hz
      obtain ⟨_, ⟨s, hs, rfl⟩, hsz⟩ := (hax i).subset ⟨hy, mem_image_of_mem _ hzd⟩
      obtain rfl := (E i).symm.injOn
        (hdt i (ofReal_mem_ball (abs_lt.2 ⟨hs.1, by linarith [hs.2, hd i]⟩))) (hdt i hzd) hsz
      simp only [u, (E i).right_inv (hdt i hzd), Complex.ofReal_re]
      set a := f i ((E i).symm (s : ℂ))
      have ha0 : 0 ≤ a := (f i).nonneg
      have ha1 : a ≤ 1 := (f i).le_one
      refine ⟨by nlinarith [hs.2], fun h0 => ⟨i, ?_⟩⟩
      have hs0 : s = 0 := by
        by_contra hne
        have hs' : s < 0 := lt_of_le_of_ne hs.2 hne
        rcases eq_or_lt_of_le ha1 with ha | ha <;> nlinarith
      simp [P, hs0]
    · rw [hzero y fun i hi => hy' ⟨i, hi⟩]
      exact ⟨zero_le_one, fun h0 => absurd h0 one_ne_zero⟩
  -- near the ends
  have hnear : ∀ i, ∃ r > 0, r ≤ d i ∧ ∀ z ∈ ball (0 : ℂ) r, g ((E i).symm z) = -z.re := by
    intro i
    have hev : ∀ᶠ z in 𝓝 (0 : ℂ), (E i).symm z ∈ W i ∧ f i ((E i).symm z) = 1 ∧
        z ∈ (E i).target := by
      have hc := (E i).continuousAt_symm (h.zero_mem i)
      filter_upwards [hc.preimage_mem_nhds ((hWo i).mem_nhds (hPW i)),
        hc.preimage_mem_nhds (f i).eventuallyEq_one,
        (E i).open_target.mem_nhds (h.zero_mem i)] with z h1 h2 h3
      exact ⟨h1, h2, h3⟩
    obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.1 hev
    refine ⟨min r (d i), lt_min hr (hd i), min_le_right _ _, fun z hz => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hrsub (ball_subset_ball (min_le_left _ _) hz)
    rw [hone i _ h1, h2]
    simp only [u, (E i).right_inv h3]
    ring
  choose r₀ hr₀ hr₀d hr₀g using hnear
  obtain ⟨r, hr, hrle⟩ : ∃ r > 0, ∀ i, r ≤ r₀ i := by
    rcases isEmpty_or_nonempty ι with hι | hι
    · exact ⟨1, one_pos, fun i => (IsEmpty.false i).elim⟩
    · exact ⟨Finset.univ.inf' Finset.univ_nonempty r₀, (Finset.lt_inf'_iff _).2 fun i _ => hr₀ i,
        fun i => Finset.inf'_le r₀ (Finset.mem_univ i)⟩
  have hball : ∀ i, ball (0 : ℂ) r ⊆ (E i).target := fun i =>
    (ball_subset_ball ((hrle i).trans (hr₀d i))).trans (hdt i)
  have haxr : ∀ i, C ∩ (E i).symm '' ball 0 r =
      (E i).symm '' ((fun x : ℝ => (x : ℂ)) '' Ioc (-r) 0) := fun i =>
    axis_mono hr ((hrle i).trans (hr₀d i)) (hdt i) (hax i)
  have hgr : ∀ i, ∀ z ∈ ball (0 : ℂ) r, g ((E i).symm z) = -z.re := fun i z hz =>
    hr₀g i z (ball_subset_ball (hrle i) hz)
  set D : Set (F × ℝ) := {p : F × ℝ | p.1 ∈ C ∧ p.2 ^ 2 = g p.1}
  have hDcl : IsClosed D := (h.isCompact.isClosed.preimage continuous_fst).inter
    (isClosed_eq (continuous_snd.pow 2) (hgs.continuous.comp continuous_fst))
  have hDc : IsCompact D := by
    obtain ⟨M, hM⟩ := (h.isCompact.image hgs.continuous).bddAbove
    refine (h.isCompact.prod (isCompact_Icc (a := -(|M| + 1)) (b := |M| + 1))).of_isClosed_subset
      hDcl fun p hp => ⟨hp.1, abs_le.1 ?_⟩
    have h1 : p.2 ^ 2 ≤ M := hp.2 ▸ hM (mem_image_of_mem g hp.1)
    nlinarith [le_abs_self M, sq_abs p.2, abs_nonneg M, abs_nonneg p.2]
  refine ⟨g, r, hr, hgs, fun i => ⟨hball i, haxr i, hgr i⟩, fun y hy => (hval y hy).1,
    fun y hy => (hval y hy).2, hDc, ?_⟩
  rintro ⟨y, t⟩ ⟨hy, hyt⟩
  dsimp only at hy hyt
  by_cases hgy : g y = 0
  · -- the two copies meet at an end
    obtain ⟨i, rfl⟩ := (hval y hy).2 hgy
    obtain rfl : t = 0 := by nlinarith [hyt, hgy]
    set a := min (1 / 2) (r / 2) with ha
    have ha0 : 0 < a := lt_min one_half_pos (half_pos hr)
    have har : a * a < r := by
      nlinarith [min_le_left (1 / 2 : ℝ) (r / 2), min_le_right (1 / 2 : ℝ) (r / 2)]
    set c : ℝ → F × ℝ := fun s => ((E i).symm ((-(s * s) : ℝ) : ℂ), s)
    have hsq : ∀ {s}, s ∈ Icc (0 - a) (0 + a) → ((-(s * s) : ℝ) : ℂ) ∈ ball (0 : ℂ) r :=
      fun {s} hs => ofReal_mem_ball (by
        rw [abs_neg, abs_mul_self]
        nlinarith [hs.1, hs.2])
    have hcm : ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ c (Icc (0 - a) (0 + a)) :=
      ((h.contMDiffOn_symm i).comp ((Complex.ofRealCLM.contDiff.comp
        (contDiff_id.mul contDiff_id).neg).contMDiff.contMDiffOn)
          fun s hs => hball i (hsq hs)).prodMk contMDiffOn_id
    have hV : IsOpen (((E i).symm '' ball 0 r) ×ˢ Ioo (0 - a) (0 + a)) :=
      ((E i).symm.isOpen_image_of_subset_source isOpen_ball (hball i)).prod isOpen_Ioo
    have hmain : IsLocalArc ((𝓡 2).prod 𝓘(ℝ, ℝ)) D (c 0) := by
      refine isLocalArc_of_union ha0 hcm.continuousOn (hcm.mono Ioo_subset_Icc_self)
        (fun s hs h0 => ?_) (fun s _ s' _ he => congrArg Prod.snd he)
        (hDcl.inter hV.isClosed_compl) ?_ ?_
      · have hd1 : MDifferentiableAt 𝓘(ℝ, ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) c s :=
          ((hcm s (Ioo_subset_Icc_self hs)).contMDiffAt
            (Icc_mem_nhds hs.1 hs.2)).mdifferentiableAt (by simp)
        have h2 := mfderiv_comp s (mdifferentiableAt_snd (x := c s)) hd1
        rw [h0, show (Prod.snd ∘ c) = (id : ℝ → ℝ) from rfl, mfderiv_id] at h2
        have h3 := DFunLike.congr_fun h2 (1 : ℝ)
        simp at h3
        exact one_ne_zero (α := ℝ) h3
      · rw [Set.disjoint_left]
        rintro _ ⟨s, hs, rfl⟩ ⟨-, hn⟩
        exact hn ⟨mem_image_of_mem _ (hsq (Ioo_subset_Icc_self hs)), hs⟩
      · refine Subset.antisymm (fun p hp => ?_) (union_subset ?_ inter_subset_left)
        · by_cases hpV : p ∈ ((E i).symm '' ball 0 r) ×ˢ Ioo (0 - a) (0 + a)
          · obtain ⟨⟨z, hz, hzp⟩, hps⟩ := hpV
            obtain ⟨_, ⟨v, hv, rfl⟩, hve⟩ :=
              (haxr i).subset ⟨hzp ▸ hp.1, mem_image_of_mem _ hz⟩
            obtain rfl := (E i).symm.injOn
              (hball i (ofReal_mem_ball (abs_lt.2 ⟨hv.1, by linarith [hv.2]⟩))) (hball i hz) hve
            have h2 := hgr i _ hz
            rw [hzp, ← hp.2, Complex.ofReal_re] at h2
            exact Or.inl ⟨p.2, Ioo_subset_Icc_self hps, Prod.ext
              (hzp ▸ by simp only [c]; rw [show -(p.2 * p.2) = v by nlinarith [h2]]) rfl⟩
          · exact Or.inr ⟨hp, hpV⟩
        · rintro _ ⟨s, hs, rfl⟩
          have hm := hsq hs
          refine ⟨((haxr i).superset ⟨_, ⟨_, ⟨?_, ?_⟩, rfl⟩, rfl⟩).1, ?_⟩
          · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt] at hm
            exact hm.1
          · nlinarith [sq_nonneg s]
          · show s ^ 2 = g _
            rw [hgr i _ hm, Complex.ofReal_re]
            ring
    simpa [c, P] using hmain
  · -- one copy over an arc
    have hgpos : 0 < g y := lt_of_le_of_ne (hval y hy).1 (Ne.symm hgy)
    have hnt : ∀ i, y ≠ (E i).symm 0 := fun i he => hgy (by
      rw [he, hgr i 0 (mem_ball_self hr)]; simp)
    obtain ⟨U, γ, hUo, hyU, hγ, hreg, hinj, himg⟩ := h.arc y hy hnt
    obtain ⟨t₀, ht₀, rfl⟩ : y ∈ γ '' Ioo (-1) 1 := himg ▸ ⟨hy, hyU⟩
    obtain ⟨σ, hσ, hσt⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ t = σ * Real.sqrt (g (γ t₀)) := by
      rcases le_total 0 t with ht | ht
      · exact ⟨1, Or.inl rfl, by rw [← hyt, Real.sqrt_sq ht, one_mul]⟩
      · exact ⟨-1, Or.inr rfl, by rw [← hyt, Real.sqrt_sq_eq_abs, abs_of_nonpos ht]; ring⟩
    have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    obtain ⟨a, ha, hsub⟩ : ∃ a > 0, ∀ s ∈ Icc (t₀ - a) (t₀ + a),
        s ∈ Ioo (-1 : ℝ) 1 ∧ 0 < g (γ s) := by
      obtain ⟨b, hb, hbs⟩ := Metric.mem_nhds_iff.1 (inter_mem (Ioo_mem_nhds ht₀.1 ht₀.2)
        (((hgs.continuous.comp hγ.continuous).tendsto t₀).eventually (eventually_gt_nhds hgpos)))
      refine ⟨b / 2, half_pos hb, fun s hs => hbs ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hs.1, hs.2]
    set c : ℝ → F × ℝ := fun s => (γ s, σ * Real.sqrt (g (γ s)))
    have hcm : ∀ s ∈ Icc (t₀ - a) (t₀ + a),
        ContMDiffAt 𝓘(ℝ, ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ c s := fun s hs => by
      refine (hγ s).prodMk ?_
      have h1 : ContDiffAt ℝ ∞ (fun v => σ * Real.sqrt v) (g (γ s)) :=
        contDiffAt_const.mul (Real.contDiffAt_sqrt (hsub s hs).2.ne')
      exact (h1.contMDiffAt : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ _ ((g ∘ γ) s)).comp (f := g ∘ γ) s
        ((hgs _).comp s (hγ s))
    set T := Icc (-1 : ℝ) 1 \ Ioo (t₀ - a) (t₀ + a)
    have hV : IsOpen ((U \ γ '' T) ×ˢ {v : ℝ | 0 < σ * v}) :=
      (hUo.sdiff ((isCompact_Icc.diff isOpen_Ioo).image hγ.continuous).isClosed).prod
        (isOpen_lt continuous_const (continuous_const.mul continuous_id))
    have hmain : IsLocalArc ((𝓡 2).prod 𝓘(ℝ, ℝ)) D (c t₀) := by
      refine isLocalArc_of_union ha (fun s hs => (hcm s hs).continuousAt.continuousWithinAt)
        (fun s hs => (hcm s (Ioo_subset_Icc_self hs)).contMDiffWithinAt) (fun s hs h0 => ?_)
        (fun s hs s' hs' he => hinj (Ioo_subset_Icc_self (hsub s hs).1)
          (Ioo_subset_Icc_self (hsub s' hs').1) (congrArg Prod.fst he))
        (hDcl.inter hV.isClosed_compl) ?_ ?_
      · have h2 := mfderiv_comp s (mdifferentiableAt_fst (x := c s))
          ((hcm s (Ioo_subset_Icc_self hs)).mdifferentiableAt (by simp))
        rw [h0, show (Prod.fst ∘ c) = γ from rfl] at h2
        exact hreg s (hsub s (Ioo_subset_Icc_self hs)).1
          (h2.trans (ContinuousLinearMap.comp_zero _))
      · rw [Set.disjoint_left]
        rintro _ ⟨s, hs, rfl⟩ ⟨-, hn⟩
        obtain ⟨hs1, hs2⟩ := hsub s (Ioo_subset_Icc_self hs)
        refine hn ⟨⟨(himg ▸ mem_image_of_mem γ hs1 : γ s ∈ C ∩ U).2, ?_⟩, ?_⟩
        · rintro ⟨w, hw, hwe⟩
          exact hw.2 (hinj hw.1 (Ioo_subset_Icc_self hs1) hwe ▸ hs)
        · show 0 < σ * (σ * _)
          rw [← mul_assoc, hσσ, one_mul]
          exact Real.sqrt_pos.2 hs2
      · refine Subset.antisymm (fun p hp => ?_) (union_subset ?_ inter_subset_left)
        · by_cases hpV : p ∈ (U \ γ '' T) ×ˢ {v : ℝ | 0 < σ * v}
          · obtain ⟨⟨hpU, hpT⟩, hps⟩ := hpV
            obtain ⟨s, hs, hsp⟩ : p.1 ∈ γ '' Ioo (-1) 1 := himg ▸ ⟨hp.1, hpU⟩
            have hsI : s ∈ Ioo (t₀ - a) (t₀ + a) := by
              by_contra hn
              exact hpT ⟨s, ⟨Ioo_subset_Icc_self hs, hn⟩, hsp⟩
            refine Or.inl ⟨s, Ioo_subset_Icc_self hsI, Prod.ext hsp ?_⟩
            show σ * Real.sqrt (g (γ s)) = p.2
            rw [hsp, ← hp.2, show p.2 ^ 2 = (σ * p.2) ^ 2 by
                rw [mul_pow, sq σ, hσσ, one_mul],
              Real.sqrt_sq (le_of_lt hps), ← mul_assoc, hσσ, one_mul]
          · exact Or.inr ⟨hp, hpV⟩
        · rintro _ ⟨s, hs, rfl⟩
          refine ⟨(himg ▸ mem_image_of_mem γ (hsub s hs).1 : γ s ∈ C ∩ U).1, ?_⟩
          show (σ * _) ^ 2 = _
          rw [mul_pow, sq σ, hσσ, one_mul, Real.sq_sqrt (hsub s hs).2.le]
    simpa [c, ← hσt] using hmain

end FurtherTheory.ColouredRelExists
