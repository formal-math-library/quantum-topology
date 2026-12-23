/-
Readings along a family of maps of the shell agree.
-/
import Canon.Lemmas.FloerLinks.Ball.CoordChange.ShellReading
import Canon.Lemmas.Lasagna.GlTwo.Natural.Square

/-!
# The square of a family of maps of the shell

Along a family of maps of the shell whose stages keep one segment off the surface, moving the time
at the lower sphere and then running the height is homotopic, through transversal paths, to running
the height and then moving the time at the upper sphere.  The two moves are tracks of paths of
charts, so the readings at the two ends agree.

## Main results

* `FloerLinks.Ball.ShellFrame.IsShellReading.isPathCobordism`,
  `FloerLinks.Ball.ShellFrame.IsShellReading.congr`: only values on the shell count.
* `FloerLinks.Ball.ShellFrame.agree_of_shellFamily`: the agreement.
-/

open FoamCat Set Function Metric Filter Module Lasagna.GlTwo
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerLinks.Ball

/-- Euclidean four-space. -/
private abbrev E₄ : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere of four-space. -/
private abbrev S₃ : Type := sphere (0 : E₄) 1

namespace ShellFrame

variable {X Y : BallLink} {R : ShellFrame X Y} {D D' : E₄ → E₄} {F : ℝ → E₄ → E₄} {q : S₃}
  {τ : R3 → S₃}

/-- The moved charts depend only on the values on the shell. -/
theorem HasEndCharts.congr {a : LinkChart X} {b : LinkChart Y} (h : R.HasEndCharts D q τ a b)
    (he : EqOn D' D roundShell) : R.HasEndCharts D' q τ a b := by
  have e : ∀ t, t = 0 ∨ t = 1 → ∀ p, endMap D' t p = endMap D t p := fun t ht p =>
    congrArg LinkedBall.radialDir (he (shellAt_mem_roundShell p
      (by rcases ht with rfl | rfl <;> norm_num)))
  exact ⟨by rw [e 0 (Or.inl rfl)]; exact h.1, fun x => by rw [e 0 (Or.inl rfl)]; exact h.2.1 x,
    by rw [e 1 (Or.inr rfl)]; exact h.2.2.1, fun x => by rw [e 1 (Or.inr rfl)]; exact h.2.2.2 x⟩

/-- A reading is the cobordism of the rested height at every time of a family at which the stage
is, on the shell, the map. -/
theorem IsShellReading.isPathCobordism {a : LinkChart X} {b : LinkChart Y}
    {T : Knot.LinkCobordism a.link b.link} (h : R.IsShellReading D q τ T) (hF : IsShellFamily F)
    (hτ : IsSphereChart q τ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (he : EqOn (F u) D roundShell) :
    (R.family hF hτ).IsPathCobordism (L := ⟨_, a.link⟩) (M := ⟨_, b.link⟩)
      (fun t => (u, restProfile t)) T := by
  obtain ⟨hD, hτ', hq, -, hT⟩ := h
  exact hT.congr (isTransversal_restProfile hD.isShellFamily hτ' ⟨le_rfl, zero_le_one⟩ hq)
    (isTransversal_restProfile hF hτ hu (hq.congr he))
    (agreeAlong_pulledFamily contDiff_const contDiff_restProfile
      (fun _ => ⟨le_rfl, zero_le_one⟩) (fun _ => hu) restProfile_mem_Icc
      fun x t => he (shellAt_mem_roundShell _ (restProfile_mem_Icc t)))

/-- Maps equal on the shell have the same readings. -/
theorem IsShellReading.congr {a : LinkChart X} {b : LinkChart Y}
    {T : Knot.LinkCobordism a.link b.link} (h : R.IsShellReading D q τ T) (hD' : IsShellMap D')
    (he : EqOn D' D roundShell) : R.IsShellReading D' q τ T :=
  ⟨hD', h.2.1, h.2.2.1.congr he, h.2.2.2.1.congr he,
    h.isPathCobordism hD'.isShellFamily h.2.1 ⟨le_rfl, zero_le_one⟩ he⟩

variable {N : ℕ} {k : Type} [CommRing k]

/-- Moving the time at one of the two spheres is moving the chart. -/
theorem isComparison_of_endPath (hP : HasChartPaths)
    (hF : IsShellFamily F) (hτ : IsSphereChart q τ) {Z : BallLink} {j : S₃ → Z.space}
    (hjs : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ j) {t : ℝ} (ht : t = 0 ∨ t = 1)
    (hcharts : ∀ u ∈ Icc (0 : ℝ) 1, ∃ a : LinkChart Z, a.point = j (endMap (F u) t q) ∧
      (∀ x, a.toFun x = j (endMap (F u) t (τ x))) ∧
      (R.family hF hτ).IsLevelLink (u, t) ⟨_, a.link⟩)
    {a₀ a₁ : LinkChart Z} (h₀ : a₀.point = j (endMap (F 0) t q))
    (h₀' : ∀ x, a₀.toFun x = j (endMap (F 0) t (τ x))) (h₁ : a₁.point = j (endMap (F 1) t q))
    (h₁' : ∀ x, a₁.toFun x = j (endMap (F 1) t (τ x)))
    {P : Knot.LinkCobordism a₀.link a₁.link}
    (hPc : (R.family hF hτ).IsPathCobordism (L := ⟨_, a₀.link⟩) (M := ⟨_, a₁.link⟩)
      (fun s => (ramp s, t)) P)
    {g : LinkKhR N k a₀.link →ₗ[k] LinkKhR N k a₁.link} (hg : IsKhRMap N k P g) :
    IsComparison a₀ a₁ g := by
  have htI : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> norm_num
  obtain ⟨W, hW, hsW, hFW⟩ := hF.exists_contDiffOn
  have hsm : ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (σ : G → S₃),
      ContMDiff 𝓘(ℝ, G) (𝓡 3) ∞ σ → ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, G)) (𝓡 3) ∞
        fun p : ℝ × G => endMap (F (ramp p.1)) t (σ p.2) := by
    intro G _ _ σ hσ
    have h1 : ContDiff ℝ ∞ fun p : ℝ × G => (ramp p.1, shellAt (σ p.2) t) :=
      (contDiff_ramp.comp contDiff_fst).prodMk
        (((contMDiff_shellAt t).comp hσ).contDiff.comp contDiff_snd)
    have h2 : ContDiff ℝ ∞ fun p : ℝ × G => F (ramp p.1) (shellAt (σ p.2) t) :=
      contDiffOn_univ.1 (hFW.comp h1.contDiffOn fun p _ =>
        hsW ⟨ramp_mem _, shellAt_mem_roundShell _ htI⟩)
    have h3 : ContMDiff 𝓘(ℝ, ℝ × G) (𝓡 3) ∞ fun p : ℝ × G => endMap (F (ramp p.1)) t (σ p.2) :=
      LinkedBall.contMDiffOn_radialDir.comp_contMDiff h2.contMDiff fun p =>
        ne_zero_of_mem_roundShell ((hF.isShellMap _ (ramp_mem _)).bijOn.mapsTo
          (shellAt_mem_roundShell _ htI))
    rwa [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h3
  set p : ℝ → Z.space := fun s => j (endMap (F (ramp s)) t q)
  set χ : ℝ → R3 → Z.space := fun s x => j (endMap (F (ramp s)) t (τ x))
  have hpath : BallLink.IsChartPath a₀ a₁ p χ := by
    refine ⟨hjs.comp ?_, hjs.comp (hsm τ hτ.1), fun s => ?_,
      ⟨1 / 3, by norm_num, fun s hs => ?_⟩, 1 / 3, by norm_num, fun s hs => ?_⟩
    · exact (hsm (fun _ : ℝ => q) contMDiff_const).comp (contMDiff_id.prodMk contMDiff_id)
    · obtain ⟨a, ha, ha', -⟩ := hcharts _ (ramp_mem s)
      have := a.isChart'
      rwa [ha, show a.toFun = χ s from funext ha'] at this
    · rw [show p s = j (endMap (F 0) t q) by simp only [p, ramp_of_le hs.le],
        show χ s = fun x => j (endMap (F 0) t (τ x)) by simp only [χ, ramp_of_le hs.le]]
      exact ⟨h₀.symm, (funext h₀').symm⟩
    · rw [show p s = j (endMap (F 1) t q) by simp only [p, ramp_of_ge (by linarith : 2 / 3 ≤ s)],
        show χ s = fun x => j (endMap (F 1) t (τ x)) by
          simp only [χ, ramp_of_ge (by linarith : 2 / 3 ≤ s)]]
      exact ⟨h₁.symm, (funext h₁').symm⟩
  obtain ⟨φ, hφ⟩ := ((hP Z a₀ a₁).2 p χ hpath).1
  refine ⟨p, χ, φ, P, hpath, hφ, ⟨⟨Equiv.refl _, fun _ _ => rfl⟩, fun s x => ?_⟩, hg⟩
  obtain ⟨a, ha, ha', hlev⟩ := hcharts _ (ramp_mem s)
  have hl : a.link = φ.toFun s :=
    link_eq_of_isLinkInChart (hpath.2.2.1 s) (funext ha' ▸ a.isLinkInChart' :) (hφ s)
  rw [hPc.1, ← hl]
  exact (Set.ext_iff.1 hlev.1 x).symm

variable (hM : HasLinkMaps N k) (hP : HasChartPaths) (hind : IsPathIndependent N k)
include hM hP hind

/-- **Readings at the two ends of a family agree** when every stage keeps one segment off. -/
theorem agree_of_shellFamily (hF : IsShellFamily F) (hτ : IsSphereChart q τ)
    (hoff : ∀ u ∈ Icc (0 : ℝ) 1, R.SegmentOff (F u) q) (h0 : EqOn (F 0) D roundShell)
    (h1 : EqOn (F 1) D' roundShell) {a a' : LinkChart X} {b b' : LinkChart Y}
    {T : Knot.LinkCobordism a.link b.link} {T' : Knot.LinkCobordism a'.link b'.link}
    (hT : R.IsShellReading D q τ T) (hT' : R.IsShellReading D' q τ T') : Agree N k T T' := by
  intro v v' g g' hv hv' hg hg'
  set W := R.family hF hτ
  have I0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have I1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hp0 := hT.isPathCobordism hF hτ I0 h0
  have hp1 := hT'.isPathCobordism hF hτ I1 h1
  have hab := hT.2.2.2.1.congr h0
  have hab' := hT'.2.2.2.1.congr h1
  obtain ⟨hL₀, hM₀⟩ := isLevelLink_family hF hτ I0 hab
  obtain ⟨hL₁, hM₁⟩ := isLevelLink_family hF hτ I1 hab'
  have r0 : restProfile 0 = 0 := restProfile_of_le (by norm_num)
  have r1 : restProfile 1 = 1 := restProfile_of_ge (by norm_num)
  have tmove : ∀ t, t = 0 ∨ t = 1 → W.IsTransversal fun s => (ramp s, t) := fun t ht =>
    isTransversal_pulledFamily contDiff_ramp contDiff_const
      ⟨1 / 3, by norm_num, fun s hs => ⟨by rw [ramp_of_le hs.le, ramp_zero], rfl⟩,
        fun s hs => ⟨by rw [ramp_of_ge (by linarith), ramp_one], rfl⟩⟩ ramp_mem
      (fun _ => by rcases ht with rfl | rfl <;> norm_num)
      (fun s => hoff _ (ramp_mem s) t (by rcases ht with rfl | rfl <;> norm_num)) fun _ => Or.inl ht
  -- the moves at the two spheres
  have tb := tmove 0 (Or.inl rfl)
  have tt := tmove 1 (Or.inr rfl)
  obtain ⟨P₀, hP₀⟩ := LevelFamily.exists_pathCobordism tb
    (L := ⟨_, a.link⟩) (M := ⟨_, a'.link⟩) (by rw [ramp_zero]; exact hL₀)
    (by rw [ramp_one]; exact hL₁)
  obtain ⟨P₁, hP₁⟩ := LevelFamily.exists_pathCobordism tt
    (L := ⟨_, b.link⟩) (M := ⟨_, b'.link⟩) (by rw [ramp_zero]; exact hM₀)
    (by rw [ramp_one]; exact hM₁)
  obtain ⟨w₀, hw₀, -⟩ := hM.existsUnique P₀
  obtain ⟨w₁, hw₁, -⟩ := hM.existsUnique P₁
  have hc₀ : IsComparison a a' w₀ := isComparison_of_endPath hP hF hτ R.contMDiff_bottom'
    (Or.inl rfl) (fun u hu => by
      obtain ⟨c, d, hcd⟩ := exists_hasEndCharts (hF.isShellMap u hu) hτ (hoff u hu)
      exact ⟨c, hcd.1, hcd.2.1, (isLevelLink_family hF hτ hu hcd).1⟩)
    hab.1 hab.2.1 hab'.1 hab'.2.1 hP₀ hw₀
  have hc₁ : IsComparison b b' w₁ := isComparison_of_endPath hP hF hτ R.contMDiff_top'
    (Or.inr rfl) (fun u hu => by
      obtain ⟨c, d, hcd⟩ := exists_hasEndCharts (hF.isShellMap u hu) hτ (hoff u hu)
      exact ⟨d, hcd.2.2.1, hcd.2.2.2, (isLevelLink_family hF hτ hu hcd).2⟩)
    hab.2.2.1 hab.2.2.2 hab'.2.2.1 hab'.2.2.2 hP₁ hw₁
  obtain rfl := (exists_unique_isComparison hM hP hind a a').unique hv hc₀
  obtain rfl := (exists_unique_isComparison hM hP hind b b').unique hv' hc₁
  -- the two ways round
  have ts0 := isTransversal_restProfile hF hτ I0 (hoff 0 I0)
  have ts1 := isTransversal_restProfile hF hτ I1 (hoff 1 I1)
  have hr11 : W.IsRegular (1, 1) := isRegular_pulledFamily I1 (Or.inr rfl) (hoff 1 I1 1 I1)
  have hr00 : W.IsRegular (0, 0) := isRegular_pulledFamily I0 (Or.inl rfl) (hoff 0 I0 0 I0)
  have hC₁ : W.IsPathCobordism (fun _ => ((1 : ℝ), (1 : ℝ))) (L := ⟨_, b'.link⟩)
      (M := ⟨_, b'.link⟩) (Knot.LinkCobordism.cylinder b'.link) :=
    LevelFamily.isPathCobordism_cylinder hr11 hM₁
  have hC₀ : W.IsPathCobordism (fun _ => ((0 : ℝ), (0 : ℝ))) (L := ⟨_, a.link⟩)
      (M := ⟨_, a.link⟩) (Knot.LinkCobordism.cylinder a.link) :=
    LevelFamily.isPathCobordism_cylinder hr00 hL₀
  have tA' := ts1.join hr11.isTransversal_const (by rw [r1])
  have tA := tb.join tA' (by rw [pathJoin_zero, ramp_one, r0])
  have hA := hP₀.stack (hp1.stack hC₁ ts1 hr11.isTransversal_const (by rw [r1])) tb tA'
    (by rw [pathJoin_zero, ramp_one, r0])
  have tB' := ts0.join tt (by rw [r1, ramp_zero])
  have tB := hr00.isTransversal_const.join tB' (by rw [pathJoin_zero, r0])
  have hB := hC₀.stack (hp0.stack hP₁ ts0 tt (by rw [r1, ramp_zero]))
    hr00.isTransversal_const tB' (by rw [pathJoin_zero, r0])
  rw [pathJoin_prodMk, pathJoin_prodMk] at tA hA tB hB
  set cA := pathJoin ramp (pathJoin (fun _ : ℝ => (1 : ℝ)) fun _ => (1 : ℝ))
  set cB := pathJoin (fun _ : ℝ => (0 : ℝ)) (pathJoin (fun _ : ℝ => (0 : ℝ)) ramp)
  set H₂ := pathJoin (fun _ : ℝ => (0 : ℝ)) (pathJoin restProfile fun _ => (1 : ℝ))
  have hcA : ContDiff ℝ ∞ cA := tA.1.fst
  have hcB : ContDiff ℝ ∞ cB := tB.1.fst
  have hH₂ : ContDiff ℝ ∞ H₂ := tA.1.snd
  have hIA : ∀ t, cA t ∈ Icc (0 : ℝ) 1 :=
    pathJoin_mem ramp_mem (pathJoin_mem (fun _ => I1) fun _ => I1)
  have hIB : ∀ t, cB t ∈ Icc (0 : ℝ) 1 :=
    pathJoin_mem (fun _ => I0) (pathJoin_mem (fun _ => I0) ramp_mem)
  have hI₂ : ∀ t, H₂ t ∈ Icc (0 : ℝ) 1 :=
    pathJoin_mem (fun _ => I0) (pathJoin_mem restProfile_mem_Icc fun _ => I1)
  obtain ⟨εA, hεA, hA0, hA1⟩ := tA.2.1
  obtain ⟨εB, hεB, hB0, hB1⟩ := tB.2.1
  have e00 : cA 0 = 0 ∧ cB 0 = 0 := by constructor <;> simp [cA, cB, pathJoin_zero]
  have e11 : cA 1 = 1 ∧ cB 1 = 1 := by constructor <;> simp [cA, cB, pathJoin_one]
  set ε := min εA εB
  have hlow : ∀ t < ε, cA t = cA 0 ∧ cB t = cA 0 ∧ H₂ t = H₂ 0 := fun t ht =>
    ⟨congrArg Prod.fst (hA0 t (ht.trans_le (min_le_left _ _))),
      (congrArg Prod.fst (hB0 t (ht.trans_le (min_le_right _ _)))).trans (e00.2.trans e00.1.symm),
      congrArg Prod.snd (hA0 t (ht.trans_le (min_le_left _ _)))⟩
  have hhigh : ∀ t > 1 - ε, cA t = cA 1 ∧ cB t = cA 1 ∧ H₂ t = H₂ 1 := fun t ht =>
    ⟨congrArg Prod.fst (hA1 t (by linarith [min_le_left εA εB])),
      (congrArg Prod.fst (hB1 t (by linarith [min_le_right εA εB]))).trans (e11.2.trans e11.1.symm),
      congrArg Prod.snd (hA1 t (by linarith [min_le_left εA εB]))⟩
  -- where the height moves the time rests
  have hsplit : ∀ t, (H₂ t = 0 ∨ H₂ t = 1) ∨
      ((∀ᶠ s in 𝓝 t, cA s = 1 ∧ cB s = 0) ∧ deriv H₂ t ≠ 0) := by
    intro t
    rcases le_or_gt t (1 / 2) with h | h
    · exact Or.inl (Or.inl (if_pos h))
    rcases le_or_gt (3 / 4) t with h' | h'
    · refine Or.inl (Or.inr ?_)
      rcases h'.eq_or_lt with rfl | h''
      · norm_num [H₂, pathJoin, r1]
      · simp only [H₂, pathJoin, if_neg (not_le.2 h),
          if_neg (not_le.2 (show 1 / 2 < 2 * t - 1 by linarith))]
    have hnh : ∀ᶠ s in 𝓝 t, 1 / 2 < s ∧ s < 3 / 4 :=
      (eventually_gt_nhds h).and (eventually_lt_nhds h')
    have hev : H₂ =ᶠ[𝓝 t] fun s => restProfile (2 * (2 * s - 1)) := hnh.mono fun s hs => by
      simp only [H₂, pathJoin, if_neg (not_le.2 hs.1),
        if_pos (show 2 * s - 1 ≤ 1 / 2 by linarith [hs.2]), sub_zero]
    by_cases hb : 2 * (2 * t - 1) ≤ 1 / 8 ∨ 7 / 8 ≤ 2 * (2 * t - 1)
    · refine Or.inl ?_
      rw [hev.self_of_nhds]
      exact hb.imp restProfile_of_le restProfile_of_ge
    push Not at hb
    refine Or.inr ⟨hnh.mono fun s hs => ⟨?_, ?_⟩, ?_⟩
    · simp only [cA, pathJoin, if_neg (not_le.2 hs.1), ite_self]
    · simp only [cB, pathJoin, if_neg (not_le.2 hs.1),
        if_pos (show 2 * s - 1 ≤ 1 / 2 by linarith [hs.2])]
    · rw [hev.deriv_eq]
      have hd : HasDerivAt (fun s : ℝ => restProfile (2 * (2 * s - 1)))
          (deriv restProfile (2 * (2 * t - 1)) * 4) t := by
        have h1 : HasDerivAt (fun s : ℝ => 2 * (2 * s - 1)) 4 t := by
          have := (((hasDerivAt_id' t).const_mul 2).sub_const 1).const_mul (2 : ℝ)
          norm_num at this
          exact this
        exact ((contDiff_restProfile.differentiable (by simp) _).hasDerivAt.comp t h1)
      rw [hd.deriv]
      exact mul_ne_zero (deriv_restProfile_pos hb.1 hb.2).ne' (by norm_num)
  set H : ℝ → ℝ → ℝ × ℝ := fun s t => ((1 - s) * cA t + s * cB t, H₂ t)
  have hHI : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, (1 - s) * cA t + s * cB t ∈ Icc (0 : ℝ) 1 := fun s hs t =>
    convex_Icc 0 1 (hIA t) (hIB t) (sub_nonneg.2 hs.2) hs.1 (sub_add_cancel 1 s)
  have hHA : H 0 = fun t => (cA t, H₂ t) := funext fun t => by simp [H]
  have hHB : H 1 = fun t => (cB t, H₂ t) := funext fun t => by simp [H]
  have hiso := LevelFamily.isotopicB_of_homotopy (W := W) (H := H)
    ((((contDiff_const.sub contDiff_fst).mul (hcA.comp contDiff_snd)).add
      (contDiff_fst.mul (hcB.comp contDiff_snd))).prodMk (hH₂.comp contDiff_snd))
    (fun s hs => isTransversal_pulledFamily
      ((contDiff_const.mul hcA).add (contDiff_const.mul hcB)) hH₂
      ⟨ε, lt_min hεA hεB, fun t ht => by
        obtain ⟨x, y, z⟩ := hlow t ht
        exact ⟨by rw [x, y, e00.2, e00.1], z⟩, fun t ht => by
        obtain ⟨x, y, z⟩ := hhigh t ht
        exact ⟨by rw [x, y, e11.2, e11.1], z⟩⟩
      (hHI s hs) hI₂ (fun t => hoff _ (hHI s hs t) _ (hI₂ t)) fun t => (hsplit t).imp_right
      fun ⟨he, hd⟩ => ⟨by
        have e : (fun r => (1 - s) * cA r + s * cB r) =ᶠ[𝓝 t] fun _ => 1 - s :=
          he.mono fun r hr => show (1 - s) * cA r + s * cB r = 1 - s by rw [hr.1, hr.2]; ring
        rw [e.deriv_eq, deriv_const], hd⟩)
    ⟨ε, lt_min hεA hεB, fun s t => ⟨fun ht => by
      obtain ⟨x, y, z⟩ := hlow t ht
      simp only [H, x, y, z, e00]
      simp, fun ht => by
      obtain ⟨x, y, z⟩ := hhigh t ht
      simp only [H, x, y, z, e11]
      simp⟩⟩ _ _ (hHA ▸ hA) (hHB ▸ hB)
  have hmA := hM.stack hw₀ (hM.stack hg' (hM.cylinder b'.link))
  have hmB := hM.stack (hM.cylinder a.link) (hM.stack hg hw₁)
  have := (hM.existsUnique _).unique (hM.isotopic hiso hmA) hmB
  simpa only [LinearMap.comp_id, LinearMap.id_comp] using this.symm

end ShellFrame

end FloerLinks.Ball

end
