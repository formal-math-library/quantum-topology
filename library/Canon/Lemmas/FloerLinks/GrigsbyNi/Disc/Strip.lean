/-
A strip from a straightened line to the side that crosses two levels in one arc each.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Disc.StripDisc
import Canon.Lemmas.FloerLinks.GrigsbyNi.Disc.StripPush
import Canon.Lemmas.Port.Knot.Alexander.PlaneLevel

/-!
# A strip crossing two levels in one arc each

The straightened segments from a line to the side cross each of the levels `0` and `1` in one arc
and in circles.  The circles bound discs in the strip and, in their levels, discs off the lines and
arcs, so they are pushed away.

## Main definitions and results

* `FloerLinks.GrigsbyNi.IsCleanStrip`: a strip with one arc in each level.
* `FloerLinks.GrigsbyNi.IsCrossedByLines.exists_cleanStrip`
-/

open Set Metric Topology Filter Function
open scoped ContDiff ComplexConjugate Manifold

noncomputable section

namespace FloerLinks

namespace GrigsbyNi

/-- A connected set off the image of the circle with a point off the disc misses the disc. -/
theorem disjoint_image_closedBall (ψ : ℂ ≃ₘ[ℝ] ℂ) {S : Set ℂ} (hS : IsPreconnected S)
    (hd : Disjoint S (ψ '' sphere 0 1)) {z : ℂ} (hz : z ∈ S) (hz1 : z ∉ ψ '' closedBall 0 1) :
    Disjoint S (ψ '' closedBall 0 1) := by
  have hmem : ∀ v, v ∈ ψ '' closedBall 0 1 ↔ ‖ψ.symm v‖ ≤ 1 := fun v => by
    constructor
    · rintro ⟨u, hu, rfl⟩
      simpa using hu
    · exact fun h => ⟨ψ.symm v, mem_closedBall_zero_iff.2 h, ψ.apply_symm_apply v⟩
  refine disjoint_left.2 fun v hv hv1 => ?_
  obtain ⟨u, hu, hu1⟩ := hS.intermediate_value hv hz
    (ψ.symm.continuous.norm).continuousOn
    (show (1 : ℝ) ∈ Icc _ _ from ⟨(hmem v).1 hv1, le_of_lt (not_le.1 fun h => hz1 ((hmem z).2 h))⟩)
  exact hd.le_bot ⟨hu, ψ.symm u, mem_sphere_zero_iff_norm.2 hu1, ψ.apply_symm_apply u⟩

/-- A linear bound on a circle of the plane holds on its disc. -/
theorem lt_of_mem_image_closedBall (ψ : ℂ ≃ₘ[ℝ] ℂ) (ℓ : ℂ →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) {b : ℝ}
    (h : ∀ v ∈ ψ '' sphere 0 1, ℓ v < b) {v : ℂ} (hv : v ∈ ψ '' closedBall 0 1) : ℓ v < b := by
  obtain ⟨m, hm, hmax⟩ := ((isCompact_closedBall (0 : ℂ) 1).image ψ.continuous).exists_isMaxOn
    ⟨v, hv⟩ ℓ.continuous.continuousOn
  refine (hmax hv).trans_lt ?_
  obtain ⟨u, hu, rfl⟩ := hm
  rcases (mem_closedBall_zero_iff.1 hu).lt_or_eq with hlt | heq
  · exfalso
    have hev : ∀ᶠ w in 𝓝 (ψ u), w ∈ ψ '' closedBall 0 1 := by
      filter_upwards [(isOpen_ball.preimage ψ.symm.continuous).eventually_mem
        (show ψ u ∈ ψ.symm ⁻¹' ball 0 1 by simpa using hlt)] with w hw
      exact ⟨ψ.symm w, ball_subset_closedBall hw, ψ.apply_symm_apply w⟩
    have hloc : IsLocalMax (ℓ : ℂ → ℝ) (ψ u) := hev.mono fun w hw => hmax hw
    exact hℓ (ℓ.fderiv.symm.trans hloc.fderiv_eq_zero)
  · exact h _ (mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 heq))

/-- A disc whose rim is in an open rectangle is in it. -/
theorem image_closedBall_subset_reProdIm (ψ : ℂ ≃ₘ[ℝ] ℂ) {a b a' b' : ℝ}
    (h : ψ '' sphere 0 1 ⊆ Ioo a b ×ℂ Ioo a' b') :
    ψ '' closedBall 0 1 ⊆ Ioo a b ×ℂ Ioo a' b' := fun v hv => by
  have hre : Complex.reCLM ≠ 0 := fun h0 => by simpa using DFunLike.congr_fun h0 1
  have him : Complex.imCLM ≠ 0 := fun h0 => by simpa using DFunLike.congr_fun h0 Complex.I
  refine ⟨⟨?_, lt_of_mem_image_closedBall ψ Complex.reCLM hre (fun u hu => (h hu).1.2) hv⟩,
    ?_, lt_of_mem_image_closedBall ψ Complex.imCLM him (fun u hu => (h hu).2.2) hv⟩
  · exact neg_lt_neg_iff.1 (lt_of_mem_image_closedBall ψ (-Complex.reCLM) (neg_ne_zero.2 hre)
      (b := -a) (fun u hu => neg_lt_neg (h hu).1.1) hv)
  · exact neg_lt_neg_iff.1 (lt_of_mem_image_closedBall ψ (-Complex.imCLM) (neg_ne_zero.2 him)
      (b := -a') (fun u hu => neg_lt_neg (h hu).2.1) hv)

/-- A set open and closed in a level that contains its point on the right side contains the level
near that side, where the height is the second coordinate. -/
theorem IsStripLevel.mem_of_near {h : ℂ → ℝ} {c X δ M a : ℝ} (hS : IsStripLevel h c X δ M a)
    {A : Set ℂ} (hA : IsCompact A) (hVA : ∃ V, IsOpen V ∧ V ∩ stripLevel h c X = A)
    (hr : (X : ℂ) + (c : ℂ) * Complex.I ∈ A) {w : ℂ} (hw : w ∈ stripLevel h c X)
    (hwδ : X - δ ≤ w.re) : w ∈ A := by
  obtain ⟨V, hV, hVA⟩ := hVA
  have hwim : w.im = c := by
    rw [← hS.right w hwδ]
    exact hw.2
  set seg : ℝ → ℂ := fun r => (r : ℂ) + (c : ℂ) * Complex.I
  have hseg : ∀ r ∈ Icc (X - δ) X, seg r ∈ stripLevel h c X := fun r hr' =>
    ⟨⟨by simp [seg]; linarith [hS.pos.2, hr'.1], by simp [seg]; linarith [hr'.2]⟩, by
      rw [hS.right (seg r) (by simp [seg]; linarith [hr'.1])]
      simp [seg]⟩
  have hclo : IsClopen ((fun r : Icc (X - δ) X => seg r) ⁻¹' A) := by
    refine ⟨hA.isClosed.preimage (by fun_prop), ?_⟩
    have : (fun r : Icc (X - δ) X => seg r) ⁻¹' A = (fun r : Icc (X - δ) X => seg r) ⁻¹' V :=
      ext fun r => ⟨fun h => (hVA.superset h).1, fun h => hVA.subset ⟨h, hseg r r.2⟩⟩
    rw [this]
    exact hV.preimage (by fun_prop)
  have : PreconnectedSpace (Icc (X - δ) X) := Subtype.preconnectedSpace isPreconnected_Icc
  have huniv := hclo.eq_univ ⟨⟨X, by constructor <;> linarith [hS.pos.1]⟩, hr⟩
  have hmem : seg w.re ∈ A :=
    huniv.symm.subset (mem_univ (⟨w.re, hwδ, hw.1.2⟩ : Icc (X - δ) X))
  rwa [show seg w.re = w from Complex.ext (by simp [seg]) (by simp [seg, hwim])] at hmem

variable {ι : Type*}

/-- A strip from the line over `p` to the side: it follows the straightened segments near both
ends, embeds the part at heights in `[0, 1]` in the cylinder off the lines and crosses each of the
levels `0`, `1` in one arc. -/
structure IsCleanStrip (Ψ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) (P : ι → ℂ) (k : ι) (e : ℂ) (X δ M : ℝ)
    (a b : ℝ) (g : ℂ → ℂ × ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ g
  side : ‖P k + X • e‖ = 1
  left : ∀ w : ℂ, w.re = 0 → g =ᶠ[𝓝 w] stripMap Ψ (P k) e
  right : ∀ w : ℂ, X - δ ≤ w.re → g w = (P k + w.re • e, w.im)
  injOn : InjOn g {w | w.re ∈ Icc 0 X ∧ (g w).2 ∈ Icc 0 1}
  immersed : ∀ w : ℂ, w.re ∈ Icc 0 X → Injective (fderiv ℝ g w)
  norm_lt : ∀ w : ℂ, w.re ∈ Ico 0 X → ‖(g w).1‖ < 1
  off_lines : ∀ w : ℂ, w.re ∈ Ioc 0 X → ∀ i t, g w ≠ Ψ (P i, t)
  bound : ∀ w : ℂ, w.re ∈ Icc 0 X → (g w).2 ∈ Icc 0 1 → |w.im| ≤ M
  level_zero : IsStripLevel (fun w => (g w).2) 0 X δ M a
  level_one : IsStripLevel (fun w => (g w).2) 1 X δ M b
  preconnected_zero : IsPreconnected (stripLevel (fun w => (g w).2) 0 X)
  preconnected_one : IsPreconnected (stripLevel (fun w => (g w).2) 1 X)

/-- The part of the strip that is fixed while the circles are removed, in a rectangle: its
complement in the open rectangle and the two arcs. -/
def fixedPart (X δ M : ℝ) (A₀ A₁ : Set ℂ) : Set ℂ :=
  ((Icc 0 X ×ℂ Icc (-M) M) \ (Ioo 0 (X - δ / 2) ×ℂ Ioo (-M) M)) ∪ A₀ ∪ A₁

/-- **Circles are pushed away.**  A map with circles in the levels of an embedded rectangle is
changed off the fixed part so that the levels meet the rectangle only there. -/
theorem IsStripDirection.exists_pushed [Finite ι] {Ψ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} {ρ : ℝ} {P : ι → ℂ}
    {x y : ι → ℝ} {k : ι} {e : ℂ} {X δ M : ℝ} (hd : IsStripDirection Ψ ρ P k e X δ)
    (hP : IsCrossedByLines Ψ ρ P x y)
    (hM : ∀ w : ℂ, w.re ∈ Icc 0 X → (stripMap Ψ (P k) e w).2 ∈ Icc 0 1 → |w.im| < M)
    {A₀ A₁ : Set ℂ} (hA₀ : IsCompact A₀) (hA₁ : IsCompact A₁) (hA₀p : IsPreconnected A₀)
    (hA₁p : IsPreconnected A₁)
    (hA₀o : ∃ V, IsOpen V ∧ V ∩ stripLevel (fun w => (stripMap Ψ (P k) e w).2) 0 X = A₀)
    (hA₁o : ∃ V, IsOpen V ∧ V ∩ stripLevel (fun w => (stripMap Ψ (P k) e w).2) 1 X = A₁)
    (hA₀r : (X : ℂ) + ((0 : ℝ) : ℂ) * Complex.I ∈ A₀)
    (hA₁r : (X : ℂ) + ((1 : ℝ) : ℂ) * Complex.I ∈ A₁)
    (hbox : ∀ w ∈ Icc 0 X ×ℂ Icc (-M) M, (stripMap Ψ (P k) e w).2 = 0 ∨
      (stripMap Ψ (P k) e w).2 = 1 → w ∉ A₀ ∪ A₁ → w ∈ Ioo 0 (X - δ / 2) ×ℂ Ioo (-M) M) :
    ∃ g : ℂ → ℂ × ℝ, ContDiff ℝ ∞ g ∧ InjOn g (Icc 0 X ×ℂ Icc (-M) M) ∧
      (∀ w ∈ Icc 0 X ×ℂ Icc (-M) M, Injective (fderiv ℝ g w)) ∧
      (∀ w ∈ Icc 0 X ×ℂ Icc (-M) M, w ∉ fixedPart X δ M A₀ A₁ →
        ‖(g w).1‖ ≠ 1 ∧ (∀ i t, g w ≠ Ψ (P i, t)) ∧ (g w).2 ≠ 0 ∧ (g w).2 ≠ 1) ∧
      ∀ w ∈ Icc 0 X ×ℂ Icc (-M) M, w ∈ fixedPart X δ M A₀ A₁ →
        g =ᶠ[𝓝 w] stripMap Ψ (P k) e := by
  classical
  set f := stripMap Ψ (P k) e
  set h : ℂ → ℝ := fun w => (f w).2
  set F : Set ℂ := Icc 0 X ×ℂ Icc (-M) M
  set box : Set ℂ := Ioo 0 (X - δ / 2) ×ℂ Ioo (-M) M
  set E := fixedPart X δ M A₀ A₁
  have hfs := contDiff_stripMap Ψ (P k) e
  have hhs : ContDiff ℝ ∞ h := contDiff_snd.comp hfs
  have hbo : IsOpen box := isOpen_Ioo.reProdIm isOpen_Ioo
  have hbF : box ⊆ interior F := interior_maximal
    (fun w hw => ⟨⟨hw.1.1.le, by linarith [hw.1.2, hd.pos.1]⟩, Ioo_subset_Icc_self hw.2⟩) hbo
  have hFc : IsCompact F := isCompact_Icc.reProdIm isCompact_Icc
  have hA₀s : A₀ ⊆ stripLevel h 0 X := by
    obtain ⟨V, -, rfl⟩ := hA₀o; exact inter_subset_right
  have hA₁s : A₁ ⊆ stripLevel h 1 X := by
    obtain ⟨V, -, rfl⟩ := hA₁o; exact inter_subset_right
  have hlev : ∀ c : ℝ, c = 0 ∨ c = 1 →
      IsStripLevel h c X δ M (if c = 0 then x k else y k) := fun c hc =>
    hd.isStripLevel hP hc fun w hw hwc =>
      (hM w hw (by
        rw [show (stripMap Ψ (P k) e w).2 = c from hwc]
        rcases hc with rfl | rfl <;> simp)).le
  have hinF : ∀ w : ℂ, w.re ∈ Icc 0 X → h w = 0 ∨ h w = 1 → w ∈ F := fun w hw hc => by
    have hb := abs_lt.1 (hM w hw (by rcases hc with hc | hc <;> simp [h] at hc <;> simp [f, hc]))
    exact ⟨hw, hb.1.le, hb.2.le⟩
  -- the circles
  set N : Set ℂ := box \ (A₀ ∪ A₁)
  set K : Set ℂ := (stripLevel h 0 X \ A₀) ∪ (stripLevel h 1 X \ A₁)
  have hKc : IsCompact K := by
    have key : ∀ c A, IsStripLevel h c X δ M (if c = 0 then x k else y k) →
        (∃ V, IsOpen V ∧ V ∩ stripLevel h c X = A) → IsCompact (stripLevel h c X \ A) := by
      rintro c A hc ⟨V, hV, rfl⟩
      rw [inter_comm, sdiff_self_inter]
      exact hc.isCompact_stripLevel.diff hV
    exact (key 0 A₀ (hlev 0 (Or.inl rfl)) hA₀o).union (key 1 A₁ (hlev 1 (Or.inr rfl)) hA₁o)
  have hKmem : ∀ w, w ∈ K ↔ w ∈ N ∧ (h w = 0 ∨ h w = 1) := fun w => by
    constructor
    · intro hw
      have hc : h w = 0 ∨ h w = 1 := hw.imp (fun h => h.1.2) fun h => h.1.2
      have hre : w.re ∈ Icc 0 X := hw.elim (fun h => h.1.1) fun h => h.1.1
      have hnA : w ∉ A₀ ∪ A₁ := by
        rintro (ha | ha)
        · exact hw.elim (fun h => h.2 ha) fun h => by
            have := (hA₀s ha).2.symm.trans h.1.2
            norm_num at this
        · exact hw.elim (fun h => by
            have := (hA₁s ha).2.symm.trans h.1.2
            norm_num at this) fun h => h.2 ha
      exact ⟨⟨hbox w (hinF w hre hc) hc hnA, hnA⟩, hc⟩
    · rintro ⟨⟨hb, hnA⟩, hc⟩
      have hre : w.re ∈ Icc 0 X := ⟨hb.1.1.le, by linarith [hb.1.2, hd.pos.1]⟩
      exact hc.imp (fun hc => ⟨⟨hre, hc⟩, fun ha => hnA (Or.inl ha)⟩)
        fun hc => ⟨⟨hre, hc⟩, fun ha => hnA (Or.inr ha)⟩
  have hregK : ∀ w : ℂ, w ∈ K → fderiv ℝ h w ≠ 0 := fun w hw =>
    hw.elim (fun hw => (hlev 0 (Or.inl rfl)).regular w hw.1.1 hw.1.2)
      fun hw => (hlev 1 (Or.inr rfl)).regular w hw.1.1 hw.1.2
  obtain ⟨n, ψ, hψd, hψK⟩ := Port.Alexander.exists_circles (h := fun w => h w * (h w - 1))
    (N := N) (hbo.sdiff (hA₀.union hA₁).isClosed) hKc (fun w hw => ((hKmem w).1 hw).1)
    (hhs.mul (hhs.sub contDiff_const)).contDiffOn
    (fun w hw => by rw [hKmem]; simp [hw, sub_eq_zero])
    fun w hw => by
      have hdd := (hhs.differentiable (by simp) w).hasFDerivAt
      have hprod : HasFDerivAt (fun w => h w * (h w - 1))
          (h w • fderiv ℝ h w + (h w - 1) • fderiv ℝ h w) w := hdd.mul (hdd.sub_const 1)
      rw [hprod.fderiv, ← add_smul]
      exact smul_ne_zero (by rcases ((hKmem w).1 hw).2 with h0 | h0 <;> simp [h0]) (hregK w hw)
  have hψN : ∀ i, ∀ u ∈ ψ i '' sphere 0 1, u ∈ K := fun i u hu => hψK.subset (mem_iUnion.2 ⟨i, hu⟩)
  have hψbox : ∀ i, ψ i '' closedBall 0 1 ⊆ box := fun i =>
    image_closedBall_subset_reProdIm (ψ i) fun u hu => ((hKmem u).1 (hψN i u hu)).1.1
  have hψA : ∀ i, Disjoint (A₀ ∪ A₁) (ψ i '' sphere 0 1) := fun i =>
    disjoint_left.2 fun u hu hus => ((hKmem u).1 (hψN i u hus)).1.2 hu
  have hAd : ∀ i A, IsPreconnected A → A ⊆ A₀ ∪ A₁ → ∀ r : ℝ,
      (X : ℂ) + (r : ℂ) * Complex.I ∈ A → Disjoint A (ψ i '' closedBall 0 1) := by
    intro i A hA hAs r hr
    refine disjoint_image_closedBall (ψ i) hA ((hψA i).mono_left hAs) hr fun hb => ?_
    have := (hψbox i hb).1.2
    simp at this
    linarith [hd.pos.1]
  have hEd : ∀ i, Disjoint E (ψ i '' closedBall 0 1) := fun i =>
    disjoint_union_left.2 ⟨disjoint_union_left.2
      ⟨disjoint_left.2 fun u hu hub => hu.2 (hψbox i hub),
        hAd i A₀ hA₀p subset_union_left 0 hA₀r⟩, hAd i A₁ hA₁p subset_union_right 1 hA₁r⟩
  have hcirc : ∀ i, ∃ c : ℝ, (c = 0 ∨ c = 1) ∧ ∀ u ∈ ψ i '' sphere 0 1, h u = c := fun i => by
    have hpre : IsPreconnected (ψ i '' sphere 0 1) :=
      (isPreconnected_sphere (by simp) 0 1).image _ (ψ i).continuous.continuousOn
    have hpos : (ψ i '' sphere 0 1).Nonempty := ⟨_, mem_image_of_mem _ (show (1 : ℂ) ∈ _ by simp)⟩
    by_cases h0 : ∀ u ∈ ψ i '' sphere 0 1, h u = 0
    · exact ⟨0, Or.inl rfl, h0⟩
    push Not at h0
    obtain ⟨u₁, hu₁, hu₁0⟩ := h0
    refine ⟨1, Or.inr rfl, fun u hu => (((hKmem u).1 (hψN i u hu)).2).resolve_left fun hu0 => ?_⟩
    have hu₁1 := (((hKmem u₁).1 (hψN i u₁ hu₁)).2).resolve_left hu₁0
    obtain ⟨v, hv, hv2⟩ := hpre.intermediate_value hu hu₁ hhs.continuous.continuousOn
      (show (1 / 2 : ℝ) ∈ Icc _ _ by rw [hu0, hu₁1]; norm_num)
    rcases ((hKmem v).1 (hψN i v hv)).2 with h1 | h1 <;> rw [h1] at hv2 <;> norm_num at hv2
  choose c hc hhc using hcirc
  -- the obstacle
  set lines : Set (ℂ × ℝ) := ⋃ i, Ψ '' ({P i} ×ˢ univ)
  set Z : Set (ℂ × ℝ) := f '' E ∪ lines ∪ {p | ‖p.1‖ = 1}
  have hEc : IsCompact E := ((hFc.diff hbo).union hA₀).union hA₁
  have hlc : IsClosed lines := isClosed_iUnion_of_finite fun i =>
    Ψ.toHomeomorph.isClosedMap _ (isClosed_singleton.prod isClosed_univ)
  have hZc : IsClosed Z := ((hEc.image hfs.continuous).isClosed.union hlc).union
    (isClosed_eq continuous_fst.norm continuous_const)
  have hfS : ∀ w ∈ F, (f w ∈ Z ∪ {p | p.2 ∈ ({0, 1} : Finset ℝ)}) ↔
      (w ∈ E ∨ ∃ i, w ∈ ψ i '' sphere 0 1) := fun w hw => by
    constructor
    · rintro (((⟨v, hv, hvw⟩ | hl) | hn) | hl)
      · exact Or.inl (injective_stripMap Ψ (P k) hd.ne_zero hvw ▸ hv)
      · obtain ⟨i, ⟨q, t⟩, ⟨rfl, -⟩, hqt⟩ := mem_iUnion.1 hl
        obtain ⟨-, h0⟩ := hd.eq_of_mem_line (w := w) hqt.symm
        exact Or.inl (Or.inl (Or.inl ⟨hw, fun hb => hb.1.1.ne' h0⟩))
      · exact Or.inl (Or.inl (Or.inl ⟨hw, fun hb => (hd.norm_fst_lt hP
          ⟨hw.1.1, by linarith [hb.1.2, hd.pos.1]⟩).ne hn⟩))
      · simp only [mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton] at hl
        by_cases hA : w ∈ A₀ ∪ A₁
        · exact Or.inl (hA.elim (fun h => Or.inl (Or.inr h)) Or.inr)
        · exact Or.inr (mem_iUnion.1
            (hψK.superset ((hKmem w).2 ⟨⟨hbox w hw hl hA, hA⟩, hl⟩)))
    · rintro (hE | ⟨i, hi⟩)
      · exact Or.inl (Or.inl (Or.inl (mem_image_of_mem f hE)))
      · refine Or.inr ?_
        show h w ∈ ({0, 1} : Finset ℝ)
        rw [hhc i w hi]
        rcases hc i with h1 | h1 <;> simp [h1]
  have hdisc : ∀ i, ∃ (α : ℂ → ℂ) (O : Set ℂ), ContDiff ℝ ∞ α ∧ IsOpen O ∧ closedBall 0 1 ⊆ O ∧
      InjOn α O ∧ (∀ z ∈ O, Injective (fderiv ℝ α z)) ∧
      α '' sphere 0 1 = (fun u => (f u).1) '' (ψ i '' sphere 0 1) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, (α z, c i) ∉ Z := by
    intro i
    have hre : ∀ u ∈ ψ i '' sphere 0 1, u.re ∈ Ioo 0 X := fun u hu => by
      have := ((hKmem u).1 (hψN i u hu)).1.1.1
      exact ⟨this.1, by linarith [this.2, hd.pos.1]⟩
    obtain ⟨α, O, hα, hO, hαO, hαi, hαd, hαs, hprop⟩ := hd.exists_levelDisc hP (hc i) (ψ i) hre
      (hhc i)
      (rest := ((A₀ ∪ A₁) ∪ ⋃ j ∈ ({i}ᶜ : Set (Fin n)), ψ j '' sphere 0 1) ∩ {w | h w = c i})
      (((hA₀.union hA₁).union ((toFinite _).isCompact_biUnion fun j _ =>
        (isCompact_sphere _ _).image (ψ j).continuous)).inter_right
          (isClosed_eq hhs.continuous continuous_const))
      (fun v hv => hv.2)
      (disjoint_left.2 fun v hv hvi => hv.1.elim (fun hA => disjoint_left.1 (hψA i) hA hvi)
        fun hj => by
          obtain ⟨j, hji, hj⟩ := mem_iUnion₂.1 hj
          exact disjoint_left.1 (hψd hji) hj hvi)
      (fun v hv hvc => by
        have hc' : h v = 0 ∨ h v = 1 := by rw [show h v = c i from hvc]; exact hc i
        by_cases hA : v ∈ A₀ ∪ A₁
        · exact Or.inr ⟨Or.inl hA, hvc⟩
        obtain ⟨j, hj⟩ := mem_iUnion.1 (hψK.superset ((hKmem v).2
          ⟨⟨hbox v (hinF v (Ioo_subset_Icc_self hv) hc') hc' hA, hA⟩, hc'⟩))
        by_cases hji : j = i
        · exact Or.inl (hji ▸ hj)
        · exact Or.inr ⟨Or.inr (mem_iUnion₂.2 ⟨j, hji, hj⟩), hvc⟩)
    refine ⟨α, O, hα, hO, hαO, hαi, hαd, hαs, fun z hz hmem => ?_⟩
    obtain ⟨hz1, hzl, hzA⟩ := hprop z hz
    rcases hmem with (⟨v, hvE, hve⟩ | hl) | hn
    · have hvh : h v = c i := congrArg Prod.snd hve
      have hvA : v ∈ A₀ ∪ A₁ := by
        rcases hvE with (⟨hvF, hvb⟩ | ha) | ha
        · by_contra hA
          exact hvb (hbox v hvF (by rw [show (f v).2 = c i from hvh]; exact hc i) hA)
        exacts [Or.inl ha, Or.inr ha]
      rcases hvA with ha | ha
      · have h0 : c i = 0 := hvh.symm.trans (hA₀s ha).2
        exact hzA A₀ hA₀p (fun w hw => (hA₀s hw).2.trans h0.symm)
          ((hψA i).mono_left subset_union_left) (h0 ▸ hA₀r) v ha hve
      · have h0 : c i = 1 := hvh.symm.trans (hA₁s ha).2
        exact hzA A₁ hA₁p (fun w hw => (hA₁s hw).2.trans h0.symm)
          ((hψA i).mono_left subset_union_right) (h0 ▸ hA₁r) v ha hve
    · obtain ⟨j, ⟨q, t⟩, ⟨rfl, -⟩, hqt⟩ := mem_iUnion.1 hl
      exact hzl j t hqt
    · exact hz1.ne hn
  obtain ⟨g, hg, hgi, hgd, hgS, hge⟩ := exists_removal (L := {0, 1}) hFc hfs
    (injective_stripMap Ψ (P k) hd.ne_zero).injOn
    (fun w _ => injective_fderiv_stripMap Ψ (P k) hd.ne_zero w) hZc ψ c
    (fun i => by rcases hc i with h0 | h0 <;> simp [h0]) hψd hfS
    (fun w _ hw => Or.inl (Or.inl (mem_image_of_mem f hw))) hEd (fun i => (hψbox i).trans hbF)
    hhc (fun i u hu => hregK u (hψN i u hu)) hdisc
  refine ⟨g, hg, hgi, hgd, fun w hw hwE => ?_, hge⟩
  have hn := mt (hgS w hw).1 hwE
  refine ⟨fun h1 => hn (Or.inl (Or.inr h1)), fun i t ht => hn (Or.inl (Or.inl (Or.inr
    (mem_iUnion.2 ⟨i, (P i, t), ⟨rfl, mem_univ _⟩, ht.symm⟩)))), ?_, ?_⟩ <;>
    exact fun h1 => hn (Or.inr (by simp [h1]))

/-- **The clean strip.** -/
theorem IsCrossedByLines.exists_cleanStrip [Finite ι] {Ψ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} {ρ : ℝ}
    {P : ι → ℂ} {x y : ι → ℝ} (hP : IsCrossedByLines Ψ ρ P x y) (k : ι) :
    ∃ e X δ M g, IsCleanStrip Ψ P k e X δ M (x k) (y k) g := by
  classical
  obtain ⟨e, X, δ, hd⟩ := hP.exists_stripDirection k
  obtain ⟨M₀, hM₀, hM₀b⟩ := hd.exists_bound hP
  set f := stripMap Ψ (P k) e
  set h : ℂ → ℝ := fun w => (f w).2
  set M := M₀ + 1
  have hbd : ∀ w : ℂ, w.re ∈ Icc 0 X → h w ∈ Icc 0 1 → |w.im| < M := fun w hw hh =>
    (hM₀b w hw hh).trans_lt (lt_add_one _)
  have hlev : ∀ c : ℝ, c = 0 ∨ c = 1 →
      IsStripLevel h c X δ M (if c = 0 then x k else y k) := fun c hc =>
    hd.isStripLevel hP hc fun w hw hwc =>
      (hbd w hw (by rcases hc with rfl | rfl <;> simp [h, f, hwc])).le
  obtain ⟨A₀, θ₀, hA₀c, hA₀p, hA₀s, hA₀l, hA₀r, hA₀o, -⟩ := (hlev 0 (Or.inl rfl)).exists_arc
  obtain ⟨A₁, θ₁, hA₁c, hA₁p, hA₁s, hA₁l, hA₁r, hA₁o, -⟩ := (hlev 1 (Or.inr rfl)).exists_arc
  simp only [one_ne_zero, if_false, if_true] at hA₀l hA₁l
  set F : Set ℂ := Icc 0 X ×ℂ Icc (-M) M
  set box : Set ℂ := Ioo 0 (X - δ / 2) ×ℂ Ioo (-M) M
  have hbox : ∀ w ∈ F, h w = 0 ∨ h w = 1 → w ∉ A₀ ∪ A₁ → w ∈ box := fun w hw hc hwA => by
    have hb := abs_lt.1 (hbd w hw.1 (by rcases hc with hc | hc <;> simp [hc]))
    refine ⟨⟨hw.1.1.lt_of_ne fun h0 => hwA ?_, not_le.1 fun hle => hwA ?_⟩, hb⟩
    · rcases hc with hc | hc
      · exact Or.inl ((hP.left_iff k e (Or.inl rfl) h0.symm).1 hc ▸ by simpa using hA₀l)
      · exact Or.inr ((hP.left_iff k e (Or.inr rfl) h0.symm).1 hc ▸ by simpa using hA₁l)
    · have hwδ : X - δ ≤ w.re := by linarith [hd.pos.1]
      rcases hc with hc | hc
      · exact Or.inl ((hlev 0 (Or.inl rfl)).mem_of_near hA₀c hA₀o hA₀r ⟨hw.1, hc⟩ hwδ)
      · exact Or.inr ((hlev 1 (Or.inr rfl)).mem_of_near hA₁c hA₁o hA₁r ⟨hw.1, hc⟩ hwδ)
  obtain ⟨g₀, hg₀, hg₀i, hg₀d, hg₀off, hg₀on⟩ :=
    hd.exists_pushed hP hbd hA₀c hA₁c hA₀p hA₁p hA₀o hA₁o hA₀r hA₁r hbox
  set E := fixedPart X δ M A₀ A₁
  set g : ℂ → ℂ × ℝ := fun w => if w ∈ F then g₀ w else f w
  have hbo : IsOpen box := isOpen_Ioo.reProdIm isOpen_Ioo
  have hbF : box ⊆ interior F := interior_maximal
    (fun w hw => ⟨⟨hw.1.1.le, by linarith [hw.1.2, hd.pos.1]⟩, Ioo_subset_Icc_self hw.2⟩) hbo
  have hgf : ∀ w, w ∉ box → g =ᶠ[𝓝 w] f := fun w hb => by
    by_cases hw : w ∈ F
    · filter_upwards [hg₀on w hw (Or.inl (Or.inl ⟨hw, hb⟩))] with v hv
      simp only [g]
      split_ifs
      exacts [hv, rfl]
    · filter_upwards [(isCompact_Icc.reProdIm isCompact_Icc).isClosed.isOpen_compl.eventually_mem
        (show w ∈ Fᶜ from hw)] with v hv
      exact if_neg hv
  have hgF : ∀ w ∈ box, g =ᶠ[𝓝 w] g₀ := fun w hw =>
    Filter.Eventually.mono (p := fun v => v ∈ F) (mem_interior_iff_mem_nhds.1 (hbF hw))
      fun v hv => if_pos hv
  have hgs : ContDiff ℝ ∞ g := contDiff_iff_contDiffAt.2 fun w => by
    by_cases hw : w ∈ box
    · exact hg₀.contDiffAt.congr_of_eventuallyEq (hgF w hw)
    · exact (contDiff_stripMap Ψ (P k) e).contDiffAt.congr_of_eventuallyEq (hgf w hw)
  -- off the fixed part nothing is met
  have hcase : ∀ w : ℂ, w.re ∈ Icc 0 X →
      ((w ∈ E ∨ w ∉ F) ∧ g =ᶠ[𝓝 w] f) ∨
        (‖(g w).1‖ ≠ 1 ∧ (∀ i t, g w ≠ Ψ (P i, t)) ∧ (g w).2 ≠ 0 ∧ (g w).2 ≠ 1) := by
    intro w hw
    by_cases hwF : w ∈ F
    · by_cases hwE : w ∈ E
      · refine Or.inl ⟨Or.inl hwE, ?_⟩
        by_cases hb : w ∈ box
        · exact (hgF w hb).trans (hg₀on w hwF hwE)
        · exact hgf w hb
      · right
        rw [show g w = g₀ w from if_pos hwF]
        exact hg₀off w hwF hwE
    · exact Or.inl ⟨Or.inr hwF, hgf w fun hb => hwF (interior_subset (hbF hb))⟩
  have hin : ∀ w : ℂ, w.re ∈ Icc 0 X → (g w).2 ∈ Icc 0 1 → w ∈ F := fun w hw hh => by
    by_contra hwF
    rw [show g w = f w from if_neg hwF] at hh
    exact hwF ⟨hw, abs_le.1 (hbd w hw hh).le⟩
  have hright : ∀ w : ℂ, X - δ / 2 ≤ w.re → g w = (P k + w.re • e, w.im) := fun w hw =>
    ((hgf w fun hb => hb.1.2.not_ge hw).eq_of_nhds).trans
      (hd.stripMap_eq hP (by linarith [hd.pos.1]))
  have hleft : ∀ w : ℂ, w.re = 0 → g =ᶠ[𝓝 w] f := fun w hw => hgf w fun hb => hb.1.1.ne' hw
  have hlevel : ∀ c : ℝ, c = 0 ∨ c = 1 →
      IsStripLevel (fun w => (g w).2) c X (δ / 2) M (if c = 0 then x k else y k) := by
    intro c hc'
    set a := if c = 0 then x k else y k
    have hL := hlev c hc'
    have hia : g =ᶠ[𝓝 ((a : ℂ) * Complex.I)] f := hleft _ (by simp)
    have hev : ∀ w : ℂ, w.re ∈ Icc 0 X → (g w).2 = c → g =ᶠ[𝓝 w] f := fun w hw hwc =>
      (hcase w hw).elim (fun h => h.2) fun h => by
        rcases hc' with rfl | rfl
        exacts [(h.2.2.1 hwc).elim, (h.2.2.2 hwc).elim]
    refine ⟨contDiff_snd.comp hgs, ⟨by linarith [hd.pos.1], by linarith [hd.pos.1, hd.pos.2]⟩,
      (congrArg Prod.snd hia.eq_of_nhds).trans hL.left,
      fun w hw hwc => hL.left_unique w hw
        ((congrArg Prod.snd (hleft w hw).eq_of_nhds).symm.trans hwc), ?_,
      fun w hw => congrArg Prod.snd (hright w hw), fun w hw hwc => ?_, fun w hw hwc => ?_⟩
    · rw [show fderiv ℝ (fun w => (g w).2) _ = fderiv ℝ h _ from
        (hia.fun_comp Prod.snd).fderiv_eq]
      exact hL.left_pos
    · exact hL.bound w hw ((congrArg Prod.snd (hev w hw hwc).eq_of_nhds).symm.trans hwc)
    · rw [show fderiv ℝ (fun w => (g w).2) _ = fderiv ℝ h _ from
        ((hev w hw hwc).fun_comp Prod.snd).fderiv_eq]
      exact hL.regular w hw ((congrArg Prod.snd (hev w hw hwc).eq_of_nhds).symm.trans hwc)
  have hEA : ∀ w : ℂ, w ∈ E → h w = 0 ∨ h w = 1 → w ∈ A₀ ∪ A₁ := by
    rintro w ((⟨hwF, hwb⟩ | ha) | ha) hh
    · by_contra hA
      exact hwb (hbox w hwF hh hA)
    exacts [Or.inl ha, Or.inr ha]
  have hconn : ∀ c A, IsPreconnected A → A ⊆ stripLevel h c X → A ⊆ E → c = 0 ∨ c = 1 →
      (∀ w ∈ stripLevel h c X, w ∈ A₀ ∪ A₁ → w ∈ A) →
      IsPreconnected (stripLevel (fun w => (g w).2) c X) := by
    intro c A hAp hA hAE hc' hEA'
    suffices stripLevel (fun w => (g w).2) c X = A from this ▸ hAp
    refine Subset.antisymm (fun w hw => ?_) fun w hw => ⟨(hA hw).1, ?_⟩
    · rcases hcase w hw.1 with ⟨hor, hev⟩ | h
      · have hwc : h w = c := (congrArg Prod.snd hev.eq_of_nhds).symm.trans hw.2
        refine hEA' w ⟨hw.1, hwc⟩ (hEA w (hor.resolve_right fun hF => hF (hin w hw.1 ?_))
          (hwc ▸ hc'))
        rw [show (g w).2 = c from hw.2]
        rcases hc' with rfl | rfl <;> simp
      · rcases hc' with rfl | rfl
        exacts [(h.2.2.1 hw.2).elim, (h.2.2.2 hw.2).elim]
    · have hwF : w ∈ F := ⟨(hA hw).1, abs_le.1 (hbd w (hA hw).1 (by
        rcases hc' with rfl | rfl <;> simp [(hA hw).2])).le⟩
      show (g w).2 = c
      rw [show g w = g₀ w from if_pos hwF, (hg₀on w hwF (hAE hw)).eq_of_nhds]
      exact (hA hw).2
  refine ⟨e, X, δ / 2, M, g, ⟨hgs, hd.side, hleft, hright, ?_, ?_, ?_, ?_,
    fun w hw hh => abs_le.2 (hin w hw hh).2, by simpa using hlevel 0 (Or.inl rfl),
    by simpa using hlevel 1 (Or.inr rfl), ?_, ?_⟩⟩
  · intro v hv w hw hvw
    rw [show g v = g₀ v from if_pos (hin v hv.1 hv.2),
      show g w = g₀ w from if_pos (hin w hw.1 hw.2)] at hvw
    exact hg₀i (hin v hv.1 hv.2) (hin w hw.1 hw.2) hvw
  · intro w hw
    by_cases hb : w ∈ box
    · rw [(hgF w hb).fderiv_eq]
      exact hg₀d w (interior_subset (hbF hb))
    · rw [(hgf w hb).fderiv_eq]
      exact injective_fderiv_stripMap Ψ (P k) hd.ne_zero w
  · intro w hw
    by_contra hn
    have hconv : IsPreconnected {v : ℂ | v.re ∈ Ico 0 X} :=
      ((convex_Ico 0 X).linear_preimage Complex.reLm).isPreconnected
    have hX : (0 : ℝ) < X := hd.pos.1.trans hd.pos.2
    obtain ⟨v, hv, hv1⟩ := hconv.intermediate_value (a := 0)
      (show (0 : ℂ).re ∈ Ico 0 X by simp [hX]) hw
      (continuous_fst.comp hgs.continuous).norm.continuousOn
      (show (1 : ℝ) ∈ Icc _ _ from ⟨by
        show ‖(g 0).1‖ ≤ 1
        rw [(hleft 0 rfl).eq_of_nhds]
        exact hd.norm_fst_le hP (by simp [hX.le]), not_lt.1 hn⟩)
    rcases hcase v ⟨hv.1, hv.2.le⟩ with h | h
    · simp only [comp_apply] at hv1
      rw [h.2.eq_of_nhds] at hv1
      exact (hd.norm_fst_lt hP hv).ne hv1
    · exact h.1 hv1
  · intro w hw i t hwt
    rcases hcase w (Ioc_subset_Icc_self hw) with h | h
    · rw [h.2.eq_of_nhds] at hwt
      exact hw.1.ne' (hd.eq_of_mem_line hwt).2
    · exact h.2.1 i t hwt
  · exact hconn 0 A₀ hA₀p hA₀s (fun w hw => Or.inl (Or.inr hw)) (Or.inl rfl) fun w hw hu =>
      hu.resolve_right fun ha => by
        have := (hA₁s ha).2.symm.trans hw.2
        norm_num at this
  · exact hconn 1 A₁ hA₁p hA₁s (fun w hw => Or.inr hw) (Or.inr rfl) fun w hw hu =>
      hu.resolve_left fun ha => by
        have := (hA₀s ha).2.symm.trans hw.2
        norm_num at this

end GrigsbyNi

end FloerLinks
