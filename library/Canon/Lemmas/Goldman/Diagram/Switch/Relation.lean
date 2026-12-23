/-
The two skein triples of a crossing change in a thickened surface.
-/
import Canon.Lemmas.Goldman.Diagram.Switch.Picture
import Canon.Lemmas.Skein.Fibred.Resolve
import Canon.Lemmas.Skein.Homotopy.TraceTriple

/-!
# Changing a crossing

Let `L` and `L'` be framed links over a diagram whose heights differ only in the order at one
double point, the first branch being above in `L` and below in `L'`.  Then `L` and `L'` are
isotopic to the first links of two skein triples with the same two smoothings, interchanged.

## Main results

* `Goldman.IsCrossingChart.exists_switch`: the two triples, with the cores of the smoothings.
* `Goldman.IsCrossingChart.mk_sub_mk_of_switch`: in the skein module
  `[L] - [L'] = (A - A⁻¹) ([L₀] - [L∞])`.
-/

open scoped Manifold ContDiff
open Set Function Module

noncomputable section

namespace Goldman

open Skein (hill standardBall crossingTangle zeroSmoothing inftySmoothing quarterTurn overStrip
  underStrip)
open Skein.KauffmanSphere (smoothingArcs zeroArcs inftyArcs)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  [IsManifold J ∞ F] [T2Space F] [FiniteDimensional ℝ E] {o : Manifold.Orientation J F} {n : ℕ}
  {γ : Fin n → ℝ → F} {i₁ i₂ : Fin n} {t₁ t₂ σ a : ℝ} {Γ : EuclideanSpace ℝ (Fin 2) → F}

namespace IsCrossingChart

/-- A framed link over a diagram is isotopic to the flat bands with the same order. -/
theorem isotopicB_flatBands (hΓ : IsCrossingChart o γ i₁ t₁ i₂ t₂ σ a Γ) (h : IsDiagram J γ)
    {g g' : Fin n → ℝ → ℝ} (hg : IsHeights γ g) (hg' : IsHeights γ g') {ε : ℝ} (hε : |ε| = 1)
    (hord : SameOrder γ g' (crossHeights (crossWindows i₁ t₁ i₂ t₂ σ a) g ε)) {r r' : ℝ}
    (hr : IsGap γ (crossHeights (crossWindows i₁ t₁ i₂ t₂ σ a) g ε) r) (hr4 : r ≤ 1 / 4)
    (hr' : IsGap γ g' r') {L Lf : Skein.FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hL : (L : Set (F × ℝ)) = Skein.bandSet (liftBands γ g' r'))
    (hLf : (Lf : Set (F × ℝ)) =
      Skein.bandSet (flatBands (crossWindows i₁ t₁ i₂ t₂ σ a) σ γ Γ g ε r)) :
    L.IsotopicB Lf := by
  have hε0 : ε ≠ 0 := fun h0 => by simp [h0] at hε
  have hG := hΓ.isHeights_cross h hg hε0
  let Lv : Skein.FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ) :=
    ⟨_, n, _, isBandFamily_liftBands h hG.contDiff hG.periodic hr, rfl⟩
  refine Relation.EqvGen.trans _ Lv _
    (bandIsotopic_of_sameOrder h hg' hG hr' hr hord hL rfl).isotopic ?_
  refine Skein.FramedLink.BandIsotopic.isotopic ⟨n, fun u => crossBands
    (crossWindows i₁ t₁ i₂ t₂ σ a) σ γ Γ (crossHeights (crossWindows i₁ t₁ i₂ t₂ σ a) g ε) r u,
    fun i => hΓ.contMDiff_crossBands h hG.contDiff r i,
    fun u hu => hΓ.isBandFamily_crossBands h hg hε hr hr4 hu, ?_, hLf⟩
  exact congrArg Skein.bandSet (hΓ.crossBands_zero h _ r).symm

/-- **Changing a crossing.**  Let the heights `g` and `g'` order all double points alike except
the one shown by the chart, where the first branch is above for `g` and below for `g'`.  The
links over the diagram at these heights are isotopic to the first links of two skein triples
with the same two smoothings, interchanged; the cores of the first triple are the lifts of the
curves, and the cores of the smoothings differ from them in the standard ball only. -/
theorem exists_switch (hΓ : IsCrossingChart o γ i₁ t₁ i₂ t₂ σ a Γ) (h : IsDiagram J γ)
    {g g' : Fin n → ℝ → ℝ} (hg : IsHeights γ g) (hg' : IsHeights γ g')
    (hgt : g i₂ t₂ < g i₁ t₁) (hlt : g' i₁ t₁ < g' i₂ t₂)
    (hsame : ∀ i t j t', γ i t = γ j t' → ¬ SameParam i t j t' → ¬ SameParam i₁ t₁ i t →
      ¬ SameParam i₂ t₂ i t → g i t < g j t' → g' i t < g' j t')
    {r r' : ℝ} (hr : IsGap γ g r) (hr' : IsGap γ g' r')
    {L L' : Skein.FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hL : (L : Set (F × ℝ)) = Skein.bandSet (liftBands γ g r))
    (hL' : (L' : Set (F × ℝ)) = Skein.bandSet (liftBands γ g' r')) :
    ∃ (Lp Lm L₀ Li : Skein.FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)) (κ : Fin n → C(ℝ, F × ℝ))
      (φ : C(EuclideanSpace ℝ (Fin 3), F × ℝ)) (d : Fin n → C(Circle, F × ℝ)) (n₀ : ℕ)
      (c₀ : Fin n₀ → C(Circle, F × ℝ)) (n₁ : ℕ) (c₁ : Fin n₁ → C(Circle, F × ℝ)),
      L.IsotopicB Lp ∧ L'.IsotopicB Lm ∧
      Skein.IsSkeinTriple (o.prod Manifold3.realLine) Lp L₀ Li ∧
      Skein.IsSkeinTriple (o.prod Manifold3.realLine) Lm Li L₀ ∧
      Skein.Homotopy.IsCrossingCores κ φ i₁ i₂ t₁ a t₂ (σ * a) ∧
      (∀ j s, (κ j s).1 = γ j s) ∧ ⇑φ = crossingBall Γ ∧
      (∀ j s, d j (Circle.exp (2 * Real.pi * s)) = κ j s) ∧
      Lp.HasCores d ∧ L₀.HasCores c₀ ∧ Li.HasCores c₁ ∧
      ⋃ i, range (c₀ i) = ((⋃ j, range (κ j)) \ φ '' standardBall) ∪
        φ '' (smoothingArcs 1 ∩ standardBall) ∧
      ⋃ i, range (c₁ i) = ((⋃ j, range (κ j)) \ φ '' standardBall) ∪
        φ '' (smoothingArcs (-1) ∩ standardBall) := by
  set W := crossWindows i₁ t₁ i₂ t₂ σ a with hW
  have hσσ : σ * σ = 1 := by
    rcases (abs_eq zero_le_one).1 hΓ.abs_sign with h' | h' <;> rw [h'] <;> norm_num
  have hσ0 : σ ≠ 0 := fun h0 => by simp [h0] at hσσ
  -- the two flat band families
  obtain ⟨r₁, hr₁⟩ := (hΓ.isHeights_cross h hg one_ne_zero).exists_isGap h
  obtain ⟨r₂, hr₂⟩ := (hΓ.isHeights_cross h hg (neg_ne_zero.2 one_ne_zero)).exists_isGap h
  set ρ := min (min r₁ r₂) (1 / 4) with hρ
  have hρpos : 0 < ρ := lt_min (lt_min hr₁.1 hr₂.1) (by norm_num)
  have hρ₁ : IsGap γ (crossHeights W g 1) ρ :=
    hr₁.mono hρpos ((min_le_left _ _).trans (min_le_left _ _))
  have hρ₂ : IsGap γ (crossHeights W g (-1)) ρ :=
    hr₂.mono hρpos ((min_le_left _ _).trans (min_le_right _ _))
  have hρ4 : ρ ≤ 1 / 4 := min_le_right _ _
  have hbp : Skein.IsBandFamily (J.prod 𝓘(ℝ, ℝ)) (flatBands W σ γ Γ g 1 ρ) :=
    hΓ.isBandFamily_crossBands h hg abs_one hρ₁ hρ4 (right_mem_Icc.2 zero_le_one)
  have hbm : Skein.IsBandFamily (J.prod 𝓘(ℝ, ℝ)) (flatBands W σ γ Γ g (-1) ρ) :=
    hΓ.isBandFamily_crossBands h hg (by simp) hρ₂ hρ4 (right_mem_Icc.2 zero_le_one)
  -- the picture of the first
  have hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      flatBands W σ γ Γ g 1 ρ i₁ (t₁ + a * x, 1 * s) = crossingBall Γ (overStrip (x, s)) := by
    intro x hx s _
    rw [hΓ.flatBands_fst h g 1 ρ (abs_le.2 hx), one_mul, one_mul]
    rfl
  have hunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      flatBands W σ γ Γ g 1 ρ i₂ (t₂ + σ * a * y, -σ * s) =
        crossingBall Γ (underStrip (y, s)) := by
    intro y hy s _
    rw [hΓ.flatBands_snd h g 1 ρ (abs_le.2 hy), one_mul,
      show -(σ * (-σ * s / 4)) = σ * σ * (s / 4) by ring, hσσ, one_mul]
    rfl
  have hinter : Skein.bandSet (flatBands W σ γ Γ g 1 ρ) ∩ crossingBall Γ '' standardBall =
      crossingBall Γ '' (crossingTangle ∩ standardBall) := by
    rw [hΓ.bandSet_flatBands_inter h g 1 ρ, signedTangle_one]
  have hball : Skein.IsOrientedBall (o.prod Manifold3.realLine) (crossingBall Γ) :=
    hΓ.isOrientedBall_chart
  have hint : ∀ p, (J.prod 𝓘(ℝ, ℝ)).IsInteriorPoint (crossingBall Γ p) := fun p =>
    Skein.isInteriorPoint_prod_real_iff.2 (hΓ.isInteriorPoint_apply _)
  have hside : i₁ = i₂ → a * 1 * (σ * a * -σ) < 0 := fun _ => by
    rw [show a * 1 * (σ * a * -σ) = -(σ * σ * (a * a)) by ring, hσσ, one_mul]
    exact neg_neg_of_pos (mul_pos hΓ.pos hΓ.pos)
  have he₂ : |(-σ)| = 1 := by rw [abs_neg, hΓ.abs_sign]
  obtain ⟨n₀, b₀, hb₀, hset₀, hcore₀, -⟩ := Skein.exists_bands_of_smoothing hbp hball.1
    hΓ.injective_crossingBall.injOn (fun p _ => (hΓ.bijective_mfderiv_chart p).1)
    (fun p _ => hint p) hΓ.pos.ne' (mul_ne_zero hσ0 hΓ.pos.ne') abs_one he₂ hover hunder hinter
    hside (T := zeroSmoothing) (C := zeroArcs) (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨n₁, b₁, hb₁, hset₁, hcore₁, -⟩ := Skein.exists_bands_of_smoothing hbp hball.1
    hΓ.injective_crossingBall.injOn (fun p _ => (hΓ.bijective_mfderiv_chart p).1)
    (fun p _ => hint p) hΓ.pos.ne' (mul_ne_zero hσ0 hΓ.pos.ne') abs_one he₂ hover hunder hinter
    hside (T := inftySmoothing) (C := inftyArcs) (Or.inr ⟨rfl, rfl⟩)
  let Lp : Skein.FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ) := ⟨_, n, _, hbp, rfl⟩
  let Lm : Skein.FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ) := ⟨_, n, _, hbm, rfl⟩
  let L₀ : Skein.FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ) := ⟨_, n₀, b₀, hb₀, rfl⟩
  let Li : Skein.FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ) := ⟨_, n₁, b₁, hb₁, rfl⟩
  let κ : Fin n → C(ℝ, F × ℝ) := fun j =>
    ⟨fun s => flatBands W σ γ Γ g 1 ρ j (s, 0), (hbp.1 j).continuous.comp (by fun_prop)⟩
  let φ : C(EuclideanSpace ℝ (Fin 3), F × ℝ) := ⟨crossingBall Γ, hball.1.continuous⟩
  have hκ : ∀ x, x ∈ ⋃ j, range (κ j) ↔ ∃ i s, flatBands W σ γ Γ g 1 ρ i (s, 0) = x := fun x => by
    rw [mem_iUnion]
    exact ⟨fun ⟨i, s, hs⟩ => ⟨i, s, hs⟩, fun ⟨i, s, hs⟩ => ⟨i, s, hs⟩⟩
  have hst : Skein.Homotopy.IsCrossingCores κ φ i₁ i₂ t₁ a t₂ (σ * a) := by
    refine ⟨fun j s => hbp.2.1 j s 0, fun j j' s s' hss' => ?_,
      hΓ.injective_crossingBall.injOn, hΓ.pos.ne', mul_ne_zero hσ0 hΓ.pos.ne', fun x hx => ?_,
      fun y hy => ?_, fun j s p hp hps => ?_⟩
    · obtain ⟨hj, -, hk⟩ := hbp.2.2.2.1 j j' s 0 s' 0 (by simp) (by simp) hss'
      exact ⟨hj, hk⟩
    · have := hover x hx 0 (by norm_num)
      rwa [mul_zero] at this
    · have := hunder y hy 0 (by norm_num)
      rwa [mul_zero] at this
    · rcases Skein.Fibred.exists_strand_of_core_eq hbp hΓ.injective_crossingBall.injOn abs_one
        he₂ hover hunder hinter hp hps with ⟨t, ht, rfl, hj, hk⟩ | ⟨t, ht, rfl, hj, hk⟩
      · exact Or.inl ⟨hj, t, ht, rfl, hk⟩
      · exact Or.inr ⟨hj, t, ht, rfl, hk⟩
  refine ⟨Lp, Lm, L₀, Li, κ, φ, fun j => hbp.coreLoop j, n₀, fun j => hb₀.coreLoop j, n₁,
    fun j => hb₁.coreLoop j, ?_, ?_, ?_, ?_, hst, fun j s => ?_, rfl,
    fun j s => hbp.coreLoop_exp j s, Skein.FramedLink.hasCores_coreLoop hbp rfl,
    Skein.FramedLink.hasCores_coreLoop hb₀ rfl, Skein.FramedLink.hasCores_coreLoop hb₁ rfl, ?_, ?_⟩
  · exact hΓ.isotopicB_flatBands h hg hg abs_one
      (hΓ.sameOrder_cross h hg (by linarith)) hρ₁ hρ4 hr hL rfl
  · refine hΓ.isotopicB_flatBands h hg hg' (by simp) ?_ hρ₂ hρ4 hr' hL' rfl
    have hne12 : ¬ SameParam i₁ t₁ i₂ t₂ := by
      simpa using hΓ.windows 0 0 (by simpa using hΓ.pos.le) (by simpa using hΓ.pos.le)
    have h12 : γ i₁ t₁ = γ i₂ t₂ := by
      have e1 := hΓ.axis_fst 0 (by norm_num)
      have e2 := hΓ.axis_snd 0 (by norm_num)
      rw [mul_zero, add_zero] at e1 e2
      exact e1.trans e2.symm
    have hper : ∀ {i j : Fin n} {t t' : ℝ}, SameParam i t j t' → g' j t' = g' i t := by
      rintro i j t t' ⟨rfl, k, rfl⟩
      simpa using (hg'.periodic i).int_mul k t
    intro i t j t' heq hne hlt'
    rcases hΓ.crossHeights_meeting h g (-1) heq hne with ⟨h1, h2, hn₁, hn₂⟩ | ⟨hi, hj, h1, h2⟩ |
      ⟨hi, hj, h1, h2⟩
    · rw [h1, h2]
      rcases lt_or_gt_of_ne (hg.ne i t j t' heq hne) with hc | hc
      · exact hc
      · exfalso
        have hn₁' : ¬ SameParam i₁ t₁ j t' := fun hs =>
          (h.eq_or_eq i₁ t₁ i₂ t₂ i t h12 ((h.apply_eq_of_sameParam hs).symm.trans heq.symm)
            hne12).elim hn₁ hn₂
        have hn₂' : ¬ SameParam i₂ t₂ j t' := fun hs =>
          (h.eq_or_eq i₁ t₁ i₂ t₂ i t h12
            ((h12.trans (h.apply_eq_of_sameParam hs).symm).trans heq.symm) hne12).elim hn₁ hn₂
        exact absurd hlt'
          (hsame j t' i t heq.symm (fun hs => hne hs.symm) hn₁' hn₂' hc).not_gt
    · rw [h1, h2]
      norm_num
    · rw [hper hi, hper hj] at hlt'
      exact absurd hlt' hlt.not_gt
  · exact Skein.Fibred.isSkeinTriple_of_smoothings hball hbp
      ⟨i₁, t₁, a, 1, hΓ.pos.ne', abs_one, hover⟩
      ⟨i₂, t₂, σ * a, -σ, mul_ne_zero hσ0 hΓ.pos.ne', he₂, hunder⟩ hinter rfl hset₀ hset₁
  · have hQ : (crossingBall Γ ∘ quarterTurn) '' standardBall = crossingBall Γ '' standardBall := by
      rw [image_comp, Skein.image_quarterTurn_standardBall]
    have hQT : ∀ T : Set (EuclideanSpace ℝ (Fin 3)),
        (crossingBall Γ ∘ quarterTurn) '' (T ∩ standardBall) =
          crossingBall Γ '' (quarterTurn '' T ∩ standardBall) := by
      intro T
      rw [image_comp, image_inter quarterTurn.injective, Skein.image_quarterTurn_standardBall]
    have hout : Skein.bandSet (flatBands W σ γ Γ g (-1) ρ) \ crossingBall Γ '' standardBall =
        Skein.bandSet (flatBands W σ γ Γ g 1 ρ) \ crossingBall Γ '' standardBall :=
      hΓ.bandSet_flatBands_sdiff h g (by simp) (by simp) ρ
    refine Skein.Fibred.isSkeinTriple_of_smoothings hball.comp_quarterTurn hbm
      ⟨i₂, t₂, σ * a, σ, mul_ne_zero hσ0 hΓ.pos.ne', hΓ.abs_sign, fun x hx s _ => ?_⟩
      ⟨i₁, t₁, -a, 1, neg_ne_zero.2 hΓ.pos.ne', abs_one, fun y hy s _ => ?_⟩ ?_ rfl ?_ ?_
    · rw [hΓ.flatBands_snd h g (-1) ρ (abs_le.2 hx)]
      show crossingBall Γ _ = crossingBall Γ _
      congr 1
      rw [Skein.quarterTurn_apply]
      ext l
      fin_cases l <;> simp [overStrip]
      linear_combination (s / 4) * hσσ
    · rw [show -a * y = a * -y by ring, one_mul,
        hΓ.flatBands_fst h g (-1) ρ (by rw [abs_neg]; exact abs_le.2 hy)]
      show crossingBall Γ _ = crossingBall Γ _
      congr 1
      rw [Skein.quarterTurn_apply]
      ext l
      fin_cases l <;> simp [underStrip, Skein.hill_neg]
    · rw [hQ, hQT, hΓ.bandSet_flatBands_inter h g (-1) ρ, signedTangle_neg_one]
    · show Skein.bandSet b₁ = _
      rw [hQ, hQT, ← Skein.inftySmoothing_eq_image_quarterTurn, hout, hset₁]
    · show Skein.bandSet b₀ = _
      rw [hQ, hQT, ← Skein.zeroSmoothing_eq_image_quarterTurn, hout, hset₀]
  · show (flatBands W σ γ Γ g 1 ρ j (s, 0)).1 = γ j s
    rw [hΓ.flatBands_core h]
  · ext x
    rw [hb₀.mem_iUnion_range_coreLoop, hcore₀ x, ← Skein.KauffmanSphere.zeroArcs_eq_smoothingArcs,
      mem_union, mem_sdiff, hκ]
    rfl
  · ext x
    rw [hb₁.mem_iUnion_range_coreLoop, hcore₁ x,
      ← Skein.KauffmanSphere.inftyArcs_eq_smoothingArcs, mem_union, mem_sdiff, hκ]
    rfl

omit [T2Space F] in
/-- **The difference of the two sides of a crossing change** in the skein module is
`A - A⁻¹` times the difference of the two smoothings. -/
theorem mk_sub_mk_of_switch {R : Type*} [CommRing R] (A : Rˣ)
    {L L' Lp Lm L₀ Li : Skein.FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)} (hp : L.IsotopicB Lp)
    (hm : L'.IsotopicB Lm) (h₁ : Skein.IsSkeinTriple (o.prod Manifold3.realLine) Lp L₀ Li)
    (h₂ : Skein.IsSkeinTriple (o.prod Manifold3.realLine) Lm Li L₀) :
    Skein.SkeinModule.mk (o.prod Manifold3.realLine) R A L -
        Skein.SkeinModule.mk (o.prod Manifold3.realLine) R A L' =
      ((A : R) - ((A⁻¹ : Rˣ) : R)) • (Skein.SkeinModule.mk (o.prod Manifold3.realLine) R A L₀ -
        Skein.SkeinModule.mk (o.prod Manifold3.realLine) R A Li) := by
  rw [Skein.SkeinModule.mk_eq_of_isotopic _ R A hp, Skein.SkeinModule.mk_eq_of_isotopic _ R A hm,
    Skein.SkeinModule.mk_skeinTriple _ R A h₁, Skein.SkeinModule.mk_skeinTriple _ R A h₂,
    sub_smul, smul_sub, smul_sub]
  abel

end IsCrossingChart

end Goldman
