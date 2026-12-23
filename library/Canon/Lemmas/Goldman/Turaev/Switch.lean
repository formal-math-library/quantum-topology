/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Goldman.Diagram.SwitchValue
import Canon.Lemmas.Goldman.Loops.Transfer
import Canon.Lemmas.Goldman.Turaev.LoopHom
import Canon.Lemmas.Goldman.Turaev.SmoothingClass
import Canon.Lemmas.Homfly.FramedSkein.SmoothingBands

/-!
# Changing a crossing of two oriented curves of a surface

Let two framed oriented links over a diagram of two curves differ in the order at one double
point, the first curve being above in the first link.  Their difference in the framed HOMFLYPT
skein is `σ z` times a knot, `σ` the sign of the double point, and the knot projects to the
product of the two loops there.

## Main results

* `Goldman.exists_triple_value`: the smoothing at a crossing over a double point.
* `Goldman.IsCrossingChart.exists_oriented_switch`: the difference of the two links.
-/

open Set Function Module
open scoped Manifold ContDiff

noncomputable section

namespace Goldman

open Skein Homfly Path.Homotopic.Quotient
open Skein.Homotopy (IsCrossingCores overCore underCore)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace H F] [IsManifold J ∞ F]
  {γ : Fin 2 → ℝ → F}

/-- The free class of the image of a based loop. -/
theorem freeClassOf_map {S T : Type*} [TopologicalSpace S] [TopologicalSpace T] (f : C(S, T))
    {p : S} (q : Path.Homotopic.Quotient p p) :
    freeClassOf (q.map f) = FreeLoopClass.map f (freeClassOf q) := by
  induction q using Path.Homotopic.Quotient.ind with | mk L =>
  rw [← Path.Homotopic.Quotient.mk_map]
  exact (mk_eq_freeClassOf (L.map f.continuous) (f.comp (circleMapOfLoop L)) fun t => by
    simp [circleMapOfLoop_exp]).symm

omit [FiniteDimensional ℝ E] [T2Space F] [IsManifold J ∞ F] in
/-- The loop of a crossing over the common point, pushed down. -/
theorem freeClassOf_map_loops (h : IsDiagram J γ) {κ : Fin 2 → C(ℝ, F × ℝ)}
    {φ : C(EuclideanSpace ℝ (Fin 3), F × ℝ)} {i j : Fin 2} {t c t' c' : ℝ}
    (hst : IsCrossingCores κ φ i j t c t' c') (hκ : ∀ k s, (κ k s).1 = γ k s)
    (hφ : ∀ z z' : EuclideanSpace ℝ (Fin 3), z 0 = z' 0 → z 1 = z' 1 → (φ z).1 = (φ z').1)
    (heq : γ i t = γ j t') :
    FreeLoopClass.map ContinuousMap.fst (freeClassOf (hst.overLoop.trans hst.underLoop)) =
      freeClassOf ((h.curveLoop i t rfl).trans (h.curveLoop j t' heq.symm)) := by
  set π : C(F × ℝ, F) := ContinuousMap.fst with hπ
  have hP : π (κ i t) = γ i t := hκ i t
  have htr : ∀ (k : Fin 2) (s : ℝ) (P : F × ℝ) (hP : κ k s = P) (hP' : κ k (s + 1) = P)
      (hQ : γ k s = π P),
      (track (κ k) s (s + 1) hP hP').map π = h.curveLoop k s hQ := by
    intro k s P hP hP' hQ
    subst hP
    rw [← mk_push (κ k) rfl hP' (PathConnectedSpace.somePath s (s + 1)), ← mk_map]
    exact (track_eq_mk (h.curve k) hQ _ (PathConnectedSpace.somePath s (s + 1)) _
      fun u => hκ k _).symm
  have hτ : ∀ {a b : EuclideanSpace ℝ (Fin 3)} {P Q : F × ℝ} (ha : φ a = P) (hb : φ b = Q)
      (_ : a 0 = b 0) (_ : a 1 = b 1) (hPQ : π P = π Q),
      (track φ a b ha hb).map π = (Path.Homotopic.Quotient.refl (π P)).cast rfl hPQ.symm := by
    intro a b P Q ha hb h0 h1 hPQ
    subst ha hb
    rw [← mk_push φ rfl rfl (Path.segment a b), ← mk_map]
    change Path.Homotopic.Quotient.mk _ =
      Path.Homotopic.Quotient.mk ((Path.refl (π (φ a))).cast rfl hPQ.symm)
    congr 1
    ext s
    refine hφ _ a ?_ ?_ <;> simp [Path.segment_apply, AffineMap.lineMap_apply_module, ← h0, ← h1]
      <;> ring
  have hA : hst.overLoop.map π = h.curveLoop i t hP.symm :=
    htr i t _ rfl (hst.periodic i t) hP.symm
  have hO : π (φ (overCore 0)) = π (κ i t) := by
    rw [← hst.over 0 (by norm_num), mul_zero, add_zero]
  have hU : π (φ (underCore 0)) = γ i t :=
    ((hφ _ (overCore 0) (by simp [overCore, underCore]) (by simp [overCore, underCore])).trans
      hO).trans hP
  have hB : hst.underLoop.map π = (h.curveLoop j t' heq.symm).cast hP hP := by
    have hQ : γ j t' = π (φ (underCore 0)) := (hU.trans heq).symm
    simp only [IsCrossingCores.underLoop, map_trans_eq]
    rw [htr j t' (φ (underCore 0)) _ _ hQ,
      hτ _ _ (by simp [overCore, underCore]) (by simp [overCore, underCore]) (hP.trans hU.symm),
      hτ _ _ (by simp [overCore, underCore]) (by simp [overCore, underCore]) (hU.trans hP.symm)]
    clear hA hO
    generalize π (φ (underCore 0)) = U at hU hQ
    generalize π (κ i t) = V at hP
    subst hP
    subst hU
    simp
  rw [← freeClassOf_map, map_trans_eq, hA, hB]
  clear hA hB hO
  generalize π (κ i t) = V at hP
  subst hP
  simp

variable {o : Manifold.Orientation J F} {R : Type*} [CommRing R] (a' z δ : R)

/-- **The smoothing at a crossing over a double point.**  If the two band families differ by the
change of a positive crossing of the two curves over the point `γ i t = γ j t'`, their difference
is `z` times a knot over the product of the loops there. -/
theorem exists_triple_value (h : IsDiagram J γ) {bp bm : Fin 2 → ℝ × ℝ → F × ℝ}
    (hp : IsBandFamily (J.prod 𝓘(ℝ, ℝ)) bp) (hm : IsBandFamily (J.prod 𝓘(ℝ, ℝ)) bm)
    {φ : EuclideanSpace ℝ (Fin 3) → F × ℝ} (hball : IsOrientedBall (thickenedOrientation o) φ)
    {i j : Fin 2} (hij : i ≠ j) {t c t' c' : ℝ} (hc : 0 < c) (hc' : 0 < c')
    (hi : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      bp i (t + c * x, 1 * s) = φ (overStrip (x, s)) ∧
        bm i (t + c * x, 1 * s) = φ (oppositeUnderStrip (x, s)))
    (hj : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      bp j (t' + c' * x, -1 * s) = φ (underStrip (x, s)) ∧
        bm j (t' + c' * x, -1 * s) = φ (oppositeOverStrip (x, s)))
    (hinter : bandSet bp ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall))
    (hout : ∀ k s u, |u| ≤ 1 → bp k (s, u) ∉ φ '' standardBall → bm k (s, u) = bp k (s, u))
    (hκ : ∀ k s, (bp k (s, 0)).1 = γ k s)
    (hφ : ∀ z z' : EuclideanSpace ℝ (Fin 3), z 0 = z' 0 → z 1 = z' 1 → (φ z).1 = (φ z').1)
    (heq : γ i t = γ j t') :
    ∃ (m : ℕ) (bz : Fin m → ℝ × ℝ → F × ℝ) (hz : IsBandFamily (J.prod 𝓘(ℝ, ℝ)) bz),
      FramedSkein.mk (thickenedOrientation o) a' z δ bp hp -
          FramedSkein.mk (thickenedOrientation o) a' z δ bm hm =
        z • FramedSkein.mk (thickenedOrientation o) a' z δ bz hz ∧
      ∀ N, projectedClasses N hz =
        loopValue N (freeClassOf ((h.curveLoop i t rfl).trans (h.curveLoop j t' heq.symm))) := by
  obtain ⟨m, bz, hz, hset, hcore, hr, hr'⟩ := exists_bands_of_oriented_smoothing hp hball hc hc'
    (fun x hx s hs => (hi x hx s hs).1) (fun y hy s hs => (hj y hy s hs).1) hinter
  have htr : IsFramedSkeinTriple (thickenedOrientation o) bp bm bz := by
    refine ⟨φ, hball, hp, hm, hz, ⟨i, t, c, 1, hc, abs_one, hi⟩,
      ⟨j, t', c', -1, hc', by simp, hj⟩, hinter, hout, ?_, ?_, hr, hr'⟩
    · rw [hset, union_inter_distrib_right, sdiff_inter_self, empty_union]
      exact inter_eq_left.2 (image_mono inter_subset_right)
    · rw [hset, union_sdiff_distrib, sdiff_sdiff, union_self,
        sdiff_eq_empty.2 (image_mono inter_subset_right), union_empty]
  refine ⟨m, bz, hz, FramedSkein.mk_triple hp hm hz htr, fun N => ?_⟩
  set κ : Fin 2 → C(ℝ, F × ℝ) := fun k =>
    ⟨fun s => bp k (s, 0), (hp.1 k).continuous.comp (by fun_prop)⟩
  set φ' : C(EuclideanSpace ℝ (Fin 3), F × ℝ) := ⟨φ, hball.1.continuous⟩
  have hst : IsCrossingCores κ φ' i j t c t' c' := by
    refine ⟨fun k s => hp.2.1 k s 0, fun k k' s s' hss' => ?_, hball.2.2, hc.ne', hc'.ne',
      fun x hx => ?_, fun y hy => ?_, fun k s p hps hpe => ?_⟩
    · obtain ⟨hk, -, hq⟩ := hp.2.2.2.1 k k' s 0 s' 0 (by simp) (by simp) hss'
      exact ⟨hk, hq⟩
    · have := (hi x hx 0 (by norm_num)).1
      rwa [mul_zero] at this
    · have := (hj y hy 0 (by norm_num)).1
      rwa [mul_zero] at this
    · rcases Skein.Fibred.exists_strand_of_core_eq hp hball.2.2 abs_one (by simp)
        (fun x hx s hs => (hi x hx s hs).1) (fun y hy s hs => (hj y hy s hs).1) hinter hps hpe with
        ⟨u, hu, rfl, hk, hq⟩ | ⟨u, hu, rfl, hk, hq⟩
      · exact Or.inl ⟨hk, u, hu, rfl, hq⟩
      · exact Or.inr ⟨hk, u, hu, rfl, hq⟩
  obtain ⟨k, hk, hcls⟩ := exists_coreLoop_smoothing_eq hz hst hij hc hc' (b := bp)
    (fun _ _ => rfl) hcore hr
  rw [projectedClasses, Finset.prod_eq_single k (fun i _ hi => absurd (hk i) hi)
    fun h => absurd (Finset.mem_univ k) h, ← FreeLoopClass.map_mk, hcls,
    freeClassOf_map_loops h hst hκ hφ heq]

variable {i₁ i₂ : Fin 2} {t₁ t₂ σ a : ℝ} {Γ : EuclideanSpace ℝ (Fin 2) → F}

omit [T2Space F] in
/-- Links over a diagram with one order are isotopic, as oriented links, to the flat bands. -/
theorem IsCrossingChart.mk_liftBands_eq {n : ℕ} {γ : Fin n → ℝ → F} {i₁ i₂ : Fin n}
    (hΓ : IsCrossingChart o γ i₁ t₁ i₂ t₂ σ a Γ)
    (h : IsDiagram J γ) {g g' : Fin n → ℝ → ℝ} (hg : IsHeights γ g) (hg' : IsHeights γ g') {ε : ℝ}
    (hε : |ε| = 1) (hord : SameOrder γ g' (crossHeights (crossWindows i₁ t₁ i₂ t₂ σ a) g ε))
    {r r' : ℝ} (hr : IsGap γ (crossHeights (crossWindows i₁ t₁ i₂ t₂ σ a) g ε) r) (hr4 : r ≤ 1 / 4)
    (hr' : IsGap γ g' r') :
    FramedSkein.mk (thickenedOrientation o) a' z δ _
        (isBandFamily_liftBands h hg'.contDiff hg'.periodic hr') =
      FramedSkein.mk (thickenedOrientation o) a' z δ
        (flatBands (crossWindows i₁ t₁ i₂ t₂ σ a) σ γ Γ g ε r)
        (hΓ.isBandFamily_crossBands h hg hε hr hr4 (right_mem_Icc.2 zero_le_one)) := by
  have hG := hΓ.isHeights_cross h hg (ε := ε) (fun h0 => by simp [h0] at hε)
  obtain ⟨B, h1, h2, h3, h4⟩ := exists_liftFamily h hg' hG hr' hr hord
  have step₁ : OrientedLinkClass.mk _ (isBandFamily_liftBands h hg'.contDiff hg'.periodic hr') =
      OrientedLinkClass.mk _ (isBandFamily_liftBands h hG.contDiff hG.periodic hr) :=
    Quotient.sound (Relation.EqvGen.rel _ _ ⟨B, Equiv.refl _, fun _ => 1, h1, h2,
      fun _ => abs_one, h3, fun i s t => by simp [h4]⟩)
  have step₂ : OrientedLinkClass.mk _ (isBandFamily_liftBands h hG.contDiff hG.periodic hr) =
      OrientedLinkClass.mk (flatBands (crossWindows i₁ t₁ i₂ t₂ σ a) σ γ Γ g ε r)
        (hΓ.isBandFamily_crossBands h hg hε hr hr4 (right_mem_Icc.2 zero_le_one)) :=
    Quotient.sound (Relation.EqvGen.rel _ _
      ⟨fun u => crossBands (crossWindows i₁ t₁ i₂ t₂ σ a) σ γ Γ
          (crossHeights (crossWindows i₁ t₁ i₂ t₂ σ a) g ε) r u,
        Equiv.refl _, fun _ => 1, fun i => hΓ.contMDiff_crossBands h hG.contDiff r i,
        fun u hu => hΓ.isBandFamily_crossBands h hg hε hr hr4 hu, fun _ => abs_one,
        hΓ.crossBands_zero h _ r, fun i s t => by simp [flatBands]⟩)
  exact FramedSkein.mk_congr _ a' z δ (step₁.trans step₂)

omit [FiniteDimensional ℝ E] [T2Space F] in
/-- Outside the ball of the chart the flat bands do not depend on the sign of the hills. -/
theorem IsCrossingChart.flatBands_eq_of_notMem {n : ℕ} {γ : Fin n → ℝ → F} {i₁ i₂ : Fin n}
    (hΓ : IsCrossingChart o γ i₁ t₁ i₂ t₂ σ a Γ)
    (h : IsDiagram J γ) (g : Fin n → ℝ → ℝ) {ε : ℝ} (hε : |ε| ≤ 1) (ε' r : ℝ) {i : Fin n}
    {t s : ℝ} (hs : |s| ≤ 1)
    (hout : flatBands (crossWindows i₁ t₁ i₂ t₂ σ a) σ γ Γ g ε r i (t, s) ∉
      crossingBall Γ '' standardBall) :
    flatBands (crossWindows i₁ t₁ i₂ t₂ σ a) σ γ Γ g ε' r i (t, s) =
      flatBands (crossWindows i₁ t₁ i₂ t₂ σ a) σ γ Γ g ε r i (t, s) := by
  set W := crossWindows i₁ t₁ i₂ t₂ σ a with hW
  by_cases hl : W.lift (fun k x => windowSign k * hill x) i t = 0
  · simp [flatBands, crossBands, crossHeights, hl]
  · obtain ⟨k, x, -, hk, hk0⟩ := hΓ.isSeparated.exists_mem_of_lift_ne_zero hill_windows hl
    have hx : |x| ≤ 1 := le_of_lt (not_le.1 fun h' => hk0 (by
      rw [Skein.hill_of_one_le h', mul_zero]))
    refine absurd ⟨_, ?_, (hΓ.flatBands_of_mem h g ε r (by linarith) hk s).symm⟩ hout
    have hs4 : |s / 4| ≤ 3 := by
      rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 4)]
      linarith
    have hh : |ε * (windowSign k * hill x)| ≤ 3 := by
      have h1 : |windowSign k| = 1 := by fin_cases k <;> simp [windowSign]
      have h2 : |hill x| ≤ 1 := abs_le.2 ⟨by linarith [Skein.hill_nonneg x], Skein.hill_le_one x⟩
      rw [abs_mul, abs_mul, h1, one_mul]
      linarith [mul_le_one₀ hε (abs_nonneg _) h2]
    intro l
    fin_cases l <;> fin_cases k <;> simp [framePoint] at hh ⊢
    all_goals first
      | linarith
      | (rw [hΓ.abs_sign, one_mul]; exact hs4)

/-- **Changing a crossing of two curves.**  If the heights `g` and `g'` differ in the order at one
double point only, the first curve being above for `g`, the difference of the two links is `σ z`
times a knot over the product of the two loops. -/
theorem IsCrossingChart.exists_oriented_switch (hΓ : IsCrossingChart o γ i₁ t₁ i₂ t₂ σ a Γ)
    (h : IsDiagram J γ) (hi : i₁ ≠ i₂) (heq : γ i₁ t₁ = γ i₂ t₂)
    {g g' : Fin 2 → ℝ → ℝ} (hg : IsHeights γ g) (hg' : IsHeights γ g')
    (hgt : g i₂ t₂ < g i₁ t₁) (hlt : g' i₁ t₁ < g' i₂ t₂)
    (hsame : ∀ i t j t', γ i t = γ j t' → ¬ SameParam i t j t' → ¬ SameParam i₁ t₁ i t →
      ¬ SameParam i₂ t₂ i t → g i t < g j t' → g' i t < g' j t')
    {r r' : ℝ} (hr : IsGap γ g r) (hr' : IsGap γ g' r') :
    ∃ (m : ℕ) (bz : Fin m → ℝ × ℝ → F × ℝ) (hz : IsBandFamily (J.prod 𝓘(ℝ, ℝ)) bz),
      FramedSkein.mk (thickenedOrientation o) a' z δ _
            (isBandFamily_liftBands h hg.contDiff hg.periodic hr) -
          FramedSkein.mk (thickenedOrientation o) a' z δ _
            (isBandFamily_liftBands h hg'.contDiff hg'.periodic hr') =
        (if 0 < σ then (1 : ℤ) else -1) •
          (z • FramedSkein.mk (thickenedOrientation o) a' z δ bz hz) ∧
      ∀ N, projectedClasses N hz =
        loopValue N (freeClassOf ((h.curveLoop i₁ t₁ rfl).trans (h.curveLoop i₂ t₂ heq.symm))) := by
  set W := crossWindows i₁ t₁ i₂ t₂ σ a with hW
  obtain ⟨r₁, hr₁⟩ := (hΓ.isHeights_cross h hg one_ne_zero).exists_isGap h
  obtain ⟨r₂, hr₂⟩ := (hΓ.isHeights_cross h hg (neg_ne_zero.2 one_ne_zero)).exists_isGap h
  set ρ := min (min r₁ r₂) (1 / 4) with hρ
  have hρpos : 0 < ρ := lt_min (lt_min hr₁.1 hr₂.1) (by norm_num)
  have hρ₁ : IsGap γ (crossHeights W g 1) ρ :=
    hr₁.mono hρpos ((min_le_left _ _).trans (min_le_left _ _))
  have hρ₂ : IsGap γ (crossHeights W g (-1)) ρ :=
    hr₂.mono hρpos ((min_le_left _ _).trans (min_le_right _ _))
  have hρ4 : ρ ≤ 1 / 4 := min_le_right _ _
  have he : |(-1 : ℝ)| = 1 := by simp
  have hord₂ : SameOrder γ g' (crossHeights W g (-1)) := by
    have hne12 : ¬ SameParam i₁ t₁ i₂ t₂ := fun hs => hi hs.1
    have hper : ∀ {i j : Fin 2} {t t' : ℝ}, SameParam i t j t' → g' j t' = g' i t := by
      rintro i j t t' ⟨rfl, k, rfl⟩
      simpa using (hg'.periodic i).int_mul k t
    intro i t j t' heq' hne hlt'
    rcases hΓ.crossHeights_meeting h g (-1) heq' hne with ⟨h1, h2, hn₁, hn₂⟩ | ⟨hi', hj', h1, h2⟩ |
      ⟨hi', hj', h1, h2⟩
    · rw [h1, h2]
      rcases lt_or_gt_of_ne (hg.ne i t j t' heq' hne) with hc | hc
      · exact hc
      · exfalso
        have hn₁' : ¬ SameParam i₁ t₁ j t' := fun hs =>
          (h.eq_or_eq i₁ t₁ i₂ t₂ i t heq ((h.apply_eq_of_sameParam hs).symm.trans heq'.symm)
            hne12).elim hn₁ hn₂
        have hn₂' : ¬ SameParam i₂ t₂ j t' := fun hs =>
          (h.eq_or_eq i₁ t₁ i₂ t₂ i t heq
            ((heq.trans (h.apply_eq_of_sameParam hs).symm).trans heq'.symm) hne12).elim hn₁ hn₂
        exact absurd hlt'
          (hsame j t' i t heq'.symm (fun hs => hne hs.symm) hn₁' hn₂' hc).not_gt
    · rw [h1, h2]
      norm_num
    · rw [hper hi', hper hj'] at hlt'
      exact absurd hlt' hlt.not_gt
  rw [hΓ.mk_liftBands_eq a' z δ h hg hg abs_one (hΓ.sameOrder_cross h hg (by linarith)) hρ₁ hρ4 hr,
    hΓ.mk_liftBands_eq a' z δ h hg hg' he hord₂ hρ₂ hρ4 hr']
  set bp := flatBands W σ γ Γ g 1 ρ with hbp
  set bm := flatBands W σ γ Γ g (-1) ρ with hbm
  have hp : IsBandFamily (J.prod 𝓘(ℝ, ℝ)) bp :=
    hΓ.isBandFamily_crossBands h hg abs_one hρ₁ hρ4 (right_mem_Icc.2 zero_le_one)
  have hm : IsBandFamily (J.prod 𝓘(ℝ, ℝ)) bm :=
    hΓ.isBandFamily_crossBands h hg he hρ₂ hρ4 (right_mem_Icc.2 zero_le_one)
  have hball : IsOrientedBall (thickenedOrientation o) (crossingBall Γ) := hΓ.isOrientedBall_chart
  have hcore : ∀ ε k s, (flatBands W σ γ Γ g ε ρ k (s, 0)).1 = γ k s := fun ε k s => by
    rw [hΓ.flatBands_core h]
  rcases (abs_eq zero_le_one).1 hΓ.abs_sign with hσ | hσ
  · simp only [show (0 : ℝ) < σ from hσ ▸ one_pos, if_true, one_zsmul]
    refine exists_triple_value a' z δ h hp hm hball hi hΓ.pos hΓ.pos (t := t₁) (t' := t₂)
      (fun x hx s _ => ⟨?_, ?_⟩) (fun y hy s _ => ⟨?_, ?_⟩) ?_
      (fun k s u hu hout => hΓ.flatBands_eq_of_notMem h g (by simp) (-1) ρ hu hout)
      (hcore 1) (fun z z' h0 h1 => by simp [crossingBall, h0, h1]) heq
    · rw [hbp, hΓ.flatBands_fst h g 1 ρ (abs_le.2 hx), one_mul, one_mul]; rfl
    · rw [hbm, hΓ.flatBands_fst h g (-1) ρ (abs_le.2 hx), one_mul, neg_one_mul]; rfl
    · have := hΓ.flatBands_snd h g 1 ρ (abs_le.2 hy) (-1 * s)
      simp only [hσ, one_mul] at this
      rw [hbp, hW, hσ, this]
      show crossingBall Γ _ = crossingBall Γ _
      congr 1
      simp [underStrip, neg_div]
    · have := hΓ.flatBands_snd h g (-1) ρ (abs_le.2 hy) (-1 * s)
      simp only [hσ, one_mul] at this
      rw [hbm, hW, hσ, this]
      show crossingBall Γ _ = crossingBall Γ _
      congr 1
      simp [oppositeOverStrip, neg_div]
    · rw [hbp, hΓ.bandSet_flatBands_inter h g 1 ρ, signedTangle_one]
  · have hball₃ : IsOrientedBall (thickenedOrientation o)
        (((crossingBall Γ ∘ quarterTurn) ∘ quarterTurn) ∘ quarterTurn) :=
      hball.comp_quarterTurn.comp_quarterTurn.comp_quarterTurn
    set φ := ((crossingBall Γ ∘ quarterTurn) ∘ quarterTurn) ∘ quarterTurn with hφ
    have hφapp : ∀ p, φ p = crossingBall Γ !₂[p 1, -p 0, p 2] := fun p => by
      simp only [hφ, comp_apply, Skein.quarterTurn_apply]
      congr 1
      ext l
      fin_cases l <;> simp
    have himg : φ '' standardBall = crossingBall Γ '' standardBall := by
      simp only [hφ, image_comp_quarterTurn_standardBall]
    refine (exists_triple_value a' z δ h hm hp hball₃ hi.symm hΓ.pos
      hΓ.pos (t := t₂) (t' := t₁) (fun x hx s _ => ⟨?_, ?_⟩) (fun y hy s _ => ⟨?_, ?_⟩) ?_
      (fun k s u hu hout => hΓ.flatBands_eq_of_notMem h g (by simp) 1 ρ hu (himg ▸ hout))
      (hcore (-1)) (fun z z' h0 h1 => by simp [hφapp, crossingBall, h0, h1]) heq.symm).elim
      fun m H => ?_
    · have := hΓ.flatBands_snd h g (-1) ρ (y := -x) (abs_le.2 ⟨by linarith [hx.2], by
        linarith [hx.1]⟩) (1 * s)
      rw [show t₂ + σ * a * -x = t₂ + a * x by rw [hσ]; ring] at this
      rw [hbm, this, hφapp]
      congr 1
      simp [overStrip, hσ, Skein.hill_neg]
    · have := hΓ.flatBands_snd h g 1 ρ (y := -x) (abs_le.2 ⟨by linarith [hx.2], by
        linarith [hx.1]⟩) (1 * s)
      rw [show t₂ + σ * a * -x = t₂ + a * x by rw [hσ]; ring] at this
      rw [hbp, this, hφapp]
      congr 1
      simp [oppositeUnderStrip, hσ, Skein.hill_neg]
    · rw [hbm, hΓ.flatBands_fst h g (-1) ρ (abs_le.2 hy), hφapp]
      congr 1
      simp [underStrip, neg_div]
    · rw [hbp, hΓ.flatBands_fst h g 1 ρ (abs_le.2 hy), hφapp]
      congr 1
      simp [oppositeOverStrip, neg_div]
    · have htwo : quarterTurn '' (quarterTurn '' crossingTangle) = crossingTangle := by
        rw [Skein.image_quarterTurn, Skein.image_quarterTurn]
        ext p
        simp [crossingTangle, Skein.hill_neg]
      rw [himg, hbm, hΓ.bandSet_flatBands_inter h g (-1) ρ]
      simp only [hφ, image_comp, image_inter quarterTurn.injective,
        Skein.image_quarterTurn_standardBall, signedTangle_neg_one, htwo]
    · obtain ⟨bz, hz, hdiff, hcls⟩ := H
      refine ⟨m, bz, hz, ?_, fun N => ?_⟩
      · rw [if_neg (by rw [hσ]; norm_num), ← hdiff, neg_smul, one_smul, neg_sub]
      · rw [hcls N, freeClassOf_trans_comm]
        have : ∀ {P Q : F} (e : P = Q) (h₁ : γ i₁ t₁ = P) (h₂ : γ i₂ t₂ = P) (h₁' : γ i₁ t₁ = Q)
            (h₂' : γ i₂ t₂ = Q),
            freeClassOf ((h.curveLoop i₁ t₁ h₁).trans (h.curveLoop i₂ t₂ h₂)) =
              freeClassOf ((h.curveLoop i₁ t₁ h₁').trans (h.curveLoop i₂ t₂ h₂')) := by
          rintro P Q rfl _ _ _ _
          rfl
        exact congrArg (loopValue N) (this heq.symm _ _ _ _)

end Goldman
