import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.RiseIndex
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.SelfClassParity
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.TorsionNonvanishing.Proofs.Classify

/-!
# The index of a periodic domain along the rises

The rises of one index of `A - j` to two levels differ in one crossing, on one radius.  So the
indices of a periodic domain there differ by twice its exponent in the direction `j` times the
difference of the levels.  For the periodic domain with exponent one in the direction `j` the
index at level zero is even and bounded, so exactly one level, a bounded one, has index zero.

## Main results

*
  `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.WindFrame.IsWinding.periodicIndex_sub_of_isRiseOf`:
  the slope.
* `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.WindFrame.exists_risenLevel_bound`: at
  level zero it is bounded.
* `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.WindFrame.exists_risenLevel`: one
  bounded level has index zero. -/

open scoped Manifold ContDiff Topology Real

open Set Function Filter HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.WindFrame

open _root_.FloerTheory.TorsionNonvanishing _root_.FloerTheory.TorsionNonvanishing.WindFrame

open FurtherProofs.DInvariant

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {d k : ℕ}
  {F : WindFrame X d k} {A : Finset (Fin k)} {n : ℤ} {h : Fin d → ℝ → ℝ} {j : Fin k}

omit [RiemannSurface X] in
/-- A periodic domain with whole jumps is a function with arcs of whole turns from any starts. -/
theorem isArcFunction_of_jumps {γ : Fin d → Circle → X} {P : X → ℤ}
    (hP : IsPeriodicDomain univ (circleSet F.lower) (circleSet γ) {F.z} P) {x y : Fin d → ℤ}
    (hx : ∀ i θ, F.lower i (Circle.exp θ) ∉ circleSet γ → HasJump P (F.lower i) θ (x i))
    (hy : ∀ i θ, γ i (Circle.exp θ) ∉ circleSet F.lower → HasJump P (γ i) θ (y i))
    (sa sb : Fin d → ℝ) {L : ℝ} (hxL : ∀ i, |(x i : ℝ) * (2 * π)| ≤ L)
    (hyL : ∀ i, |(y i : ℝ) * (2 * π)| ≤ L) :
    F.IsArcFunction γ P sa (fun i => sa i + x i * (2 * π)) sb
      (fun i => sb i + y i * (2 * π)) L where
  apply_z := hP.2.1 F.z (mem_singleton _)
  eq_of_mem_component p hp q hq :=
    hP.1 p ⟨mem_univ p, hp⟩ q (by rwa [← compl_eq_univ_sdiff])
  hasJump_lower i θ hθ := by
    rw [DomainDetermines.crossCount_add_int_mul]
    exact hx i θ hθ
  hasJump_upper i θ hθ := by
    rw [DomainDetermines.crossCount_add_int_mul]
    exact hy i θ hθ
  abs_lower_le i := by simpa using hxL i
  abs_upper_le i := by simpa using hyL i

/-- Periodic domains of a winding with the same exponents agree off the circles. -/
theorem IsWinding.eq_of_exponent_eq (hw : F.IsWinding n h) {f g : X → ℤ}
    (hf : IsPeriodicDomain univ (circleSet F.lower) (circleSet (F.family A n h)) {F.z} f)
    (hg : IsPeriodicDomain univ (circleSet F.lower) (circleSet (F.family A n h)) {F.z} g)
    (he : ∀ a ∈ A, F.exponent f a = F.exponent g a) :
    ∀ p ∉ circleSet F.lower ∪ circleSet (F.family A n h), f p = g p := by
  obtain ⟨P, -, -, -, -, hspan, -⟩ := hw.exists_periodicBasis A
  intro p hp
  rw [hspan f hf p hp, hspan g hg p hp]
  exact Finset.sum_congr rfl fun b hb => by rw [he b hb]

/-- The index of a periodic domain at the generator of an index, by its crossings. -/
theorem IsWinding.periodicIndex_generatorEquiv (hw : F.IsWinding n h) (hd : 0 < d) (P : X → ℤ)
    (c : F.GeneratorIndex A n) :
    periodicIndex (hw.isSmallTranslate.diagram hd A (hw.isPreconnected A) F.z (hw.z_notMem A)) P
        (hw.isSmallTranslate.generatorEquiv hd A (hw.isPreconnected A) F.z (hw.z_notMem A) c) =
      eulerMeasure (range ∘ F.lower) (range ∘ F.family A n h) P +
        2 * ∑ q, pointMeasureAt (range ∘ F.lower) (range ∘ F.family A n h) P
          (F.crossingPoint A n h q (c.1.2 q)) :=
  congrArg (fun r => eulerMeasure (range ∘ F.lower) (range ∘ F.family A n h) P + 2 * r)
    (IND.pointMeasure_mk _ _ _ fun q => F.crossingPoint A n h q (c.1.2 q))

omit [RiemannSurface X] in
/-- The point of a rise is on the rising piece at its angle and level. -/
theorem IsWinding.exists_height_of_isRiseOf (hw : F.IsWinding n h) {c : F.GeneratorIndex A n}
    {c' : F.GeneratorIndex (A.erase j) n} {x : ℝ} {l : ℤ} (hc : F.IsRiseOf j c c' x l) :
    ∃ t ∈ Ioo (-17 / 20 : ℝ) (-13 / 20), F.windAngle n h j t = x + l * (2 * π) ∧
      F.crossingPoint A n h (F.idx j) (c.1.2 (F.idx j)) = F.dual j (F.windAngle n h j t, t) ∧
      F.dual j (F.windAngle n h j t, t) ∈ circleSet F.lower := by
  obtain ⟨hx, hxP, hl⟩ := IsRiseOf.mem F hc
  have hxP' : x ∈ F.pieceLevel .rise j (c.1.1 (F.idx j)) := by simpa [pieceLevel] using hxP
  obtain ⟨ht, hσ⟩ := hw.isSmallTranslate.crossingHeight_spec (P := .rise) hx hxP' hl
  refine ⟨_, ht, hσ, ?_, ?_⟩
  · rw [hc.2.2.1, hσ, (F.isBand_dual j).periodic_int]
    rfl
  · rw [hσ, (F.isBand_dual j).periodic_int]
    exact mem_iUnion.2 ⟨_, (F.dual_mem_lower_iff ht).2 hxP'⟩

/-- **The slope of the index along the rises**: twice the exponent per level, downwards. -/
theorem IsWinding.periodicIndex_sub_of_isRiseOf (hw : F.IsWinding n h) (hd : 0 < d) (hj : j ∈ A)
    {P : X → ℤ}
    (hP : IsPeriodicDomain univ (circleSet F.lower) (circleSet (F.family A n h)) {F.z} P)
    {c e : F.GeneratorIndex A n} {c' : F.GeneratorIndex (A.erase j) n} {x y : ℝ} {l m : ℤ}
    (hc : F.IsRiseOf j c c' x l) (he : F.IsRiseOf j e c' y m) :
    periodicIndex (hw.isSmallTranslate.diagram hd A (hw.isPreconnected A) F.z (hw.z_notMem A)) P
        (hw.isSmallTranslate.generatorEquiv hd A (hw.isPreconnected A) F.z (hw.z_notMem A) e) -
      periodicIndex (hw.isSmallTranslate.diagram hd A (hw.isPreconnected A) F.z (hw.z_notMem A)) P
        (hw.isSmallTranslate.generatorEquiv hd A (hw.isPreconnected A) F.z (hw.z_notMem A) c) =
      -2 * (F.exponent P j : ℚ) * ((m : ℚ) - l) := by
  classical
  have := F.isOfType.compactSpace
  obtain ⟨u, v, -, hu, hv, -⟩ := exists_null_jumps F.isOfType
    (F.isAttachingFamily_lower F.z_notMem_lower) (hw.isAttachingFamily A)
    (isTransversePair_of_crosses (hw.isSmallTranslate.crosses_lower_family A)) hP
  obtain ⟨ρ, hρ⟩ := hw.exists_isWoundArc A j hj
  have hE : F.exponent P j = -v (F.idx j) :=
    hρ.exponent_eq_neg (hw.isAttachingFamily A).isCurveFamily hP (hv (F.idx j))
  set L : ℝ := ∑ i, (|(u i : ℝ) * (2 * π)| + |(v i : ℝ) * (2 * π)|)
  have hle : ∀ i, |(u i : ℝ) * (2 * π)| + |(v i : ℝ) * (2 * π)| ≤ L := fun i =>
    Finset.single_le_sum (f := fun i => |(u i : ℝ) * (2 * π)| + |(v i : ℝ) * (2 * π)|)
      (fun _ _ => by positivity) (Finset.mem_univ i)
  have hg := isArcFunction_of_jumps hP hu hv (fun _ => 0) (fun _ => 0) (L := L)
    (fun i => (le_add_of_nonneg_right (abs_nonneg _)).trans (hle i))
    (fun i => (le_add_of_nonneg_left (abs_nonneg _)).trans (hle i))
  obtain ⟨t, ht, htx, hct, hlow⟩ := hw.exists_height_of_isRiseOf hc
  obtain ⟨t', ht', htx', het, -⟩ := hw.exists_height_of_isRiseOf he
  obtain rfl : x = y := Crossing.straight.inj (hc.2.2.2.symm.trans he.2.2.2)
  have hmem : ∀ {s : ℝ}, s ∈ Ioo (-17 / 20 : ℝ) (-13 / 20) → s ∈ Ioo (-39 / 40 : ℝ) (-13 / 20) :=
    fun h => ⟨by linarith [h.1], h.2⟩
  have hpm := pointMeasureAt_sub_of_levels hw hg hj
    (fun θ => DomainDetermines.crossCount_add_int_mul θ 0 (v (F.idx j))) (m := m - l) (hmem ht)
    (hmem ht') (by rw [htx, htx']; push_cast; ring) hlow
  set f : F.GeneratorIndex A n → Fin d → ℚ := fun c q =>
    pointMeasureAt (range ∘ F.lower) (range ∘ F.family A n h) P
      (F.crossingPoint A n h q (c.1.2 q))
  have hsum : ∑ q, f e q - ∑ q, f c q = f e (F.idx j) - f c (F.idx j) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_eq_single _ (fun q _ hq => ?_) fun h => absurd (Finset.mem_univ _) h
    simp only [f, hc.2.1 q hq, he.2.1 q hq, sub_self]
  simp only [f, hct, het, hpm] at hsum
  rw [hw.periodicIndex_generatorEquiv hd P e, hw.periodicIndex_generatorEquiv hd P c, hE]
  push_cast at hsum ⊢
  linarith

variable (F)

/-- **At level zero the index of the periodic domain of the direction is bounded**, whatever the
number of turns. -/
theorem exists_risenLevel_bound (hd : 0 < d) :
    ∃ C : ℕ, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ n h, IsFlatTranslate δ h → ∀ hw : F.IsWinding n h,
      ∀ A, ∀ j ∈ A, ∀ P,
        IsPeriodicDomain univ (circleSet F.lower) (circleSet (F.family A n h)) {F.z} P →
        (∀ a ∈ A, F.exponent P a = if a = j then 1 else 0) →
        ∀ c c' x, F.IsRiseOf j c c' x 0 →
          |periodicIndex (hw.isSmallTranslate.diagram hd A (hw.isPreconnected A) F.z
              (hw.z_notMem A)) P (hw.isSmallTranslate.generatorEquiv hd A (hw.isPreconnected A)
                F.z (hw.z_notMem A) c)| ≤ C := by
  classical
  have := F.isOfType.compactSpace
  have hcore := F.isAttachingFamily_core.1
  obtain ⟨xF, yF, hxy, -, -, hyidx⟩ := F.exists_frame_jumps
  set L : ℝ := ∑ b, ∑ i, (|(xF b i : ℝ) * (2 * π)| + |(yF b i : ℝ) * (2 * π)|)
  have hle : ∀ b i, |(xF b i : ℝ) * (2 * π)| + |(yF b i : ℝ) * (2 * π)| ≤ L := fun b i =>
    (Finset.single_le_sum (f := fun i => |(xF b i : ℝ) * (2 * π)| + |(yF b i : ℝ) * (2 * π)|)
      (fun _ _ => by positivity) (Finset.mem_univ i)).trans (Finset.single_le_sum
      (f := fun b => ∑ i, (|(xF b i : ℝ) * (2 * π)| + |(yF b i : ℝ) * (2 * π)|))
      (fun _ _ => by positivity) (Finset.mem_univ b))
  obtain ⟨Ce, he⟩ := F.exists_eulerMeasure_bound L
  obtain ⟨C, hC⟩ := F.exists_pointMeasure_turns_bound L
  refine ⟨⌈|(Ce : ℝ)| + 2 * ((d : ℝ) * (|C| + 2))⌉₊, ?_⟩
  filter_upwards [he, hC] with δ he hC n h hf hw A j hj P hP hPe c c' x hc
  have hh := hw.isSmallTranslate
  obtain ⟨f, hfp, hfx, hfy⟩ := exists_periodic_of_null F.isOfType
    (F.isAttachingFamily_lower F.z_notMem_lower) (hw.isAttachingFamily A) (x := xF j) (y := yF j)
    fun u => by
      rw [hw.sum_degree_family hcore (yF j) fun i hi => by
        rw [hyidx, if_neg fun e : i = j => hi (e ▸ hj)]]
      exact hxy j u
  have heq : EqOn P f (offCurves (range ∘ F.lower) (range ∘ F.family A n h)) := fun p hp => by
    refine hw.eq_of_exponent_eq hP hfp (fun a ha => ?_) p hp
    obtain ⟨ρ, hρ⟩ := hw.exists_isWoundArc A a ha
    rw [hPe a ha, hρ.exponent_eq_neg (hw.isAttachingFamily A).isCurveFamily hfp
      (hfy (F.idx a)), hyidx]
    split_ifs <;> rfl
  set p : Fin d → X := fun q => F.crossingPoint A n h q (c.1.2 q) with hp
  have hmem : ∀ q, p q ∈ range (F.family A n h q) ∩ range (F.lower (c.1.1 q)) := fun q =>
    (hh.bijOn_crossingPoint A q _).mapsTo (c.2 q)
  choose θ hθ using fun q => show ∃ θ : ℝ, F.family A n h q (Circle.exp θ) = p q by
    obtain ⟨w, hw'⟩ := (hmem q).1
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective w
    exact ⟨θ, hw'⟩
  have hlow : ∀ q, p q ∈ circleSet F.lower := fun q => mem_iUnion.2 ⟨_, (hmem q).2⟩
  have hg := isArcFunction_of_jumps hfp hfx hfy (fun _ => 0) θ (L := L)
    (fun i => (le_add_of_nonneg_right (abs_nonneg _)).trans (hle j i))
    (fun i => (le_add_of_nonneg_left (abs_nonneg _)).trans (hle j i))
  have heul := he n h hf hw A f _ _ θ _ hg (fun q => hθ q ▸ hlow q) fun q => by
    rw [Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
    exact hθ q ▸ hlow q
  have hpm : ∀ q, |(pointMeasureAt (range ∘ F.lower) (range ∘ F.family A n h) f (p q) : ℝ)| ≤
      |C| + 2 := fun q => by
    have hb := hC n h hf hw A f _ _ θ _ hg (yF j)
      (fun i s => DomainDetermines.crossCount_add_int_mul s (θ i) _) q (p q)
      ⟨hlow q, (hmem q).1⟩
    by_cases hq : q = F.idx j
    · subst hq
      obtain ⟨t, ht, htx, hpt, -⟩ := hw.exists_height_of_isRiseOf hc
      have habs : |t| < 39 / 40 := abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have h1 := (hb.2 j hj t habs hpt).trans (le_abs_self C)
      rw [hyidx, if_pos rfl, Int.cast_neg, Int.cast_one, neg_one_mul, sub_neg_eq_add] at h1
      have h2 := abs_lt.1 (hh.abs_windAngle_sub_lt (i := j) habs)
      rw [htx, turnShift] at h2
      obtain ⟨hx0, hx1⟩ := (IsRiseOf.mem F hc).1
      have hT : |turns n t| ≤ 2 := by
        rw [abs_le]
        simp only [Int.cast_zero, zero_mul, add_zero] at h2
        constructor <;> nlinarith [F.gap_lt, Real.pi_pos]
      rw [abs_le] at h1 hT ⊢
      constructor <;> linarith
    · refine ((hb.1 fun i _ e => ?_).trans (le_abs_self C)).trans (by linarith)
      rw [← e, hyidx, if_neg fun h' : i = j => hq (h' ▸ e.symm)]
  rw [← Rat.cast_le (K := ℝ), Rat.cast_abs, Rat.cast_natCast,
    hw.periodicIndex_generatorEquiv hd P c, eulerMeasure_congr heq]
  simp only [pointMeasureAt_congr heq]
  push_cast
  refine le_trans ?_ (Nat.le_ceil _)
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [← Rat.cast_abs]
    exact (Rat.cast_le.2 heul).trans (le_abs_self _)
  · rw [abs_mul, abs_two]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_card_nsmul _ _ _ fun q _ => hpm q).trans (le_of_eq ?_))) two_pos.le
    simp
    ring

/-- **One bounded level of the rises of an index has index zero** for the periodic domain of the
direction, once the winding has enough turns. -/
theorem exists_risenLevel (hd : 0 < d) :
    ∃ C : ℕ, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ N : ℕ, C + 3 ≤ N → ∀ h, IsFlatTranslate δ h →
      ∀ hw : F.IsWinding (-(N : ℤ)) h, ∀ A, ∀ j ∈ A, ∀ P,
        IsPeriodicDomain univ (circleSet F.lower) (circleSet (F.family A (-(N : ℤ)) h)) {F.z} P →
        (∀ a ∈ A, F.exponent P a = if a = j then 1 else 0) →
        ∀ c' : F.GeneratorIndex (A.erase j) (-(N : ℤ)), ∃ l : ℤ, |l| ≤ C ∧
          l ∈ Piece.rise.levels (-(N : ℤ)) ∧ ∀ c x m, F.IsRiseOf j c c' x m →
            (periodicIndex (hw.isSmallTranslate.diagram hd A (hw.isPreconnected A) F.z
              (hw.z_notMem A)) P (hw.isSmallTranslate.generatorEquiv hd A (hw.isPreconnected A)
                F.z (hw.z_notMem A) c) = 0 ↔ m = l) := by
  obtain ⟨C, hC⟩ := F.exists_risenLevel_bound hd
  refine ⟨C, ?_⟩
  filter_upwards [hC] with δ hC N hN h hf hw A j hj P hP hPe c'
  have hlev : ∀ l : ℤ, |l| ≤ C → l ∈ Piece.rise.levels (-(N : ℤ)) := fun l hl => by
    obtain ⟨h₁, h₂⟩ := abs_le.1 hl
    simp only [Piece.levels, Piece.first, Piece.last, neg_neg, Finset.mem_Ico]
    omega
  obtain ⟨c₀, x₀, hc₀⟩ := F.exists_isRiseOf hj c' (hlev 0 (by simp))
  obtain ⟨i₀, hi₀, hi₀'⟩ := exists_hasDegreeDifference_periodicIndex
    (D := hw.isSmallTranslate.diagram hd A (hw.isPreconnected A) F.z (hw.z_notMem A)) rfl
    (hw.isSmallTranslate.generatorEquiv hd A (hw.isPreconnected A) F.z (hw.z_notMem A) c₀)
    (P := P) (by
      refine ⟨hP.1, fun w hw' => hP.2.1 w ?_, hP.2.2⟩
      obtain ⟨_, rfl⟩ := hw'
      exact mem_singleton _)
  obtain ⟨l, rfl⟩ := even_of_hasDegreeDifference_self hi₀
  have hb := hC (-(N : ℤ)) h hf hw A j hj P hP hPe c₀ c' x₀ hc₀
  rw [← hi₀'] at hb
  have hl : |l| ≤ (C : ℤ) := by
    have h2 : |((l + l : ℤ) : ℚ)| ≤ ((C : ℤ) : ℚ) := by exact_mod_cast hb
    rw [← Int.cast_abs, Int.cast_le] at h2
    rw [abs_le] at h2 ⊢
    omega
  refine ⟨l, hl, hlev l hl, fun c x m hc => ?_⟩
  have key := hw.periodicIndex_sub_of_isRiseOf hd hj hP hc₀ hc
  rw [hPe j hj, if_pos rfl, ← hi₀'] at key
  push_cast at key
  constructor
  · intro h0
    have h3 : (m : ℚ) = l := by linarith [key, h0]
    exact_mod_cast h3
  · rintro rfl
    linarith [key]

end FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.WindFrame

end
