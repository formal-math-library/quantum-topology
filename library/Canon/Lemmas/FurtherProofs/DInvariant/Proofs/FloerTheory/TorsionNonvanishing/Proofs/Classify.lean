import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.SelfDegrees
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.TorsionNonvanishing.Proofs.EulerBound
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.TorsionNonvanishing.Proofs.FixedPointMeasures
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.TorsionNonvanishing.Proofs.WoundValues

/-!
# Torsion generators are at bounded levels

In a winding of the set `A` the periodic domain with exponent one in the direction `b` of `A` has
at the point of a generator on the wound circle of `b` the point measure of the turns there, up to
a bound that does not depend on the number of turns, and bounded point measures at the other
points and a bounded Euler measure.  So at a torsion generator, where its index is zero, the turns
are bounded: no point of a torsion generator is in the middle of a dual band once the number of
turns is large, and the others are on bounded levels (Ozsváth and Szabó, *Holomorphic disks and
three-manifold invariants: properties and applications*, Section 10).

## Main results

* `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.WindFrame.exists_level_bound`: the
  levels of torsion generators. -/

open scoped Manifold ContDiff Topology Real

open Set Filter HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis

open FloerTheory.AbsoluteGrading (IsTorsionAt)

open FloerTheory.GradingAgreement FurtherProofs.DInvariant.FloerTheory.GradingAgreement

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.WindFrame

open _root_.FloerTheory.TorsionNonvanishing

open FurtherProofs.DInvariant

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {d k : ℕ}
  (F : WindFrame X d k)

/-- At a point of a circle of a winding the point measure of a function with whole turns on the
circles is the turns times the number of turns there, up to a bound. -/
theorem exists_pointMeasure_turns_bound (L : ℝ) :
    ∃ C : ℝ, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ n h, IsFlatTranslate δ h → F.IsWinding n h →
      ∀ A g sa ta sb tb, F.IsArcFunction (F.family A n h) g sa ta sb tb L →
      ∀ (c : Fin d → ℤ), (∀ j θ, crossCount θ (sb j) (tb j) = c j) →
      ∀ j, ∀ p ∈ circleSet F.lower ∩ range (F.family A n h j),
        ((∀ i ∈ A, F.idx i = j → c j = 0) →
          |(pointMeasureAt (range ∘ F.lower) (range ∘ F.family A n h) g p : ℝ)| ≤ C) ∧
        ∀ i ∈ A, ∀ t : ℝ, |t| < 39 / 40 → p = F.dual i (F.windAngle n h i t, t) →
          |(pointMeasureAt (range ∘ F.lower) (range ∘ F.family A n h) g p : ℝ) - c j * turns n t| ≤
            C := by
  obtain ⟨C₁, h₁⟩ := F.exists_pointMeasure_outside_bound L
  obtain ⟨C₂, h₂⟩ := F.exists_pointMeasure_middle_bound L
  obtain ⟨C₃, h₃⟩ := F.exists_pointMeasure_winding_bound L
  refine ⟨max (C₁ : ℝ) (max C₂ C₃), ?_⟩
  filter_upwards [h₁, h₂, h₃] with δ o₁ o₂ o₃ n h hf hw A g sa ta sb tb hg c hc j p hp
  -- at a point of a dual band
  have hband : ∀ i ∈ A, ∀ t : ℝ, |t| < 39 / 40 → p = F.dual i (F.windAngle n h i t, t) →
      |(pointMeasureAt (range ∘ F.lower) (range ∘ F.family A n h) g p : ℝ) - c j * turns n t| ≤
        max (C₁ : ℝ) (max C₂ C₃) := by
    intro i hi t ht hpt
    obtain ⟨u, hu⟩ := hp.2
    obtain rfl := F.eq_idx_of_windBand_eq_dual (q := (F.windAngle n h i t, t))
      (hw.isSmallTranslate.abs_lt j _) (ht.trans (by norm_num)) (hu.trans hpt)
    have hl := hp.1
    rw [hpt] at hl ⊢
    by_cases hm : |t| ≤ 13 / 20
    · have := o₂ n h hf hw A g sa ta sb tb hg i hi _ (hc _) t hm hl
      rw [← Rat.cast_le (K := ℝ)] at this
      push_cast at this
      rw [turns_middle (by linarith [neg_le_of_abs_le hm]) (le_of_abs_le hm)]
      exact this.trans (le_max_of_le_right (le_max_left _ _))
    · exact (o₃ n h hf hw A g sa ta sb tb hg i hi _ (hc _) t (not_le.1 hm) ht hl).trans
        (le_max_of_le_right (le_max_right _ _))
  refine ⟨fun hc0 => ?_, hband⟩
  by_cases hb : ∃ i ∈ A, ∃ q : ℝ × ℝ, |q.2| ≤ 19 / 20 ∧ F.dual i q = p
  · obtain ⟨i, hi, q, hq, hqp⟩ := hb
    have hq' : |q.2| < 39 / 40 := hq.trans_lt (by norm_num)
    obtain ⟨u, hu⟩ := hp.2
    obtain rfl := F.eq_idx_of_windBand_eq_dual (q := q)
      (hw.isSmallTranslate.abs_lt j _) (hq'.trans (by norm_num)) (hu.trans hqp.symm)
    obtain ⟨x, t⟩ := q
    obtain ⟨l, hl⟩ := (hw.isSmallTranslate.dual_mem_family_iff hi hq').1 (hqp ▸ hp.2)
    simp only at hl hq'
    subst hl
    have := hband i hi t hq' (hqp.symm.trans ((F.isBand_dual i).periodic_int l _ t))
    rwa [hc0 i hi rfl, Int.cast_zero, zero_mul, sub_zero] at this
  · push Not at hb
    have := o₁ n h hf hw A g sa ta sb tb hg p ⟨hp.1, mem_iUnion.2 ⟨j, hp.2⟩⟩ hb
    rw [← Rat.cast_le (K := ℝ), Rat.cast_abs] at this
    exact this.trans (le_max_left _ _)

/-- **Torsion generators are at bounded levels.** -/
theorem exists_level_bound (hd : 0 < d) :
    ∃ (B : ℕ) (N₀ : ℕ), ∀ N : ℕ, N₀ ≤ N → ∃ δ : ℝ, 0 < δ ∧ ∀ h, IsFlatTranslate δ h →
      ∀ hw : F.IsWinding (-(N : ℤ)) h, ∀ A, ∀ x,
        IsTorsionAt (hw.isSmallTranslate.diagram hd A (hw.isPreconnected A) F.z (hw.z_notMem A)) x →
        ∀ v : Fin d → X, SymmetricProductSpace.mk v = (x.1 : SymmetricProductSpace X d) →
          ∀ j, F.IsBoundedPoint A (-(N : ℤ)) h B (v j) := by
  classical
  have := F.isOfType.compactSpace
  obtain ⟨xF, yF, -, hxF, hyF, hyidx⟩ := F.exists_frame_jumps
  set L : ℝ := 2 * π * ∑ b, ∑ j, (|(xF b j : ℝ)| + |(yF b j : ℝ)|) with hL
  have hle : ∀ b j, |(xF b j : ℝ) * (2 * π)| ≤ L ∧ |(yF b j : ℝ) * (2 * π)| ≤ L := by
    intro b j
    have h₁ : (|(xF b j : ℝ)| + |(yF b j : ℝ)|) ≤ ∑ b, ∑ j, (|(xF b j : ℝ)| + |(yF b j : ℝ)|) :=
      (Finset.single_le_sum (f := fun j => |(xF b j : ℝ)| + |(yF b j : ℝ)|)
        (fun _ _ => by positivity)
        (Finset.mem_univ j)).trans (Finset.single_le_sum
        (f := fun b => ∑ j, (|(xF b j : ℝ)| + |(yF b j : ℝ)|)) (fun _ _ => by positivity)
        (Finset.mem_univ b))
    have := abs_nonneg (xF b j : ℝ)
    have := abs_nonneg (yF b j : ℝ)
    constructor <;> rw [abs_mul, abs_of_pos Real.two_pi_pos, hL, mul_comm] <;> gcongr <;> linarith
  obtain ⟨Ce, he⟩ := F.exists_eulerMeasure_bound L
  obtain ⟨C, hC⟩ := F.exists_pointMeasure_turns_bound L
  obtain ⟨δ, ⟨he, hC⟩, hδ⟩ := ((he.and hC).and self_mem_nhdsWithin).exists
  refine ⟨⌈(|(Ce : ℝ)|) + (d + 1) * |C|⌉₊, 0, fun N _ => ⟨δ, hδ, fun h hf hw A x hx v hv j i hi
    t ht hvt => ?_⟩⟩
  set n : ℤ := -(N : ℤ)
  set γ := F.family A n h
  -- the points of the generator, on their circles
  obtain ⟨p, hp, hpx⟩ := x.2.2
  obtain ⟨q, hq, hqx⟩ := x.2.1
  have hlow : ∀ j, p j ∈ circleSet F.lower := fun j => by
    obtain ⟨σ, hσ⟩ := (mk_fibres q p).1 (hqx.trans hpx.symm)
    exact mem_iUnion.2 ⟨σ j, by rw [hσ]; exact hq (σ j)⟩
  obtain ⟨σ, hσ⟩ := (mk_fibres p v).1 (hpx.trans hv.symm)
  have hvt' : p (σ j) = F.dual i (F.windAngle n h i t, t) := by rw [← hvt, hσ]; rfl
  obtain ⟨u, hu⟩ := hp (σ j)
  have hji : σ j = F.idx i := F.eq_idx_of_windBand_eq_dual (q := (F.windAngle n h i t, t))
    (hw.isSmallTranslate.abs_lt _ _) (ht.trans (by norm_num)) (hu.trans hvt')
  choose θ hθ using fun j => show ∃ θ : ℝ, γ j (Circle.exp θ) = p j by
    obtain ⟨w, hw'⟩ := hp j
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective w
    exact ⟨θ, hw'⟩
  -- the periodic domain of the direction
  obtain ⟨P, x', y', hP, -, -, hjump, hjF⟩ := hw.exists_periodicBasis A
  have hjx : ∀ j, x' i j = xF i j := fun j => by
    obtain ⟨s, hs⟩ := DomainDetermines.exists_angle_notMem F.isCurveFamily_lower
      F.isAttachingFamily_core.1.isCurveFamily F.isAttachingFamily_core.2.crosses j
    have hs' : F.lower j (Circle.exp s) ∉ circleSet F.core := fun h =>
      (mem_iUnion.1 h).elim hs
    exact (((hjF i).2 j s).1 hs').unique (hxF i j s hs')
  have hjy : ∀ j, y' i j = yF i j := fun j => by
    obtain ⟨s, hs⟩ := DomainDetermines.exists_angle_notMem
      F.isAttachingFamily_core.1.isCurveFamily F.isCurveFamily_lower
      (isTransversePair_comm F.isAttachingFamily_core.2).crosses j
    have hs' : F.core j (Circle.exp s) ∉ circleSet F.lower := fun h =>
      (mem_iUnion.1 h).elim hs
    exact (((hjF i).2 j s).2 hs').unique (hyF i j s hs')
  have hg : F.IsArcFunction γ (P i) (fun _ => 0) (fun j => 0 + xF i j * (2 * π)) θ
      (fun j => θ j + yF i j * (2 * π)) L :=
    ⟨(hP i hi).2.1 F.z (mem_singleton _),
      fun p hp q hq => (hP i hi).1 p ⟨mem_univ p, hp⟩ q (by rwa [← compl_eq_univ_sdiff]),
      fun j θ hθ => by
        rw [DomainDetermines.crossCount_add_int_mul, ← hjx]
        exact (hjump i hi j θ).1 hθ,
      fun j θ hθ => by
        rw [DomainDetermines.crossCount_add_int_mul, ← hjy]
        exact (hjump i hi j θ).2 hθ,
      fun j => by simpa using (hle i j).1, fun j => by simpa using (hle i j).2⟩
  -- its index is zero
  have hidx := (isTorsionAt_iff rfl x).1 hx (P i) (by
    refine ⟨(hP i hi).1, fun w hw' => (hP i hi).2.1 w ?_, (hP i hi).2.2⟩
    obtain ⟨_, rfl⟩ := hw'
    exact mem_singleton _)
  have hmem : ∀ j, γ j (Circle.exp (θ j)) ∈ circleSet F.lower := fun j => hθ j ▸ hlow j
  have heul := he n h hf hw A (P i) _ _ θ _ hg hmem fun j => by
    rw [Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]; exact hmem j
  have hpm := hC n h hf hw A (P i) _ _ θ _ hg (yF i)
    (fun j s => DomainDetermines.crossCount_add_int_mul s (θ j) _)
  set f : Fin d → ℝ := fun j =>
    (pointMeasureAt (range ∘ F.lower) (range ∘ γ) (P i) (p j) : ℝ) with hf'
  have hsum : (eulerMeasure (range ∘ F.lower) (range ∘ γ) (P i) : ℝ) + 2 * ∑ j, f j = 0 := by
    unfold periodicIndex pointMeasure at hidx
    rw [← hpx, SymmetricProductSpace.points_mk, Multiset.map_coe, Multiset.sum_coe,
      List.map_ofFn, List.sum_ofFn] at hidx
    have := congrArg (fun r : ℚ => (r : ℝ)) hidx
    push_cast at this
    exact this
  have hother : ∀ j ∈ Finset.univ.erase (F.idx i), |f j| ≤ |C| := fun j hj =>
    ((hpm j (p j) ⟨hlow j, hp j⟩).1 fun a ha e => by
      rw [← e, hyidx, if_neg]
      exact fun h => (Finset.mem_erase.1 hj).1 (h ▸ e.symm)).trans (le_abs_self C)
  have hown : |f (F.idx i) + turns n t| ≤ |C| := by
    have := (hpm (F.idx i) (p (F.idx i)) ⟨hlow _, hp _⟩).2 i hi t ht (hji ▸ hvt')
    rw [hyidx, if_pos rfl] at this
    simpa using this.trans (le_abs_self C)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (F.idx i))] at hsum
  have hrest : |∑ j ∈ Finset.univ.erase (F.idx i), f j| ≤ d * |C| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ hother).trans ?_)
    rw [nsmul_eq_mul]
    gcongr
    exact_mod_cast (Finset.card_erase_le.trans (by simp))
  have hee : |(eulerMeasure (range ∘ F.lower) (range ∘ γ) (P i) : ℝ)| ≤ |(Ce : ℝ)| := by
    rw [← Rat.cast_abs]
    exact (Rat.cast_le.2 heul).trans (le_abs_self _)
  refine le_trans ?_ (Nat.le_ceil _)
  rw [abs_le] at hown hrest hee ⊢
  constructor <;> linarith [abs_nonneg (Ce : ℝ), abs_nonneg C]

end FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.WindFrame
