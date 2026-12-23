/-
Wide intervals of a surface which hold the strands of banded points and further strands.
-/
import Canon.Lemmas.Manifold.Orientation.EuclideanLinear
import Canon.Lemmas.FurtherNotions.FlatCrossing.StandardPlaces
import Canon.Lemmas.FurtherNotions.PointAction.IntervalCharts

/-!
# Wide intervals

Every banded point of a surface lies in an interval which is three times as wide, and on which there
is room for further strands beside those of the banded point.  For any number of further strands the
wide interval has a parameter for which all the strands together are those of one cable.  A circle
round the wide interval can be chosen first.

## Main definitions

* `FurtherNotions.PointAction.segmentPoints`: banded points on segments in disjoint planes.

## Main results

* `FurtherNotions.PointAction.exists_wideCharts`
-/

open Set Function Manifold Skein
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.PointAction

variable {S : BordismB.ExtendedSurface}

/-- Banded points on segments in disjoint planes `E i`: each of them runs from `a - v` to
`a + v`. -/
def segmentPoints {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}
    {E : Fin n → V → S.surface.carrier} (hE : ∀ i, IsLocalDiffeomorph 𝓘(ℝ, V) (𝓡 2) ∞ (E i))
    (hEi : ∀ i, Injective (E i)) (hEd : Pairwise fun i j => Disjoint (range (E i)) (range (E j)))
    (a : V) {v : V} (hv : v ≠ 0) (c : Fin n → ℕ) : WRT.BandedPoints S where
  count := n
  interval i t := E i (a + t • v)
  colour := c
  contMDiffOn_interval i := ((hE i).contMDiff.comp (ContDiff.contMDiff (contDiff_const.add
    (contDiff_id.smul contDiff_const)))).contMDiffOn
  mfderivWithin_interval_ne_zero i t ht h0 := by
    have hl : HasFDerivAt (fun t : ℝ => a + t • v) (ContinuousLinearMap.toSpanSingleton ℝ v) t :=
      (ContinuousLinearMap.toSpanSingleton ℝ v).hasFDerivAt.const_add a
    have hm := ((hE i).contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt.comp t hl.hasMFDerivAt
    have hu := (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1) t ht).uniqueMDiffWithinAt
    have h1 := DFunLike.congr_fun ((hm.hasMFDerivWithinAt.mfderivWithin hu).symm.trans h0) (1 : ℝ)
    have h2 : (1 : ℝ) • v = 0 :=
      ((hE i _).mfderivToContinuousLinearEquiv (by simp)).injective (h1.trans (map_zero _).symm)
    exact hv (by simpa using h2)
  interval_injective i j t _ s _ h := by
    obtain rfl : i = j := by_contra fun hij =>
      disjoint_left.1 (hEd hij) (mem_range_self _) ⟨_, h.symm⟩
    exact ⟨rfl, smul_left_injective ℝ hv (add_left_cancel (hEi i h))⟩

/-- Every strand of every banded point is a strand of the cable. -/
theorem exists_cable_eq (P : WRT.BandedPoints S) (i : Fin P.count) (k : Fin (P.colour i)) :
    ∃ j, ∀ t, P.cable j t = P.interval i (cableStrand _ k t) :=
  ⟨finSigmaFinEquiv ⟨i, k⟩, fun t => by
    unfold WRT.BandedPoints.cable
    rw [Equiv.symm_apply_apply]⟩

/-- The strands of a cable keep a distance from the ends of its interval. -/
theorem abs_le_of_mem_strands {n : ℕ} {k k' : Fin n} {u : ℝ}
    (hu : u ∈ Icc (cableStrand n k (-1)) (cableStrand n k' 1)) : |u| ≤ 1 - 1 / (2 * n) := by
  have h1 : (0 : ℝ) < n := by exact_mod_cast k.pos
  have h2 : ((k' : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast k'.2
  have h3 : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
  have h4 : cableStrand n k (-1) = -(1 - 1 / (2 * n)) + 2 * k / n := by
    simp only [cableStrand, cableCentre]
    field_simp
    ring
  have h5 : cableStrand n k' 1 = 1 - 1 / (2 * n) - 2 * (n - (k' + 1)) / n := by
    simp only [cableStrand, cableCentre]
    field_simp
    ring
  have h6 : 0 ≤ 2 * (k : ℝ) / n := by positivity
  have h7 : 0 ≤ 2 * ((n : ℝ) - (k' + 1)) / n := div_nonneg (by linarith) h1.le
  exact abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩

/-- **Two blocks of strands**, of `n` and `m` strands of a cable, are moved to their places by
diffeomorphisms of the unit disc. -/
theorem exists_moveBlocks (n m : ℕ) :
    ∃ Φ : ℝ → ℂ → ℂ, IsSupportedFamily (Metric.ball 0 1) Φ ∧
      (∀ k k' : Fin n, ∀ u ∈ Icc (cableStrand n k (-1)) (cableStrand n k' 1),
        Φ 1 ((3 / 4 * ((1 + u) * (n / (n + m : ℕ)) - 1) : ℝ) : ℂ) = (1 / 4 * u : ℝ)) ∧
      ∀ k k' : Fin m, ∀ u ∈ Icc (cableStrand m k (-1)) (cableStrand m k' 1),
        Φ 1 ((3 / 4 * (1 - (1 - u) * (m / (n + m : ℕ))) : ℝ) : ℂ) = (5 / 8 + 1 / 8 * u : ℝ) := by
  -- the parts of the cable, a block without strands having a small width
  obtain ⟨a, b, ha, hb, han, hbm, hab⟩ : ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      (0 < n → a = n / (n + m : ℕ)) ∧ (0 < m → b = m / (n + m : ℕ)) ∧
      a * (2 - 1 / (2 * n)) + b * (2 - 1 / (2 * m)) < 2 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · exact ⟨1 / 4, 1 / 4, by norm_num, by norm_num, by simp, by simp, by norm_num⟩
      · have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
        refine ⟨1 / (8 * m), 1, by positivity, one_pos, by simp, fun _ => ?_, ?_⟩
        · rw [zero_add, div_self hm'.ne']
        · have : 1 / (8 * (m : ℝ)) * 2 < 1 / (2 * m) := by
            rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by positivity)]
            linarith
          simp only [Nat.cast_zero, mul_zero, div_zero, sub_zero]
          linarith
    · have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · refine ⟨1, 1 / (8 * n), one_pos, by positivity, fun _ => ?_, by simp, ?_⟩
        · rw [add_zero, div_self hn'.ne']
        · have : 1 / (8 * (n : ℝ)) * 2 < 1 / (2 * n) := by
            rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by positivity)]
            linarith
          simp only [Nat.cast_zero, mul_zero, div_zero, sub_zero]
          linarith
      · have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
        refine ⟨n / (n + m : ℕ), m / (n + m : ℕ), by positivity, by positivity, fun _ => rfl,
          fun _ => rfl, ?_⟩
        have h1 : (n : ℝ) / (n + m : ℕ) + m / (n + m : ℕ) = 1 := by
          push_cast
          field_simp
        have h2 : 0 < (n : ℝ) / (n + m : ℕ) * (1 / (2 * n)) := by positivity
        have h3 : 0 < (m : ℝ) / (n + m : ℕ) * (1 / (2 * m)) := by positivity
        linarith
  have hh : ∀ l : ℕ, 1 / 2 ≤ 1 - 1 / (2 * (l : ℝ)) ∧ 1 - 1 / (2 * (l : ℝ)) ≤ 1 := fun l => by
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · norm_num
    · have : (1 : ℝ) ≤ l := Nat.one_le_cast.2 hl
      have h1 : 1 / (2 * (l : ℝ)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      have h2 : 0 < 1 / (2 * (l : ℝ)) := by positivity
      constructor <;> linarith
  set h : ℕ → ℝ := fun l => 1 - 1 / (2 * l) with hdef
  have ha2 : a * (1 + h n) + b * (1 + h m) < 2 := by
    simp only [hdef]
    linarith
  have ha3 : 0 ≤ a * (1 - h n) := mul_nonneg ha.le (by linarith [(hh n).2])
  have hb3 : 0 ≤ b * (1 - h m) := mul_nonneg hb.le (by linarith [(hh m).2])
  have ha4 : 0 < a * h n := mul_pos ha (by linarith [(hh n).1])
  have hb4 : 0 < b * h m := mul_pos hb (by linarith [(hh m).1])
  have hlt : ∀ {x w : Fin 2 → ℝ}, x 0 + w 0 < x 1 - w 1 →
      ∀ k l, k < l → x k + w k < x l - w l := fun h => Fin.forall_fin_two.2
    ⟨Fin.forall_fin_two.2 ⟨fun hk => (lt_irrefl _ hk).elim, fun _ => h⟩,
      fun l hl => absurd hl (Fin.le_last l).not_gt⟩
  obtain ⟨Φ, hΦ, hΦt⟩ := FlatCrossing.exists_move_segments (D := Metric.ball 0 1) (p := -(3 / 4))
    (q := 3 / 4) (N := 2) (x := ![3 / 4 * (a - 1), 3 / 4 * (1 - b)])
    (w := ![3 / 4 * (a * h n), 3 / 4 * (b * h m)]) (x' := ![0, 5 / 8])
    (w' := ![1 / 4 * h n, 1 / 8 * h m]) Metric.isOpen_ball (fun u hu => by
      rw [mem_ball_zero_iff, Complex.norm_real]
      exact (abs_le.2 hu).trans_lt (by norm_num))
    (Fin.forall_fin_two.2 ⟨mul_pos (by norm_num) ha4, mul_pos (by norm_num) hb4⟩)
    (Fin.forall_fin_two.2 ⟨mul_pos (by norm_num) (by linarith [(hh n).1]),
      mul_pos (by norm_num) (by linarith [(hh m).1])⟩)
    (hlt (show 3 / 4 * (a - 1) + 3 / 4 * (a * h n) < 3 / 4 * (1 - b) - 3 / 4 * (b * h m) by
      linarith))
    (hlt (show (0 : ℝ) + 1 / 4 * h n < 5 / 8 - 1 / 8 * h m by linarith [(hh n).2, (hh m).2]))
    (Fin.forall_fin_two.2 ⟨show -(3 / 4) ≤ 3 / 4 * (a - 1) - 3 / 4 * (a * h n) ∧
        3 / 4 * (a - 1) + 3 / 4 * (a * h n) ≤ 3 / 4 by constructor <;> linarith,
      show -(3 / 4) ≤ 3 / 4 * (1 - b) - 3 / 4 * (b * h m) ∧
        3 / 4 * (1 - b) + 3 / 4 * (b * h m) ≤ 3 / 4 by constructor <;> linarith⟩)
    (Fin.forall_fin_two.2 ⟨show -(3 / 4) ≤ (0 : ℝ) - 1 / 4 * h n ∧ 0 + 1 / 4 * h n ≤ 3 / 4 by
        constructor <;> linarith [(hh n).2],
      show -(3 / 4) ≤ (5 / 8 : ℝ) - 1 / 8 * h m ∧ 5 / 8 + 1 / 8 * h m ≤ 3 / 4 by
        constructor <;> linarith [(hh m).2]⟩)
  have key : ∀ {l : ℕ} {u : ℝ}, |u| ≤ h l → u / h l ∈ Icc (-1 : ℝ) 1 ∧ h l * (u / h l) = u :=
    fun {l u} hu => by
      have hl : 0 < h l := by linarith [(hh l).1]
      refine ⟨abs_le.1 ?_, mul_div_cancel₀ _ hl.ne'⟩
      rw [abs_div, abs_of_pos hl]
      exact (div_le_one hl).2 hu
  refine ⟨Φ, hΦ, fun k k' u hu => ?_, fun k k' u hu => ?_⟩
  · obtain ⟨h1, h2⟩ := key (abs_le_of_mem_strands hu)
    have h3 : Φ 1 ((3 / 4 * (a - 1) + 3 / 4 * (a * h n) * (u / h n) : ℝ) : ℂ) =
      ((0 + 1 / 4 * h n * (u / h n) : ℝ) : ℂ) := hΦt 0 _ h1
    rw [← han k.pos]
    refine (congrArg (Φ 1) (congrArg _ ?_)).trans (h3.trans (congrArg _ ?_))
    · linear_combination -(3 / 4 * a) * h2
    · linear_combination 1 / 4 * h2
  · obtain ⟨h1, h2⟩ := key (abs_le_of_mem_strands hu)
    have h3 : Φ 1 ((3 / 4 * (1 - b) + 3 / 4 * (b * h m) * (u / h m) : ℝ) : ℂ) =
      ((5 / 8 + 1 / 8 * h m * (u / h m) : ℝ) : ℂ) := hΦt 1 _ h1
    rw [← hbm k.pos]
    refine (congrArg (Φ 1) (congrArg _ ?_)).trans (h3.trans (congrArg _ ?_))
    · linear_combination -(3 / 4 * b) * h2
    · linear_combination 1 / 8 * h2

/-- **Wide intervals.**  Round the intervals of the banded points there are disjoint planes `E i`,
in which they are the segments `[-1/4, 1/4]` of the real axes.  For all numbers `n i` and `m i`
there are disjoint positive planes `F i`, which agree with these outside the unit discs up to
factors, such that the first axis of `F i` holds the strands of a cable of `n i` strands on the
interval of the banded point with the gaps between them, and then a cable of `m i` strands on the
segment `[1/2, 3/4]` of the real axis of `E i`. -/
theorem exists_wideCharts (P : WRT.BandedPoints S) :
    ∃ E : Fin P.count → ℂ → S.surface.carrier,
      (∀ i, IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ (E i)) ∧ (∀ i, Injective (E i)) ∧
      (Pairwise fun i j => Disjoint (range (E i)) (range (E j))) ∧
      (∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, E i (1 / 4 * t : ℝ) = P.interval i t) ∧
      ∀ n m : Fin P.count → ℕ, ∃ F : Fin P.count → EuclideanSpace ℝ (Fin 2) → S.surface.carrier,
        (∀ i, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (F i)) ∧ (∀ i, Injective (F i)) ∧
        (Pairwise fun i j => Disjoint (range (F i)) (range (F j))) ∧
        (∀ i, (Orientation.euclidean 2).Preserves S.surface.orientation (F i)) ∧
        (∀ i z, 1 ≤ ‖z‖ → F i !₂[4 / 3 * z.re, z.im / 6] = E i z) ∧
        (∀ i (k k' : Fin (n i)), ∀ u ∈ Icc (cableStrand _ k (-1)) (cableStrand _ k' 1),
          F i !₂[(1 + u) * (n i / (n i + m i : ℕ)) - 1, 0] = P.interval i u) ∧
        ∀ i (k k' : Fin (m i)), ∀ u ∈ Icc (cableStrand _ k (-1)) (cableStrand _ k' 1),
          F i !₂[1 - (1 - u) * (m i / (n i + m i : ℕ)), 0] = E i (5 / 8 + 1 / 8 * u : ℝ) := by
  obtain ⟨G, hG, hGi, hGd, hGo, hGt⟩ := exists_intervalCharts P
  let L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ :=
    Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv
  have hLx : ∀ x, L x = ⟨x 0, x 1⟩ := fun x => by
    show Complex.orthonormalBasisOneI.repr.symm x = _
    exact Complex.ext (by simp) (by simp)
  have hLt : ∀ t : ℝ, L !₂[t, 0] = t := fun t => hLx _
  let c : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (ContinuousLinearEquiv.smulLeft (Units.mk0 (4 : ℝ) (by norm_num))).trans L.symm
  let E : Fin P.count → ℂ → S.surface.carrier := fun i => G i ∘ c
  have hE : ∀ i, IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ (E i) := fun i v =>
    (c.toDiffeomorph.isLocalDiffeomorph v).comp _ _ (hG i _)
  have hEi : ∀ i, Injective (E i) := fun i => (hGi i).comp c.injective
  have hEd : Pairwise fun i j => Disjoint (range (E i)) (range (E j)) := fun i j hij =>
    (hGd hij).mono (range_comp_subset_range _ _) (range_comp_subset_range _ _)
  have hEt : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, E i (1 / 4 * t : ℝ) = P.interval i t := fun i t ht => by
    rw [← hGt i t ht]
    refine congrArg (G i) (L.symm_apply_eq.2 ?_)
    show (4 : ℝ) • ((1 / 4 * t : ℝ) : ℂ) = _
    rw [hLt, Complex.real_smul, ← Complex.ofReal_mul]
    congr 1
    ring
  refine ⟨E, hE, hEi, hEd, hEt, fun n m => ?_⟩
  choose Φ hΦ hΦn hΦm using fun i => exists_moveBlocks (n i) (m i)
  let b : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ := L.trans ((Complex.equivRealProdCLM.trans
    ((ContinuousLinearEquiv.smulLeft (Units.mk0 (3 / 4 : ℝ) (by norm_num))).prodCongr
      (ContinuousLinearEquiv.smulLeft (Units.mk0 (6 : ℝ) (by norm_num))))).trans
        Complex.equivRealProdCLM.symm)
  have hb : ∀ x, b x = ⟨3 / 4 * x 0, 6 * x 1⟩ := fun x => by
    show Complex.equivRealProdCLM.symm ((3 / 4 : ℝ) • (L x).re, (6 : ℝ) • (L x).im) = _
    rw [hLx]
    exact Complex.ext (by simp) (by simp)
  have hbt : ∀ t : ℝ, b !₂[t, 0] = (3 / 4 * t : ℝ) := fun t => by
    rw [hb]
    exact Complex.ext (by simp) (by simp)
  have hΦl : ∀ i, IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (Φ i 1) := fun i z =>
    isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
      (.of_forall fun y => ((hΦ i).contDiff 1).contMDiff y)
      (by rw [mfderiv_eq_fderiv]; exact (hΦ i).bijective_fderiv 1 z)
  have hF : ∀ i, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (E i ∘ Φ i 1 ∘ b) := fun i x =>
    ((b.toDiffeomorph.isLocalDiffeomorph x).comp _ _ (hΦl i _)).comp _ _ (hE i _)
  have hfix : ∀ i z, 1 ≤ ‖z‖ → Φ i 1 z = z := fun i z hz =>
    (hΦ i).eq_of_notMem 1 fun h => (mem_ball_zero_iff.1 h).not_ge hz
  refine ⟨fun i => E i ∘ Φ i 1 ∘ b, hF, fun i =>
    (hEi i).comp (((hΦ i).bijective 1).1.comp b.injective), fun i j hij =>
      (hEd hij).mono (range_comp_subset_range _ _) (range_comp_subset_range _ _), fun i x => ?_,
    fun i z hz => ?_, fun i k k' u hu => ?_, fun i k k' u hu => ?_⟩
  · have h3 : (Orientation.euclidean 2).Preserves (Orientation.euclidean 2) (b.trans c) := by
      refine Orientation.euclidean_preserves_of_det_pos _ ?_
      have e : ∀ x, c (b x) = !₂[3 * x 0, 24 * x 1] := fun x => L.symm_apply_eq.2 (by
        show (4 : ℝ) • b x = _
        rw [hb, hLx]
        exact Complex.ext (by simp; ring) (by simp; ring))
      rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
      simp [LinearMap.toMatrix_apply, e]
    have : IsManifold (𝓡 2) 1 S.surface.carrier := IsManifold.of_le (n := ∞) (by simp)
    refine ((Orientation.PreservesAt.comp (hGo i _) (h3 !₂[2, 0])
      ((hG i).mdifferentiable (by simp) _) ((b.trans c).toDiffeomorph.mdifferentiable (by simp)
        _)).congr_of_eventuallyEq ?_).of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
      isPreconnected_univ (fun y _ => hF i y) (mem_univ _) (mem_univ x)
    have h2 : 1 < ‖b !₂[2, 0]‖ := by
      rw [hbt, Complex.norm_real]
      norm_num
    filter_upwards [(b.continuous.norm).continuousAt.eventually (lt_mem_nhds h2)] with y hy
    exact congrArg (E i) (hfix i _ hy.le).symm
  · have h1 : b !₂[4 / 3 * z.re, z.im / 6] = z := by
      rw [hb]
      exact Complex.ext (by simp; ring) (by simp; ring)
    show E i (Φ i 1 (b _)) = _
    rw [h1, hfix i z hz]
  · show E i (Φ i 1 (b _)) = _
    rw [hbt, hΦn i k k' u hu, hEt i u (abs_le.1 ((abs_le_of_mem_strands hu).trans
      (sub_le_self _ (by positivity))))]
  · show E i (Φ i 1 (b _)) = _
    rw [hbt, hΦm i k k' u hu]

end FurtherNotions.PointAction
