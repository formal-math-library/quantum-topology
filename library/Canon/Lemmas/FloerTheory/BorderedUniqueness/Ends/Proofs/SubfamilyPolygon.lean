/-
Domains of fewer curves in a nice pair of curve families.
-/
import Canon.Lemmas.FloerAnalysis.IND.IndexFormula
import Canon.Lemmas.FloerAnalysis.IND.RegionSection
import Canon.Lemmas.FloerAnalysis.NICE.ModelEmbedded
import Canon.Lemmas.FloerAnalysis.NICE.Proofs.Shape

/-!
# Domains of fewer curves in a nice pair

Let `P` be a nice pair of curve families and `Q` a pair of some of its curves.  A domain of `Q`
is constant on the regions of `P`.  A section of the fourth power of the tangent lines for `P`
serves for `Q` as well, so the index of a class of `Q` is the Euler measure of its domain for `P`
plus the two point measures.  When the ends are completed to tuples of `P` by common points at
which the domain is zero, a non-negative domain that vanishes at the marks is a nice domain of
`P`: it is zero for index at most zero, and a bigon or a square for index one.  The curves of `P`
that are left out carry no corner of it, so it is then a bigon or a square of `Q`.

## Main results

* `FloerTheory.BorderedUniqueness.Subfamily.maslovIndex_eq`: the index, measured for `P`.
* `FloerTheory.BorderedUniqueness.Subfamily.indexSum_eq`: the index as a sum over corners.
* `FloerTheory.BorderedUniqueness.Subfamily.eq_zero_or_polygon`: the alternative.
-/

open Set Filter Metric Topology HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FloerAnalysis.Cells
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerTheory.BorderedUniqueness.Subfamily

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {d d' : ℕ}
  {P : CurvePair S d} {Q : CurvePair S d'} {ι : Bool → Fin d' → Fin d}
  (hι : ∀ c k, Q.curve c k = P.curve c (ι c k))

include hι

/-- The curves of the smaller pair are among those of the larger. -/
theorem union_subset (c : Bool) : Q.union c ⊆ P.union c :=
  iUnion_subset fun k => (hι c k) ▸ subset_iUnion (fun i => range (P.curve c i)) (ι c k)

/-- Points off the larger pair are off the smaller. -/
theorem off_subset : P.off ⊆ Q.off := fun _ hq =>
  Q.mem_off_iff.2 fun c h => P.mem_off_iff.1 hq c (union_subset hι c h)

/-- A function constant on the regions of the smaller pair is constant on those of the larger. -/
theorem isRegionConstant {f : S → ℤ} (hf : Q.IsRegionConstant f) : P.IsRegionConstant f :=
  fun q hq _ hr => hf q (off_subset hι hq) _ (connectedComponentIn_mono q (off_subset hι) hr)

/-- The crossings of the smaller pair are crossings of the larger. -/
theorem crossings_subset : Q.crossings ⊆ P.crossings :=
  inter_subset_inter (union_subset hι false) (union_subset hι true)

variable [RiemannSurface S]

/-- A point of a curve of the larger pair in the chart of a frame is on the smaller pair exactly
when the crossing is. -/
theorem frame_mem_union_iff (p : P.Crossing) (c : Bool) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (h : (P.frame p).chart.symm z ∈ P.union c) :
    (P.frame p).chart.symm z ∈ Q.union c ↔ (p : S) ∈ Q.union c := by
  set F := P.frame p with hF
  obtain ⟨θ, hθ⟩ : ∃ θ, P.path c (F.index c) θ = F.chart.symm z := by
    have hz' : z ∈ ball (0 : ℂ) 1 := hz
    rw [mem_ball_zero_iff] at hz'
    cases c
    · have h0 := (F.mem_union_iff z hz).1.1 h
      have := F.symm_dir 0 z.re ((Complex.abs_re_le_norm z).trans_lt hz')
      rw [show ((z.re : ℝ) : ℂ) * dir 0 = z by
        apply Complex.ext <;> simp [dir, h0]] at this
      exact ⟨_, this.symm⟩
    · have h0 := (F.mem_union_iff z hz).2.1 h
      have := F.symm_dir 1 z.im ((Complex.abs_im_le_norm z).trans_lt hz')
      rw [show ((z.im : ℝ) : ℂ) * dir 1 = z by
        apply Complex.ext <;> simp [dir, h0, show (1 : ZMod 4).val = 1 from rfl]] at this
      exact ⟨_, this.symm⟩
  have key : ∀ φ, P.path c (F.index c) φ ∈ Q.union c ↔ F.index c ∈ range (ι c) := fun φ => by
    refine ⟨fun hm => ?_, fun ⟨k, hk⟩ =>
      mem_iUnion.2 ⟨k, by rw [hι c k, hk]; exact mem_range_self _⟩⟩
    obtain ⟨k, ψ, hψ⟩ := Q.exists_path_eq hm
    have e : P.path c (ι c k) ψ = P.path c (F.index c) φ := by
      rw [← hψ, CurvePair.path, CurvePair.path, hι c k]
    exact ⟨k, (P.eq_of_path_eq e).1⟩
  have h2 := key (F.angle c)
  rw [F.path_angle c] at h2
  rw [← hθ, key, h2]

/-- At a crossing of the smaller pair the chart of a frame is a crossing chart of it. -/
theorem isCrossingChart_frame (p : P.Crossing) (hp : (p : S) ∈ Q.crossings) :
    Manifold3.IsCrossingChart univ (Q.union false) (Q.union true) (p : S)
      (CornerChart.onUniv (P.frame p).chart) := by
  set F := P.frame p with hF
  have h0 : (0 : ℂ) ∈ F.chart.target := by simp [F.target_eq]
  refine CornerChart.isCrossingChart_onUniv F.target_eq
    (mem_of_eq_of_mem F.symm_zero.symm (F.chart.map_target h0))
    ((congrArg F.chart F.symm_zero).symm.trans (F.chart.right_inv h0)) fun q hq => ?_
  have hz : F.chart q ∈ ball (0 : ℂ) 1 := F.target_eq ▸ F.chart.map_source hq
  obtain ⟨ha, hb⟩ := F.mem_union_iff (F.chart q) hz
  have hkey := fun c h => frame_mem_union_iff hι p c hz h
  rw [F.chart.left_inv hq] at ha hb hkey
  exact ⟨⟨fun h => ha.1 (union_subset hι false h),
      fun h => (hkey false (ha.2 h)).2 hp.1⟩,
    ⟨fun h => hb.1 (union_subset hι true h), fun h => (hkey true (hb.2 h)).2 hp.2⟩⟩

variable {f : S → ℤ} (hf : Q.IsRegionConstant f)

include hf

/-- Across a curve that is left out the values at a crossing agree. -/
theorem apply_symm_eq (p : P.Crossing) (c : Bool) (hp : (p : S) ∉ Q.union c) {z w : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1)
    (hoff : ∀ u ∈ segment ℝ z w, (P.frame p).chart.symm u ∉ P.union (!c)) :
    f ((P.frame p).chart.symm z) = f ((P.frame p).chart.symm w) := by
  set F := P.frame p with hF
  have hball : segment ℝ z w ⊆ ball (0 : ℂ) 1 := (convex_ball 0 1).segment_subset hz hw
  have hsub : F.chart.symm '' segment ℝ z w ⊆ Q.off := by
    rintro _ ⟨u, hu, rfl⟩
    refine Q.mem_off_iff.2 fun e he => ?_
    rcases Bool.eq_or_eq_not e c with rfl | rfl
    · exact hp ((frame_mem_union_iff hι p _ (hball hu) (union_subset hι _ he)).1 he)
    · exact hoff u hu (union_subset hι _ he)
  refine (hf _ (hsub ⟨z, left_mem_segment ℝ z w, rfl⟩) _ ?_).symm
  exact ((convex_segment z w).isPreconnected.image _
    (F.chart.continuousOn_symm.mono (F.target_eq ▸ hball))).subset_connectedComponentIn
    ⟨z, left_mem_segment ℝ z w, rfl⟩ hsub ⟨w, right_mem_segment ℝ z w, rfl⟩

/-- At a crossing that is left out the corner values agree in pairs. -/
theorem dartValue_pairs (p : P.Crossing) (hp : (p : S) ∉ Q.crossings) :
    (P.dartValue f (p, 0) = P.dartValue f (p, 3) ∧ P.dartValue f (p, 1) = P.dartValue f (p, 2)) ∨
      P.dartValue f (p, 0) = P.dartValue f (p, 1) ∧
        P.dartValue f (p, 3) = P.dartValue f (p, 2) := by
  set z : ZMod 4 → ℂ := fun j => (1 + Complex.I) / 2 * dir j with hzdef
  have hv : ∀ j, P.dartValue f (p, j) = f ((P.frame p).chart.symm (z j)) := fun j => rfl
  have hz : ∀ j, z j ∈ ball (0 : ℂ) 1 := fun j =>
    mem_ball_zero_iff.2 (CornerChart.middle_mem_sector j).1
  have hre : ∀ {a b : ZMod 4}, (z a).re = (z b).re → (z a).re ≠ 0 →
      ∀ u ∈ segment ℝ (z a) (z b), (P.frame p).chart.symm u ∉ P.union true := by
    intro a b hab h0 u hu hm
    obtain ⟨s, t, hs, ht, hst, rfl⟩ := hu
    have hu' : s • z a + t • z b ∈ ball (0 : ℂ) 1 :=
      (convex_ball 0 1).segment_subset (hz a) (hz b) ⟨s, t, hs, ht, hst, rfl⟩
    have := ((P.frame p).mem_union_iff _ hu').2.1 hm
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, ← hab, ← add_mul, hst, one_mul] at this
    exact h0 this
  have him : ∀ {a b : ZMod 4}, (z a).im = (z b).im → (z a).im ≠ 0 →
      ∀ u ∈ segment ℝ (z a) (z b), (P.frame p).chart.symm u ∉ P.union false := by
    intro a b hab h0 u hu hm
    obtain ⟨s, t, hs, ht, hst, rfl⟩ := hu
    have hu' : s • z a + t • z b ∈ ball (0 : ℂ) 1 :=
      (convex_ball 0 1).segment_subset (hz a) (hz b) ⟨s, t, hs, ht, hst, rfl⟩
    have := ((P.frame p).mem_union_iff _ hu').1.1 hm
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, ← hab, ← add_mul, hst, one_mul] at this
    exact h0 this
  have hd : dir 0 = 1 ∧ dir 1 = Complex.I ∧ dir 2 = -1 ∧ dir 3 = -Complex.I := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [dir, show (1 : ZMod 4).val = 1 from rfl,
      show (2 : ZMod 4).val = 2 from rfl, show (3 : ZMod 4).val = 3 from rfl, pow_succ]
  simp only [hv]
  rcases not_and_or.1 hp with hp | hp
  · exact .inl ⟨apply_symm_eq hι hf p false hp (hz _) (hz _)
        (hre (by simp [hzdef, hd]) (by simp [hzdef, hd])),
      apply_symm_eq hι hf p false hp (hz _) (hz _)
        (hre (by simp [hzdef, hd]) (by simp [hzdef, hd]))⟩
  · exact .inr ⟨apply_symm_eq hι hf p true hp (hz _) (hz _)
        (him (by simp [hzdef, hd]) (by simp [hzdef, hd])),
      apply_symm_eq hι hf p true hp (hz _) (hz _)
        (him (by simp [hzdef, hd]) (by simp [hzdef, hd]))⟩

/-- At a crossing of the smaller pair the two point measures agree. -/
theorem pointMeasureAt_eq {p : S} (hp : p ∈ Q.crossings) :
    pointMeasureAt (Q.circles false) (Q.circles true) f p =
      pointMeasureAt (P.circles false) (P.circles true) f p := by
  set p' : P.Crossing := ⟨p, crossings_subset hι hp⟩
  have hc : IsCrossing (Q.circles false) (Q.circles true) p := Q.isCrossing_iff.2 hp
  obtain ⟨e₁, e₂, h₁, h₂, h⟩ := CornerChart.exists_quarterFlip (A := Q.union false)
    (B := Q.union true) (f := f) (fun q hq r hr => hf q hq r hr)
    (Classical.choose_spec hc : Manifold3.IsCrossingChart univ _ _ p (crossingChart hc))
    (isCrossingChart_frame hι p' hp)
  rw [CurvePair.pointMeasureAt_eq (isRegionConstant hι hf) p', pointMeasureAt, dif_pos hc,
    Int.cast_sum]
  congr 1
  refine Fintype.sum_equiv (IND.involutive_quarterFlip h₁ h₂).toPerm _ _ fun j => ?_
  exact congrArg (fun z : ℤ => (z : ℚ)) (h j)

omit hf

variable [Nonempty S] {x y : SymmetricProductSpace S d'} {f : S → ℤ}
  {φ : WhitneyClass (torus (Q.circles false)) (torus (Q.circles true)) x y}
  (hdom : IsDomain (Q.circles false) (Q.circles true) φ f)

include hdom

open Classical in
/-- The corners of a domain of the smaller pair, in the frames of the larger. -/
theorem dartValue_defect (hx : x ∈ torus (Q.circles false) ∩ torus (Q.circles true))
    (hy : y ∈ torus (Q.circles false) ∩ torus (Q.circles true)) (p : P.Crossing) :
    P.dartValue f (p, 1) + P.dartValue f (p, 3) - P.dartValue f (p, 0) - P.dartValue f (p, 2) =
        ((SymmetricProductSpace.points y).count (p : S) : ℤ) -
          (SymmetricProductSpace.points x).count (p : S) ∨
      P.dartValue f (p, 1) + P.dartValue f (p, 3) - P.dartValue f (p, 0) - P.dartValue f (p, 2) =
        -(((SymmetricProductSpace.points y).count (p : S) : ℤ) -
          (SymmetricProductSpace.points x).count (p : S)) := by
  classical
  have hf := CurvePair.isRegionConstant_of_isDomain hdom
  by_cases hp : (p : S) ∈ Q.crossings
  · have h := CurvePair.dartValue_defect hdom ⟨p, hp⟩
    have hq : ∀ q ∉ Q.union false ∪ Q.union true,
        ∀ r ∈ connectedComponentIn (Q.union false ∪ Q.union true)ᶜ q, f r = f q :=
      fun q hq r hr => hf q hq r hr
    have halt := CornerChart.alternatingSum_eq_or_neg hq (isCrossingChart_frame hι p hp)
      (Q.isCrossingChart_frame ⟨p, hp⟩)
    simp only [CornerChart.alternatingSum, P.quadrantPoint_frame, Q.quadrantPoint_frame] at halt
    simp only [CurvePair.dartValue] at h ⊢
    omega
  · have hcount : ∀ {z : SymmetricProductSpace S d'},
        z ∈ torus (Q.circles false) ∩ torus (Q.circles true) →
        (SymmetricProductSpace.points z).count (p : S) = 0 := fun hz =>
      Multiset.count_eq_zero.2 fun h => hp (CurvePair.mem_crossings_of_mem_points hz h)
    rw [hcount hx, hcount hy]
    rcases dartValue_pairs hι hf p hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

variable
  (hsmooth : ∀ c i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => P.curve c i (Circle.exp θ))

include hsmooth

/-- **The index, measured for the larger pair.** -/
theorem maslovIndex_eq (hx : x ∈ torus (Q.circles false) ∩ torus (Q.circles true))
    (hy : y ∈ torus (Q.circles false) ∩ torus (Q.circles true)) {μ : ℤ}
    (hμ : IsMaslovIndex (Q.circles false) (Q.circles true) φ μ) [CompactSpace S]
    [ConnectedSpace S] :
    (μ : ℚ) = eulerMeasure (P.circles false) (P.circles true) f +
      pointMeasure (Q.circles false) (Q.circles true) f x +
      pointMeasure (Q.circles false) (Q.circles true) f y := by
  obtain ⟨σ, Z, sgn, ψ, hσ, hzero, hsgn, hσa, hψ, hσb, hψX, hsum⟩ :=
    RegionIndex.exists_quarticSection (P.isCurveFamily false) (P.isCurveFamily true) P.crosses
      (hsmooth false) (hsmooth true)
  rw [IND.index_eq_sum_of_section (Q.isCurveFamily false) (Q.isCurveFamily true) Q.crosses hσ
    hzero hsgn (fun k t => hι false k ▸ hσa _ t)
    (fun k => hψ.comp ((Q.isCurveFamily true).continuous k)) (fun k t => hι true k ▸ hσb _ t)
    (fun i j s t h => by
      rw [hι false i, hι true j] at h ⊢
      exact hψX _ _ s t h) hx hy hμ hdom]
  rw [IND.sum_mul_eq_four_mul_eulerMeasure (a := P.circles false) (b := P.circles true)
    (fun R hR s hs => ?_)
    (IND.zeros_subset_offCurves (P.isCurveFamily false) (P.isCurveFamily true) hzero hσa hσb)
    hsum]
  · ring
  · obtain ⟨q, hq, rfl⟩ := hR
    have hrc := isRegionConstant hι (CurvePair.isRegionConstant_of_isDomain hdom)
    rw [regionValue, dif_pos ⟨q, mem_connectedComponentIn hq⟩]
    exact (hrc q hq _ hs).trans (hrc q hq _ (Set.Nonempty.some_mem _)).symm

open Classical in
/-- **The index sum of the values at the corners of the larger pair** is four times the index,
when the ends are completed by common points where the domain is zero. -/
theorem indexSum_eq [CompactSpace S] [ConnectedSpace S] [Fintype P.Dart] {M : Set S}
    (hn : P.IsNice M) (hzero : ∀ q ∈ M, f q = 0)
    (hx : x ∈ torus (Q.circles false) ∩ torus (Q.circles true))
    (hy : y ∈ torus (Q.circles false) ∩ torus (Q.circles true))
    {x' y' : SymmetricProductSpace S d}
    (hx' : x' ∈ torus (P.circles false) ∩ torus (P.circles true))
    (hy' : y' ∈ torus (P.circles false) ∩ torus (P.circles true)) {r : Multiset S}
    (hxr : SymmetricProductSpace.points x' = r + SymmetricProductSpace.points x)
    (hyr : SymmetricProductSpace.points y' = r + SymmetricProductSpace.points y)
    (hr : ∀ p ∈ r, pointMeasureAt (P.circles false) (P.circles true) f p = 0) {μ : ℤ}
    (hμ : IsMaslovIndex (Q.circles false) (Q.circles true) φ μ) :
    DartMap.indexSum P.dartMap (P.vertexSet x') (P.vertexSet y') (P.dartValue f) = 4 * μ := by
  have hQ := CurvePair.isRegionConstant_of_isDomain hdom
  have hP := isRegionConstant hι hQ
  suffices hμ' : ((DartMap.indexSum P.dartMap (P.vertexSet x') (P.vertexSet y') (P.dartValue f) : ℤ)
      : ℚ) = 4 * (μ : ℚ) by exact_mod_cast hμ'
  have he := CurvePair.eulerMeasure_eq hn hP hzero
  have h1 := CurvePair.sum_vertexSet_eq hP hx'
  have h2 := CurvePair.sum_vertexSet_eq hP hy'
  have hsplit : ∀ {z : SymmetricProductSpace S d'} {z' : SymmetricProductSpace S d},
      z ∈ torus (Q.circles false) ∩ torus (Q.circles true) →
      SymmetricProductSpace.points z' = r + SymmetricProductSpace.points z →
      pointMeasure (P.circles false) (P.circles true) f z' =
        pointMeasure (Q.circles false) (Q.circles true) f z := fun {z z'} hz hzr => by
    rw [pointMeasure, pointMeasure, hzr, Multiset.map_add, Multiset.sum_add,
      Multiset.sum_eq_zero fun v hv => ?_, zero_add,
      Multiset.map_congr rfl fun p hp => (pointMeasureAt_eq hι hQ
        (CurvePair.mem_crossings_of_mem_points hz hp)).symm]
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hv
    exact hr p hp
  rw [DartMap.indexSum, Int.cast_add, Int.cast_add, maslovIndex_eq hι hdom hsmooth hx hy hμ,
    mul_add, mul_add, ← hsplit hx hxr, ← hsplit hy hyr]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · convert he.symm; rfl
  · convert h1
  · convert h2

open Classical in
/-- **Fewer curves in a nice pair.**  A non-negative domain of the smaller pair that is zero at
the marks and at the common points completing its ends is zero for index at most zero, and a
bigon or square for index one. -/
theorem eq_zero_or_polygon [CompactSpace S] [ConnectedSpace S] {M : Set S} (hn : P.IsNice M)
    (hM : M ⊆ P.off) (hcomp : ∀ c, ∀ q ∉ P.union c, ∃ w ∈ M,
      w ∈ connectedComponentIn (P.union c)ᶜ q)
    (hx : x ∈ torus (Q.circles false) ∩ torus (Q.circles true))
    (hy : y ∈ torus (Q.circles false) ∩ torus (Q.circles true))
    {x' y' : SymmetricProductSpace S d}
    (hx' : x' ∈ torus (P.circles false) ∩ torus (P.circles true))
    (hy' : y' ∈ torus (P.circles false) ∩ torus (P.circles true)) {r : Multiset S}
    (hxr : SymmetricProductSpace.points x' = r + SymmetricProductSpace.points x)
    (hyr : SymmetricProductSpace.points y' = r + SymmetricProductSpace.points y)
    (hr : ∀ p ∈ r, pointMeasureAt (P.circles false) (P.circles true) f p = 0)
    (hpos : ∀ q ∈ Q.off, 0 ≤ f q) (hzero : ∀ q ∈ M, f q = 0) {μ : ℤ}
    (hμ : IsMaslovIndex (Q.circles false) (Q.circles true) φ μ) (hμ1 : μ ≤ 1) :
    (∀ q ∈ Q.off, f q = 0) ∨ μ = 1 ∧
      (IsPolygonDomain (Q.circles false) (Q.circles true) 1 x y f ∨
        IsPolygonDomain (Q.circles false) (Q.circles true) 2 x y f) := by
  have : Fintype P.Dart := Fintype.ofFinite _
  have hQ := CurvePair.isRegionConstant_of_isDomain hdom
  have hP := isRegionConstant hι hQ
  -- the open regions of the smaller pair meet the complement of the larger
  have hdense : ∀ q ∈ Q.off, ∃ q' ∈ P.off, f q' = f q := fun q hq => by
    have hopen : IsOpen (connectedComponentIn Q.off q) := by
      have := ChartedSpace.locallyConnectedSpace ℂ S
      exact Q.isOpen_off.connectedComponentIn
    obtain ⟨q', hq'⟩ := P.dense_off.inter_open_nonempty _ hopen
      ⟨q, mem_connectedComponentIn hq⟩
    exact ⟨q', hq'.2, hQ q hq _ hq'.1⟩
  have hμi := indexSum_eq hι hdom hsmooth hn hzero hx hy hx' hy' hxr hyr hr hμ
  -- the domain on darts
  have hN : P.dartMap.IsNiceDomain (P.IsMarked M) (P.vertexSet x') (P.vertexSet y')
      (P.dartValue f) := by
    have hdef : ∀ p : P.Crossing,
        P.dartValue f (p, 1) + P.dartValue f (p, 3) - P.dartValue f (p, 0) - P.dartValue f (p, 2) =
          ((if (p : S) ∈ SymmetricProductSpace.points y' then 1 else 0) -
            (if (p : S) ∈ SymmetricProductSpace.points x' then 1 else 0) : ℤ) ∨
        P.dartValue f (p, 1) + P.dartValue f (p, 3) - P.dartValue f (p, 0) - P.dartValue f (p, 2) =
          -((if (p : S) ∈ SymmetricProductSpace.points y' then 1 else 0) -
            (if (p : S) ∈ SymmetricProductSpace.points x' then 1 else 0) : ℤ) := fun p => by
      rw [← CurvePair.count_points hy'.1, ← CurvePair.count_points hx'.1, hxr, hyr,
        Multiset.count_add, Multiset.count_add]
      push_cast
      have := dartValue_defect hι hdom hx hy p
      omega
    refine
      { faceConstant := hP.isFaceConstant
        nonneg := fun e => hpos _ (off_subset hι (P.cornerPoint_mem_off e))
        zero_of_marked := fun e he => ?_
        nice := fun e he => hn.square_or_bigon he
        eq_zero_of_no_jump := fun c g hg hgW hjump =>
          hn.eq_zero_of_no_jump hM (hcomp (!c)) hg hgW hjump
        fst_rot := fun e => Iff.rfl
        snd_rot := fun e => Iff.rfl
        fst_line := CurvePair.exists_east_mem_vertexSet hx'
        snd_line := CurvePair.exists_east_mem_vertexSet hy'
        fst_unique := CurvePair.atVertex_of_mem_vertexSet hx'
        snd_unique := CurvePair.atVertex_of_mem_vertexSet hy'
        balanced := ?_
        defect := ?_ }
    · obtain ⟨q, hq, hqM⟩ := not_disjoint_iff.1 he
      rw [CurvePair.dartValue, ← hP _ (P.cornerPoint_mem_off e) _ hq, hzero q hqM]
    · rintro ⟨p, j⟩ hxy
      have h := hdef p
      simp only [CurvePair.vertexSet] at hxy
      simp only [hxy, sub_self, neg_zero, or_self] at h
      simp only [DartMap.Balanced, CurvePair.dartMap_rot]
      rcases Manifold3.quarter_cases j with rfl | rfl | rfl | rfl <;>
        simp only [show (0 : ZMod 4) + 1 = 1 from rfl, show (1 : ZMod 4) + 1 = 2 from rfl,
          show (2 : ZMod 4) + 1 = 3 from rfl, show (3 : ZMod 4) + 1 = 0 from rfl] <;> omega
    · rintro ⟨p, j⟩ hxy
      have h := hdef p
      simp only [CurvePair.vertexSet] at hxy
      have h1 : ((if (p : S) ∈ SymmetricProductSpace.points y' then (1 : ℤ) else 0) -
          (if (p : S) ∈ SymmetricProductSpace.points x' then 1 else 0)) = 1 ∨
        ((if (p : S) ∈ SymmetricProductSpace.points y' then (1 : ℤ) else 0) -
          (if (p : S) ∈ SymmetricProductSpace.points x' then 1 else 0)) = -1 := by
        split_ifs with a b b
        · exact absurd (iff_of_true b a) hxy
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd (iff_of_false b a) hxy
      simp only [CurvePair.dartMap_rot]
      rcases Manifold3.quarter_cases j with rfl | rfl | rfl | rfl <;>
        simp only [show (0 : ZMod 4) + 1 = 1 from rfl, show (1 : ZMod 4) + 1 = 2 from rfl,
          show (2 : ZMod 4) + 1 = 3 from rfl, show (3 : ZMod 4) + 1 = 0 from rfl] <;> omega
  rcases hμ1.lt_or_eq with hlt | rfl
  · refine .inl fun q hq => ?_
    obtain ⟨q', hq', he⟩ := hdense q hq
    rw [← he]
    have h0 : P.dartValue f = 0 := by
      by_contra hne
      have := hN.two_le_indexSum hne
      omega
    by_cases hd : Disjoint (P.regionOf q') M
    · obtain ⟨a, ha⟩ := hn.exists_corner hq' hd
      rw [← hP q' hq' _ (P.cornerPoint_mem_regionOf_iff.2 ha)]
      exact congrFun h0 a
    · obtain ⟨v, hv, hvM⟩ := not_disjoint_iff.1 hd
      rw [← hP q' hq' _ hv, hzero v hvM]
  · refine .inr ⟨rfl, ?_⟩
    obtain ⟨n, hn12, hval, hhom, hcorners, hno, hint⟩ :=
      CurvePair.polygon_of_indexSum_eq_four hn hP hzero hx' hy' hN (by omega)
    -- the same set for the smaller pair
    have hset : closure {q ∈ Q.off | f q = 1} = closure {q ∈ P.off | f q = 1} := by
      refine subset_antisymm (closure_minimal ?_ isClosed_closure)
        (closure_mono fun q hq => ⟨off_subset hι hq.1, hq.2⟩)
      rintro q ⟨hq, hq1⟩
      have := ChartedSpace.locallyConnectedSpace ℂ S
      have hR : IsOpen (connectedComponentIn Q.off q) := Q.isOpen_off.connectedComponentIn
      refine mem_closure_iff.2 fun O hO hqO => ?_
      obtain ⟨v, hv⟩ := P.dense_off.inter_open_nonempty _ (hO.inter hR)
        ⟨q, hqO, mem_connectedComponentIn hq⟩
      exact ⟨v, hv.1.1, hv.2, (hQ q hq _ hv.1.2).trans hq1⟩
    have hcross : ∀ p, IsCrossing (P.circles false) (P.circles true) p →
        pointMeasureAt (P.circles false) (P.circles true) f p = 1 / 4 →
        p ∈ Q.crossings := fun p hp hp4 => by
      by_contra hc
      set g : ZMod 4 → ℤ := fun j => P.dartValue f (⟨p, P.isCrossing_iff.1 hp⟩, j) with hg
      rw [CurvePair.pointMeasureAt_eq hP ⟨p, P.isCrossing_iff.1 hp⟩,
        show (∑ j : ZMod 4, P.dartValue f (⟨p, P.isCrossing_iff.1 hp⟩, j)) =
          g 0 + g 1 + g 2 + g 3 from Fin.sum_univ_four g] at hp4
      have h4 : ((g 0 + g 1 + g 2 + g 3 : ℤ) : ℚ) = 1 := by linarith
      have h4' : g 0 + g 1 + g 2 + g 3 = 1 := by exact_mod_cast h4
      rcases dartValue_pairs hι hQ ⟨p, P.isCrossing_iff.1 hp⟩ hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        simp only [hg] at h4' <;> omega
    have hiff : {p | IsCrossing (Q.circles false) (Q.circles true) p ∧
        pointMeasureAt (Q.circles false) (Q.circles true) f p = 1 / 4} =
        {p | IsCrossing (P.circles false) (P.circles true) p ∧
          pointMeasureAt (P.circles false) (P.circles true) f p = 1 / 4} := by
      ext p
      refine ⟨fun ⟨hp, hp4⟩ => ⟨P.isCrossing_iff.2 (crossings_subset hι (Q.isCrossing_iff.1 hp)),
        pointMeasureAt_eq hι hQ (Q.isCrossing_iff.1 hp) ▸ hp4⟩, fun ⟨hp, hp4⟩ =>
        ⟨Q.isCrossing_iff.2 (hcross p hp hp4), ?_⟩⟩
      rw [pointMeasureAt_eq hι hQ (hcross p hp hp4), hp4]
    have hpoly : IsPolygonDomain (Q.circles false) (Q.circles true) n x y f := by
      refine ⟨⟨φ, hdom⟩, fun q hq => ?_, ?_, hiff ▸ hcorners, fun p hp => ?_, fun p hp => ?_⟩
      · obtain ⟨q', hq', he⟩ := hdense q hq
        exact he ▸ hval q' hq'
      · change Nonempty (↥(closure {q ∈ Q.off | f q = 1}) ≃ₜ _)
        rw [hset]
        exact hhom
      · have hpQ := Q.isCrossing_iff.1 hp
        rw [pointMeasureAt_eq hι hQ hpQ]
        exact hno p (P.isCrossing_iff.2 (crossings_subset hι hpQ))
      · change p ∉ interior (closure {q ∈ Q.off | f q = 1})
        rw [hset]
        refine hint p ?_
        rw [hxr, hyr]
        exact hp.imp (fun h => Multiset.mem_add.2 (.inr h)) fun h => Multiset.mem_add.2 (.inr h)
    rcases hn12 with rfl | rfl
    exacts [.inl hpoly, .inr hpoly]

end FloerTheory.BorderedUniqueness.Subfamily

end
