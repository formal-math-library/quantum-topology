/-
Further points which count the points of generators at the short crossings.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Closing.Corners
import Canon.Lemmas.FloerAnalysis.HS.DomainCorners
import Canon.Lemmas.FurtherProofs.TautFoliation.Comparison.Proofs.TwoDiagrams
import Canon.Lemmas.FurtherProofs.TautFoliation.Comparison.Rims
import Canon.Lemmas.FurtherProofs.TautFoliation.SeveralPoints.Marks
import Canon.Lemmas.FurtherProofs.TautFoliation.SeveralPoints.Proofs.BalancedPoints

/-!
# Marks near the short crossings

At a short crossing the alternating sum of the values of a domain in the four quarters counts the
points of the two generators, and one of the quarters lies in the region of the basepoint.  So
points in the three other quarters count the common points with the states of the short crossings.
Further points on lines between the pieces of the surface make the whole set balanced.  The same
points serve for two diagrams on one surface that look alike near the short crossings.

## Main definitions

* `FurtherProofs.TautFoliation.Rims.quarter`: the quarters at a short crossing.

## Main results

* `FurtherProofs.TautFoliation.Rims.sub_sub_eq`: the values of a domain at a short crossing.
* `FurtherProofs.TautFoliation.exists_marks_of_rims`: marks on two diagrams.
-/

noncomputable section

open Set HeegaardFloer FloerAnalysis SymmetricProductSpace
open Canon.Sutured.FilledFlow.Reading (quarterValue apply_eq_quarterValue)
open scoped Topology Manifold ContDiff

namespace FurtherProofs.TautFoliation

variable {D : PointedDiagram} {L : Type*} (R : Rims D L)

namespace Rims

/-- The quarter at a short crossing on which the coordinates have the signs of `s` and `t`, the
first one counted from the side of the region of the basepoint. -/
def quarter (b : Bool) (l : L) (s t : ℝ) : Set D.Surface :=
  (R.chart b l).source ∩ R.chart b l ⁻¹' {z | 0 < s * (side b * z.re) ∧ 0 < t * z.im}

/-- The quarters are open. -/
theorem isOpen_quarter (b : Bool) (l : L) (s t : ℝ) : IsOpen (R.quarter b l s t) :=
  (R.chart b l).isOpen_inter_preimage <| IsOpen.and
    (isOpen_lt (f := fun _ : ℂ => (0 : ℝ)) continuous_const (by fun_prop))
      (isOpen_lt (f := fun _ : ℂ => (0 : ℝ)) continuous_const (by fun_prop))

/-- The quarters come up to the crossing. -/
theorem mem_closure_quarter (b : Bool) (l : L) {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) :
    R.point b l ∈ closure (R.quarter b l s t) := by
  have hΨ := R.isStraightening b l
  have h0 : (0 : ℂ) ∈ (R.chart b l).target := hΨ.target_eq ▸ Metric.mem_ball_self one_pos
  have hp : R.point b l = (R.chart b l).symm 0 := by
    rw [← hΨ.map_self, (R.chart b l).left_inv hΨ.mem_source]
  have hside : side b * side b = 1 := by cases b <;> simp [side]
  set u : ℝ → ℂ := fun r => ⟨r * (s * side b), r * t⟩
  have hu : Filter.Tendsto u (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous u := Complex.equivRealProdCLM.symm.continuous.comp
      (f := fun r : ℝ => (r * (s * side b), r * t)) (by fun_prop)
    exact (h.tendsto' 0 0 (by simp [u, Complex.ext_iff])).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto (f := fun r => (R.chart b l).symm (u r)) (b := 𝓝[>] (0 : ℝ))
    (hp ▸ ((R.chart b l).continuousAt_symm h0).tendsto.comp hu) ?_
  filter_upwards [hu.eventually ((R.chart b l).open_target.mem_nhds h0), self_mem_nhdsWithin]
    with r hr hr0
  refine ⟨(R.chart b l).map_target hr, ?_⟩
  have hr0 : 0 < r := hr0
  rw [mem_preimage, (R.chart b l).right_inv hr]
  constructor
  · have h : s * (side b * (r * (s * side b))) = r * s ^ 2 * (side b * side b) := by ring
    simp only [u, h, hside]
    positivity
  · have h : t * (r * t) = r * t ^ 2 := by ring
    simp only [u, h]
    positivity

/-- The quarters are not empty. -/
theorem nonempty_quarter (b : Bool) (l : L) {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) :
    (R.quarter b l s t).Nonempty :=
  closure_nonempty_iff.1 ⟨_, R.mem_closure_quarter b l hs ht⟩

/-- One quarter lies in the region of the basepoint. -/
theorem mem_baseRegion {b : Bool} {l : L} {p : D.Surface} (hp : p ∈ R.quarter b l 1 (-1)) :
    p ∈ baseRegion D (R.disc l) :=
  (R.mem_baseRegion_iff b l p hp.1).2 ⟨by linarith [hp.2.2], by linarith [hp.2.1]⟩

open Classical in
/-- The height of a generator over the states of the empty and of the full set. -/
theorem height_state [Fintype L] (y : SymmetricProductSpace D.Surface D.d) :
    height (R.state ∅).1 (R.state Finset.univ).1 y =
      ∑ c : Bool × L, cond c.1 (-1) 1 * ((points y).count (R.point c.1 c.2) : ℤ) := by
  have h : ∀ A b, (∀ l, (b = true ↔ R.disc l ∈ A)) →
      (common (R.state A).1 y : ℤ) = ∑ l, ((points y).count (R.point b l) : ℤ) := fun A b hA => by
    rw [common, state, points_mk, Multiset.map_coe, Multiset.sum_coe, List.map_ofFn, List.sum_ofFn]
    push_cast
    refine (Fintype.sum_equiv R.low _ _ fun l => ?_).symm
    rw [Function.comp_apply, (R.statePoint_eq_iff (A := A) (i := R.low l)).2 ⟨rfl, hA l⟩]
  rw [height, h ∅ false (by simp), h Finset.univ true (by simp), Fintype.sum_prod_type]
  simp [Finset.sum_neg_distrib, sub_eq_neg_add]

open Classical in
/-- **The values of a domain at a short crossing.** -/
theorem sub_sub_eq {y v : D.Generator} {f : D.Surface → ℤ} (hf : HasDomain D y v f)
    (h0 : ∀ m, f (D.w m) = 0) (b : Bool) (l : L) {p q r : D.Surface}
    (hp : p ∈ R.quarter b l (-1) 1) (hq : q ∈ R.quarter b l (-1) (-1))
    (hr : r ∈ R.quarter b l 1 1) :
    f p - f q - f r = cond b (-1) 1 * (((points y.1).count (R.point b l) : ℤ) -
      (points v.1).count (R.point b l)) := by
  obtain ⟨φ, hφ⟩ := hf
  set Ψ := R.chart b l
  have hΨ : IsStraightening 1 (R.point b l) Ψ := R.isStraightening b l
  have hax : ∀ x ∈ Ψ.source, (x ∈ ⋃ k, range (D.lower k) ↔ (Ψ x).im = 0) ∧
      (x ∈ ⋃ k, range (D.upper k) ↔ (Ψ x).re = 0) := fun x hx =>
    ⟨R.mem_lower_iff b l x hx, R.mem_upper_iff b l x hx⟩
  have hreg : ∀ x ∉ (⋃ k, range (D.lower k)) ∪ ⋃ k, range (D.upper k), ∀ x' ∈
      connectedComponentIn ((⋃ k, range (D.lower k)) ∪ ⋃ k, range (D.upper k))ᶜ x, f x' = f x :=
    fun x hx x' hx' => (HasDomain.isRegionConstant ⟨φ, hφ⟩) x hx x' hx'
  have hsum := (hφ.hasCorners D.isCurveFamily_lower D.isCurveFamily_upper
    D.crosses).alternatingSum_eq hreg (p := R.point b l) ⟨mem_iUnion.2 ⟨_, (R.point_mem b l).1⟩,
      mem_iUnion.2 ⟨_, (R.point_mem b l).2⟩⟩ one_ne_zero hΨ hax
  have hval : ∀ {s t : ℝ} {p : D.Surface}, p ∈ R.quarter b l s t →
      f p = quarterValue f Ψ (decide (0 < (Ψ p).re)) (decide (0 < (Ψ p).im)) := fun {s t p} hp =>
    apply_eq_quarterValue hreg hΨ hax hp.1 (fun h => by
      have h1 := hp.2.1
      rw [h, mul_zero, mul_zero] at h1
      exact lt_irrefl _ h1) fun h => by
        have h1 := hp.2.2
        rw [h, mul_zero] at h1
        exact lt_irrefl _ h1
  obtain ⟨o, ho⟩ := R.nonempty_quarter b l (s := 1) (t := -1) one_ne_zero (by norm_num)
  have ho0 : f o = 0 := by
    rw [HasDomain.apply_eq ⟨φ, hφ⟩ (R.mem_baseRegion ho), h0]
  rw [hval ho] at ho0
  rw [hval hp, hval hq, hval hr]
  have hneg : ∀ {r : ℝ}, 0 < -r → decide (0 < r) = false := fun h =>
    decide_eq_false (not_lt.2 (neg_pos.1 h).le)
  have h1 := hp.2
  have h2 := hq.2
  have h3 := hr.2
  have h4 := ho.2
  cases b <;> simp only [side, cond_true, cond_false, one_mul, neg_mul, neg_neg] at h1 h2 h3 h4
  · rw [decide_eq_true h1.1, decide_eq_true h1.2, decide_eq_true h2.1, hneg h2.2, hneg h3.1,
      decide_eq_true h3.2]
    rw [hneg h4.1, hneg h4.2] at ho0
    simp only [quarterValue, CornerChart.alternatingSum, Bool.false_eq_true, if_true, if_false,
      cond_false] at *
    linarith
  · rw [hneg h1.1, decide_eq_true h1.2, hneg h2.1, hneg h2.2, decide_eq_true h3.1,
      decide_eq_true h3.2]
    rw [decide_eq_true h4.1, hneg h4.2] at ho0
    simp only [quarterValue, CornerChart.alternatingSum, Bool.false_eq_true, if_true, if_false,
      cond_true] at *
    linarith

/-- The points on one side of a line in a straightening chart lie in one piece. -/
theorem mem_connectedComponentIn_of_side {P : D.Surface}
    {Ψ : OpenPartialHomeomorph D.Surface ℂ} (hΨ : IsStraightening 1 P Ψ) (Λ : ℂ →L[ℝ] ℝ)
    {A : Set D.Surface} (hA : ∀ x ∈ Ψ.source, x ∈ A → Λ (Ψ x) = 0) {o p : D.Surface}
    (ho : o ∈ Ψ.source) (ho' : 0 < Λ (Ψ o)) (hp : p ∈ Ψ.source) (hp' : 0 < Λ (Ψ p)) :
    p ∈ connectedComponentIn Aᶜ o := by
  have hpre : IsPreconnected (Ψ.symm '' (Metric.ball 0 1 ∩ {z | 0 < Λ z})) :=
    ((convex_ball 0 1).inter (convex_halfSpace_gt Λ.toLinearMap.isLinear 0)).isPreconnected.image _
      (Ψ.continuousOn_symm.mono (hΨ.target_eq ▸ inter_subset_left))
  have hmem : ∀ {x}, x ∈ Ψ.source → 0 < Λ (Ψ x) → x ∈ Ψ.symm '' (Metric.ball 0 1 ∩ {z | 0 < Λ z}) :=
    fun {x} hx hx' => ⟨Ψ x, ⟨hΨ.target_eq ▸ Ψ.map_source hx, hx'⟩, Ψ.left_inv hx⟩
  refine hpre.subset_connectedComponentIn (hmem ho ho') ?_ (hmem hp hp')
  rintro _ ⟨z, ⟨hz, hz'⟩, rfl⟩ h
  have ht : z ∈ Ψ.target := hΨ.target_eq ▸ hz
  have h1 := hA _ (Ψ.map_target ht) h
  rw [Ψ.right_inv ht] at h1
  exact hz'.ne' h1

/-- On the side of the region a neighbourhood lies in the lower piece of the basepoint. -/
theorem mem_lower_piece (b : Bool) (l : L) {p : D.Surface} (hp : p ∈ (R.chart b l).source)
    (him : (R.chart b l p).im < 0) :
    p ∈ connectedComponentIn (Manifold3.circleSet D.lower)ᶜ (D.w (R.disc l)) := by
  obtain ⟨o, ho⟩ := R.nonempty_quarter b l (s := 1) (t := -1) one_ne_zero (by norm_num)
  have h4 : o ∈ connectedComponentIn (Manifold3.circleSet D.lower)ᶜ (D.w (R.disc l)) :=
    isPreconnected_connectedComponentIn.subset_connectedComponentIn (w_mem_baseRegion _)
      ((connectedComponentIn_subset _ _).trans (compl_subset_compl.2 subset_union_left))
        (R.mem_baseRegion ho)
  rw [connectedComponentIn_eq h4]
  refine mem_connectedComponentIn_of_side (R.isStraightening b l) (-Complex.imCLM)
    (fun x hx h => ?_) ho.1 ?_ hp ?_
  · simpa using (R.mem_lower_iff b l x hx).1 h
  · simpa using ho.2.2
  · simpa using him

/-- On the side of the region a neighbourhood lies in the upper piece of the basepoint. -/
theorem mem_upper_piece (b : Bool) (l : L) {p : D.Surface} (hp : p ∈ (R.chart b l).source)
    (hre : 0 < side b * (R.chart b l p).re) :
    p ∈ connectedComponentIn (Manifold3.circleSet D.upper)ᶜ (D.w (R.disc l)) := by
  obtain ⟨o, ho⟩ := R.nonempty_quarter b l (s := 1) (t := -1) one_ne_zero (by norm_num)
  have h4 : o ∈ connectedComponentIn (Manifold3.circleSet D.upper)ᶜ (D.w (R.disc l)) :=
    isPreconnected_connectedComponentIn.subset_connectedComponentIn (w_mem_baseRegion _)
      ((connectedComponentIn_subset _ _).trans (compl_subset_compl.2 subset_union_right))
        (R.mem_baseRegion ho)
  rw [connectedComponentIn_eq h4]
  refine mem_connectedComponentIn_of_side (R.isStraightening b l) (side b • Complex.reCLM)
    (fun x hx h => ?_) ho.1 ?_ hp ?_
  · simp [(R.mem_upper_iff b l x hx).1 h]
  · simpa using ho.2.1
  · simpa using hre

/-- A function that is constant on the regions is constant on a quarter. -/
theorem apply_eq {f : D.Surface → ℤ} (hf : (Cells.cellPair D).IsRegionConstant f) {b : Bool} {l : L}
    {s t : ℝ} {p q : D.Surface} (hp : p ∈ R.quarter b l s t) (hq : q ∈ R.quarter b l s t) :
    f p = f q := by
  have hax : ∀ x ∈ (R.chart b l).source, (x ∈ ⋃ k, range (D.lower k) ↔ (R.chart b l x).im = 0) ∧
      (x ∈ ⋃ k, range (D.upper k) ↔ (R.chart b l x).re = 0) := fun x hx =>
    ⟨R.mem_lower_iff b l x hx, R.mem_upper_iff b l x hx⟩
  have hval : ∀ {p}, p ∈ R.quarter b l s t → f p = quarterValue f (R.chart b l)
      (decide (0 < (R.chart b l p).re)) (decide (0 < (R.chart b l p).im)) := fun {p} hp =>
    apply_eq_quarterValue (fun x hx x' hx' => hf x hx x' hx') (R.isStraightening b l) hax hp.1
      (right_ne_zero_of_mul (right_ne_zero_of_mul hp.2.1.ne')) (right_ne_zero_of_mul hp.2.2.ne')
  have hpos : ∀ {c x y : ℝ}, 0 < c * x → 0 < c * y → 0 < x → 0 < y := fun hx hy h =>
    (mul_pos_iff_of_pos_left (pos_of_mul_pos_left hx h.le)).1 hy
  have h1 := hp.2.1
  have h2 := hq.2.1
  rw [← mul_assoc] at h1 h2
  rw [hval hp, hval hq, decide_eq_decide.2 ⟨hpos h1 h2, hpos h2 h1⟩,
    decide_eq_decide.2 ⟨hpos hp.2.2 hq.2.2, hpos hq.2.2 hp.2.2⟩]

end Rims

/-- **Marks on two diagrams** that look alike on a part `W` of the surface which contains the short
crossings.  Let `r` join the two basepoints of every line in `W` that is used, from the lower to the
upper piece, and let every such line lie on a closed path of lines.  Then there are points in `W` of
total multiplicity zero on periodic domains which count, for both diagrams, the common points with
the first and with the second short crossings. -/
theorem exists_marks_of_rims {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} (hD : D.IsDiagramOf o)
    (hM : ∀ u : C(M, Circle), Bruschlinsky.IsNull u) [Fintype L] {D' : PointedDiagram}
    (R' : Rims D' L) (e : D.Surface ≃ₜ D'.Surface) {W : Set D.Surface} (hW : IsOpen W)
    (hoff : ∀ p ∈ W, p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) →
      e p ∈ offCurves (range ∘ D'.lower) (range ∘ D'.upper))
    (hchart : ∀ b l, ∀ᶠ p in 𝓝 (R.point b l), p ∈ W ∧
      ∀ s t, p ∈ R.quarter b l s t → e p ∈ R'.quarter b l s t)
    {r : Fin D.k → Fin D.k → Prop} (hr : ∀ i j, r i j → Relation.ReflTransGen r j i)
    (hline : ∀ i j, r i j → ∃ p ∈ W,
      p ∈ connectedComponentIn (Manifold3.circleSet D.lower)ᶜ (D.w i) ∧
        p ∈ connectedComponentIn (Manifold3.circleSet D.upper)ᶜ (D.w j))
    (hrim : ∀ b l, ∃ i j, r i (R.disc l) ∧ r (R.disc l) j ∧ ∀ᶠ p in 𝓝 (R.point b l),
      (0 < (R.chart b l p).im →
        p ∈ connectedComponentIn (Manifold3.circleSet D.lower)ᶜ (D.w i)) ∧
      (side b * (R.chart b l p).re < 0 →
        p ∈ connectedComponentIn (Manifold3.circleSet D.upper)ᶜ (D.w j)))
    {m : ℕ} (hm : 0 < m) :
    ∃ z : Finset D.Surface,
      (∀ p ∈ z, p ∈ W ∧ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper)) ∧
      D.VanishesOnPeriodic z ∧ HasHeights D z m (R.state ∅) (R.state Finset.univ) ∧
      HasHeights D' (z.map e.toEquiv.toEmbedding) m (R'.state ∅) (R'.state Finset.univ) := by
  classical
  have hS : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  have hinf : ∀ {V : Set D.Surface}, IsOpen V → V.Nonempty → V.Infinite := fun {V} hV ⟨y, hy⟩ => by
    have := FloerAnalysis.INV.neBot_punctured y
    exact infinite_of_mem_nhds y (hV.mem_nhds hy)
  set low : Fin D.k → Set D.Surface := fun i =>
    connectedComponentIn (Manifold3.circleSet D.lower)ᶜ (D.w i)
  set up : Fin D.k → Set D.Surface := fun i =>
    connectedComponentIn (Manifold3.circleSet D.upper)ᶜ (D.w i)
  have hpiece : ∀ {A : Fin D.d → Set D.Surface}, (∀ i, IsClosed (A i)) → ∀ p,
      IsOpen (connectedComponentIn (⋃ i, A i)ᶜ p) := fun hA p =>
    (isClosed_iUnion_of_finite hA).isOpen_compl.connectedComponentIn
  have hopen : ∀ i j, IsOpen (W ∩ (low i ∩ up j)) := fun i j => hW.inter
    ((hpiece (fun i => (D.isClosed_circles i).1) _).inter
      (hpiece (fun i => (D.isClosed_circles i).2) _))
  have hO : ∀ {i j p}, p ∈ low i ∩ up j → p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) :=
    fun {i j p} hp h => h.elim (connectedComponentIn_subset _ _ hp.1)
      (connectedComponentIn_subset _ _ hp.2)
  choose! P hPW hPl hPu using hline
  choose a c ha hc hac using hrim
  choose N hN hNo hPN using fun k : Bool × L =>
    eventually_nhds_iff.1 ((hchart k.1 k.2).and (hac k.1 k.2))
  have hne : ∀ k {s t : ℝ}, s ≠ 0 → t ≠ 0 → (N k ∩ R.quarter k.1 k.2 s t).Nonempty :=
    fun k s t hs ht => mem_closure_iff.1 (R.mem_closure_quarter k.1 k.2 hs ht) _ (hNo k) (hPN k)
  have hqi : ∀ k {s t : ℝ}, s ≠ 0 → t ≠ 0 → (N k ∩ R.quarter k.1 k.2 s t).Infinite :=
    fun k s t hs ht => hinf ((hNo k).inter (R.isOpen_quarter _ _ _ _)) (hne k hs ht)
  -- the pieces of the four quarters
  have hq : ∀ k {s t : ℝ} {p}, p ∈ N k ∩ R.quarter k.1 k.2 s t → p ∈ W ∧
      (t = 1 → p ∈ low (a k.1 k.2)) ∧ (t = -1 → p ∈ low (R.disc k.2)) ∧
        (s = 1 → p ∈ up (R.disc k.2)) ∧ (s = -1 → p ∈ up (c k.1 k.2)) :=
    fun k s t p ⟨hp, hps, h1, h2⟩ => by
      obtain ⟨h3, h4⟩ := hN k p hp
      refine ⟨h3.1, ?_, ?_, ?_, ?_⟩ <;> rintro rfl
      · exact h4.1 (by linarith)
      · exact R.mem_lower_piece _ _ hps (by linarith)
      · exact R.mem_upper_piece _ _ hps (by linarith)
      · exact h4.2 (by linarith)
  obtain ⟨z, hz, hbal, hsum⟩ := exists_marks_of_crossings hr (i := fun k : Bool × L => R.disc k.2)
    (a := fun k => a k.1 k.2) (b := fun k => c k.1 k.2) (fun k => ha _ _) (fun k => hc _ _) hm
    (Q := fun i j => W ∩ (low i ∩ up j))
    (line := fun i j => connectedComponentIn (W ∩ (low i ∩ up j)) (P i j))
    (fun i j h => ⟨hinf (hopen i j).connectedComponentIn ⟨_, mem_connectedComponentIn
      ⟨hPW i j h, hPl i j h, hPu i j h⟩⟩, connectedComponentIn_subset _ _⟩)
    (out := fun k => N k ∩ R.quarter k.1 k.2 (-1) 1)
    (top := fun k => N k ∩ R.quarter k.1 k.2 (-1) (-1))
    (bot := fun k => N k ∩ R.quarter k.1 k.2 1 1)
    (fun k => ⟨hqi k (by norm_num) one_ne_zero, fun p hp => ⟨(hq k hp).1, (hq k hp).2.1 rfl,
      (hq k hp).2.2.2.2 rfl⟩⟩)
    (fun k => ⟨hqi k (by norm_num) (by norm_num), fun p hp => ⟨(hq k hp).1, (hq k hp).2.2.1 rfl,
      (hq k hp).2.2.2.2 rfl⟩⟩)
    (fun k => ⟨hqi k one_ne_zero one_ne_zero, fun p hp => ⟨(hq k hp).1, (hq k hp).2.1 rfl,
      (hq k hp).2.2.2.1 rfl⟩⟩)
  have hzO : ∀ p ∈ z, p ∈ W ∧ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) := fun p hp => by
    obtain ⟨i, j, h1, h2⟩ := hz p hp
    exact ⟨h1, hO h2⟩
  have key : ∀ {D'' : PointedDiagram} (R'' : Rims D'' L) {g : D.Surface → D''.Surface},
      Continuous g → (∀ k s t, ∀ p ∈ N k ∩ R.quarter k.1 k.2 s t, g p ∈ R''.quarter k.1 k.2 s t) →
      (∀ p ∈ W, p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) →
        g p ∈ offCurves (range ∘ D''.lower) (range ∘ D''.upper)) →
      ∀ (y v : D''.Generator) (f : D''.Surface → ℤ), HasDomain D'' y v f →
      (∀ m, f (D''.w m) = 0) → ∑ p ∈ z, f (g p) ≡
        height (R''.state ∅).1 (R''.state Finset.univ).1 y.1 -
          height (R''.state ∅).1 (R''.state Finset.univ).1 v.1 [ZMOD m] := by
    intro D'' R'' g hgc hgq hgo y v f hf h0
    choose p₁ hp₁ using fun k => hne k (s := -1) (t := 1) (by norm_num) one_ne_zero
    choose p₂ hp₂ using fun k => hne k (s := -1) (t := -1) (by norm_num) (by norm_num)
    choose p₃ hp₃ using fun k => hne k (s := 1) (t := 1) one_ne_zero one_ne_zero
    have hc := hf.isRegionConstant
    refine (hsum (f ∘ g) (fun k => f (g (p₁ k))) (fun k => f (g (p₂ k))) (fun k => f (g (p₃ k)))
      (fun k => ⟨fun p hp => R''.apply_eq hc (hgq _ _ _ _ hp) (hgq _ _ _ _ (hp₁ k)),
        fun p hp => R''.apply_eq hc (hgq _ _ _ _ hp) (hgq _ _ _ _ (hp₂ k)),
        fun p hp => R''.apply_eq hc (hgq _ _ _ _ hp) (hgq _ _ _ _ (hp₃ k))⟩)
      fun i j hij p hp q hq => ?_).trans (congrArg (· % (m : ℤ)) ?_)
    · have hsub := (connectedComponentIn_subset (W ∩ (low i ∩ up j)) (P i j))
      have h1 : g q ∈ connectedComponentIn (offCurves (range ∘ D''.lower) (range ∘ D''.upper))
          (g p) := by
        refine IsPreconnected.subset_connectedComponentIn
          (isPreconnected_connectedComponentIn.image g hgc.continuousOn) ⟨p, hp, rfl⟩ ?_
          ⟨q, hq, rfl⟩
        rintro _ ⟨x, hx, rfl⟩
        exact hgo x (hsub hx).1 (hO (hsub hx).2)
      exact (hc _ (hgo p (hsub hp).1 (hO (hsub hp).2)) _ h1).symm
    · rw [R''.height_state, R''.height_state, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← mul_sub, ← R''.sub_sub_eq hf h0 k.1 k.2 (hgq _ _ _ _ (hp₁ k)) (hgq _ _ _ _ (hp₂ k))
        (hgq _ _ _ _ (hp₃ k))]
  have hlow : ∀ {i v p}, p ∈ low i → p ∈ low v → i = v := fun {i v p} hi hv =>
    (D.lower_component p (connectedComponentIn_subset _ _ hi)).unique
      (connectedComponentIn_eq hi ▸ mem_connectedComponentIn fun h => D.w_notMem i (.inl h))
      (connectedComponentIn_eq hv ▸ mem_connectedComponentIn fun h => D.w_notMem v (.inl h))
  have hup : ∀ {i v p}, p ∈ up i → p ∈ up v → i = v := fun {i v p} hi hv =>
    (D.upper_component p (connectedComponentIn_subset _ _ hi)).unique
      (connectedComponentIn_eq hi ▸ mem_connectedComponentIn fun h => D.w_notMem i (.inr h))
      (connectedComponentIn_eq hv ▸ mem_connectedComponentIn fun h => D.w_notMem v (.inr h))
  refine ⟨z, hzO, vanishesOnPeriodic_of_card_eq hD hM (fun p hp => (hzO p hp).2)
    (hbal low up fun i j p hp v => ⟨⟨hlow hp.2.1, fun h => h ▸ hp.2.1⟩, ⟨hup hp.2.2,
      fun h => h ▸ hp.2.2⟩⟩), key R continuous_id (fun _ _ _ _ hp => hp.2) fun _ _ h => h,
    fun y v f hf h0 => ?_⟩
  rw [Finset.sum_map]
  exact key R' e.continuous (fun k s t p hp => (hN k p hp.1).1.2 s t hp.2) hoff y v f hf h0

end FurtherProofs.TautFoliation

end
