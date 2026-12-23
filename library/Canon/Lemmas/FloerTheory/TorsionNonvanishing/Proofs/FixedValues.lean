/-
The values of functions with short arcs of jumps outside the windings are bounded.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.ArcFunction
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.ArcWindings
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Generators
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.ArcBound
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.DiscStep
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.WindingField
import Canon.Lemmas.FloerAnalysis.CLS.ClassFromDomainOne
import Canon.Lemmas.FloerAnalysis.SpinPairing.EulerField

/-!
# The values outside the windings

A function which is one on the windings of a set of directions composes with each circle of a
winding as with the circle before the twist.  So its angle grows along the circles by a constant
times one more than the change of the parameter, whatever the number of turns.  With the step of
a small disc outside the windings this bounds the difference of the values of a function with
short arcs of jumps at two points of the disc, and, the surface without the windings being
connected, its value at each fixed point there.

## Main results

* `FloerTheory.TorsionNonvanishing.exists_angle_growth`: angles along graphs in a strip.
* `FloerTheory.TorsionNonvanishing.WindFrame.exists_step_bound`: two points of a small disc.
* `FloerTheory.TorsionNonvanishing.WindFrame.exists_difference_bound`: two points of a connected
  open set.
* `FloerTheory.TorsionNonvanishing.WindFrame.exists_value_bound`: the values.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter Metric HeegaardFloer HeegaardFloer.CurveFamily Manifold3

noncomputable section

namespace FloerTheory.TorsionNonvanishing

open FloerAnalysis FloerAnalysis.Surgery HeegaardFloer.ModelDisk PoleDegree
open FloerAnalysis.Isotopy (IsBand)

/-- On a periodic strip a function without zeros has along all graphs an angle that grows at most
linearly, with one constant. -/
theorem exists_angle_growth {S : Type*} [TopologicalSpace S] {f : S → ℂ} {G : ℝ × ℝ → S}
    (hG : Continuous G) (hper : ∀ θ y, G (θ + 2 * π, y) = G (θ, y)) {w : ℝ} (hw : 0 < w)
    (hf : ∀ p : ℝ × ℝ, |p.2| ≤ w → ContinuousAt f (G p) ∧ f (G p) ≠ 0) :
    ∃ K : ℝ, ∀ y : ℝ → ℝ, Continuous y → (∀ θ, |y θ| ≤ w) → ∃ ϑ : ℝ → ℝ, Continuous ϑ ∧
      (∀ θ, Complex.exp (ϑ θ * Complex.I) = f (G (θ, y θ)) / ‖f (G (θ, y θ))‖) ∧
      ∀ s t, |ϑ t - ϑ s| ≤ K * (|t - s| + 1) := by
  set clip : ℝ → ℝ := fun y => w * max (-1) (min 1 y)
  have hclip : ∀ y, |clip y| ≤ w := fun y => by
    rw [abs_mul, abs_of_pos hw]
    exact mul_le_of_le_one_right hw.le
      (abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩)
  set H : ℝ × ℝ → S := fun q => G (q.1, clip q.2)
  have hHf : ∀ q, ContinuousAt (fun q => f (H q)) q := fun q =>
    (hf (q.1, clip q.2) (hclip q.2)).1.comp_of_eq
      (hG.comp (by fun_prop : Continuous fun q : ℝ × ℝ => (q.1, clip q.2))).continuousAt rfl
  have hne : ∀ q, f (H q) ≠ 0 := fun q => (hf (q.1, clip q.2) (hclip q.2)).2
  set φ : ℝ × ℝ → Circle := fun q => ⟨f (H q) / ‖f (H q)‖,
    mem_sphere_zero_iff_norm.2 (by simp [hne q])⟩
  have hφ : Continuous φ := (continuous_iff_continuousAt.2 fun q =>
    (hHf q).div (Complex.continuous_ofReal.continuousAt.comp (hHf q).norm)
      (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hne q)))).subtype_mk _
  obtain ⟨U, e, M, hU, hUe, -, hM⟩ := exists_stripArgument (ContinuousMap.id Circle) hφ
    fun s t => Subtype.ext (by simp only [φ, H]; rw [hper])
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 0 (by simp) (by simp))
  refine ⟨M + |(e : ℝ)|, fun y hy hyw => ?_⟩
  have h1 : ∀ θ, |y θ / w| ≤ 1 := fun θ => by
    rw [abs_div, abs_of_pos hw, div_le_one hw]
    exact hyw θ
  refine ⟨fun θ => U (θ, y θ / w), hU.comp (continuous_id.prodMk (hy.div_const w)), fun θ => ?_,
    fun s t => ?_⟩
  · have hθ : clip (y θ / w) = y θ := by
      obtain ⟨ha, hb⟩ := abs_le.1 (h1 θ)
      simp only [clip, min_eq_right hb, max_eq_right ha]
      field_simp
    have := congrArg (fun z : Circle => (z : ℂ)) (hUe (θ, y θ / w))
    simp only [Circle.coe_exp, φ, H, hθ] at this
    exact this
  · have h := abs_le.1 (hM (t, y t / w) (s, y s / w) (h1 t) (h1 s))
    have he := abs_le.1 ((abs_mul (e : ℝ) (t - s)).le)
    have hm := mul_nonneg hM0 (abs_nonneg (t - s))
    refine abs_le.2 ⟨?_, ?_⟩ <;> simp only <;> nlinarith [abs_nonneg (e : ℝ)]

namespace WindFrame

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {d k : ℕ}
  (F : WindFrame X d k)

omit [RiemannSurface X] in
/-- A function which is one where the turns of a direction change is fixed by its twist. -/
theorem apply_twist_eq {i : Fin k} {f : X → ℂ}
    (h1 : ∀ p : ℝ × ℝ, 13 / 20 < |p.2| → |p.2| ≤ 19 / 20 → f (F.dual i p) = 1) (n : ℤ) (x : X) :
    f (F.twist n i x) = f x := by
  by_cases hx : ∀ q : ℝ × ℝ, |q.2| < 19 / 20 → F.dual i q ≠ x
  · rw [F.twist_eq_self n i hx]
  · push Not at hx
    obtain ⟨q, hq, rfl⟩ := hx
    rcases le_or_gt |q.2| (13 / 20) with hmid | hmid
    · rw [F.twist_dual_middle n i hmid]
    · rw [F.twist_dual n i (hq.trans (by norm_num)), h1 q hmid hq.le,
        h1 (q.1 + turnShift n q.2, q.2) hmid hq.le]

/-- So it composes with the circles of a winding as with those of no turns. -/
theorem apply_family_eq {A : Finset (Fin k)} {f : X → ℂ}
    (h1 : ∀ i ∈ A, ∀ p : ℝ × ℝ, 13 / 20 < |p.2| → |p.2| ≤ 19 / 20 → f (F.dual i p) = 1) (n : ℤ)
    {h : Fin d → ℝ → ℝ} {j : Fin d} (hper : Periodic (h j) (2 * π)) (θ : ℝ) :
    f (F.family A n h j (Circle.exp θ)) = f (F.windBand A 0 j (θ, h j θ)) := by
  rw [F.family_exp A n hper]
  by_cases hj : ∃ i ∈ A, F.idx i = j
  · obtain ⟨i, hi, rfl⟩ := hj
    rw [F.windBand_of_mem n hi, F.windBand_of_mem 0 hi, comp_apply, comp_apply,
      F.apply_twist_eq (h1 i hi) n, F.apply_twist_eq (h1 i hi) 0]
  · push Not at hj
    rw [F.windBand_eq_zero_of_forall_ne (n := n) hj]

open scoped Classical in
/-- **Two points of a small disc**, outside where the turns of `A` change, have values within a
bound. -/
theorem exists_step_bound (A : Finset (Fin k)) {x : X} {R : ℝ} (hR : 0 < R)
    (hball : closedBall (chartAt ℂ x x) R ⊆ (chartAt ℂ x).target)
    (hout : ∀ i ∈ A, ∀ p : ℝ × ℝ, 13 / 20 < |p.2| → |p.2| ≤ 19 / 20 →
      F.dual i p ∉ (chartAt ℂ x).symm '' closedBall (chartAt ℂ x x) R)
    {q p : X} (hq : q ∈ (chartAt ℂ x).symm '' ball (chartAt ℂ x x) (R / 8))
    (hp : p ∈ (chartAt ℂ x).symm '' ball (chartAt ℂ x x) (R / 8))
    (hql : q ∉ circleSet F.lower ∪ circleSet (F.family A 0 0))
    (hpl : p ∉ circleSet F.lower ∪ circleSet (F.family A 0 0)) (L : ℝ) :
    ∃ C : ℤ, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ n h, IsFlatTranslate δ h → F.IsWinding n h →
      ∀ g sa ta sb tb, F.IsArcFunction (F.family A n h) g sa ta sb tb L → |g q - g p| ≤ C := by
  rcases eq_or_ne q p with rfl | hne
  · exact ⟨0, Eventually.of_forall fun _ _ _ _ _ g _ _ _ _ _ => by simp⟩
  have := F.isOfType.compactSpace
  have := F.isOfType.t2Space
  obtain ⟨f, hfq, hfp, hf, hfout, hwq⟩ := exists_discStep hR hball hq hp hne
  have hf1 : ∀ i ∈ A, ∀ r : ℝ × ℝ, 13 / 20 < |r.2| → |r.2| ≤ 19 / 20 → f (F.dual i r) = 1 :=
    fun i hi r hr hr' => hfout _ (hout i hi r hr hr')
  have hne' : ∀ y, f y ≠ 0 → y ≠ q ∧ y ≠ p := fun y hy =>
    ⟨fun e => hy (e ▸ hfq), fun e => hy (e ▸ hfp)⟩
  have hfP : ∀ y ∉ ({q, p} : Finset X), ContinuousAt f y ∧ f y ≠ 0 := fun y hy => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
    exact hf y hy.1 hy.2
  -- the growth along the lower circles and on the strips
  have hfl : IsCurveFamily F.lower :=
    TorusChart.isCurveFamily F.lower_isSmoothEmbedding F.lower_disjoint
  have hlow : ∀ j, ∃ K : ℝ, ∃ ϑ : ℝ → ℝ, Continuous ϑ ∧ (∀ θ, Complex.exp (ϑ θ * Complex.I) =
      f (F.lower j (Circle.exp θ)) / ‖f (F.lower j (Circle.exp θ))‖) ∧
      ∀ s t, |ϑ t - ϑ s| ≤ K * (|t - s| + 1) := fun j => by
    obtain ⟨K, hK⟩ := exists_angle_growth (f := f)
      (G := fun r => F.lower j (Circle.exp r.1))
      ((hfl.continuous j).comp (Circle.exp.continuous.comp continuous_fst))
      (fun θ _ => by simp only [Circle.exp_add_two_pi]) one_pos fun r _ =>
        hf _ (fun e => hql (Or.inl (mem_iUnion.2 ⟨j, _, e⟩)))
          fun e => hpl (Or.inl (mem_iUnion.2 ⟨j, _, e⟩))
    exact ⟨K, hK 0 continuous_const fun _ => by simp⟩
  choose Ka ϑa hϑa hϑae hKa using hlow
  obtain ⟨w, hw, -, hwK⟩ := exists_strips_notMem (fun j => F.isBand_windBand A 0 j)
    (K := {q, p}) ((finite_singleton p).insert q).isClosed one_pos fun j s hs => by
      have e : F.family A 0 0 j (Circle.exp s) = F.windBand A 0 j (s, 0) :=
        F.family_exp A 0 (h := 0) (fun _ => rfl) s
      rcases hs with hs | hs
      · exact hql (Or.inr (mem_iUnion.2 ⟨j, _, e.trans hs⟩))
      · exact hpl (Or.inr (mem_iUnion.2 ⟨j, _, e.trans (mem_singleton_iff.1 hs)⟩))
  have hup : ∀ j, ∃ K : ℝ, ∀ y : ℝ → ℝ, Continuous y → (∀ θ, |y θ| ≤ w) →
      ∃ ϑ : ℝ → ℝ, Continuous ϑ ∧ (∀ θ, Complex.exp (ϑ θ * Complex.I) =
        f (F.windBand A 0 j (θ, y θ)) / ‖f (F.windBand A 0 j (θ, y θ))‖) ∧
      ∀ s t, |ϑ t - ϑ s| ≤ K * (|t - s| + 1) := fun j =>
    exists_angle_growth (F.isBand_windBand A 0 j).contMDiff.continuous
      (F.isBand_windBand A 0 j).periodic hw fun r hr => by
        have hr' := hwK j (r.1, r.2 / w) (by rw [abs_div, abs_of_pos hw, div_le_one hw]; exact hr)
        rw [show w * (r.2 / w) = r.2 by field_simp] at hr'
        exact hf _ (fun e => hr' (Or.inl e)) fun e => hr' (Or.inr e)
  choose Kb hKb using hup
  set T : ℝ := ∑ j, |Ka j| * (L + 1) + ∑ j, |Kb j| * (L + 1)
  refine ⟨⌈T / (2 * π)⌉, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT hw] with δ hδ n h hflat hwind g sa ta sb tb hg
  have hh := hwind.isSmallTranslate
  have hfam : IsCurveFamily (F.family A n h) :=
    F.isCurveFamily_family A n hh.contDiff hh.periodic hh.abs_lt
  have hcr := hh.crosses_lower_family A
  choose ϑb hϑb hϑbe hKb' using fun j => hKb j (h j) (hh.contDiff j).continuous
    fun θ => ((hflat j).2.2 θ).1.trans hδ.2
  -- the two points are off the circles
  have hfne : ∀ j u, f (F.family A n h j u) ≠ 0 := fun j u => by
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
    rw [F.apply_family_eq hf1 n (hh.periodic j)]
    intro h0
    have := congrArg (‖·‖) (hϑbe j θ)
    simp [h0, Complex.norm_exp] at this
  have hoff : ∀ y ∈ ({q, p} : Finset X),
      y ∉ circleSet F.lower ∪ circleSet (F.family A n h) := fun y hy => by
    have hy0 : f y = 0 ∧ y ∉ circleSet F.lower := by
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact ⟨hfq, fun h => hql (Or.inl h)⟩
      · obtain rfl := Finset.mem_singleton.1 hy
        exact ⟨hfp, fun h => hpl (Or.inl h)⟩
    rintro (hl | hm)
    · exact hy0.2 hl
    · obtain ⟨j, u, rfl⟩ := mem_iUnion.1 hm
      exact hfne j u hy0.1
  -- small discs
  have hcl : IsClosed (circleSet F.lower ∪ circleSet (F.family A n h)) :=
    (DomainBoundary.isClosed_curves hfl).union (DomainBoundary.isClosed_curves hfam)
  obtain ⟨O, hO, hOdisj⟩ := ({q, p} : Finset X).finite_toSet.t2_separation
  have hrad : ∀ y ∈ ({q, p} : Finset X), ∀ᶠ r : ℝ in 𝓝[>] 0,
      closedBall (chartAt ℂ y y) r ⊆ (chartAt ℂ y).target ∧
        (chartAt ℂ y).symm '' closedBall (chartAt ℂ y y) r ⊆
          O y ∩ (circleSet F.lower ∪ circleSet (F.family A n h))ᶜ := fun y hy => by
    set c := chartAt ℂ y
    obtain ⟨ρ, hρ, hρs⟩ := nhds_basis_closedBall.mem_iff.1
      (inter_mem (c.open_target.mem_nhds (mem_chart_target ℂ y))
        ((c.continuousAt_symm (mem_chart_target ℂ y)).preimage_mem_nhds
          (((hO y).2.inter hcl.isOpen_compl).mem_nhds (by
            rw [c.left_inv (mem_chart_source ℂ y)]
            exact ⟨(hO y).1, hoff y hy⟩))))
    filter_upwards [Ioc_mem_nhdsGT hρ] with r hr
    have hsub := (closedBall_subset_closedBall hr.2).trans hρs
    exact ⟨hsub.trans inter_subset_left, image_subset_iff.2 (hsub.trans inter_subset_right)⟩
  obtain ⟨r, ⟨⟨hrq, hrp⟩, hrw⟩, hr0⟩ := (((hrad q (by simp)).and (hrad p (by simp))).and
    hwq).and self_mem_nhdsWithin |>.exists
  replace hr0 : (0 : ℝ) < r := hr0
  have hdisc : ∀ y ∈ ({q, p} : Finset X),
      closedBall (chartAt ℂ y y) r ⊆ (chartAt ℂ y).target ∧
        (chartAt ℂ y).symm '' closedBall (chartAt ℂ y y) r ⊆
          O y ∩ (circleSet F.lower ∪ circleSet (F.family A n h))ᶜ := fun y hy => by
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact hrq
    · exact Finset.mem_singleton.1 hy ▸ hrp
  -- the winding round the other point
  have hring : ∀ z : ℂ, ‖z‖ = 1 → chartAt ℂ p p + r * z ∈ closedBall (chartAt ℂ p p) r ∧
      (chartAt ℂ p).symm (chartAt ℂ p p + r * z) ≠ q ∧
      (chartAt ℂ p).symm (chartAt ℂ p p + r * z) ≠ p := fun z hz => by
    have hb : chartAt ℂ p p + r * z ∈ closedBall (chartAt ℂ p p) r := by
      simp [hz, abs_of_pos hr0]
    refine ⟨hb, fun e => ?_, fun e => ?_⟩
    · exact Set.disjoint_left.1 (hOdisj (by simp) (by simp) hne.symm) (hrp.2 ⟨_, hb, rfl⟩).1
        (e ▸ (hO q).1)
    · have := congrArg (chartAt ℂ p) e
      rw [(chartAt ℂ p).right_inv (hrp.1 hb), add_eq_left] at this
      simp [hr0.ne'] at this
      simp [this] at hz
  obtain ⟨m, hm⟩ := exists_hasWinding
    (g := fun z => f ((chartAt ℂ p).symm (chartAt ℂ p p + r * z))) (fun z hz => by
      obtain ⟨hb, h1, h2⟩ := hring z (mem_sphere_zero_iff_norm.1 hz)
      exact ContinuousAt.continuousWithinAt (ContinuousAt.comp_of_eq (g := f)
        (f := fun z : ℂ => (chartAt ℂ p).symm (chartAt ℂ p p + r * z)) (hf _ h1 h2).1
        (((chartAt ℂ p).continuousAt_symm (hrp.1 hb)).comp_of_eq
          (f := fun z : ℂ => chartAt ℂ p p + r * z) (by fun_prop) rfl) rfl))
    fun z hz => (hf _ (hring z hz).2.1 (hring z hz).2.2).2
  set ν : X → ℤ := fun y => if y = q then 1 else m
  have hdisj : (({q, p} : Finset X) : Set X).PairwiseDisjoint
      fun y => (chartAt ℂ y).symm '' closedBall (chartAt ℂ y y) r := fun a ha b hb hab =>
    (hOdisj ha hb hab).mono (fun _ hy => ((hdisc a ha).2 hy).1) fun _ hy => ((hdisc b hb).2 hy).1
  have hν : ∀ y ∈ ({q, p} : Finset X),
      HasWinding (fun z => f ((chartAt ℂ y).symm (chartAt ℂ y y + r * z))) (ν y) := fun y hy => by
    rcases Finset.mem_insert.1 hy with rfl | hy
    · simpa [ν] using hasWinding_of_winds
        (G := fun z => f ((chartAt ℂ y).symm (chartAt ℂ y y + r * z))) hrw
    · obtain rfl := Finset.mem_singleton.1 hy
      simpa [ν, hne.symm] using hm
  have hcont : ContinuousOn f (({q, p} : Finset X) : Set X)ᶜ := fun y hy =>
    (hfP y hy).1.continuousWithinAt
  have hsum0 := sum_winding_eq_zero hcont (fun y hy => (hfP y hy).2) (r := fun _ => r)
    (fun y hy => ⟨hr0, (hdisc y hy).1⟩) hdisj hν
  have key := sum_winding_mul_eq_sum_angle (isArrangement_sum_elim hfl hfam hcr) (g := g)
    (fun y hy => HS.eventually_eq_of_components hcl hg.eq_of_mem_component (by
      rintro (hy' | hy') <;> obtain ⟨j, hj⟩ := mem_iUnion.1 hy'
      exacts [hy (mem_iUnion.2 ⟨.inl j, hj⟩), hy (mem_iUnion.2 ⟨.inr j, hj⟩)]))
    (s := Sum.elim sa sb) (t := Sum.elim ta tb) (fun j θ hoth _ _ => by
      rcases j with j | j
      · exact hg.hasJump_lower j θ fun hm => by
          obtain ⟨l, hl⟩ := mem_iUnion.1 hm
          exact hoth (.inr l) (by simp) hl
      · exact hg.hasJump_upper j θ fun hm => by
          obtain ⟨l, hl⟩ := mem_iUnion.1 hm
          exact hoth (.inl l) (by simp) hl)
    hcont (fun y hy => (hfP y hy).2) (r := fun _ => r)
    (fun y hy => ⟨hr0, (hdisc y hy).1⟩) hdisj
    (fun y hy j => Set.disjoint_left.2 fun z hz hz' => ((hdisc y hy).2 hz).2 (by
      rcases j with j | j
      exacts [Or.inl (mem_iUnion.2 ⟨j, hz'⟩), Or.inr (mem_iUnion.2 ⟨j, hz'⟩)]))
    hν (ϑ := Sum.elim ϑa ϑb) (fun j => by rcases j with j | j; exacts [hϑa j, hϑb j])
    (fun j θ => by
      rcases j with j | j
      · exact hϑae j θ
      · simp only [Sum.elim_inr]
        rw [F.apply_family_eq hf1 n (hh.periodic j)]
        exact hϑbe j θ)
  rw [Finset.sum_pair hne] at hsum0
  rw [Finset.sum_pair hne, Fintype.sum_sum_type] at key
  have hm1 : m = -1 := by
    simp [ν, hne.symm] at hsum0
    omega
  simp only [Sum.elim_inl, Sum.elim_inr, ν, if_pos, if_neg hne.symm, hm1] at key
  -- the bound
  have hL : ∀ {K x y : ℝ}, |y - x| ≤ L → K * (|y - x| + 1) ≤ |K| * (L + 1) := fun {K x y} hxy =>
    (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)).trans
      (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg K))
  have hsumle : |∑ j, (ϑa j (ta j) - ϑa j (sa j)) + ∑ j, (ϑb j (tb j) - ϑb j (sb j))| ≤ T :=
    (abs_add_le _ _).trans (add_le_add
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ =>
        (hKa j (sa j) (ta j)).trans (hL (hg.abs_lower_le j))))
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ =>
        (hKb' j (sb j) (tb j)).trans (hL (hg.abs_upper_le j)))))
  rw [← key] at hsumle
  push_cast at hsumle
  rw [abs_mul, abs_of_pos Real.two_pi_pos, ← le_div_iff₀' Real.two_pi_pos] at hsumle
  have hfin : (|g q - g p| : ℝ) ≤ (⌈T / (2 * π)⌉ : ℝ) := by
    refine le_trans ?_ (hsumle.trans (Int.le_ceil _))
    simp [sub_eq_add_neg]
  exact_mod_cast hfin

/-- **Two points of a connected open set**, outside where the turns of `A` change, have values
within a bound. -/
theorem exists_difference_bound (A : Finset (Fin k)) {U : Set X} (hUo : IsOpen U)
    (hUc : IsPreconnected U)
    (hUt : ∀ i ∈ A, ∀ p : ℝ × ℝ, 13 / 20 < |p.2| → |p.2| ≤ 19 / 20 → F.dual i p ∉ U)
    {q p : X} (hq : q ∈ U) (hp : p ∈ U)
    (hql : q ∉ circleSet F.lower ∪ circleSet (F.family A 0 0))
    (hpl : p ∉ circleSet F.lower ∪ circleSet (F.family A 0 0)) (L : ℝ) :
    ∃ C : ℤ, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ n h, IsFlatTranslate δ h → F.IsWinding n h →
      ∀ g sa ta sb tb, F.IsArcFunction (F.family A n h) g sa ta sb tb L → |g q - g p| ≤ C := by
  classical
  have := F.isOfType.t2Space
  set good : Set X := (circleSet F.lower ∪ circleSet (F.family A 0 0))ᶜ
  have hgood : Dense good := by
    have hz := F.isSmallTranslate_zero 0
    have hfam : IsCurveFamily (F.family A 0 0) :=
      F.isCurveFamily_family A 0 hz.contDiff hz.periodic hz.abs_lt
    have hfl : IsCurveFamily F.lower :=
      TorusChart.isCurveFamily F.lower_isSmoothEmbedding F.lower_disjoint
    simp only [good, compl_union]
    exact (dense_compl_iUnion_range hfl).inter_of_isOpen_left (dense_compl_iUnion_range hfam)
      (DomainBoundary.isClosed_curves hfl).isOpen_compl
  set B : X → X → Prop := fun a b => ∃ C : ℤ, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ n h,
    IsFlatTranslate δ h → F.IsWinding n h → ∀ g sa ta sb tb,
      F.IsArcFunction (F.family A n h) g sa ta sb tb L → |g a - g b| ≤ C
  set P : X → X → Prop := fun x y => ∃ W ∈ 𝓝 x, ∃ W' ∈ 𝓝 y, ∀ a ∈ W, ∀ b ∈ W',
    a ∈ good → b ∈ good → B a b
  have hP : P q p := by
    refine hUc.induction₂ P (fun x hx => ?_) (fun x y z _ _ _ hxy hyz => ?_)
      (fun x y _ _ hxy => ?_) hq hp
    · set φ := chartAt ℂ x
      obtain ⟨R, hR, hRs⟩ := nhds_basis_closedBall.mem_iff.1
        (inter_mem (φ.open_target.mem_nhds (mem_chart_target ℂ x))
          ((φ.continuousAt_symm (mem_chart_target ℂ x)).preimage_mem_nhds (hUo.mem_nhds (by
            rw [φ.left_inv (mem_chart_source ℂ x)]
            exact hx))))
      have hW : φ.symm '' ball (φ x) (R / 8) ∈ 𝓝 x :=
        (φ.isOpen_image_symm_of_subset_target isOpen_ball (((ball_subset_closedBall.trans
          (closedBall_subset_closedBall (by linarith))).trans hRs).trans
            inter_subset_left)).mem_nhds
          ⟨φ x, mem_ball_self (by linarith), φ.left_inv (mem_chart_source ℂ x)⟩
      filter_upwards [nhdsWithin_le_nhds (eventually_mem_nhds_iff.2 hW)] with y hy
      refine ⟨_, hW, _, hy, fun a ha b hb hag hbg =>
        F.exists_step_bound A hR (hRs.trans inter_subset_left) (fun i hi r hr hr' hm => ?_) ha hb
          hag hbg L⟩
      obtain ⟨u, hu, e⟩ := hm
      exact hUt i hi r hr hr' (e ▸ (hRs hu).2)
    · obtain ⟨W, hW, W₁, hW₁, h₁⟩ := hxy
      obtain ⟨W₂, hW₂, W', hW', h₂⟩ := hyz
      obtain ⟨c, hc, hcg⟩ := hgood.inter_nhds_nonempty (inter_mem hW₁ hW₂)
      refine ⟨W, hW, W', hW', fun a ha b hb hag hbg => ?_⟩
      obtain ⟨C₁, hC₁⟩ := h₁ a ha c hcg.1 hag hc
      obtain ⟨C₂, hC₂⟩ := h₂ c hcg.2 b hb hc hbg
      refine ⟨C₁ + C₂, ?_⟩
      filter_upwards [hC₁, hC₂] with δ e₁ e₂ n h hf hw g sa ta sb tb hg
      exact (abs_sub_le _ (g c) _).trans
        (add_le_add (e₁ n h hf hw g sa ta sb tb hg) (e₂ n h hf hw g sa ta sb tb hg))
    · obtain ⟨W, hW, W', hW', h⟩ := hxy
      refine ⟨W', hW', W, hW, fun a ha b hb hag hbg => ?_⟩
      obtain ⟨C, hC⟩ := h b hb a ha hbg hag
      refine ⟨C, hC.mono fun δ e n h hf hw g sa ta sb tb hg => ?_⟩
      rw [abs_sub_comm]
      exact e n h hf hw g sa ta sb tb hg
  obtain ⟨W, hW, W', hW', h⟩ := hP
  exact h q (mem_of_mem_nhds hW) p (mem_of_mem_nhds hW') hql hpl

/-- **The value at a fixed point outside the windings is bounded.** -/
theorem exists_value_bound (A : Finset (Fin k)) {q : X} (hql : q ∉ circleSet F.lower)
    (hqw : ∀ i ∈ A, ∀ p : ℝ × ℝ, |p.2| ≤ 19 / 20 → F.dual i p ≠ q)
    (hqc : q ∉ circleSet (F.family A 0 0)) (L : ℝ) :
    ∃ C : ℤ, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ n h, IsFlatTranslate δ h → F.IsWinding n h →
      ∀ g sa ta sb tb, F.IsArcFunction (F.family A n h) g sa ta sb tb L → |g q| ≤ C := by
  have := F.isOfType.t2Space
  have hzc : F.z ∉ circleSet F.lower ∪ circleSet (F.family A 0 0) := by
    rintro (h' | h')
    · exact F.z_notMem_lower h'
    · obtain ⟨j, u, hu⟩ := mem_iUnion.1 h'
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
      rw [F.family_exp A 0 (h := 0) fun _ => rfl] at hu
      exact F.windBand_ne_z A 0 j (p := (θ, 0)) (by simp) hu
  have hU : ∀ {y}, y ∈ (⋃ i ∈ (A : Set (Fin k)), F.dual i '' {p | |p.2| ≤ 19 / 20})ᶜ ↔
      ∀ i ∈ A, ∀ p : ℝ × ℝ, |p.2| ≤ 19 / 20 → F.dual i p ≠ y := fun {y} => by simp
  obtain ⟨C, hC⟩ := F.exists_difference_bound A (F.isOpen_compl_windings A)
    (F.isPreconnected_compl_windings (A : Set (Fin k)))
    (fun i hi p _ hp hm => hU.1 hm i hi p hp rfl) (hU.2 hqw)
    (hU.2 fun i _ p hp => F.z_notMem_dual i p (hp.trans_lt (by norm_num)))
    (fun h' => h'.elim hql hqc) hzc L
  refine ⟨C, hC.mono fun δ e n h hf hw g sa ta sb tb hg => ?_⟩
  simpa [hg.apply_z] using e n h hf hw g sa ta sb tb hg

end WindFrame

end FloerTheory.TorsionNonvanishing

end
