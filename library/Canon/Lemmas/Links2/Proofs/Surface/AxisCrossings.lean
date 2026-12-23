import Canon.Bridge.Proofs.Heegaard.Smoothing
import Canon.Lemmas.Links2.Surface.CurvePosition

/-!
# Curves crossing in charts

The proofs describe closed curves on a surface that meet in transverse double points by
parametrisations and by a chart at each crossing.  The official notion is that of simple closed
curves in general position, which are sets.  Curves are in general position exactly when such
parametrisations and charts exist, and every parametrisation can be taken.

## Main results

* `inGeneralPosition`, `range_point`: the curves of the proofs are in general position, and the
  marked points are the points on two of them.
* `exists_curve_eq`: parametrised curves in general position have charts at their crossings.
* `inGeneralPosition_iff`: the two notions agree for all families of subsets of a Hausdorff space.
-/

open Set Function Filter Topology Published2.CurvePosition

namespace Published2.Links.AxisCrossings

variable {X ι κ : Type*} [TopologicalSpace X]

/-- The marked points are the points on two of the curves. -/
theorem range_point (D : Canon.AxisCrossings X ι κ) :
    range (fun k => D.curve (D.fst k) (D.fstTime k)) =
      {x | ∃ i j, i ≠ j ∧ x ∈ range (D.curve i) ∩ range (D.curve j)} := by
  ext x
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨_, _, D.fst_ne_snd k, mem_range_self _, _, D.eq_point k⟩
  · rintro ⟨i, j, h, ⟨s, rfl⟩, t, ht⟩
    obtain ⟨k, hk, -⟩ := D.exists_crossing i j h s t ht.symm
    exact ⟨k, hk⟩

/-- A closed curve without double points is a simple closed curve. -/
theorem isSimpleClosedCurve_range [T2Space X] {γ : ℝ → X} (hc : Continuous γ) (hp : Periodic γ 1)
    (hi : ∀ x y, γ x = γ y → ∃ n : ℤ, y = x + n) : Surface.IsSimpleClosedCurve (range γ) := by
  have hl : Continuous hp.lift := continuous_coinduced_dom.2 hc
  have hj : Injective hp.lift := by
    intro a b
    induction a using QuotientAddGroup.induction_on with | H x =>
    induction b using QuotientAddGroup.induction_on with | H y =>
    intro h
    obtain ⟨n, rfl⟩ := hi x y h
    exact QuotientAddGroup.eq.2 ⟨n, by simp⟩
  let e := (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm
  refine ⟨hp.lift ∘ e,
    ((hl.comp e.continuous).isClosedEmbedding (hj.comp e.injective)).isEmbedding, ?_⟩
  rw [e.surjective.range_comp]
  exact (QuotientAddGroup.mk_surjective.range_comp hp.lift).symm

/-- The curves cross at the marked points. -/
theorem crossAt (D : Canon.AxisCrossings X ι κ) (k : κ) :
    CrossAt (range (D.curve (D.fst k))) (range (D.curve (D.snd k)))
      (D.curve (D.fst k) (D.fstTime k)) := by
  have ht : (0 : ℂ) ∈ (D.chart k).target := D.map_point k ▸ (D.chart k).map_source (D.mem_source k)
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1
    (((D.chart k).open_target.preimage Complex.equivRealProdCLM.symm.continuous).mem_nhds
      (show (0 : ℝ × ℝ) ∈ _ by simpa using ht))
  have hf : ∀ p, Complex.equivRealProdCLM.symm (Surface.planeShrink ε p) ∈ (D.chart k).target :=
    fun p => hb (Surface.planeShrink_mem_ball hε p)
  let g := (Complex.equivRealProdCLM.symm.toHomeomorph.isOpenEmbedding.comp
    (Surface.isOpenEmbedding_planeShrink hε)).toOpenPartialHomeomorph
  have hg : (g.trans (D.chart k).symm).source = univ := eq_univ_of_forall fun p => ⟨trivial, hf p⟩
  have hs : ∀ p, (g.trans (D.chart k).symm) p ∈ (D.chart k).source := fun p =>
    (D.chart k).map_target (hf p)
  have hc : ∀ p, D.chart k ((g.trans (D.chart k).symm) p) =
      Complex.equivRealProdCLM.symm (Surface.planeShrink ε p) := fun p =>
    (D.chart k).right_inv (hf p)
  refine crossAt_iff_exists_chart.2 ⟨_, (g.trans (D.chart k).symm).isOpenEmbedding hg, ?_, ?_, ?_⟩
  · refine (D.chart k).injOn (hs _) (D.mem_source k) ?_
    rw [hc, D.map_point, show ((0, 0) : ℝ × ℝ) = 0 from rfl, Surface.planeShrink_zero, map_zero]
  · ext p
    rw [mem_preimage, ← D.im_eq_zero_iff k _ (hs p), hc]
    exact Surface.planeShrink_snd_eq_zero hε p
  · ext p
    rw [mem_preimage, ← D.re_eq_zero_iff k _ (hs p), hc]
    exact Surface.planeShrink_fst_eq_zero hε p

/-- The curves are in general position. -/
theorem inGeneralPosition [T2Space X] (D : Canon.AxisCrossings X ι κ) :
    InGeneralPosition fun i => range (D.curve i) where
  isSimpleClosedCurve i := isSimpleClosedCurve_range (D.continuous_curve i) (D.periodic_curve i)
    (D.curve_injective_mod i)
  crossAt i j h x hx := by
    obtain ⟨⟨s, rfl⟩, t, ht⟩ := hx
    obtain ⟨k, hk, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := D.exists_crossing i j h s t ht.symm
    · exact hk ▸ crossAt D k
    · exact hk ▸ (crossAt D k).symm
  inter_eq_empty i j l hij hjl hil := by
    refine eq_empty_of_forall_notMem fun x ⟨⟨⟨s, hs⟩, t, ht⟩, u, hu⟩ => ?_
    obtain ⟨a, ha, ha'⟩ := D.exists_crossing i j hij s t (hs.trans ht.symm)
    obtain ⟨b, hb, hb'⟩ := D.exists_crossing j l hjl t u (ht.trans hu.symm)
    obtain rfl : a = b := D.point_injective (ha.trans (hs.trans (ht.symm.trans hb.symm)))
    rcases ha' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hb' with ⟨h, h'⟩ | ⟨h, h'⟩
    exacts [hij h, hil h, hil h', hij h']

/-- Right after a point a curve runs on one side of the other axis. -/
theorem exists_side {γ : ℝ → X} (hc : Continuous γ) (hi : ∀ x y, γ x = γ y → ∃ n : ℤ, y = x + n)
    {e : OpenPartialHomeomorph X ℂ} {r : ℝ} (hr : γ r ∈ e.source) {f : ℂ → ℝ} (hf : Continuous f)
    (h0 : ∀ u, γ u ∈ e.source → f (e (γ u)) = 0 → γ u = γ r) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < σ * f (e (γ (r + u))) := by
  have ht : Tendsto (fun u => γ (r + u)) (𝓝 0) (𝓝 (γ r)) :=
    (hc.comp (continuous_const_add r)).tendsto' 0 _ (by simp)
  obtain ⟨δ, hδ, hs⟩ := Metric.eventually_nhds_iff.1 (ht.eventually (e.open_source.mem_nhds hr))
  have hin : ∀ u ∈ Ioo 0 (min δ 1), γ (r + u) ∈ e.source := fun u hu => hs (by
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos hu.1]
    exact hu.2.trans_le (min_le_left _ _))
  refine Bridge.exists_eventually_sign (lt_min hδ one_pos) ?_ fun u hu h => ?_
  · exact hf.comp_continuousOn
      (e.continuousOn.comp (hc.comp (continuous_const_add r)).continuousOn hin)
  · obtain ⟨n, hn⟩ := hi _ _ (h0 _ (hin u hu) h).symm
    have h1 : (0 : ℝ) < n := by linarith [hu.1]
    have h2 : (n : ℝ) < 1 := by linarith [hu.2.trans_le (min_le_right _ _)]
    norm_cast at h1 h2
    omega

/-- Curves in general position have charts at their crossings. -/
theorem exists_curve_eq {γ : ι → ℝ → X} (hc : ∀ i, Continuous (γ i)) (hp : ∀ i, Periodic (γ i) 1)
    (hi : ∀ i x y, γ i x = γ i y → ∃ n : ℤ, y = x + n)
    (h : InGeneralPosition fun i => range (γ i)) :
    ∃ D : Canon.AxisCrossings X ι {x // ∃ i j, i ≠ j ∧ x ∈ range (γ i) ∩ range (γ j)},
      D.curve = γ := by
  have key : ∀ x : {x // ∃ i j, i ≠ j ∧ x ∈ range (γ i) ∩ range (γ j)}, ∃ (i j : ι) (s t η : ℝ)
      (c : OpenPartialHomeomorph X ℂ), i ≠ j ∧ γ i s = x ∧ γ j t = x ∧ (η = 1 ∨ η = -1) ∧
        x.1 ∈ c.source ∧ c x = 0 ∧ (∀ z ∈ c.source, (c z).im = 0 ↔ z ∈ range (γ i)) ∧
        (∀ z ∈ c.source, (c z).re = 0 ↔ z ∈ range (γ j)) ∧
        (∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < (c (γ i (s + u))).re) ∧
        ∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < η * (c (γ j (t + u))).im := by
    rintro ⟨x, i, j, hij, ⟨s, hs⟩, t, ht⟩
    obtain ⟨φ, hφ, rfl, ha, hb⟩ := crossAt_iff_exists_chart.1
      (h.crossAt i j hij x ⟨⟨s, hs⟩, t, ht⟩)
    let e := hφ.toOpenPartialHomeomorph.symm.transHomeomorph
      Complex.equivRealProdCLM.symm.toHomeomorph
    have he : ∀ p, e (φ p) = Complex.equivRealProdCLM.symm p := fun p =>
      congrArg Complex.equivRealProdCLM.symm (hφ.toOpenPartialHomeomorph.left_inv trivial)
    have hsrc : ∀ z, z ∈ e.source → z ∈ range φ := fun z hz => by simpa [e] using hz
    have hφs : ∀ p, φ p ∈ e.source := fun p => by simp [e]
    have hA : ∀ p : ℝ × ℝ, φ p ∈ range (γ i) ↔ p.2 = 0 := fun p => Set.ext_iff.1 ha p
    have hB : ∀ p : ℝ × ℝ, φ p ∈ range (γ j) ↔ p.1 = 0 := fun p => Set.ext_iff.1 hb p
    obtain ⟨σ, hσ, hσe⟩ := exists_side (hc i) (hi i) (e := e) (r := s) (hs ▸ hφs _)
      Complex.continuous_re fun u hu h0 => by
        obtain ⟨p, hp⟩ := hsrc _ hu
        rw [← hp, he] at h0
        rw [hs, ← hp]
        exact congrArg φ (Prod.ext h0 ((hA p).1 ⟨u, hp.symm⟩))
    obtain ⟨η, hη, hηe⟩ := exists_side (hc j) (hi j) (e := e) (r := t) (ht ▸ hφs _)
      Complex.continuous_im fun u hu h0 => by
        obtain ⟨p, hp⟩ := hsrc _ hu
        rw [← hp, he] at h0
        rw [ht, ← hp]
        exact congrArg φ (Prod.ext ((hB p).1 ⟨u, hp.symm⟩) h0)
    have hσ0 : σ ≠ 0 := by rcases hσ with h | h <;> simp [h]
    let L := Canon.AxisCrossings.planeScale σ 1 hσ0 one_ne_zero
    have hre : ∀ z, (e.transHomeomorph L.toHomeomorph z).re = σ * (e z).re := fun z => rfl
    have him : ∀ z, (e.transHomeomorph L.toHomeomorph z).im = (e z).im := fun z => one_mul _
    refine ⟨i, j, s, t, η, e.transHomeomorph L.toHomeomorph, hij, hs, ht, hη, hφs _, ?_,
      fun z hz => ?_, fun z hz => ?_, hσe.mono fun u hu => ?_, hηe.mono fun u hu => ?_⟩
    · refine Complex.ext ?_ ?_
      · rw [hre, he]; exact mul_zero σ
      · rw [him, he]; rfl
    · obtain ⟨p, rfl⟩ := hsrc z hz
      rw [him, he, hA]; rfl
    · obtain ⟨p, rfl⟩ := hsrc z hz
      rw [hre, he, hB, mul_eq_zero, or_iff_right hσ0]; rfl
    · rwa [hre]
    · rwa [him]
  choose i j s t η c hij hs ht hη hcs hc0 him hre hre' him' using key
  refine ⟨{
    curve := γ
    continuous_curve := hc
    periodic_curve := hp
    curve_injective_mod := hi
    fst := i
    snd := j
    fstTime := s
    sndTime := t
    sign := η
    sign_eq := hη
    fst_ne_snd := hij
    chart := c
    mem_source := fun k => by rw [hs]; exact hcs k
    map_point := fun k => by rw [hs]; exact hc0 k
    eq_point := fun k => (ht k).trans (hs k).symm
    im_eq_zero_iff := him
    re_eq_zero_iff := hre
    eventually_re_pos := hre'
    eventually_im_pos := him'
    point_injective := fun k l e => Subtype.ext ((hs k).symm.trans (e.trans (hs l)))
    exists_crossing := fun a b hab u v huv => ?_ }, rfl⟩
  let x : {x // ∃ i j, i ≠ j ∧ x ∈ range (γ i) ∩ range (γ j)} :=
    ⟨γ a u, a, b, hab, ⟨u, rfl⟩, v, huv.symm⟩
  have h3 : ∀ l, γ a u ∈ range (γ l) → l = a ∨ l = b := fun l hl => by
    by_contra! hne
    exact eq_empty_iff_forall_notMem.1 (h.inter_eq_empty a b l hab hne.2.symm hne.1.symm) (γ a u)
      ⟨⟨⟨u, rfl⟩, v, huv.symm⟩, hl⟩
  refine ⟨x, hs x, ?_⟩
  have h₁ := h3 (i x) ⟨s x, hs x⟩
  have h₂ := h3 (j x) ⟨t x, ht x⟩
  have h₃ := hij x
  grind

/-- A simple closed curve is the image of a closed curve of period one without double points. -/
theorem exists_range_eq {c : Set X} (h : Surface.IsSimpleClosedCurve c) :
    ∃ γ : ℝ → X, Continuous γ ∧ Periodic γ 1 ∧ (∀ x y, γ x = γ y → ∃ n : ℤ, y = x + n) ∧
      range γ = c := by
  obtain ⟨a, ha, rfl⟩ := h
  refine ⟨fun u => a (Circle.exp (2 * Real.pi * u)), ha.continuous.comp
    (Circle.exp.continuous.comp (continuous_const.mul continuous_id)), fun u => ?_,
    fun u v h => ?_, Surjective.range_comp (fun z => ?_) a⟩
  · simp [mul_add, Circle.exp_add]
  · obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (ha.injective h)
    exact ⟨-m, by push_cast; nlinarith [Real.pi_pos]⟩
  · obtain ⟨s, rfl⟩ := Circle.exp_surjective z
    exact ⟨s / (2 * Real.pi), congrArg Circle.exp (mul_div_cancel₀ _ (by positivity))⟩

/-- **Curves crossing in charts.**  Subsets of a Hausdorff space are simple closed curves in general
position exactly when they are the images of curves that cross in charts at marked points, one for
each point on two of them. -/
theorem inGeneralPosition_iff [T2Space X] {c : ι → Set X} :
    InGeneralPosition c ↔
      ∃ D : Canon.AxisCrossings X ι {x // ∃ i j, i ≠ j ∧ x ∈ c i ∩ c j},
        ∀ i, range (D.curve i) = c i := by
  refine ⟨fun h => ?_, fun ⟨D, hD⟩ => funext hD ▸ inGeneralPosition D⟩
  choose γ hc hp hi hr using fun i => exists_range_eq (h.isSimpleClosedCurve i)
  obtain rfl : (fun i => range (γ i)) = c := funext hr
  obtain ⟨D, hD⟩ := exists_curve_eq hc hp hi h
  exact ⟨D, fun i => congrArg range (congrFun hD i)⟩

end Published2.Links.AxisCrossings
