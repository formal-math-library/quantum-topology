/-
The transport of a parallel section round the singular set of a bifold is a half turn.
-/
import Canon.Lemmas.FurtherProofs.BifoldPart.ChartPotential

/-!
# Half turns round the singular set

The parallel transport of a flat marked connection along paths off the singular set turns the planes
orthogonal to a parallel section without zeros.  Round the singular set this is a half turn, since
the local group of a singular point acts on the fibre by a half turn round the section.

## Main result

* `FurtherProofs.BifoldPart.transport_singular`
-/

open scoped Manifold ContDiff Topology Quaternion Real
open Set Filter InstantonWeb TopologicalSpace FloerAnalysis GaugeAnalysis Metric Topology
open FarTopology.Excision.ParallelFrame

noncomputable section

namespace FurtherProofs.BifoldPart

/-- A convex set stays connected without a subspace of codimension two. -/
private theorem isPreconnected_setOf_ne_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] {B : Set V}
    (hB : Convex ℝ B) {φ ψ : V →ₗ[ℝ] ℝ} {p q r : V} (hp : p ∈ B ∧ 0 < φ p ∧ 0 < ψ p)
    (hq : q ∈ B ∧ φ q < 0 ∧ 0 < ψ q) (hr : r ∈ B ∧ φ r < 0 ∧ ψ r < 0) :
    IsPreconnected {x ∈ B | φ x ≠ 0 ∨ ψ x ≠ 0} := by
  have h1 (f : V →ₗ[ℝ] ℝ) : IsPreconnected (B ∩ {x | 0 < f x}) :=
    (hB.inter (convex_halfSpace_gt f.isLinear 0)).isPreconnected
  have h2 (f : V →ₗ[ℝ] ℝ) : IsPreconnected (B ∩ {x | f x < 0}) :=
    (hB.inter (convex_halfSpace_lt f.isLinear 0)).isPreconnected
  have h3 : IsPreconnected (B ∩ {x | 0 < φ x} ∪ B ∩ {x | 0 < ψ x}) :=
    .union p ⟨hp.1, hp.2.1⟩ ⟨hp.1, hp.2.2⟩ (h1 φ) (h1 ψ)
  have h4 : IsPreconnected (B ∩ {x | φ x < 0} ∪ B ∩ {x | ψ x < 0}) :=
    .union r ⟨hr.1, hr.2.1⟩ ⟨hr.1, hr.2.2⟩ (h2 φ) (h2 ψ)
  refine (congrArg IsPreconnected (Set.ext fun x => ?_)).mpr
    (h3.union q (.inr ⟨hq.1, hq.2.2⟩) (.inl ⟨hq.1, hq.2.1⟩) h4)
  simp only [mem_union, mem_inter_iff, mem_ofPred_eq, ne_iff_lt_or_gt]
  tauto

/-- Near each singular point there is one whose stabiliser has order two. -/
private theorem exists_double {T : Finset (Fin 3)} {x : Coord 3} (hx : ¬IsFree T x)
    {W : Set (Coord 3)} (hW : W ∈ 𝓝 x) : ∃ s ∈ signGroup T, s ≠ 1 ∧ ∃ y ∈ W, signAct s y = y ∧
      ∃ k, y k ≠ 0 ∧ ∀ j, s j = if j = k then 1 else -1 := by
  obtain ⟨s, hs, hsx, hs1⟩ : ∃ s ∈ signGroup T, signAct s x = x ∧ s ≠ 1 := by
    simpa only [IsFree, not_forall, exists_prop] using hx
  obtain ⟨k, hk⟩ : ∃ k, ∀ j, s j = if j = k then 1 else -1 := by
    have h : ∀ s : Fin 3 → ℤˣ, ∏ k, s k = 1 → s ≠ 1 → ∃ k, ∀ j, s j = if j = k then 1 else -1 := by
      decide
    exact h s hs.2 hs1
  have hc : ContinuousAt (fun t : ℝ => x + t • EuclideanSpace.single k 1) 0 := by fun_prop
  obtain ⟨t, ht, ht'⟩ := (dense_compl_singleton (-x k)).inter_nhds_nonempty
    (hc.preimage_mem_nhds (by simpa using hW))
  refine ⟨s, hs, hs1, _, ht', PiLp.ext fun j => ?_, k, ?_, hk⟩
  · have h1 : ((s j : ℤ) : ℝ) * x j = x j := congrArg (fun y : Coord 3 => y j) hsx
    by_cases hj : j = k
    · simp [signAct, hk, hj]
    · simp [signAct, hj, h1]
  · simpa [add_eq_zero_iff_eq_neg'] using ht

/-- The free points of a ball around a point whose stabiliser has order two are connected. -/
private theorem isPreconnected_isFree {T : Finset (Fin 3)} {s : Fin 3 → ℤˣ} (hs : s ∈ signGroup T)
    {k : Fin 3} (hk : ∀ j, s j = if j = k then 1 else -1) {y : Coord 3} (hy : signAct s y = y)
    {r : ℝ} (hr : 0 < r) (hD : ∀ z ∈ ball y r, z k ≠ 0) :
    IsPreconnected {z ∈ ball y r | IsFree T z} := by
  have h0 : ∀ k : Fin 3, ∃ a b, a ≠ k ∧ b ≠ k ∧ a ≠ b ∧ ∀ j, j = k ∨ j = a ∨ j = b := by decide
  obtain ⟨a, b, ha, hb, hab, h1⟩ := h0 k
  have h2 {j : Fin 3} (hj : j ≠ k) : j ∈ T ∧ y j = 0 := by
    have h3 : s j = -1 := by rw [hk, if_neg hj]
    refine ⟨by_contra fun h => ?_, ?_⟩
    · rw [hs.1 j h] at h3
      exact absurd h3 (by decide)
    · have h4 : ((s j : ℤ) : ℝ) * y j = y j := congrArg (fun y : Coord 3 => y j) hy
      rw [h3] at h4
      push_cast at h4
      linarith
  have h3 {z : Coord 3} (hz : z ∈ ball y r) : IsFree T z ↔ z a ≠ 0 ∨ z b ≠ 0 := by
    rw [WebAtlas.isFree_iff]
    refine ⟨fun h => ?_, fun h i hi j hj hzi hzj => ?_⟩
    · by_contra! h4
      exact hab (h a (h2 ha).1 b (h2 hb).1 h4.1 h4.2)
    · have h4 := hD z hz
      rcases h1 i with rfl | rfl | rfl <;> rcases h1 j with rfl | rfl | rfl <;> tauto
  let p (α β : ℝ) : Coord 3 := y + (α • EuclideanSpace.single a 1 + β • EuclideanSpace.single b 1)
  have hp {α β : ℝ} (hα : |α| ≤ r / 3) (hβ : |β| ≤ r / 3) :
      p α β ∈ ball y r ∧ p α β a = α ∧ p α β b = β := by
    refine ⟨?_, ?_, ?_⟩
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
      refine (norm_add_le _ _).trans_lt ?_
      simp only [norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]
      linarith
    · simp [p, (h2 ha).2, hab]
    · simp [p, (h2 hb).2, hab.symm]
  have h5 : 0 < r / 3 := by linarith
  have h6 : -(r / 3) < 0 := neg_neg_of_pos h5
  have h4 : |r / 3| ≤ r / 3 ∧ |-(r / 3)| ≤ r / 3 := by rw [abs_neg, abs_of_pos h5, and_self]
  obtain ⟨p₁, hp₁, hq₁⟩ := hp h4.1 h4.1
  obtain ⟨p₂, hp₂, hq₂⟩ := hp h4.2 h4.1
  obtain ⟨p₃, hp₃, hq₃⟩ := hp h4.2 h4.2
  exact (congrArg IsPreconnected (Set.ext fun z => and_congr_right h3)).mpr
    (isPreconnected_setOf_ne_zero (φ := (EuclideanSpace.proj a : Coord 3 →L[ℝ] ℝ).toLinearMap)
      (ψ := (EuclideanSpace.proj b : Coord 3 →L[ℝ] ℝ).toLinearMap) (convex_ball y r)
        ⟨p₁, h5.trans_eq hp₁.symm, h5.trans_eq hq₁.symm⟩
          ⟨p₂, hp₂.trans_lt h6, h5.trans_eq hq₂.symm⟩ ⟨p₃, hp₃.trans_lt h6, hq₃.trans_lt h6⟩)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S w : Set M} {A : BifoldAtlas 3 I M S} {O : Opens M}
  {hO : Disjoint (O : Set M) S} {c : MarkedConnection A univ w} {u : FrameZeroForm A}
  {hu : c.bundle.IsZeroForm u}
  {hpar : ∀ i, ∀ x ∈ A.domain i, A.chart i x ∈ O → ∀ μ, covDeriv c.form u i x μ = 0}
  {hflat : ∀ i, ∀ x ∈ A.domain i, A.chart i x ∈ O → ∀ μ ν, curvature c.form i x μ ν = 0}

/-- **Round the singular set** the transport is a half turn. -/
theorem transport_singular {Θ : ∀ ⦃x y : O⦄, Path x y → Additive Circle}
    {χ : (flatSection hO hu hpar hflat).Frame → O → Additive Circle} (hΘ : IsPathInvariant Θ)
    (hχ : ∀ k l, ∀ x ∈ FlatSection.frameSet k ∩ FlatSection.frameSet l,
      χ l x = χ k x + FlatSection.squareChange l k x)
    (hΘχ : ∀ k (x y : O) (p : Path x y), (∀ t, p t ∈ FlatSection.frameSet k) → Θ p = χ k y - χ k x)
    {f : ℂ × ℝ → M} (hf : IsOpenEmbedding f) (hfS : ∀ q, f q ∈ S ↔ q.1 = 0)
    (hfO : ∀ q, q.1 ≠ 0 → f q ∈ O)
    (hfu : ∀ i, ∀ x ∈ A.domain i, A.chart i x ∈ range f → (∀ μ, covDeriv c.form u i x μ = 0) ∧
      u i x ≠ 0 ∧ ∀ μ ν, curvature c.form i x μ ν = 0) {r a : ℝ} (hr : 0 < r) {x : O} (p : Path x x)
    (hp : ∀ t : unitInterval, (p t : M) = f (r * Complex.exp (2 * π * t * Complex.I), a)) :
    Θ p = Additive.ofMul (Circle.exp π) := by
  -- the transport off the axis
  set F : OffAxis → O := fun q => ⟨f (q.1, q.2), hfO _ q.1.2⟩ with hF
  have hFc : Continuous F := (hf.continuous.comp (by fun_prop)).subtype_mk _
  obtain ⟨m, hm, hm0⟩ := exists_monodromy (hΘ.map hFc)
  have hcirc {ρ : ℝ} (hρ : 0 < ρ) (a : ℝ) : ∃ (y : OffAxis) (q : Path y y), ∀ t : unitInterval,
      (q t).1.1 = ρ * Complex.exp (2 * π * t * Complex.I) ∧ (q t).2 = a := by
    let e (t : unitInterval) : OffAxis := (⟨ρ * Complex.exp (2 * π * t * Complex.I), by
      simp [hρ.ne']⟩, a)
    exact ⟨e 0, ⟨⟨e, by fun_prop⟩, rfl, Prod.ext (Subtype.ext (by simp [e])) rfl⟩,
      fun t => ⟨rfl, rfl⟩⟩
  suffices h : m = Additive.ofMul (Circle.exp π) by
    obtain ⟨y, q, hq⟩ := hcirc hr a
    rw [← h, ← hm r a q hr hq]
    refine IsPathInvariant.congr Θ _ _ fun t => Subtype.ext ((hp t).trans ?_)
    rw [← (hq t).1, ← (hq t).2]
    rfl
  -- a singular point whose stabiliser has order two
  obtain ⟨i, x₀, hx₀, hx₀'⟩ := A.exists_chart (f 0)
  have hx₀f : ¬IsFree (A.axes i) x₀ := (A.chart_mem_iff i x₀ hx₀).1 (hx₀' ▸ (hfS 0).2 rfl)
  have hW {z : Coord 3} (hz : z ∈ A.domain i) (hzf : A.chart i z ∈ range f) :
      ∀ᶠ y in 𝓝 z, y ∈ A.domain i ∧ A.chart i y ∈ range f := by
    have h1 : ∀ᶠ y in 𝓝 z, y ∈ A.domain i := (A.isOpen_domain i).mem_nhds hz
    exact h1.and (((A.continuousOn_chart i).continuousAt h1).eventually
      (hf.isOpen_range.mem_nhds hzf))
  obtain ⟨s, hs, hs1, x₁, hx₁, hsx, k, hxk, hk⟩ := exists_double hx₀f (hW hx₀ ⟨0, hx₀'.symm⟩)
  have hpos : ∀ᶠ y in 𝓝 x₁, 0 < x₁ k * y k :=
    (continuousAt_const.mul (by fun_prop : ContinuousAt (fun y : Coord 3 => y k) x₁)).eventually
      (lt_mem_nhds (mul_self_pos.2 hxk))
  obtain ⟨ρ, hρ, g, hsub, hg, ha⟩ := exists_axisGauge c.isConnection hu
    ((hW hx₁.1 hx₁.2).and hpos) (fun y hy => (hfu i y hy.1 hy.2.1.2).2.2)
      (fun y hy => (hfu i y hy.1 hy.2.1.2).1) hx₁.1 (hfu i x₁ hx₁.1 hx₁.2).2.1
  set D := ball x₁ ρ with hD
  have hx₁D : x₁ ∈ D := mem_ball_self hρ
  have hDi : D ⊆ A.domain i := fun y hy => (hsub hy).1
  have hsD : MapsTo (signAct s) D D := fun y hy => by
    rw [hD, mem_ball] at hy ⊢
    refine lt_of_eq_of_lt ?_ hy
    nth_rw 1 [← hsx]
    rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun j _ => congrArg (· ^ 2) ?_)
    rcases Int.units_eq_one_or (s j) with h | h <;> simp [signAct, h]
  have hstab {s' : Fin 3 → ℤˣ} (hs' : s' ∈ signGroup (A.axes i)) {y : Coord 3} (hy : y ∈ D)
      (hy' : signAct s' y ∈ D) : s' = 1 ∨ s' = s := by
    have h1 : s' k = 1 := by
      refine (Int.units_eq_one_or _).resolve_right fun h => ?_
      have h2 := (hsub hy).2.2
      have h3 := (hsub hy').2.2
      have h4 : signAct s' y k = -y k := by simp [signAct, h]
      rw [h4] at h3
      linarith
    have h2 : ∀ (s' : Fin 3 → ℤˣ) (k : Fin 3), ∏ k, s' k = 1 → s' k = 1 →
        s' = 1 ∨ s' = fun j => if j = k then 1 else -1 := by decide
    exact (h2 s' k hs'.2 h1).imp_right fun h => h.trans (funext hk).symm
  have hconn := isPreconnected_isFree hs hk hsx hρ fun z hz h =>
    (hsub hz).2.2.ne' (by rw [h, mul_zero])
  have hfree {y : Coord 3} (hy : y ∈ D) (hyf : IsFree (A.axes i) y) :
      ∃ q : OffAxis, (F q : M) = A.chart i y := by
    obtain ⟨q, hq⟩ := (hsub hy).2.1.2
    have h1 : q.1 ≠ 0 := fun h => (A.chart_mem_iff i y (hDi hy)).1 (hq ▸ (hfS q).2 h) hyf
    exact ⟨(⟨q.1, h1⟩, q.2), hq⟩
  obtain ⟨X, hX, hXN⟩ := exists_chartPotential hχ hΘχ isOpen_ball hDi
    (fun y hy hyf => by obtain ⟨q, hq⟩ := hfree hy hyf; exact hq ▸ (F q).2) hg ha hs hsD
    fun y hy hyf q hq => isotropy_mul_self c.isConnection isOpen_ball hDi hg hs hs1 hsD hconn hx₁D
      hsx (fun s' hs' h => hstab hs' hx₁D (by rwa [h])) hy hyf hq
  have hXs {y y' : Coord 3} (hy : y ∈ D) (hyf : IsFree (A.axes i) y) (hy' : y' ∈ D)
      (h : A.chart i y = A.chart i y') : 2 • X y' = 2 • X y := by
    obtain ⟨s', hs', rfl⟩ := (A.chart_eq_iff i y (hDi hy) y' (hDi hy')).1 h
    rcases hstab hs' hy hy' with rfl | rfl
    · rw [FlatModel.signAct_one]
    · have h1 : 2 • Additive.ofMul (Circle.exp π) = 0 := by
        rw [two_nsmul, ← ofMul_mul, ← Circle.exp_add, ← two_mul, Circle.exp_two_pi, ofMul_one]
      rw [hX y hy hyf, nsmul_add, h1, add_zero]
  -- small circles round the singular set
  obtain ⟨q₁, hq₁⟩ := hx₁.2
  have hq₁0 : q₁.1 = 0 := (hfS q₁).1 <| hq₁ ▸ (A.chart_mem_iff i x₁ hx₁.1).2 fun h =>
    hs1 (h s hs hsx)
  have hN : IsOpen (A.chart i '' D) := A.isOpen_image i D isOpen_ball hDi
  obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhds_iff.1 (hf.continuous.continuousAt.preimage_mem_nhds
    (hN.mem_nhds (⟨x₁, hx₁D, hq₁.symm⟩ : f q₁ ∈ A.chart i '' D)))
  obtain ⟨y₀, q₀, hq₀⟩ := hcirc (half_pos hε) q₁.2
  have hq₀N (t : unitInterval) : (F (q₀ t) : M) ∈ A.chart i '' D := hεN <| by
    rw [mem_ball, Prod.dist_eq, max_lt_iff, hq₁0, (hq₀ t).1, (hq₀ t).2, dist_self]
    refine ⟨?_, hε⟩
    have h1 : (2 * π * t * Complex.I : ℂ) = ((2 * π * t : ℝ) : ℂ) * Complex.I := by push_cast; rfl
    rw [dist_zero_right, norm_mul, h1, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (half_pos hε).le]
    exact half_lt_self hε
  have hOf {y : Coord 3} (hy : y ∈ D) (h : A.chart i y ∈ O) : IsFree (A.axes i) y :=
    not_not.1 fun h1 => disjoint_left.1 hO h ((A.chart_mem_iff i y (hDi hy)).2 h1)
  have h2 : 2 • m = 0 := by
    let b (x : {x : O // (x : M) ∈ A.chart i '' D}) : Additive Circle := 2 • X x.2.choose
    have hb {x} {y : Coord 3} (hy : y ∈ D) (h : A.chart i y = x.1) : b x = 2 • X y :=
      hXs hy (hOf hy (h ▸ x.1.2)) x.2.choose_spec.1 (h.trans x.2.choose_spec.2.symm)
    have h3 (x) : ∃ U ∈ 𝓝 x, ∀ y z (p : Path y z), (∀ t, p t ∈ U) →
        2 • Θ (p.map continuous_subtype_val) = b z - b y := by
      obtain ⟨y, hy, hyx⟩ := x.2
      obtain ⟨N, hNo, hyN, hND, h4⟩ := hXN y hy (hOf hy (hyx ▸ x.1.2))
      refine ⟨{z | (z.1 : M) ∈ A.chart i '' N}, ((A.isOpen_image i N hNo fun z hz =>
        hDi (hND hz).1).preimage (by fun_prop)).mem_nhds ⟨y, hyN, hyx⟩, fun y' z' p hp => ?_⟩
      obtain ⟨y₁, h₁, h₁'⟩ := p.source ▸ hp 0
      obtain ⟨y₂, h₂, h₂'⟩ := p.target ▸ hp 1
      rw [hb (hND h₁).1 h₁', hb (hND h₂).1 h₂', ← nsmul_sub,
        h4 y₁ h₁ y₂ h₂ _ _ (p.map continuous_subtype_val) h₁'.symm h₂'.symm hp]
    let z₀ : {x : O // (x : M) ∈ A.chart i '' D} := ⟨F y₀, q₀.source ▸ hq₀N 0⟩
    let p₀ : Path z₀ z₀ := ⟨⟨fun t => ⟨F (q₀ t), hq₀N t⟩, by fun_prop⟩,
      Subtype.ext (congrArg F q₀.source), Subtype.ext (congrArg F q₀.target)⟩
    have h4 := ((hΘ.map continuous_subtype_val).nsmul 2).eq_sub_of_forall_nhds h3 p₀
    rw [sub_self] at h4
    rw [← hm _ _ q₀ (half_pos hε) hq₀]
    exact h4
  refine eq_half_turn h2 fun h0 => ?_
  -- a potential off the axis would give one near the singular point
  obtain ⟨b, hb⟩ := hm0 h0
  have := Subtype.preconnectedSpace hconn
  choose e he using fun y : {y ∈ D | IsFree (A.axes i) y} => hfree y.2.1 y.2.2
  have hec : Continuous e := by
    refine (hf.isInducing.comp (IsInducing.subtypeVal.prodMap IsInducing.id)).continuous_iff.2 ?_
    exact (continuousOn_iff_continuous_domRestrict.1 ((A.continuousOn_chart i).mono
      fun y hy => hDi hy.1)).congr fun y => (he y).symm
  have hloc : IsLocallyConstant fun y => X y.1 - b (e y) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun y => ?_
    obtain ⟨N, hNo, hy, hNP, h3⟩ := hXN y y.2.1 y.2.2
    obtain ⟨δ, hδ, hδN⟩ := Metric.isOpen_iff.1 hNo y hy
    filter_upwards [ball_mem_nhds y hδ] with y' hy'
    have hseg (t : unitInterval) : Path.segment (y : Coord 3) y' t ∈ N := hδN <| by
      rw [Path.segment_apply]
      exact (convex_ball _ δ).segment_subset (mem_ball_self hδ) hy'
        (segment_eq_image_lineMap ℝ y.1 y'.1 ▸ ⟨t.1, t.2, rfl⟩)
    let p : Path y y' := ⟨⟨fun t => ⟨_, hNP (hseg t)⟩, by fun_prop⟩,
      Subtype.ext (Path.source _), Subtype.ext (Path.target _)⟩
    have h4 := h3 y hy y' (hδN hy') _ _ ((p.map hec).map hFc) (he y) (he y') fun t =>
      ⟨_, hseg t, (he (p t)).symm⟩
    rw [hb] at h4
    exact sub_eq_sub_iff_sub_eq_sub.1 h4.symm
  obtain ⟨y, hy, h5⟩ := hq₀N 0
  have hyf := hOf hy (h5 ▸ (F _).2)
  have hyP : signAct s y ∈ {y ∈ D | IsFree (A.axes i) y} :=
    ⟨hsD hy, (WebAtlas.isFree_signAct s).2 hyf⟩
  have h6 := hloc.apply_eq_of_preconnectedSpace ⟨_, hyP⟩ ⟨y, hy, hyf⟩
  have h7 : e ⟨_, hyP⟩ = e ⟨y, hy, hyf⟩ := by
    have h8 : f ((e ⟨_, hyP⟩).1, (e ⟨_, hyP⟩).2) = f ((e ⟨y, hy, hyf⟩).1, (e ⟨y, hy, hyf⟩).2) :=
      (he ⟨_, hyP⟩).trans (((A.chart_eq_iff i y (hDi hy) _ (hDi (hsD hy))).2
        ⟨s, hs, rfl⟩).symm.trans (he ⟨y, hy, hyf⟩).symm)
    have h9 := Prod.mk.inj (hf.injective h8)
    exact Prod.ext (Subtype.ext h9.1) h9.2
  rw [h7, sub_left_inj, hX y hy hyf, add_eq_left] at h6
  exact Circle.exp_pi_ne_one h6

end FurtherProofs.BifoldPart
