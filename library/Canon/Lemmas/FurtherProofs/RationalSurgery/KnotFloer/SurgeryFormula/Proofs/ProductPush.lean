/-
The band of the finger along the second curve.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.ProductBoxPush
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.ProductStrands

/-!
# The band of the finger

In a band along the second curve a point on a height of the band of the meridian lies at the
parameter of that height in some window.  The second curve passes the lowered height only beside
the opposite radius, where it is constant.  So a narrow band misses what the curve misses over the
span of a finger and meets the lowered height and the meridian there in the segments at their
parameters, and between these it stays outside the strip between the two.

## Main results

* `KnotFloer.SurgeryFormula.IsCurveBand.exists_windowParam`: the parameter of a height.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.exp_windowParam_of_mem_graph`: the places of a graph
  on the curve.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.exists_fingerPush`: the finger push exists.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery HeegaardFloer
open FloerAnalysis.Isotopy (IsBand IsPositiveAt)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

/-- Nearby heights have one parameter only once. -/
theorem windowParam_inj {a₀ δ₀ : ℝ} {q : ℕ} (hq : 0 < q) (hδ : 0 < δ₀) (hδ1 : δ₀ ≤ 1) {k l : ℤ}
    {θ θ' : ℝ} (he : windowParam a₀ δ₀ q k θ = windowParam a₀ δ₀ q l θ') (hθ : |θ - θ'| ≤ 2) :
    k = l ∧ θ = θ' := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [windowParam, windowParam, div_left_inj' hq'] at he
  have h1 : ((k - l : ℤ) : ℝ) * (2 * π) = δ₀ * (θ - θ') := by push_cast; linarith
  have h2 : |((k - l : ℤ) : ℝ)| * (2 * π) < 1 * (2 * π) := by
    calc |((k - l : ℤ) : ℝ)| * (2 * π) = |δ₀ * (θ - θ')| := by
          rw [← h1, abs_mul, abs_of_pos Real.two_pi_pos]
      _ ≤ 1 * 2 := by
          rw [abs_mul, abs_of_pos hδ]
          exact mul_le_mul hδ1 hθ (abs_nonneg _) zero_le_one
      _ < 1 * (2 * π) := by linarith [Real.pi_gt_three]
  have h3 : |((k - l : ℤ) : ℝ)| < 1 := lt_of_mul_lt_mul_right h2 Real.two_pi_pos.le
  have h4 : |k - l| < 1 := by exact_mod_cast (by rwa [Int.cast_abs] : ((|k - l| : ℤ) : ℝ) < 1)
  obtain rfl : k = l := by rw [abs_lt] at h4; omega
  refine ⟨rfl, mul_left_cancel₀ hδ.ne' ?_⟩
  linarith

/-- Middle heights in the span are those of the window of the foot below the box or of the next
window above it. -/
theorem windowParam_mem_span {a₀ δ₀ ν : ℝ} {q : ℕ} {i l : ℤ} {θ : ℝ} (hq : 0 < q) (hδ : 0 < δ₀)
    (hδ1 : δ₀ ≤ 1) (hν : 0 < ν) (hν' : ν < 1 / 8) (hθ : |θ| ≤ 1 / 2)
    (h : windowParam a₀ δ₀ q l θ ∈ fingerSpan a₀ δ₀ q i ν) :
    (l = i ∧ θ ≤ -(1 / 8) - ν / 2) ∨ (l = i + 1 ∧ -(1 / 24) ≤ θ) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  obtain ⟨h1, h2⟩ := h
  simp only [windowParam, div_le_div_iff_of_pos_right hq'] at h1 h2
  push_cast at h2
  obtain ⟨hθ1, hθ2⟩ := abs_le.1 hθ
  have hπ := Real.pi_gt_three
  have hl : i ≤ l := by
    by_contra hlt
    have : (l : ℝ) ≤ i - 1 := by exact_mod_cast (show l ≤ i - 1 by omega)
    nlinarith
  have hl' : l ≤ i + 1 := by
    by_contra hlt
    have : (i : ℝ) + 2 ≤ l := by exact_mod_cast (show i + 2 ≤ l by omega)
    nlinarith
  rcases (show l = i ∨ l = i + 1 by omega) with rfl | rfl
  · exact Or.inl ⟨rfl, le_of_mul_le_mul_left (by linarith) hδ⟩
  · push_cast at h1 h2
    exact Or.inr ⟨rfl, le_of_mul_le_mul_left (by linarith) hδ⟩

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- **A tube about the core** over a compact set of parameters misses a closed set that the core
misses there. -/
theorem exists_compact_tube {G : ℝ × ℝ → S} (hG : IsBand G) {Y : Set ℝ} (hY : IsCompact Y)
    {Z : Set S} (hZ : IsClosed Z) (hoff : ∀ y ∈ Y, G (y, 0) ∉ Z) :
    ∃ r > 0, ∀ y ∈ Y, ∀ u, |u| ≤ r → G (y, u) ∉ Z := by
  have hopen : ∀ y ∈ Y, ∀ᶠ z in 𝓝 ((0 : ℝ), y), G (z.2, z.1) ∉ Z := fun y hy =>
    (hG.contMDiff.continuous.comp (continuous_snd.prodMk continuous_fst)).continuousAt
      (x := ((0 : ℝ), y)) |>.preimage_mem_nhds (hZ.isOpen_compl.mem_nhds (hoff y hy))
  obtain ⟨g, hg, hball⟩ := Metric.eventually_nhds_iff.1
    (hY.eventually_forall_of_forall_eventually (P := fun u y => G (y, u) ∉ Z) hopen)
  exact ⟨g / 2, half_pos hg, fun y hy u hu =>
    hball (by rw [Real.dist_eq, sub_zero]; linarith) y hy⟩

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}
  {T : Knot.Tube K} {t : ℕ} {φT : Fin t → E3 → Y} {ι : S → Y} {F : WindingFrame S (t + 1)}
  {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ} {q : ℕ} {ρ : ℝ} {G : ℝ × ℝ → S} {Λ : ℝ → ℝ}

/-- The band narrowed. -/
theorem IsCurveBand.scale (hG : IsCurveBand T ι q Λ ρ G) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    IsCurveBand T ι q Λ (ρ * r) fun p => G (p.1, r * p.2) where
  isBand := by
    simpa using hG.isBand.shear (f := fun _ => (0 : ℝ)) contDiff_const (fun _ => rfl) hr
      fun _ => by simpa using hr1
  pos := mul_pos hG.pos hr
  apply_eq p hp := by
    have h : |r * p.2| < 1 := by
      rw [abs_mul, abs_of_pos hr]
      nlinarith [abs_nonneg p.2]
    rw [hG.apply_eq (p.1, r * p.2) h]
    ring_nf

/-- **A point of a height of the band of the meridian** is at a parameter of that height. -/
theorem IsCurveBand.exists_windowParam (hG : IsCurveBand T ι q Λ ρ G)
    (W : IsTubeFrame T φT ι F a₀ δ₀ σ) (hq : 0 < q) {p : ℝ × ℝ} (hp : |p.2| < 1) {s θ : ℝ}
    (hθ : |θ| < 1) (he : G p = F.band F.μ (s, θ)) : ∃ k, p.1 = windowParam a₀ δ₀ q k θ := by
  have e := congrArg ι he
  rw [hG.apply_eq p hp, W.level_band (s, θ) hθ] at e
  obtain ⟨⟨k, hk⟩, -⟩ := torusPoint_eq_iff.1 e
  simp only at hk
  refine ⟨k, ?_⟩
  rw [windowParam, eq_div_iff (by exact_mod_cast hq.ne' : (q : ℝ) ≠ 0)]
  linarith

namespace IsTwistedSystem

variable [RiemannSurface S] {n : ℤ} {m a : ℕ} {ε b c η φ : ℝ} {γ δ : Circle → S}
  (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ)
  (hb8 : b + ε * q ≤ F.s₀ + 1 / 8)

include D hb8

omit [RiemannSurface S] in
/-- The levels of the middle lie beside the opposite radius. -/
theorem exists_offset_middle (j : ℤ) {θ : ℝ} (hθ : |θ| ≤ 1 / 4) :
    ∃ o : ℝ, o ∈ Ioo (0 : ℝ) (1 / 8) ∧ ∃ k : ℤ,
      twistLevel q n m a ε (b + c) j θ = F.s₀ + π + o + k * (2 * π) :=
  ⟨_, ⟨(D.strandOffset_mem j).1, (D.strandOffset_mem j).2.trans_le (by linarith)⟩, _,
    twistLevel_offset (n := n) (m := m) (a := a) (b + c) F.s₀ j hθ⟩

omit [RiemannSurface S] in
/-- **A graph on the curve**: a graph that leaves the middle only off the second family and is
constant beside the opposite radius meets the curve at the parameters of that constant. -/
theorem exp_windowParam_of_mem_graph {h : ℝ → ℝ} {θ₀ : ℝ} (hper : Periodic h (2 * π))
    (hclear : ∀ s, |h s| ≤ 1 / 4 ∨ F.band F.μ (s, h s) ∉ circleSet (fractionalFamily F δ))
    (hflat : ∀ s, s - (F.s₀ + π) ∈ Ioo (0 : ℝ) (1 / 8) → h s = θ₀) {y : ℝ}
    (hy : δ (Circle.exp y) ∈ range (graphCircle (F.band F.μ) h)) :
    ∃ l, y = windowParam a₀ δ₀ q l θ₀ := by
  obtain ⟨u, hu⟩ := hy
  obtain ⟨s, rfl⟩ := Circle.exp_surjective u
  rw [graphCircle, Manifold.circleDescent_exp ((F.isBand F.μ).periodic_graph hper)] at hu
  have hθ : |h s| ≤ 1 / 4 := (hclear s).resolve_right fun hn => hn (mem_iUnion.2
    ⟨F.μ, Circle.exp y, by rw [fractionalFamily_self]; exact hu.symm⟩)
  obtain ⟨l, he, k, hk⟩ := D.second.curve.exists_window_of_eq D.second.strands D.second.frame
    D.second.injective (hθ.trans (by norm_num)) hu.symm
  obtain ⟨o, ho, k', hk'⟩ := D.exists_offset_middle hb8 ((n + q * m) * l) hθ
  have hs : h s = θ₀ := by
    have hs' : s = F.s₀ + π + o + ((k' + k : ℤ) : ℝ) * (2 * π) := by
      rw [hk, hk']; push_cast; ring
    rw [hs', hper.int_mul (k' + k)]
    exact hflat _ (by simpa using ho)
  rw [hs] at he
  obtain ⟨j, hj⟩ := Circle.exp_eq_exp.1 he
  refine ⟨l + j * q, ?_⟩
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast D.second.strands.pos.ne'
  rw [hj, windowParam]
  push_cast
  field_simp
  ring

variable {κ ν : ℝ}

/-- **The finger push exists.**  For a band along the second curve and a closed set that the curve
misses over the span of the window `i` there are a narrower band and a push. -/
theorem exists_fingerPush (hG : IsCurveBand T ι q
      (stackedLevel (n + q * m) a₀ δ₀ (angleStrands σ (twistLevel q n m a ε (b + c)))) ρ G)
    (hκ : 0 ≤ κ) (hν : 0 < ν) (hκν : κ + ν < 1 / 16)
    (hclear : ∀ s, |lowHeight κ ν F.s₀ s| ≤ 1 / 4 ∨
      F.band F.μ (s, lowHeight κ ν F.s₀ s) ∉ circleSet (fractionalFamily F δ))
    {Z : Set S} (hZ : IsClosed Z) (i : ℤ)
    (hZoff : ∀ y ∈ fingerSpan a₀ δ₀ q i ν, δ (Circle.exp y) ∉ Z) :
    ∃ (ρ' : ℝ) (G' : ℝ × ℝ → S) (e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S),
      IsCurveBand T ι q
        (stackedLevel (n + q * m) a₀ δ₀ (angleStrands σ (twistLevel q n m a ε (b + c)))) ρ' G' ∧
      IsFingerPush F a₀ δ₀ q i κ ν δ Z G' e := by
  have := F.isOfType.compactSpace
  have := F.isOfType.t2Space
  have := SmoothEmbedding.isManifold_real S
  have hq : 0 < q := D.second.strands.pos
  have W := D.second.frame
  have hι := D.second.injective
  have hA := D.second.strands.isAngleStrands W hι
  have hν8 : ν < 1 / 8 := by linarith
  have hax : ∀ y, δ (Circle.exp y) = G (y, 0) :=
    hG.apply_zero hι (hA.isSlopeLevel W.pos W.le_one) D.second.curve.apply_eq
  obtain ⟨h01, h12, h23, h34, -⟩ := fingerSpan_order (a₀ := a₀) (i := i) hq W.pos W.le_one hν hν8
  set lo := windowParam a₀ δ₀ q i (-(1 / 8) - ν / 2)
  set hi := windowParam a₀ δ₀ q (i + 1) (-(1 / 24))
  set A := windowParam a₀ δ₀ q i (-(1 / 8) - ν) with hAdef
  set B := windowParam a₀ δ₀ q (i + 1) 0 with hBdef
  set h := lowHeight κ ν F.s₀ with hh
  have hhs : ContDiff ℝ ∞ h := (moveHeight_spec κ ν F.s₀).2.1
  have hhp : Periodic h (2 * π) := (moveHeight_spec κ ν F.s₀).2.2
  have hhb : ∀ s, |h s| < 1 / 2 := fun s => (moveHeight_mem hκ hν.le (by linarith) F.s₀ s).2.1
  have hhneg : ∀ s, h s < 0 := fun s => (moveHeight_mem hκ hν.le (by linarith) F.s₀ s).2.2
  have hflat : ∀ s, s - (F.s₀ + π) ∈ Icc (-1) (1 / 2 : ℝ) → h s = -(1 / 8) - ν := fun s hs => by
    have e := (productHeight_of_le (κ := κ) (δ := ν) hs.1 (by linarith [hs.2])).2
    have hc : cosineHump (1 / 4) (3 / 4) (s - (F.s₀ + π)) = 0 := cosineHump_eq_zero (by norm_num)
      (by rw [abs_of_neg (by linarith [hs.2])]; linarith [hs.2])
      (by rw [abs_of_neg (by linarith [hs.2])]; linarith [hs.1, Real.pi_gt_three])
    rw [hh]
    show loweredHeight κ ν _ = _
    rw [e, hc]
    ring
  -- the middle beside the opposite radius
  set O : Set (ℝ × ℝ) := {p | p.1 - (F.s₀ + π) ∈ Ioo (-1) (1 / 2 : ℝ) ∧ |p.2| < 1 / 2}
  have hOo : IsOpen O := ((isOpen_Ioo.preimage (by fun_prop : Continuous fun p : ℝ × ℝ =>
    p.1 - (F.s₀ + π))).inter (isOpen_lt continuous_snd.abs continuous_const))
  set U : Set S := F.band F.μ '' O
  have hUo : IsOpen U := (F.isBand F.μ).isOpen_image hOo fun p hp => hp.2.trans (by norm_num)
  have hδU : ∀ l θ, |θ| ≤ 1 / 4 → δ (Circle.exp (windowParam a₀ δ₀ q l θ)) ∈ U := fun l θ hθ => by
    rw [windowParam, D.second.curve.apply_exp_band D.second.strands W hι l (hθ.trans (by norm_num))]
    obtain ⟨o, ho, k, hk⟩ := D.exists_offset_middle hb8 ((n + q * m) * l) hθ
    refine ⟨(F.s₀ + π + o, θ), ⟨?_, hθ.trans_lt (by norm_num)⟩, ?_⟩
    · simp only [add_sub_cancel_left]
      exact ⟨by linarith [ho.1], by linarith [ho.2]⟩
    · rw [hk, (F.isBand F.μ).periodic_int]
  set low := range (graphCircle (F.band F.μ) h) with hlowdef
  have hlc : IsClosed low := (isCompact_range ((F.isBand F.μ).isSmoothEmbedding_graph hhs hhp
    fun s => (hhb s).trans (by norm_num)).contMDiff.continuous).isClosed
  have hδlow : ∀ y, δ (Circle.exp y) ∉ low \ U := fun y hy => by
    obtain ⟨l, rfl⟩ := D.exp_windowParam_of_mem_graph hb8 hhp hclear
      (fun s hs => hflat s ⟨by linarith [hs.1], by linarith [hs.2]⟩) hy.1
    exact hy.2 (hδU l _ (abs_le.2 ⟨by linarith, by linarith⟩))
  -- the narrower band
  obtain ⟨r₁, hr₁, hr₁'⟩ := exists_band_tube hG.isBand isClosed_univ (fun _ _ _ => mem_univ _)
    (isClosed_halfBands (F := F)) fun y _ hm => by
      rw [← hax] at hm
      obtain ⟨j, hj, p, hp, e⟩ := mem_iUnion₂.1 hm
      exact D.second.missesTunnels j hj p hp _ e
  obtain ⟨r₂, hr₂, hr₂'⟩ := exists_compact_tube hG.isBand (isCompact_Icc (a := lo) (b := hi))
    (hlc.sdiff hUo) fun y _ => hax y ▸ hδlow y
  obtain ⟨r₃, hr₃, hr₃'⟩ := exists_compact_tube hG.isBand (isCompact_Icc (a := lo) (b := hi)) hZ
    fun y hy => hax y ▸ hZoff y hy
  obtain ⟨r₄, hr₄, hr₄'⟩ := exists_compact_tube hG.isBand
    ((finite_singleton B).insert A).isCompact hUo.isClosed_compl fun y hy => by
      rw [← hax, notMem_compl_iff]
      rcases hy with rfl | rfl
      exacts [hδU i _ (abs_le.2 ⟨by linarith, by linarith⟩), hδU (i + 1) 0 (by norm_num)]
  set r := min (min r₁ r₂) (min (min r₃ r₄) 1)
  have hr : 0 < r := lt_min (lt_min hr₁ hr₂) (lt_min (lt_min hr₃ hr₄) one_pos)
  set G' : ℝ × ℝ → S := fun p => G (p.1, r * p.2)
  have hG' := hG.scale hr ((min_le_right _ _).trans (min_le_right _ _))
  have hsmall : ∀ {x : ℝ}, |x| < 1 → |r * x| ≤ r := fun {x} hx => by
    rw [abs_mul, abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le hx.le
  have hpos : IsPositiveAt G' 0 := hG'.bandArea_pos W hι hA (p := (0, 0)) (by simp)
  -- the two segments
  have hlow : ∀ p : ℝ × ℝ, p.1 ∈ fingerSpan a₀ δ₀ q i ν → |p.2| < 1 → (G' p ∈ low ↔ p.1 = A) := by
    intro p hp hp'
    constructor
    · intro hm
      have hU' : G' p ∈ U := by
        by_contra hn
        exact hr₂' p.1 hp _ ((hsmall hp').trans ((min_le_left _ _).trans (min_le_right _ _)))
          ⟨hm, hn⟩
      obtain ⟨x, hx, hxe⟩ := hU'
      have hx1 : |x.2| < 1 := hx.2.trans (by norm_num)
      have hxl : x.2 = h x.1 := ((F.isBand F.μ).mem_range_graphCircle_iff hhp
        (fun s => (hhb s).trans (by norm_num)) hx1).1 (hxe ▸ hm)
      rw [hflat x.1 (Ioo_subset_Icc_self hx.1)] at hxl
      obtain ⟨k, hk⟩ := hG'.exists_windowParam W hq hp' hx1 hxe.symm
      rw [hk, hxl] at hp
      rcases windowParam_mem_span hq W.pos W.le_one hν hν8
        (abs_le.2 ⟨by linarith, by linarith⟩) hp with ⟨rfl, -⟩ | ⟨-, hle⟩
      · rw [hk, hxl]
      · linarith
    · intro he
      have hU' : G' p ∈ U := not_not.1 fun hn =>
        hr₄' p.1 (by simp [he]) _ ((hsmall hp').trans ((min_le_right _ _).trans
          ((min_le_left _ _).trans (min_le_right _ _)))) hn
      obtain ⟨x, hx, hxe⟩ := hU'
      obtain ⟨k, hk⟩ := hG'.exists_windowParam W hq hp' (hx.2.trans (by norm_num)) hxe.symm
      have e := (windowParam_inj hq W.pos W.le_one (hk.symm.trans he) (by
        obtain ⟨h1, h2⟩ := abs_lt.1 hx.2
        exact abs_le.2 ⟨by linarith, by linarith⟩)).2
      rw [← hxe, show x = (x.1, h x.1) from Prod.ext rfl (by
        rw [hflat x.1 (Ioo_subset_Icc_self hx.1), e])]
      exact ⟨Circle.exp x.1, Manifold.circleDescent_exp ((F.isBand F.μ).periodic_graph hhp) x.1⟩
  have hcore : ∀ p : ℝ × ℝ, p.1 ∈ fingerSpan a₀ δ₀ q i ν → |p.2| < 1 →
      (G' p ∈ range (F.core F.μ) ↔ p.1 = B) := by
    intro p hp hp'
    constructor
    · rintro ⟨v, hv⟩
      obtain ⟨s, rfl⟩ := Circle.exp_surjective v
      rw [F.core_exp] at hv
      obtain ⟨k, hk⟩ := hG'.exists_windowParam W hq hp' (θ := 0) (by simp) hv.symm
      rw [hk] at hp
      rcases windowParam_mem_span hq W.pos W.le_one hν hν8 (by norm_num) hp with
        ⟨-, hle⟩ | ⟨rfl, -⟩
      · linarith
      · exact hk
    · intro he
      have hU' : G' p ∈ U := not_not.1 fun hn =>
        hr₄' p.1 (by simp [he]) _ ((hsmall hp').trans ((min_le_right _ _).trans
          ((min_le_left _ _).trans (min_le_right _ _)))) hn
      obtain ⟨x, hx, hxe⟩ := hU'
      obtain ⟨k, hk⟩ := hG'.exists_windowParam W hq hp' (hx.2.trans (by norm_num)) hxe.symm
      have e := (windowParam_inj hq W.pos W.le_one (hk.symm.trans he) (by
        obtain ⟨h1, h2⟩ := abs_lt.1 hx.2
        exact abs_le.2 ⟨by linarith, by linarith⟩)).2
      exact ⟨Circle.exp x.1, by rw [F.core_exp, ← hxe, show (x.1, (0 : ℝ)) = x from
        Prod.ext rfl e.symm]⟩
  -- the strip between the lowered height and the meridian
  set O' : Set (ℝ × ℝ) := {p | h p.1 < p.2 ∧ p.2 < 0}
  set P : Set S := F.band F.μ '' O'
  have hPo : IsOpen P := (F.isBand F.μ).isOpen_image
    ((isOpen_lt (hhs.continuous.comp continuous_fst) continuous_snd).inter
      (isOpen_lt continuous_snd continuous_const))
    fun p hp => abs_lt.2 ⟨by linarith [hp.1, (abs_lt.1 (hhb p.1)).1], by linarith [hp.2]⟩
  set P' : Set S := F.band F.μ '' {p | h p.1 ≤ p.2 ∧ p.2 ≤ 0}
  have hP'c : IsClosed P' := by
    suffices e : P' = F.band F.μ '' ((Icc 0 (2 * π) ×ˢ Icc (-1) 0) ∩ {p | h p.1 ≤ p.2}) by
      rw [e]
      exact (((isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le
        (hhs.continuous.comp continuous_fst) continuous_snd)).image
          (F.isBand F.μ).contMDiff.continuous).isClosed
    refine Subset.antisymm ?_ (image_mono fun p hp => ⟨hp.2, hp.1.2.2⟩)
    rintro _ ⟨p, ⟨h1, h2⟩, rfl⟩
    have hk : toIcoMod Real.two_pi_pos 0 p.1 =
        p.1 + ((-toIcoDiv Real.two_pi_pos 0 p.1 : ℤ) : ℝ) * (2 * π) := by
      rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul]; push_cast; ring
    have hm := toIcoMod_mem_Ico Real.two_pi_pos 0 p.1
    refine ⟨(toIcoMod Real.two_pi_pos 0 p.1, p.2),
      ⟨⟨⟨hm.1, by linarith [hm.2]⟩, by linarith [(abs_lt.1 (hhb p.1)).1], h2⟩, ?_⟩, ?_⟩
    · show h _ ≤ p.2
      rw [hk, hhp.int_mul]
      exact h1
    · rw [hk]
      exact (F.isBand F.μ).periodic_int _ _ _
  have hedge : ∀ x ∈ P', x ∈ P ∨ x ∈ low ∨ x ∈ range (F.core F.μ) := by
    rintro _ ⟨p, ⟨h1, h2⟩, rfl⟩
    rcases h1.eq_or_lt with e | h1
    · exact Or.inr (Or.inl ⟨Circle.exp p.1, by
        rw [graphCircle, Manifold.circleDescent_exp ((F.isBand F.μ).periodic_graph hhp), e]⟩)
    rcases h2.eq_or_lt with e | h2
    · exact Or.inr (Or.inr ⟨Circle.exp p.1, by rw [F.core_exp, ← e]⟩)
    exact Or.inl ⟨p, ⟨h1, h2⟩, rfl⟩
  have hpiece : ∀ (Y : Set ℝ) (y₀ : ℝ), IsPreconnected Y → y₀ ∈ Y →
      Y ⊆ fingerSpan a₀ δ₀ q i ν → A ∉ Y → B ∉ Y → ∀ y ∈ Y, ∀ u : ℝ, |u| < 1 →
        (G' (y, u) ∈ P ↔ δ (Circle.exp y₀) ∈ P) := by
    intro Y y₀ hY hy₀ hYs hAY hBY
    set C := G' '' (Y ×ˢ Ioo (-1 : ℝ) 1)
    have hC : IsPreconnected C :=
      (hY.prod isPreconnected_Ioo).image _ hG'.isBand.contMDiff.continuous.continuousOn
    have hsub : C ⊆ P ∪ P'ᶜ := by
      rintro _ ⟨p, hp, rfl⟩
      by_cases h : G' p ∈ P'
      · rcases hedge _ h with h | h | h
        · exact Or.inl h
        · exact absurd ((hlow p (hYs hp.1) (abs_lt.2 hp.2)).1 h ▸ hp.1) hAY
        · exact absurd ((hcore p (hYs hp.1) (abs_lt.2 hp.2)).1 h ▸ hp.1) hBY
      · exact Or.inr h
    have hPP : P ⊆ P' := image_mono fun p (hp : h p.1 < p.2 ∧ p.2 < 0) => ⟨hp.1.le, hp.2.le⟩
    have hdisj : Disjoint P P'ᶜ := disjoint_compl_right.mono_left hPP
    have h0 : G' (y₀, 0) = δ (Circle.exp y₀) := by rw [hax]; simp [G']
    intro y hy u hu
    constructor <;> intro hm
    · rw [← h0]
      exact hC.subset_left_of_subset_union hPo hP'c.isOpen_compl hdisj hsub
        ⟨_, ⟨(y, u), ⟨hy, abs_lt.1 hu⟩, rfl⟩, hm⟩ ⟨(y₀, 0), ⟨hy₀, by norm_num⟩, rfl⟩
    · exact hC.subset_left_of_subset_union hPo hP'c.isOpen_compl hdisj hsub
        ⟨_, ⟨(y₀, 0), ⟨hy₀, by norm_num⟩, rfl⟩, h0 ▸ hm⟩ ⟨(y, u), ⟨hy, abs_lt.1 hu⟩, rfl⟩
  have hmid : ∀ l θ, |θ| ≤ 1 / 4 →
      (δ (Circle.exp (windowParam a₀ δ₀ q l θ)) ∈ P ↔ θ ∈ Ioo (-(1 / 8) - ν) 0) := by
    intro l θ hθ
    rw [windowParam, D.second.curve.apply_exp_band D.second.strands W hι l (hθ.trans (by norm_num))]
    obtain ⟨o, ho, k, hk⟩ := D.exists_offset_middle hb8 ((n + q * m) * l) hθ
    have hl : ∀ j : ℤ, h (twistLevel q n m a ε (b + c) ((n + q * m) * l) θ + j * (2 * π)) =
        -(1 / 8) - ν := fun j => by
      rw [hk, hhp.int_mul j, hhp.int_mul k]
      exact hflat _ ⟨by linarith [ho.1], by linarith [ho.2]⟩
    refine ⟨fun ⟨x, hx, hxe⟩ => ?_, fun hθ' => ⟨_, ⟨?_, hθ'.2⟩, rfl⟩⟩
    · have hx1 : |x.2| < 1 :=
        abs_lt.2 ⟨by linarith [hx.1, (abs_lt.1 (hhb x.1)).1], by linarith [hx.2]⟩
      obtain ⟨e, j, hj⟩ := (F.isBand F.μ).injective x _ hx1 (hθ.trans_lt (by norm_num)) hxe
      simp only at e hj
      have := hx.1
      rw [show x.1 = twistLevel q n m a ε (b + c) ((n + q * m) * l) θ + (j : ℝ) * (2 * π) by
        linarith, hl j, e] at this
      exact ⟨this, e ▸ hx.2⟩
    · have := hl 0
      rw [Int.cast_zero, zero_mul, add_zero] at this
      simpa [this] using hθ'.1
  have hbetween : ∀ p : ℝ × ℝ, p.1 ∈ fingerSpan a₀ δ₀ q i ν → |p.2| < 1 →
      ((∃ s θ, θ ∈ Ioo (h s) 0 ∧ G' p = F.band F.μ (s, θ)) ↔ p.1 ∉ Icc A B) := by
    intro p hp hp'
    rw [show (∃ s θ, θ ∈ Ioo (h s) 0 ∧ G' p = F.band F.μ (s, θ)) ↔ G' p ∈ P from
      ⟨fun ⟨s, θ, hθ, e⟩ => ⟨(s, θ), hθ, e.symm⟩, fun ⟨x, hx, e⟩ => ⟨x.1, x.2, hx, e.symm⟩⟩]
    by_cases hAB : p.1 ∈ Icc A B
    · refine iff_of_false (fun hm => ?_) (fun h => h hAB)
      rcases hAB.1.eq_or_lt with e | h1
      · obtain ⟨x, hx, hxe⟩ := hm
        have hl := (hlow p hp hp').2 e.symm
        rw [← hxe] at hl
        exact hx.1.ne' (((F.isBand F.μ).mem_range_graphCircle_iff hhp
          (fun s => (hhb s).trans (by norm_num)) (abs_lt.2
            ⟨by linarith [hx.1, (abs_lt.1 (hhb x.1)).1], by linarith [hx.2]⟩)).1 hl)
      rcases hAB.2.eq_or_lt with e | h2
      · obtain ⟨x, hx, hxe⟩ := hm
        obtain ⟨v, hv⟩ := (hcore p hp hp').2 e
        obtain ⟨s, rfl⟩ := Circle.exp_surjective v
        rw [F.core_exp, ← hxe] at hv
        exact hx.2.ne ((F.isBand F.μ).injective (s, 0) x (by simp) (abs_lt.2
          ⟨by linarith [hx.1, (abs_lt.1 (hhb x.1)).1], by linarith [hx.2]⟩) hv).1.symm
      set θm := -(1 / 8) - 3 * ν / 2 with hθm
      have hym : windowParam a₀ δ₀ q i θm ∈ Ioo A B := by
        have hq' : (0 : ℝ) < q := by exact_mod_cast hq
        simp only [hAdef, hBdef, windowParam, mem_Ioo, div_lt_div_iff_of_pos_right hq', hθm]
        push_cast
        constructor <;> nlinarith [W.pos, W.le_one, Real.pi_gt_three]
      have := (hpiece (Ioo A B) _ isPreconnected_Ioo hym
        (fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩) (fun h => lt_irrefl _ h.1)
        (fun h => lt_irrefl _ h.2) p.1 ⟨h1, h2⟩ p.2 hp').1 hm
      exact absurd ((hmid i θm (abs_le.2 ⟨by linarith, by linarith⟩)).1 this).1 (by linarith)
    · refine iff_of_true ?_ hAB
      rcases lt_or_ge p.1 A with h1 | h1
      · refine (hpiece (Ico lo A) lo isPreconnected_Ico ⟨le_rfl, h01⟩
          (fun y hy => ⟨hy.1, by linarith [hy.2]⟩) (fun h => lt_irrefl _ h.2)
          (fun h => by linarith [h.2]) p.1 ⟨hp.1, h1⟩ p.2 hp').2 ?_
        exact (hmid i _ (abs_le.2 ⟨by linarith, by linarith⟩)).2 ⟨by linarith, by linarith⟩
      · have h2 : B < p.1 := lt_of_not_ge fun h => hAB ⟨h1, h⟩
        refine (hpiece (Ioc B hi) hi isPreconnected_Ioc ⟨by linarith, le_rfl⟩
          (fun y hy => ⟨by linarith [hy.1], hy.2⟩) (fun h => by linarith [h.1])
          (fun h => lt_irrefl _ h.1) p.1 ⟨h2, hp.2⟩ p.2 hp').2 ?_
        exact (hmid (i + 1) _ (by norm_num)).2 ⟨by linarith, by norm_num⟩
  obtain ⟨e, hdet, hfix, hedge'⟩ :=
    exists_fingerDiffeomorph hG'.isBand hpos (a₀ := a₀) i hq W.pos W.le_one hν hν8
  exact ⟨_, G', e, hG', {
    isBand := hG'.isBand
    isPositiveAt := hpos
    apply_zero := fun y => by rw [hax]; simp [G']
    tunnels := fun p hp =>
      hr₁' p.1 (mem_univ _) _ ((hsmall hp).trans ((min_le_left _ _).trans (min_le_left _ _)))
    misses := fun p hp hp' => hr₃' p.1 hp _ ((hsmall hp').trans ((min_le_right _ _).trans
      ((min_le_left _ _).trans (min_le_left _ _))))
    low_iff := hlow
    core_iff := hcore
    between_iff := hbetween
    det_pos := hdet
    fixes := hfix
    apply_edge := hedge' }⟩

end IsTwistedSystem

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
