/-
The jump of a domain across the tip of a finger.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.ProductPush
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.ProductSecond
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.ProductThird
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.ProductTip

/-!
# Jumps at the finger

Across a segment of the band of a push that crosses the pushed curve where that curve runs across
the band a function jumps by plus or minus its jump along the curve, the sign depending on the
place only.  The periodic domain of the finger, whose jump along the pushed curve is read at the
radius of the longitude, fixes the sign at the tip: the inside of the finger is one jump above the
outside.

## Main results

* `KnotFloer.SurgeryFormula.IsFingerPush.fingerPeriodic_eq_indicator`: the domain of the finger
  away from the tip.
* `KnotFloer.SurgeryFormula.IsFingerPush.sub_eq_of_hasJump_tip`: the jump at the tip.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery HeegaardFloer HeegaardFloer.CurveFamily
open FloerAnalysis.Isotopy (IsBand IsPositiveAt)
open FloerAnalysis.Degeneration (Gen)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- Near a point of one circle of a family off a closed set the family and the set are that
circle. -/
theorem eventually_mem_member [CompactSpace S] {d : ℕ} {fam : Fin d → Circle → S}
    (hfam : IsCurveFamily fam) {O : Set S} (hO : IsClosed O) {k : Fin d} {x : S}
    (hx : x ∈ range (fam k)) (hxO : x ∉ O) :
    ∀ᶠ y in 𝓝 x, y ∈ O ∪ circleSet fam → y ∈ range (fam k) := by
  have hcl : ∀ j, IsClosed (range (fam j)) := fun j =>
    (isCompact_range (hfam.continuous j)).isClosed
  have h1 : x ∉ O ∪ ⋃ j ∈ ({k}ᶜ : Set (Fin d)), range (fam j) := by
    rintro (h | h)
    · exact hxO h
    · obtain ⟨j, hj, hm⟩ := mem_iUnion₂.1 h
      exact (hfam.disjoint hj).le_bot ⟨hm, hx⟩
  filter_upwards [(hO.union ((toFinite _).isClosed_biUnion fun j _ => hcl j)).isOpen_compl
    |>.mem_nhds h1] with y hy hyC
  rcases hyC with h | h
  · exact absurd (Or.inl h) hy
  · obtain ⟨j, hj⟩ := mem_iUnion.1 h
    rcases eq_or_ne j k with rfl | hne
    · exact hj
    · exact absurd (Or.inr (mem_iUnion₂.2 ⟨j, hne, hj⟩)) hy

/-- **A segment along a band across a curve** that runs across it there: functions jump by their
jumps along the curve times one sign of the place. -/
theorem exists_sub_eq_mul_jump {G : ℝ × ℝ → S} (hG : IsBand G) (hpos : IsPositiveAt G 0)
    {c : Circle → S} (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) {p : ℝ × ℝ}
    (hp : |p.2| < 1) (hpc : G p ∈ range c) {g : ℝ → ℝ} (hg : HasDerivAt g 0 p.2)
    (honly : ∀ᶠ x in 𝓝 p, G x ∈ range c → x.1 = g x.2) :
    ∃ (s : ℤ) (θ : ℝ), c (Circle.exp θ) = G p ∧ ∀ {C : Set S}, IsClosed C → ∀ {f : S → ℤ},
      (∀ u ∈ Cᶜ, ∀ u' ∈ connectedComponentIn Cᶜ u, f u' = f u) →
      (∀ᶠ y in 𝓝 (G p), y ∈ C → y ∈ range c) → ∀ {n : ℤ}, HasJump f c θ n → ∀ {τ : ℝ}, 0 < τ →
      (∀ t ∈ Icc (-τ) τ, t ≠ 0 → G (p.1 + t, p.2) ∉ C) →
      f (G (p.1 - τ, p.2)) - f (G (p.1 + τ, p.2)) = s * n := by
  have := SmoothEmbedding.isManifold_real S
  obtain ⟨u, hu, r, w, hw, hLw, hr, hr0, hev⟩ :=
    exists_path_of_only (hG.isLocalDiffeomorphAt p hp) hc hpc
      (Φ := fun x => x.1 - g x.2)
      (hasFDerivAt_fst.sub (hg.comp_hasFDerivAt p hasFDerivAt_snd))
      (honly.mono fun x hx hxc => sub_eq_zero.2 (hx hxc))
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
  have hw1 : w.1 = 0 := by simpa using hLw
  have hw2 : w.2 ≠ 0 := fun h => hw (Prod.ext hw1 h)
  refine ⟨if 0 < w.2 then 1 else -1, θ, hu, fun {C} hC {f} hf hloc {n} hn {τ} hτ hoff => ?_⟩
  have hcurve : IsCurveFamily fun _ : Fin 1 => c :=
    Diag.isCurveFamily_of_isSmoothEmbedding (fun _ => hc) fun i j hij =>
      absurd (Subsingleton.elim i j) hij
  have ht : Tendsto (fun φ : ℝ => φ - θ) (𝓝 θ) (𝓝 0) :=
    (continuous_id.sub continuous_const).tendsto' θ 0 (sub_self θ)
  have hγ : HasDerivAt (fun φ => r (φ - θ)) w θ :=
    ((hr.scomp_of_eq θ ((hasDerivAt_id θ).sub_const θ) (by simp)).congr_deriv (one_smul ℝ w) :)
  have hcγ : ∀ᶠ φ in 𝓝 θ, c (Circle.exp φ) = G (r (φ - θ)) := by
    filter_upwards [ht.eventually hev] with φ hφ
    simpa [← Circle.exp_add] using hφ
  have hd := hG.contMDiff.mdifferentiableAt (x := p) (by simp)
  have key : ∀ {e : ℝ × ℝ}, 0 < w.1 * e.2 - w.2 * e.1 →
      (∀ t ∈ Icc (-τ) τ, t ≠ 0 → G (p + t • e) ∉ C) →
      f (G (p + τ • e)) - f (G (p + (-τ) • e)) = n := fun {e} he hoff' => by
    have := Plus.sub_eq_of_hasJump_coords_near (P := G) hC hf (hcurve.injective 0)
      (hcurve.contMDiff 0) (hcurve.velocity_ne_zero 0) hn (by rw [hu]; exact hloc) hγ hcγ
      (by simpa [hr0] using hd)
      (by
        have := hG.bandArea_pos hpos (p := p) hp
        rw [bandArea_self hd] at this
        exact (show r (θ - θ) = p by simp [hr0]).symm ▸ this) he hτ
      (hG.contMDiff.continuous.comp (by fun_prop)).continuousOn
      (by simpa [hr0] using hoff')
    simpa [hr0] using this
  have hadd : ∀ t : ℝ, p + t • ((1 : ℝ), (0 : ℝ)) = (p.1 + t, p.2) := fun t =>
    Prod.ext (by simp) (by simp)
  have hsub : ∀ t : ℝ, p + t • ((-1 : ℝ), (0 : ℝ)) = (p.1 - t, p.2) := fun t =>
    Prod.ext (by simp [sub_eq_add_neg]) (by simp)
  rcases hw2.lt_or_gt with h | h
  · have := key (e := (1, 0)) (by simp only [hw1]; linarith) fun t ht' hne => by
      rw [hadd]
      exact hoff t ht' hne
    rw [hadd, hadd, ← sub_eq_add_neg] at this
    rw [if_neg h.not_gt]
    linarith
  · have := key (e := (-1, 0)) (by simp only [hw1]; linarith) fun t ht' hne => by
      rw [hsub, sub_eq_add_neg]
      exact hoff (-t) ⟨by linarith [ht'.2], by linarith [ht'.1]⟩ (neg_ne_zero.2 hne)
    rw [hsub, hsub, sub_neg_eq_add] at this
    rw [if_pos h, one_mul]
    exact this

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}
  {T : Knot.Tube K} {t : ℕ} {φT : Fin t → E3 → Y} {ι : S → Y} {F : WindingFrame S (t + 1)}
  {a₀ δ₀ κ ν : ℝ} {q : ℕ} {i : ℤ} {δ : Circle → S} {Z : Set S} {G : ℝ × ℝ → S}
  {e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S} {σ : ℝ × ℝ → ℝ} {Λ : ℝ → ℝ} {ρ : ℝ}

namespace IsFingerPush

variable (P : IsFingerPush F a₀ δ₀ q i κ ν δ Z G e) (hq : 0 < q) (hδ : 0 < δ₀) (hδ1 : δ₀ ≤ 1)
  (hν : 0 < ν) (hν' : ν < 1 / 8)

include P hq hδ hδ1 hν hν'

omit [RiemannSurface S] in
/-- **Away from the tip the domain of the finger** is one below the meridian and zero elsewhere. -/
theorem fingerPeriodic_eq_indicator {x : S}
    (hx : x ∉ G '' (fingerSpan a₀ δ₀ q i ν ×ˢ Icc (1 / 4) (3 / 4))) :
    fingerPeriodic F a₀ δ₀ q i κ ν G x = (belowCore F κ ν).indicator 1 x := by
  obtain ⟨h01, h12, h23, h34, -⟩ := fingerSpan_order (a₀ := a₀) (i := i) hq hδ hδ1 hν hν'
  obtain ⟨hout, hmem, -⟩ := fingerEdge_spec (a₀ := a₀) (i := i) hq hδ hδ1 hν hν'
  set A := windowParam a₀ δ₀ q i (-(1 / 8) - ν)
  set B := windowParam a₀ δ₀ q (i + 1) 0
  have hu : ∀ {p : ℝ × ℝ}, p.2 ∈ Ioo (0 : ℝ) 1 → |p.2| < 1 := fun {p} hp =>
    abs_lt.2 ⟨by linarith [hp.1], hp.2⟩
  have hedge : ∀ {p : ℝ × ℝ}, p.1 ∈ fingerSpan a₀ δ₀ q i ν → p.2 ∈ Ioo (0 : ℝ) 1 → G p = x →
      fingerEdge a₀ δ₀ q i ν p.2 = A := fun {p} hp hp2 hpe =>
    hout _ (hu hp2) fun h => hx ⟨p, ⟨hp, Ioo_subset_Icc_self h⟩, hpe⟩
  have hL : x ∉ fingerLens a₀ δ₀ q i ν G := by
    rintro ⟨p, ⟨hp2, h1, h2⟩, hpe⟩
    have := hedge ⟨by linarith, by linarith [(hmem p.2).2]⟩ hp2 hpe
    linarith
  have hX : x ∈ fingerAnnulus F a₀ δ₀ q i κ ν G ↔ x ∈ belowCore F κ ν := by
    constructor
    · rintro (⟨h, -⟩ | ⟨p, ⟨hp, h⟩, rfl⟩)
      · exact h
      · rw [P.mem_belowCore_iff (Ioo_subset_Icc_self hp.1) (hu hp.2)]
        rw [hedge (Ioo_subset_Icc_self hp.1) hp.2 rfl, min_eq_left h12.le, max_eq_right h12.le]
          at h
        exact h
    · intro h
      by_cases hin : x ∈ G '' (Ioo (windowParam a₀ δ₀ q i (-(1 / 8) - ν / 2))
          (windowParam a₀ δ₀ q (i + 1) (-(1 / 24))) ×ˢ Ioo 0 1)
      · obtain ⟨p, hp, rfl⟩ := hin
        rw [P.mem_belowCore_iff (Ioo_subset_Icc_self hp.1) (hu hp.2)] at h
        refine Or.inr ⟨p, ⟨hp, ?_⟩, rfl⟩
        rwa [hedge (Ioo_subset_Icc_self hp.1) hp.2 rfl, min_eq_left h12.le, max_eq_right h12.le]
      · exact Or.inl ⟨h, hin⟩
  simp only [fingerPeriodic, indicator_of_notMem hL, mul_zero, add_zero]
  by_cases h : x ∈ belowCore F κ ν
  · rw [indicator_of_mem h, indicator_of_mem (hX.2 h)]
  · rw [indicator_of_notMem h, indicator_of_notMem (mt hX.1 h)]

variable (W : IsTubeFrame T φT ι F a₀ δ₀ σ) (hGb : IsCurveBand T ι q Λ ρ G)
  (hκ : 0 ≤ κ) (hκν : κ + ν < 1 / 8)

include W hGb hκ hκν

omit [RiemannSurface S] in
/-- The graph of the lowered height at the radius of the longitude is away from the finger. -/
theorem low_radius_notMem :
    F.band F.μ (F.s₀, lowHeight κ ν F.s₀ F.s₀) ∉
      G '' (fingerSpan a₀ δ₀ q i ν ×ˢ Icc (1 / 4) (3 / 4)) := by
  obtain ⟨-, -, hp⟩ := moveHeight_spec κ ν F.s₀
  have hb : |lowHeight κ ν F.s₀ F.s₀| < 1 :=
    ((moveHeight_mem hκ hν.le hκν F.s₀ F.s₀).2.1).trans (by norm_num)
  have he : lowHeight κ ν F.s₀ F.s₀ = -(1 / 4) - κ - ν := by
    rw [lowHeight, show F.s₀ - (F.s₀ + π) = π + ((-1 : ℤ) : ℝ) * (2 * π) by push_cast; ring,
      (productHeight_spec κ ν).2.2.int_mul (-1) π, productHeight_pi.2]
  rintro ⟨p, ⟨hp1, hp2⟩, hpe⟩
  have h2 : |p.2| < 1 := abs_lt.2 ⟨by linarith [hp2.1], by linarith [hp2.2]⟩
  have hA : p.1 = windowParam a₀ δ₀ q i (-(1 / 8) - ν) := (P.low_iff p hp1 h2).1
    ⟨Circle.exp F.s₀, (Manifold.circleDescent_exp ((F.isBand F.μ).periodic_graph hp) _).trans
      hpe.symm⟩
  obtain ⟨k, hk⟩ := hGb.exists_windowParam W hq h2 hb hpe
  have := (windowParam_inj hq hδ hδ1 (hk.symm.trans hA)
    (abs_le.2 ⟨by linarith [(abs_lt.1 hb).1], by linarith [(abs_lt.1 hb).2]⟩)).2
  linarith

/-- **The jump at the tip**: the inside of the finger is the jump of the pushed curve above the
outside. -/
theorem sub_eq_of_hasJump_tip [Nonempty S] :
    ∃ θ : ℝ, (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)) (Circle.exp θ) =
        G (fingerTip a₀ δ₀ q i, 1 / 2) ∧
      ∀ {C : Set S}, IsClosed C → ∀ {f : S → ℤ},
      (∀ u ∈ Cᶜ, ∀ u' ∈ connectedComponentIn Cᶜ u, f u' = f u) →
      (∀ᶠ y in 𝓝 (G (fingerTip a₀ δ₀ q i, 1 / 2)), y ∈ C →
        y ∈ range (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀))) → ∀ {n : ℤ},
      HasJump f (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)) θ n → ∀ {τ : ℝ}, 0 < τ →
      (∀ t ∈ Icc (-τ) τ, t ≠ 0 → G (fingerTip a₀ δ₀ q i + t, 1 / 2) ∉ C) →
      f (G (fingerTip a₀ δ₀ q i - τ, 1 / 2)) - f (G (fingerTip a₀ δ₀ q i + τ, 1 / 2)) = n := by
  classical
  have := SmoothEmbedding.isManifold_real S
  have := F.isOfType.compactSpace
  have := F.isOfType.t2Space
  obtain ⟨h01, h12, h23, h34, -⟩ := fingerSpan_order (a₀ := a₀) (i := i) hq hδ hδ1 hν hν'
  obtain ⟨-, hmem, htip, u₁, hu₁, hgu, -⟩ :=
    fingerEdge_spec (a₀ := a₀) (i := i) hq hδ hδ1 hν hν'
  obtain ⟨-, hs, hp⟩ := moveHeight_spec κ ν F.s₀
  have hm := fun s => moveHeight_mem hκ hν.le hκν F.s₀ s
  have hb1 : ∀ s, |lowHeight κ ν F.s₀ s| < 1 := fun s => (hm s).2.1.trans (by norm_num)
  have hb : ∀ s, |lowHeight κ ν F.s₀ s| < 3 / 4 := fun s => (hm s).2.1.trans (by norm_num)
  set T₀ := fingerTip a₀ δ₀ q i with hT₀
  set B := windowParam a₀ δ₀ q (i + 1) 0
  set c := ⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀) with hcdef
  have hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c :=
    ((F.isBand F.μ).isSmoothEmbedding_graph hs hp hb1).diffeomorph_comp e
  have hTs : T₀ ∈ fingerSpan a₀ δ₀ q i ν := ⟨by linarith, h34.le⟩
  have hgd : HasDerivAt (fingerEdge a₀ δ₀ q i ν) 0 (1 / 2) := by
    have hd : DifferentiableAt ℝ (fingerEdge a₀ δ₀ q i ν) (1 / 2) :=
      ((((cosineHump_spec (1 / 4) (1 / 2)).1.differentiable (by simp)) _).const_mul _).const_add _
    have hmax : IsLocalMax (fingerEdge a₀ δ₀ q i ν) (1 / 2) :=
      Eventually.of_forall fun u => htip.symm ▸ (hmem u).2
    exact hmax.deriv_eq_zero ▸ hd.hasDerivAt
  have hnear : ∀ᶠ x in 𝓝 (T₀, (1 / 2 : ℝ)), x.1 ∈ fingerSpan a₀ δ₀ q i ν ∧ |x.2| < 1 := by
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (Icc_mem_nhds
        (show windowParam a₀ δ₀ q i (-(1 / 8) - ν / 2) < T₀ by linarith) h34),
      continuous_snd.abs.continuousAt.preimage_mem_nhds
        (Iio_mem_nhds (show |(1 / 2 : ℝ)| < 1 by norm_num))] with x h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨σ₀, θ, hθ, key⟩ := exists_sub_eq_mul_jump P.isBand P.isPositiveAt hc
    (p := (T₀, 1 / 2)) (by norm_num)
    ((P.mem_range_pushed_iff hq hδ hδ1 hν hν' (p := (T₀, 1 / 2)) hTs (by norm_num)).2 htip.symm)
    hgd (hnear.mono fun x hx hxc =>
      (P.mem_range_pushed_iff hq hδ hδ1 hν hν' hx.1 hx.2).1 hxc)
  refine ⟨θ, hθ, fun {C} hC {f} hf hloc {n} hn {τ} hτ hoff => ?_⟩
  rw [key hC hf hloc hn hτ hoff]
  suffices hσ : σ₀ = 1 by rw [hσ, one_mul]
  -- the periodic domain of the finger with the jump one
  set a := waveFamily F lowWave c with ha
  have hv : |lowWave.1| + |lowWave.2| ≤ 1 / 4 := by norm_num [lowWave]
  have hv0 : lowWave ≠ 0 := by simp [lowWave]
  have hneg : ∀ s, lowHeight κ ν F.s₀ s < 0 := fun s => (hm s).2.2
  have hBs : B ∈ fingerSpan a₀ δ₀ q i ν := ⟨by linarith, by linarith⟩
  have hu : |u₁| < 1 := abs_lt.2 ⟨by linarith [hu₁.1], by linarith [hu₁.2]⟩
  let y : Gen a (waveFamily F 0 (F.core F.μ)) := ⟨moveTuple F lowWave 0 (G (B, u₁)),
    moveTuple_mem lowWave 0
      ((P.mem_range_pushed_iff hq hδ hδ1 hν hν' (p := (B, u₁)) hBs hu).2 hgu.symm)
      ((P.core_iff (B, u₁) hBs hu).2 rfl)⟩
  obtain ⟨φ, m, c', hφ, -, hjump, -, -⟩ :=
    P.exists_fingerClass hq hδ hδ1 hν hν' hv hv0 hb hneg y 1
  set g := fun x => m * fingerPeriodic F a₀ δ₀ q i κ ν G x + c'
  have hafam : IsCurveFamily a := isCurveFamily_waveFamily (hv.trans (by norm_num)) hc
    (P.missesTunnels_pushed hb1)
  have hbc : IsClosed (circleSet F.core) := DomainBoundary.isClosed_curves F.isCurveFamily_core
  have hgC : IsClosed (circleSet F.core ∪ circleSet a) :=
    hbc.union (DomainBoundary.isClosed_curves hafam)
  have hgconst : ∀ u ∈ (circleSet F.core ∪ circleSet a)ᶜ,
      ∀ u' ∈ connectedComponentIn (circleSet F.core ∪ circleSet a)ᶜ u, g u' = g u := by
    have e' : offCurves (range ∘ a) (range ∘ waveFamily F 0 (F.core F.μ)) =
        (circleSet F.core ∪ circleSet a)ᶜ := by
      rw [waveFamily_core, union_comm]
      rfl
    intro u hu u' hu'
    rw [← e'] at hu hu'
    exact hφ.eq_of_mem_connectedComponentIn hafam.isClosed_range
      (fun k => (isCurveFamily_waveFamily (v := 0) (γ := F.core F.μ) (by simp)
        (F.isSmoothEmbedding_core F.μ) (missesTunnels_core F)).isClosed_range k) hu hu'
  have hga : a F.μ = c := waveFamily_self _ _
  have hgjump : ∀ θ', c (Circle.exp θ') ∉ circleSet F.core → HasJump g c θ' 1 := fun θ' h => by
    rw [← hga]
    refine hjump θ' fun j hj => h ?_
    rw [waveFamily_self, waveFamily_core] at hj
    exact mem_iUnion.2 ⟨j, hj⟩
  have hgloc : ∀ {x}, x ∈ range c → x ∉ circleSet F.core →
      ∀ᶠ y in 𝓝 x, y ∈ circleSet F.core ∪ circleSet a → y ∈ range c := fun {x} h h' => by
    rw [← hga] at h ⊢
    exact eventually_mem_member hafam hbc h h'
  -- its value one at the radius of the longitude
  set l₀ := lowHeight κ ν F.s₀ F.s₀
  set K₀ := G '' (fingerSpan a₀ δ₀ q i ν ×ˢ Icc (1 / 4) (3 / 4))
  have hK₀ : IsClosed K₀ := ((isCompact_Icc.prod isCompact_Icc).image
    P.isBand.contMDiff.continuous).isClosed
  have hbox : ∀ {x}, x ∉ K₀ → e x = x := fun {x} hx => P.fixes x fun ⟨p, hp, hpx⟩ =>
    hx ⟨p, ⟨(fingerBox_subset hp).1, Ioo_subset_Icc_self hp.2⟩, hpx⟩
  have hx₀K : F.band F.μ (F.s₀, l₀) ∉ K₀ :=
    P.low_radius_notMem hq hδ hδ1 hν hν' W hGb hκ hκν
  have hcont : Continuous (F.band F.μ) := (F.isBand F.μ).contMDiff.continuous
  have hlow : ∀ r, graphCircle (F.band F.μ) (lowHeight κ ν F.s₀) (Circle.exp r) =
      F.band F.μ (r, lowHeight κ ν F.s₀ r) :=
    Manifold.circleDescent_exp ((F.isBand F.μ).periodic_graph hp)
  have hcx₀ : c (Circle.exp F.s₀) = F.band F.μ (F.s₀, l₀) := by
    rw [hcdef, comp_apply, hlow, hbox hx₀K]
  have hcγ : ∀ᶠ r in 𝓝 F.s₀, c (Circle.exp r) = F.band F.μ (r, lowHeight κ ν F.s₀ r) := by
    filter_upwards [(hcont.comp (continuous_id.prodMk hs.continuous)).continuousAt.preimage_mem_nhds
      (hK₀.isOpen_compl.mem_nhds hx₀K)] with r hr
    rw [hcdef, comp_apply, hlow]
    exact hbox hr
  have hx₀core : F.band F.μ (F.s₀, l₀) ∉ circleSet F.core :=
    F.notMem_core (hb1 _) (hneg _).ne
  obtain ⟨τ₀, hτ₀, hball⟩ := Metric.eventually_nhds_iff.1
    (((hcont.comp (by fun_prop : Continuous fun t : ℝ => (F.s₀, l₀ + t))).tendsto'
      (0 : ℝ) (F.band F.μ (F.s₀, l₀)) (by simp)).eventually
        (hK₀.isOpen_compl.mem_nhds hx₀K))
  set τ₁ := min (τ₀ / 2) (min (-l₀ / 2) (1 / 8))
  have hτ₁ : 0 < τ₁ := lt_min (half_pos hτ₀) (lt_min (by linarith [hneg F.s₀]) (by norm_num))
  have h1 := min_le_left (τ₀ / 2) (min (-l₀ / 2) (1 / 8))
  have h2 := min_le_right (τ₀ / 2) (min (-l₀ / 2) (1 / 8))
  have hτ₁' : τ₁ < τ₀ ∧ τ₁ < -l₀ ∧ τ₁ ≤ 1 / 8 :=
    ⟨by linarith, by linarith [h2.trans (min_le_left _ _), hneg F.s₀], h2.trans (min_le_right _ _)⟩
  have hl₀ : |l₀| < 1 / 2 := (hm F.s₀).2.1
  have hsmall : ∀ t : ℝ, |t| ≤ τ₁ → F.band F.μ (F.s₀, l₀ + t) ∉ K₀ ∧ |l₀ + t| < 1 ∧
      l₀ + t ≠ 0 ∧ (F.band F.μ (F.s₀, l₀ + t) ∈ belowCore F κ ν ↔ 0 < t) := by
    intro t ht
    obtain ⟨ht1, ht2⟩ := abs_le.1 ht
    obtain ⟨hl1, hl2⟩ := abs_lt.1 hl₀
    have h1 : |l₀ + t| < 1 := abs_lt.2 ⟨by linarith [hτ₁'.2.2], by linarith [hτ₁'.2.2]⟩
    have h0 : l₀ + t < 0 := by linarith [hτ₁'.2.1]
    refine ⟨hball (by rw [Real.dist_eq, sub_zero]; linarith [hτ₁'.1]), h1, h0.ne,
      ⟨fun ⟨s', θ', hθ', he⟩ => ?_, fun h => ⟨F.s₀, l₀ + t, ⟨by linarith, h0⟩, rfl⟩⟩⟩
    obtain ⟨h2, k, hk⟩ := (F.isBand F.μ).injective (F.s₀, l₀ + t) (s', θ') h1
      (abs_lt.2 ⟨by linarith [(abs_lt.1 (hb1 s')).1, hθ'.1], by linarith [hθ'.2]⟩) he
    simp only at h2 hk
    rw [show s' = F.s₀ + (-k : ℤ) * (2 * π) by push_cast; linarith, hp.int_mul] at hθ'
    linarith [hθ'.1]
  have hgval : ∀ t : ℝ, |t| ≤ τ₁ → g (F.band F.μ (F.s₀, l₀ + t)) =
      m * (if 0 < t then 1 else 0) + c' := fun t ht => by
    obtain ⟨hK, -, -, hiff⟩ := hsmall t ht
    simp only [g, P.fingerPeriodic_eq_indicator hq hδ hδ1 hν hν' hK, indicator_apply, hiff,
      Pi.one_apply]
  have hm1 : m = 1 := by
    have h := Plus.sub_eq_of_hasJump_coords_near (P := F.band F.μ) hgC hgconst
      (hc.isEmbedding.injective) ((hc.contMDiff.comp contMDiff_circleExp).of_le (by simp))
      (fun u => hga ▸ hafam.velocity_ne_zero F.μ u) (hgjump F.s₀ (hcx₀.symm ▸ hx₀core))
      (hcx₀.symm ▸ hgloc ⟨_, hcx₀⟩ hx₀core)
      (γ := fun r => (r, lowHeight κ ν F.s₀ r))
      (v := (1, deriv (lowHeight κ ν F.s₀) F.s₀))
      ((hasDerivAt_id _).prodMk (hs.differentiable (by simp) _).hasDerivAt)
      hcγ ((F.isBand F.μ).contMDiff.mdifferentiableAt (by simp))
      (F.band_pos F.μ _ (hb1 F.s₀)) (e := ((0 : ℝ), (1 : ℝ))) (by norm_num) hτ₁
      (hcont.comp (by fun_prop)).continuousOn
      (fun r hr hr0 => by
        simp only [Prod.smul_mk, smul_eq_mul, mul_zero, mul_one, Prod.mk_add_mk, add_zero]
        obtain ⟨hK, h1, h0, -⟩ := hsmall r (abs_le.2 hr)
        rintro (h | h)
        · exact F.band_notMem_core (j := F.μ) (p := (F.s₀, l₀ + r)) h1 h0 h
        · obtain ⟨k, hk⟩ := mem_iUnion.1 h
          rcases eq_or_ne k F.μ with rfl | hkμ
          · rw [hga] at hk
            obtain ⟨u, hu⟩ := hk
            have := ((F.isBand F.μ).mem_range_graphCircle_iff hp hb1 (p := (F.s₀, l₀ + r)) h1).1
              ⟨u, e.injective (hu.trans (hbox hK).symm)⟩
            simp only at this
            exact hr0 (by simpa [l₀] using this)
          · exact band_notMem_wave (hv.trans (by norm_num)) _ hkμ (p := (F.s₀, l₀ + r)) h1 hk)
    simp only [Prod.smul_mk, smul_eq_mul, mul_zero, mul_one, Prod.mk_add_mk, add_zero] at h
    rw [hgval τ₁ (abs_of_pos hτ₁).le, hgval (-τ₁) (by rw [abs_neg, abs_of_pos hτ₁]),
      if_pos hτ₁, if_neg (by linarith)] at h
    linarith
  -- at the tip
  set τ₂ := min (T₀ - B) (windowParam a₀ δ₀ q (i + 1) (-(1 / 24)) - T₀) / 2 with hτ₂e
  have hτ₂ : 0 < τ₂ := half_pos (lt_min (by linarith) (by linarith))
  have hτ₂' : τ₂ < T₀ - B ∧ τ₂ < windowParam a₀ δ₀ q (i + 1) (-(1 / 24)) - T₀ :=
    ⟨by linarith [min_le_left (T₀ - B) (windowParam a₀ δ₀ q (i + 1) (-(1 / 24)) - T₀), hτ₂e],
      by linarith [min_le_right (T₀ - B) (windowParam a₀ δ₀ q (i + 1) (-(1 / 24)) - T₀), hτ₂e]⟩
  have hspan : ∀ t, |t| ≤ τ₂ → T₀ + t ∈ Ioo (windowParam a₀ δ₀ q i (-(1 / 8) - ν / 2))
      (windowParam a₀ δ₀ q (i + 1) (-(1 / 24))) ∧ B < T₀ + t := fun t ht => by
    obtain ⟨h1, h2⟩ := abs_le.1 ht
    exact ⟨⟨by linarith [hτ₂'.1], by linarith [hτ₂'.2]⟩, by linarith [hτ₂'.1]⟩
  have hTcore : G (T₀, 1 / 2) ∉ circleSet F.core := fun h => by
    obtain ⟨-, -, h3⟩ := P.mem_families_iff hq hδ hδ1 hν hν' (p := (T₀, 1 / 2)) hTs (by norm_num)
    exact h23.ne' (h3.1 h)
  have htips := key hgC hgconst (hgloc ⟨_, hθ⟩ hTcore) (hgjump θ (hθ.symm ▸ hTcore)) hτ₂
    fun t ht hne h => by
      obtain ⟨hI, hB⟩ := hspan t (abs_le.2 ht)
      obtain ⟨-, h2, h3⟩ := P.mem_families_iff hq hδ hδ1 hν hν' (p := (T₀ + t, 1 / 2))
        (Ioo_subset_Icc_self hI) (by norm_num)
      rcases h with h | h
      · exact hB.ne' (h3.1 h)
      · exact hne (by have := h2.1 h; simp only at this; linarith [htip])
  simp only [g, hm1, one_mul] at htips
  rw [P.fingerPeriodic_window hq hδ hδ1 hν hν' (p := (T₀ - τ₂, 1 / 2))
      (by simpa [sub_eq_add_neg] using (hspan (-τ₂) (by rw [abs_neg, abs_of_pos hτ₂])).1)
      (by norm_num) (by simp only [htip]; intro h; linarith)
      (by intro h; simp only at h; linarith [hτ₂'.1]),
    P.fingerPeriodic_window hq hδ hδ1 hν hν' (p := (T₀ + τ₂, 1 / 2))
      (hspan τ₂ (abs_of_pos hτ₂).le).1 (by norm_num) (by simp only [htip]; intro h; linarith)
      (by intro h; simp only at h; linarith [hτ₂'.2]),
    if_pos (by simp only [htip]; linarith), if_neg (by simp only [not_lt]; linarith [hτ₂'.1]),
    if_neg (by simp only [htip, not_lt]; linarith), if_neg (by simp only [not_lt]; linarith)]
    at htips
  linarith

end IsFingerPush

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
