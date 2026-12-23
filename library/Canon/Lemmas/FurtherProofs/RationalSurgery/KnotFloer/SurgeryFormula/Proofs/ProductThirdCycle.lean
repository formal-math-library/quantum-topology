/-
The pair of the third step: admissibility, periodic classes and the cycle.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.ProductTip
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.ProductTipSums

/-!
# The pair of the third step

A periodic domain of the finger and the meridian is, out of the tunnels, a multiple of the domain
of the finger up to a constant, and in each tunnel two lenses of opposite values.  Read at a point
of the band below the meridian this takes both signs unless it is zero, so the pair is admissible
there, has the periodic classes, and with two cuts of the labels beside the second curve the tuple
at the first crossing is a cycle.

## Main results

* `KnotFloer.SurgeryFormula.IsMovePair.eq_zero_of_tunnelOutside`: the lenses in the tunnels.
* `KnotFloer.SurgeryFormula.IsFingerPush.isAdmissible_pushed`: admissibility.
* `KnotFloer.SurgeryFormula.IsFingerPush.hasMeridianClasses_third`: the periodic classes.
* `KnotFloer.SurgeryFormula.IsFingerPush.holdsForGenericPath_thirdCycle`: the cycle.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FurtherProofs.RationalSurgery.FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.Weighted HeegaardFloer
  HeegaardFloer.CurveFamily
open FloerAnalysis.Isotopy (wave abs_wave_le)
open FloerAnalysis.Degeneration (Gen)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open FurtherProofs.RationalSurgery

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {t : ℕ}
  {F : WindingFrame S (t + 1)}

/-- **The lenses in the tunnels**: a periodic domain without negative values that vanishes out of
the tunnels is zero, as the two lenses over a tunnel have opposite values. -/
theorem IsMovePair.eq_zero_of_tunnelOutside {v v' : ℝ × ℝ} {γ γ' : Circle → S}
    (h : IsMovePair F v v' γ γ') {O : Set S} {f : S → ℤ}
    (hf : IsPeriodicDomain univ (circleSet (waveFamily F v γ)) (circleSet (waveFamily F v' γ')) O f)
    (hnn : ∀ p ∉ circleSet (waveFamily F v γ) ∪ circleSet (waveFamily F v' γ'), 0 ≤ f p)
    (hout : ∀ p ∈ tunnelOutside F (waveFamily F v γ) (waveFamily F v' γ'), f p = 0) :
    ∀ p ∉ circleSet (waveFamily F v γ) ∪ circleSet (waveFamily F v' γ'), f p = 0 := by
  classical
  obtain ⟨T, hT⟩ := h.isWavePair.exists_table
  have hconst := DomainBoundary.eq_on_regions_of_isPeriodicDomain hf
  have heq := T.eqOn_spread (f := f) hconst hout
  set w := fun c => regionValue f (T.region c)
  have hpos : ∀ c, 0 ≤ w c := fun c => by
    obtain ⟨p, hp⟩ := T.region_nonempty c
    have hoff := RegionTable.mem_offCurves (T.region_mem c) hp
    have e := heq hoff
    rw [T.spread_apply _ hp] at e
    exact e ▸ hnn p hoff
  have hzero : ∀ c, w c = 0 := by
    rintro ⟨j, b⟩
    have hsum := DomainBoundary.alternatingSum_eq_zero hf (T.crossing (.inl (j, true))).2
      (T.isCrossingChart (.inl (j, true)))
    have hq : ∀ k, f (quadrantPoint (CornerChart.onUniv (T.chart (.inl (j, true)))) k) =
        T.spread w (quadrantPoint (CornerChart.onUniv (T.chart (.inl (j, true)))) k) := fun k =>
      heq (quadrantPoint_mem_offCurves (T.isCrossingChart (.inl (j, true))) k)
    have hval := T.alternatingSum_eq w (.inl (j, true))
    simp only [CornerChart.alternatingSum, hq] at hsum hval
    rw [hval] at hsum
    simp only [RegionTable.quarterValue, hT.quarter] at hsum
    change w (j, true) - 0 + w (j, false) - 0 = 0 at hsum
    have h1 := hpos (j, true)
    have h2 := hpos (j, false)
    cases b <;> omega
  intro p hp
  rw [heq (show p ∈ offCurves _ _ from hp)]
  unfold RegionTable.spread
  split_ifs <;> simp [hzero]

namespace IsFingerPush

variable [Nonempty S] {a₀ δ₀ κ ν : ℝ} {q : ℕ} {i : ℤ} {δ : Circle → S} {Z : Set S}
  {G : ℝ × ℝ → S} {e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S}
  (P : IsFingerPush F a₀ δ₀ q i κ ν δ Z G e) (hq : 0 < q) (hδ : 0 < δ₀) (hδ1 : δ₀ ≤ 1)
  (hν : 0 < ν) (hν' : ν < 1 / 8) {v : ℝ × ℝ} (hv : |v.1| + |v.2| ≤ 1 / 4) (hv0 : v ≠ 0)
  (hb : ∀ s, |lowHeight κ ν F.s₀ s| < 3 / 4) (hneg : ∀ s, lowHeight κ ν F.s₀ s < 0)
  {r r₁ : ℝ} (hr : r ∈ Ioo (lowHeight κ ν F.s₀ F.s₀) 0) (hr₁ : r₁ ∈ Ioo (0 : ℝ) 1)
  (hrZ : F.band F.μ (F.s₀, r) ∈ Z) (hr₁Z : F.band F.μ (F.s₀, r₁) ∈ Z)

include P hq hδ hδ1 hν hν' hv hb hneg

omit [RiemannSurface S] [Nonempty S] hq hδ hδ1 hneg in
/-- A point of the band of the meridian off the meridian and the second curve that the band of
the finger misses is off both families and out of the tunnels. -/
theorem band_mem_tunnelOutside {s θ : ℝ} (hθ : |θ| < 1) (h0 : θ ≠ 0)
    (hl : θ ≠ lowHeight κ ν F.s₀ s) (hZ : F.band F.μ (s, θ) ∈ Z) :
    F.band F.μ (s, θ) ∈ tunnelOutside F
      (waveFamily F v (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)))
      (waveFamily F 0 (F.core F.μ)) := by
  have hb1 : ∀ s, |lowHeight κ ν F.s₀ s| < 1 := fun s => (hb s).trans (by norm_num)
  refine ⟨fun h => ?_, fun j hj p hp h => ?_⟩
  · rcases h with h | h <;> obtain ⟨j, hj⟩ := mem_iUnion.1 h <;>
      rcases eq_or_ne j F.μ with rfl | hjμ
    · simp only [comp_apply, waveFamily_self] at hj
      obtain ⟨u, hu⟩ := hj
      have hfix := P.apply_eq_self (x := F.band F.μ (s, θ)) (Or.inr hZ)
      exact hl (((F.isBand F.μ).mem_range_graphCircle_iff (moveHeight_spec κ ν F.s₀).2.2 hb1
        (p := (s, θ)) hθ).1 ⟨u, e.injective (hu.trans hfix.symm)⟩)
    · exact band_notMem_wave (hv.trans (by norm_num)) _ hjμ (p := (s, θ)) hθ hj
    · simp only [comp_apply, waveFamily_self] at hj
      exact h0 (((F.isBand F.μ).mem_range_graphCircle_iff (f := fun _ => (0 : ℝ)) (fun _ => rfl)
        (fun _ => by norm_num) (p := (s, θ)) hθ).1 hj)
    · exact band_notMem_wave (v := 0) (by simp) _ hjμ (p := (s, θ)) hθ hj
  · refine hj (F.band_disjoint j F.μ (p.1, p.2 / 2) (s, θ) ?_ hθ h)
    show |p.2 / 2| < 1
    rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    linarith [abs_nonneg p.2]

omit [RiemannSurface S] [Nonempty S] hb hneg in
/-- A point in the band of the push off the finger and the meridian is off both families and out
of the tunnels. -/
theorem window_mem_tunnelOutside {p : ℝ × ℝ} (hp : p.1 ∈ fingerSpan a₀ δ₀ q i ν)
    (hp2 : |p.2| < 1) (hg : p.1 ≠ fingerEdge a₀ δ₀ q i ν p.2)
    (hM : p.1 ≠ windowParam a₀ δ₀ q (i + 1) 0) :
    G p ∈ tunnelOutside F
      (waveFamily F v (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)))
      (waveFamily F 0 (F.core F.μ)) := by
  refine ⟨fun h => ?_, fun j hj x hx h =>
    P.tunnels p hp2 (h ▸ band_mem_halfBands hj (p := (x.1, x.2 / 2)) ?_)⟩
  · rcases h with h | h
    · exact hg ((P.mem_range_pushed_iff hq hδ hδ1 hν hν' hp hp2).1
        ((P.mem_circleSet_window_iff (hv.trans (by norm_num)) _ hp2).1 h))
    · exact hM ((P.core_iff p hp hp2).1 ((P.mem_circleSet_window_iff (by simp) _ hp2).1 h))
  · rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    linarith

include hv0 hr hr₁ hrZ hr₁Z

/-- **The pair of the finger and the meridian is admissible** read at a point of the band below
the meridian. -/
theorem isAdmissible_pushed
    (hp₀ : F.band F.μ (F.s₀, r) ∉
      circleSet (waveFamily F v (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀))) ∪
      circleSet (waveFamily F 0 (F.core F.μ))) :
    ((P.isMovePair_pushed hq hδ hδ1 hν hν' hv hv0 hb fun s => (hneg s).ne).diagram
      hp₀).IsAdmissible := by
  classical
  have hb1 : ∀ s, |lowHeight κ ν F.s₀ s| < 1 := fun s => (hb s).trans (by norm_num)
  have hmp := P.isMovePair_pushed hq hδ hδ1 hν hν' hv hv0 hb fun s => (hneg s).ne
  obtain ⟨h01, h12, h23, h34, -⟩ := fingerSpan_order (a₀ := a₀) (i := i) hq hδ hδ1 hν hν'
  obtain ⟨-, -, htip, u₁, hu₁, hgu, -⟩ := fingerEdge_spec (a₀ := a₀) (i := i) hq hδ hδ1 hν hν'
  set a := waveFamily F v (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀))
  set b := waveFamily F 0 (F.core F.μ)
  set D := hmp.diagram hp₀
  set M := windowParam a₀ δ₀ q (i + 1) 0
  suffices key : ∀ f : S → ℤ, IsPeriodicDomain univ (circleSet a) (circleSet b)
      (range fun _ : Fin 1 => F.band F.μ (F.s₀, r)) f →
      (∀ p ∉ circleSet a ∪ circleSet b, 0 ≤ f p) → ∀ p ∉ circleSet a ∪ circleSet b, f p = 0 from
    fun f hf hnn p hp => key f hf (fun p hp => hnn p ⟨mem_univ p, hp⟩) p hp.2
  intro f hf hnn'
  have hX : IsPreconnected (circleSet b)ᶜ := by
    simp only [b, waveFamily_core]; exact F.core_isPreconnected
  -- a class with the domain up to a constant
  have hM : M ∈ fingerSpan a₀ δ₀ q i ν := ⟨by linarith, by linarith⟩
  have hu : |u₁| < 1 := abs_lt.2 ⟨by linarith [hu₁.1], by linarith [hu₁.2]⟩
  let y : Gen a b := ⟨moveTuple F v 0 (G (M, u₁)), moveTuple_mem v 0
    ((P.mem_range_pushed_iff hq hδ hδ1 hν hν' (p := (M, u₁)) hM hu).2 hgu.symm)
    ((P.core_iff (M, u₁) hM hu).2 rfl)⟩
  obtain ⟨χ, c, hχ⟩ : ∃ (χ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) y.1 y.1) (c : ℤ),
      IsDomain (range ∘ a) (range ∘ b) χ (fun x => f x + c) := by
    rcases (Nat.succ_le_of_lt D.d_pos).eq_or_lt with hd | hd
    · exact PointedDiagram.exists_isDomain_add_of_isPeriodicDomain (D := D) hd.symm y.2 hf
    · obtain ⟨χ, hχ⟩ := PointedDiagram.exists_isDomain_of_isPeriodicDomain (D := D) hd y hf
      exact ⟨χ, 0, by simp only [add_zero]; exact hχ⟩
  -- against the finger's class with the opposite jump
  obtain ⟨s, s', -, -, hs, hs', -, -, hj, -⟩ :=
    exists_boundary_jumps hmp.isCurveFamily hmp.isCurveFamily' hχ
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (congrFun
    ((isClosedEmbedding_mk_curves hmp.isCurveFamily).injective (hs'.trans hs.symm)) F.μ)
  obtain ⟨φ, m, c', hφ, -, hjump, -, -⟩ :=
    P.exists_fingerClass hq hδ hδ1 hν hν' hv hv0 hb hneg y (-k)
  have hflat : ∀ θ, (∀ j, a F.μ (Circle.exp θ) ∉ range (b j)) →
      HasJump ((fun x => f x + c) + fun x => m * fingerPeriodic F a₀ δ₀ q i κ ν G x + c')
        (a F.μ) θ 0 := fun θ hθ => by
    have h := (hj F.μ θ hθ).add (hjump θ hθ)
    rwa [hk, DomainDetermines.crossCount_add_int_mul, add_neg_cancel] at h
  have hr' : |r| < 1 :=
    abs_lt.2 ⟨by linarith [hr.1, (abs_lt.1 (hb1 F.s₀)).1], by linarith [hr.2]⟩
  have hw0 := P.band_mem_tunnelOutside hν hν' hv hb hr' hr.2.ne hr.1.ne' hrZ
  have hval : ∀ p ∈ tunnelOutside F a b,
      f p + m * fingerPeriodic F a₀ δ₀ q i κ ν G p = m := fun p hp => by
    have h := hmp.eq_on_tunnelOutside hX (isDomain_juxtapose y.2 y.2 y.2 hχ hφ) hflat hp hw0
    have h0 : f (F.band F.μ (F.s₀, r)) = 0 := hf.2.1 _ ⟨(0 : Fin 1), rfl⟩
    have hbelow : F.band F.μ (F.s₀, r) ∈ belowCore F κ ν := ⟨_, _, hr, rfl⟩
    simp only [Pi.add_apply, h0,
      P.fingerPeriodic_of_mem hq hδ hδ1 hν hν' (x := F.band F.μ (F.s₀, r)) hrZ,
      indicator_of_mem hbelow, Pi.one_apply, mul_one] at h
    linarith
  have hm : m = 0 := by
    have h1 := hval _ (P.band_mem_tunnelOutside hν hν' hv hb
      (abs_lt.2 ⟨by linarith [hr₁.1], hr₁.2⟩) hr₁.1.ne' (by linarith [hneg F.s₀, hr₁.1]) hr₁Z)
    rw [P.fingerPeriodic_of_mem hq hδ hδ1 hν hν' hr₁Z,
      indicator_of_notMem (band_notMem_belowCore hb1 ⟨hr₁.1.le, hr₁.2⟩)] at h1
    have hT : ((M + fingerTip a₀ δ₀ q i) / 2) ∈ fingerSpan a₀ δ₀ q i ν :=
      ⟨by linarith, by linarith⟩
    have hne : (M + fingerTip a₀ δ₀ q i) / 2 ≠ fingerEdge a₀ δ₀ q i ν (1 / 2) := by
      rw [htip]; intro h; linarith
    have hne' : (M + fingerTip a₀ δ₀ q i) / 2 ≠ M := fun h => by linarith
    have hout' := P.window_mem_tunnelOutside hq hδ hδ1 hν hν' hv
      (p := ((M + fingerTip a₀ δ₀ q i) / 2, 1 / 2)) hT (by norm_num) hne hne'
    have h2 := hval _ hout'
    rw [P.fingerPeriodic_window hq hδ hδ1 hν hν' (p := ((M + fingerTip a₀ δ₀ q i) / 2, 1 / 2))
      (by constructor <;> linarith) (by norm_num) hne hne',
      if_pos (by rw [htip]; show (_ : ℝ) < _; linarith),
      if_neg (by simp only [not_lt]; linarith)] at h2
    have n1 := hnn' _ hout'.1
    have n2 := hnn' _ (P.band_mem_tunnelOutside hν hν' hv hb
      (abs_lt.2 ⟨by linarith [hr₁.1], hr₁.2⟩) hr₁.1.ne' (by linarith [hneg F.s₀, hr₁.1]) hr₁Z).1
    linarith
  intro p hp
  exact hmp.eq_zero_of_tunnelOutside hf hnn' (fun p hp => by simpa [hm] using hval p hp) p hp

/-- **The periodic classes of the third step** at a point of the band below the meridian. -/
theorem hasMeridianClasses_third (y : Gen
    (waveFamily F v (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀))) F.core) :
    HasMeridianClasses F (waveFamily F v (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)))
      F.core (F.band F.μ (F.s₀, r))
      {G ((windowParam a₀ δ₀ q (i + 1) 0 + fingerTip a₀ δ₀ q i) / 2, 1 / 2),
        F.band F.μ (F.s₀, r₁)} y := by
  revert y
  rw [← waveFamily_core (F := F)]
  exact P.hasMeridianClasses_pushed hq hδ hδ1 hν hν' hv hv0 hb hneg ⟨_, _, hr, rfl⟩ hrZ
    (band_notMem_belowCore (fun s => (hb s).trans (by norm_num)) ⟨hr₁.1.le, hr₁.2⟩) hr₁Z

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace E3 Y] [IsManifold (𝓡 3) ∞ Y] {oY : Manifold.Orientation (𝓡 3) Y}
  {K : Knot.Link (𝓡 3) Y 1} {Tu : Knot.Tube K} {φ : Fin t → E3 → Y} {X : Type} [TopologicalSpace X]
  [T2Space X] [CompactSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
  {oX : Manifold.Orientation (𝓡 2) X} {C : X × ℝ → Y} {Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X}
  {σ : ℝ × ℝ → ℝ}

/-- **The cycle of the third step**: read at a point of the band below the meridian, with the cuts
of the labels beside the second curve short of the meridian, the tuple of tops through the first
crossing is a cycle for generic paths. -/
theorem holdsForGenericPath_thirdCycle {u₁ : ℝ} (hu₁ : u₁ ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgu : fingerEdge a₀ δ₀ q i ν u₁ = windowParam a₀ δ₀ q (i + 1) 0) {w : Fin 3 → S} {y₀ ρ : ℝ}
    (hy₀ : y₀ ∈ Ioo (windowParam a₀ δ₀ q i (-(1 / 8) - ν)) (windowParam a₀ δ₀ q (i + 1) 0))
    (hρ : |ρ| < 1 / 4) (h0 : w 0 = F.band F.μ (F.s₀, r)) (h1 : w 1 = G (y₀, -ρ))
    (h2 : w 2 = G (y₀, ρ))
    {θ : Gen (waveFamily F v (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)))
      (waveFamily F 0 (F.core F.μ))}
    (hθ : θ.1 = moveTuple F v 0 (G (windowParam a₀ δ₀ q (i + 1) 0, u₁)))
    (I : BP.MoveInputs) (W : IsTubeFrame Tu φ (Diag.level C ∘ Φ) F a₀ δ₀ σ)
    (hC : SurfaceCollar oY Tu φ oX C) (ho : Tu.PreservesOrientation oY)
    (hφ : IsTunnelCharts Tu.closedTube φ)
    (hH : IsSmoothHandlebody (t + 1) (tunnelExterior Tu φ))
    (hp₀ : w 0 ∉
      circleSet (waveFamily F v (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀))) ∪
      circleSet (waveFamily F 0 (F.core F.μ)))
    (A : AnalyticData
      ((P.isMovePair_pushed hq hδ hδ1 hν hν' hv hv0 hb fun s => (hneg s).ne).diagram hp₀))
    (N m : ℕ) :
    A.HoldsForGenericPath fun (J : ℝ → ∀ x : SymmetricProductSpace S (t + 1),
        TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x) =>
      ∀ y, discSum (twistedValue N m)
        (waveFamily F v (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)))
        (waveFamily F 0 (F.core F.μ)) w J θ y = 0 := by
  have hb1 : ∀ s, |lowHeight κ ν F.s₀ s| < 1 := fun s => (hb s).trans (by norm_num)
  obtain ⟨h01, h12, h23, h34, -⟩ := fingerSpan_order (a₀ := a₀) (i := i) hq hδ hδ1 hν hν'
  obtain ⟨hout, -⟩ := fingerEdge_spec (a₀ := a₀) (i := i) hq hδ hδ1 hν hν'
  have hy : y₀ ∈ fingerSpan a₀ δ₀ q i ν := ⟨by linarith [hy₀.1], by linarith [hy₀.2]⟩
  have hr' : |r| < 1 :=
    abs_lt.2 ⟨by linarith [hr.1, (abs_lt.1 (hb1 F.s₀)).1], by linarith [hr.2]⟩
  have hcut : ∀ u, |u| < 1 / 4 → G (y₀, u) ∈ tunnelOutside F
      (waveFamily F v (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)))
      (waveFamily F 0 (F.core F.μ)) := fun u hu =>
    P.window_mem_tunnelOutside hq hδ hδ1 hν hν' hv (p := (y₀, u)) hy (hu.trans (by norm_num))
      (by
        rw [hout u (hu.trans (by norm_num)) fun h => by linarith [h.1, (abs_lt.1 hu).2]]
        exact hy₀.1.ne') hy₀.2.ne
  have hρ' : |(-ρ)| < 1 / 4 := by rwa [abs_neg]
  have hw : ∀ j, w j ∈ tunnelOutside F
      (waveFamily F v (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)))
      (waveFamily F 0 (F.core F.μ)) := fun j => by
    fin_cases j
    · exact h0 ▸ P.band_mem_tunnelOutside hν hν' hv hb hr' hr.2.ne hr.1.ne' hrZ
    · exact h1 ▸ hcut _ hρ'
    · exact h2 ▸ hcut _ hρ
  have hwZ : ∀ j, w j ∈ Z ∨ ∃ p : ℝ × ℝ, w j = G p ∧ |p.2| < 1 ∧
      p.1 ∈ fingerSpan a₀ δ₀ q i ν ∧ p.1 ≤ windowParam a₀ δ₀ q (i + 1) 0 := fun j => by
    fin_cases j
    · exact Or.inl (h0 ▸ hrZ)
    · exact Or.inr ⟨(y₀, -ρ), h1, hρ'.trans (by norm_num), hy, hy₀.2.le⟩
    · exact Or.inr ⟨(y₀, ρ), h2, hρ.trans (by norm_num), hy, hy₀.2.le⟩
  refine P.holdsForGenericPath_discSum_eq_zero hq hδ hδ1 hν hν' hv hv0 hb (fun s => (hneg s).ne)
    hu₁ hgu hw hwZ (fun y => h0 ▸ P.hasMeridianClasses_pushed hq hδ hδ1 hν hν' hv hv0 hb hneg
      ⟨_, _, hr, rfl⟩ hrZ (band_notMem_belowCore hb1 ⟨hr₁.1.le, hr₁.2⟩) hr₁Z y)
    (fun y χ g hg => P.eq_of_periodic_pushed hq hδ hδ1 hν hν' hv hv0 hb hneg hg (hw 1) (hw 2)
      (by rw [h1, h2, P.fingerPeriodic_cut hq hδ hδ1 hν hν' (p := (y₀, -ρ)) hy₀ hρ',
        P.fingerPeriodic_cut hq hδ hδ1 hν hν' (p := (y₀, ρ)) hy₀ hρ]))
    hθ I W hC ho hφ hH hp₀ ?_ A N m
  clear A
  revert hp₀
  rw [h0]
  exact fun hp₀ => P.isAdmissible_pushed hq hδ hδ1 hν hν' hv hv0 hb hneg hr hr₁ hrZ hr₁Z hp₀

end IsFingerPush

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
