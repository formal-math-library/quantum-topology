/-
Isomorphisms of marked bifold connections form a groupoid.
-/
import Canon.Lemmas.GaugeAnalysis.BifoldConnection.Stabiliser
import Canon.Lemmas.TopologicalTheories.Excision.ParallelFrame

/-!
# Isomorphisms of lifts and of marked connections

An isomorphism of bundles that extends to the lifts has an inverse and composites that extend to
them as well.  So marked connections fall into isomorphism classes.

## Main results

* `GaugeAnalysis.BifoldConnection.isCompatible_refl`, `GaugeAnalysis.BifoldConnection.isCompatible_symm`,
  `GaugeAnalysis.BifoldConnection.isCompatible_trans`: extensions to lifts.
* `GaugeAnalysis.BifoldConnection.isIso_refl`, `GaugeAnalysis.BifoldConnection.isIso_symm`,
  `GaugeAnalysis.BifoldConnection.isIso_trans`: isomorphisms of marked connections.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonWeb
open FarTopology.Excision.FrameHolonomy (mul_star_of_isRotation isBundleIso_star)
open FarTopology.Excision.ParallelFrame (unit_mul_star lifts_mul)

noncomputable section

namespace GaugeAnalysis.BifoldConnection

/-- The conjugate of a quaternion over a rotation lies over the inverse rotation. -/
theorem liftsRotation_star {q : ℍ[ℝ]} {h : End3} (hh : IsRotation h) (hq : LiftsRotation q h) :
    LiftsRotation (star q) (star h) := by
  refine ⟨by rw [Quaternion.norm_star, hq.1], fun v => ?_⟩
  have e := hq.2 (star h v)
  rw [show h (star h v) = (h * star h) v from rfl, mul_star_of_isRotation hh,
    show (1 : End3) v = v from rfl] at e
  obtain ⟨h1, h2⟩ := unit_mul_star hq.1
  rw [star_star, e, ← mul_assoc, ← mul_assoc, h2, one_mul, mul_assoc, h2, mul_one]

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S} {P Q V : BifoldBundle A}
  {R R' R'' T U w : Set M}

/-- Two continuous maps into a chart over one map to the bifold which agree at a point, with a free
value, agree near it. -/
theorem eventuallyEq_of_chart_eq {j : A.Index} {f g : Coord n → Coord n} {r : Coord n}
    (hf : ContinuousAt f r) (hg : ContinuousAt g r) (hfr : A.IsRegularPoint j (f r))
    (he : g r = f r) (hc : ∀ᶠ t in 𝓝 r, g t ∈ A.domain j ∧ A.chart j (g t) = A.chart j (f t)) :
    g =ᶠ[𝓝 r] f := by
  have hne : ∀ᶠ t in 𝓝 r, ∀ s ∈ {s | s ∈ signGroup (A.axes j) ∧ s ≠ 1}, g t ≠ signAct s (f t) := by
    rw [eventually_all_finite (Set.toFinite _)]
    intro s hs
    have hc' : ContinuousAt (fun t => (g t, signAct s (f t))) r :=
      hg.prodMk ((contDiff_signAct s).continuous.continuousAt.comp hf)
    exact hc'.eventually_mem (isClosed_diagonal.isOpen_compl.mem_nhds fun h =>
      hs.2 (hfr.2 s hs.1 ((h : g r = signAct s (f r)).symm.trans he)))
  filter_upwards [hc, hf.eventually_mem ((A.isOpen_domain j).mem_nhds hfr.1), hne]
    with t ht htd htn
  obtain ⟨s, hs, hs'⟩ := (A.chart_eq_iff j _ htd _ ht.1).1 ht.2.symm
  rcases eq_or_ne s 1 with rfl | h1
  · ext k
    simp [hs', signAct]
  · exact absurd hs' (htn s ⟨hs, h1⟩)

/-- The identity extends to the lifts. -/
theorem isCompatible_refl (L : SpinLift P R) : L.IsCompatible L T fun _ _ => 1 :=
  ⟨L.lift, fun p hp q hq x hx y hy h _ => by simpa using L.liftsRotation p hp q hq x hx y hy h,
    fun p hp p' hp' q hq q' hq' x hx x' hx' y hy y' hy' h1 h2 h3 _ => by
      rw [L.lift_comp p hp p' hp' q' hq' x hx x' hx' y' hy' h1 (h1.symm.trans h3),
        L.lift_comp p hp q hq q' hq' x hx y hy y' hy' h2 (h2.symm.trans h3)],
    fun p hp q hq U ψ hl => (L.continuousOn_lift p hp q hq U ψ hl).mono fun _ hr =>
      ⟨hr.1, hr.2.1⟩⟩

/-- An isomorphism of bundles that extends to the lifts has an inverse that does. -/
theorem isCompatible_symm {L : SpinLift P R} {L' : SpinLift Q R'} {τ : FrameZeroForm A}
    (hτ : P.IsBundleIso Q τ) (h : L.IsCompatible L' T τ) :
    L'.IsCompatible L T fun i x => star (τ i x) := by
  obtain ⟨u, hu1, hu2, hu3⟩ := h
  have hnorm : ∀ p ∈ L.pieces, ∀ q ∈ L'.pieces, ∀ x ∈ p.2, ∀ y ∈ q.2,
      A.chart p.1 x = A.chart q.1 y → A.chart p.1 x ∈ T →
        u p q x y * star (u p q x y) = 1 ∧ star (u p q x y) * u p q x y = 1 :=
    fun p hp q hq x hx y hy e hm => unit_mul_star (hu1 p hp q hq x hx y hy e hm).1
  refine ⟨fun q p y x => star (u p q x y), fun q hq p hp y hy x hx e hm => ?_,
    fun q hq q' hq' p hp p' hp' y hy y' hy' x hx x' hx' h1 h2 h3 hm => ?_, ?_⟩
  · have hxr := ((L.isOpen_piece p hp).2 x hx).1
    have hyr := ((L'.isOpen_piece q hq).2 y hy).1
    have hrot := isRotation_mul (Q.isRotation p.1 q.1 x y hxr hyr e.symm) (hτ.2.1 p.1 x hxr.1)
    have := liftsRotation_star hrot (hu1 p hp q hq x hx y hy e.symm (e ▸ hm))
    have e' : star (Q.transition p.1 q.1 x y * τ p.1 x) =
        P.transition q.1 p.1 y x * star (τ q.1 y) := by
      rw [hτ.2.2 p.1 q.1 x y hxr hyr e.symm, star_mul]
      refine congrArg (· * star (τ q.1 y)) ?_
      rw [← one_mul (star (P.transition p.1 q.1 x y)), ← P.transition_self p.1 x hxr,
        ← P.transition_comp p.1 q.1 p.1 x y x hxr hyr hxr e.symm e, mul_assoc,
        mul_star_of_isRotation (P.isRotation p.1 q.1 x y hxr hyr e.symm), mul_one]
    rwa [e'] at this
  · have hxm : A.chart p.1 x ∈ T := h2 ▸ hm
    have hxm' : A.chart p'.1 x' ∈ T := h3 ▸ hm
    have hxx : A.chart p.1 x = A.chart p'.1 x' := h2.symm.trans h3
    have e := hu2 p hp p' hp' q hq q' hq' x hx x' hx' y hy y' hy' hxx h2.symm
      (h2.symm.trans h1) hxm
    obtain ⟨a, -⟩ := hnorm p hp q hq x hx y hy h2.symm hxm
    obtain ⟨-, b⟩ := hnorm p' hp' q' hq' x' hx' y' hy' (h3.symm.trans h1) hxm'
    calc star (u p' q' x' y') * L'.lift q q' y y'
        = star (u p' q' x' y') * (L'.lift q q' y y' * u p q x y) * star (u p q x y) := by
          simp only [mul_assoc, a, mul_one]
      _ = L.lift p p' x x' * star (u p q x y) := by
          rw [← e, ← mul_assoc (star (u p' q' x' y')), b, one_mul]
  · intro q hq p hp U ψ hl r₀ hr₀
    obtain ⟨⟨hrU, hrq⟩, hψp, hrT⟩ := hr₀
    obtain ⟨U', φ, hU', hxU', hU'd, hφ0, hφm, hφs, hφc⟩ := A.exists_lift p.1 q.1 (ψ r₀)
      ((L.isOpen_piece p hp).2 _ hψp).1.1 r₀ (hl.2.1 hrU) (hl.2.2.2.2 r₀ hrU)
    have hψ : ContinuousAt ψ r₀ := hl.2.2.2.1.continuousOn.continuousAt (hl.1.mem_nhds hrU)
    have hφ : ContinuousAt φ (ψ r₀) := hφs.continuousOn.continuousAt (hU'.mem_nhds hxU')
    have hev : (fun r => φ (ψ r)) =ᶠ[𝓝 r₀] id :=
      eventuallyEq_of_chart_eq continuousAt_id (hφ.comp hψ)
        ((L'.isOpen_piece q hq).2 r₀ hrq).1 hφ0 (by
          filter_upwards [hψ.eventually_mem (hU'.mem_nhds hxU'), hl.1.mem_nhds hrU] with r h1 h2
          exact ⟨hφm h1, (hφc _ h1).trans (hl.2.2.2.2 r h2)⟩)
    have hG := hu3 p hp q hq U' φ ⟨hU', hU'd, hφm, hφs, hφc⟩
    have hG0 := hG (ψ r₀) ⟨⟨hxU', hψp⟩, by rw [hφ0]; exact hrq,
      by rw [hl.2.2.2.2 r₀ hrU]; exact hrT⟩
    have hmaps : Tendsto ψ (𝓝[{r ∈ U ∩ q.2 | ψ r ∈ p.2 ∧ A.chart q.1 r ∈ T}] r₀)
        (𝓝[{x ∈ U' ∩ p.2 | φ x ∈ q.2 ∧ A.chart p.1 x ∈ T}] ψ r₀) := by
      refine tendsto_nhdsWithin_iff.2 ⟨hψ.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (hψ.eventually_mem (hU'.mem_nhds hxU')),
        hev.filter_mono nhdsWithin_le_nhds] with r hr h1 h2
      exact ⟨⟨h1, hr.2.1⟩, by rw [show φ (ψ r) = r from h2]; exact hr.1.2,
        by rw [hl.2.2.2.2 r hr.1.1]; exact hr.2.2⟩
    show Tendsto (fun r => star (u p q (ψ r) r)) _ (𝓝 (star (u p q (ψ r₀) r₀)))
    have hlim := (continuous_star.tendsto _).comp (hG0.tendsto.comp hmaps)
    simp only [hφ0] at hlim
    refine hlim.congr' ?_
    filter_upwards [hev.filter_mono nhdsWithin_le_nhds] with r h2
    simp only [Function.comp_apply, show φ (ψ r) = r from h2]

open Classical in
/-- Composites of isomorphisms of bundles that extend to the lifts extend to them. -/
theorem isCompatible_trans {L : SpinLift P R} {L' : SpinLift Q R'} {L'' : SpinLift V R''}
    {τ τ' : FrameZeroForm A} (hτ' : Q.IsBundleIso V τ') (hT : T ⊆ R')
    (h : L.IsCompatible L' T τ) (h' : L'.IsCompatible L'' T τ') :
    L.IsCompatible L'' T fun i x => τ' i x * τ i x := by
  obtain ⟨u, hu1, hu2, hu3⟩ := h
  obtain ⟨u', hu1', hu2', hu3'⟩ := h'
  have indep : ∀ p ∈ L.pieces, ∀ q ∈ L'.pieces, ∀ q' ∈ L'.pieces, ∀ o ∈ L''.pieces,
      ∀ x ∈ p.2, ∀ y ∈ q.2, ∀ y' ∈ q'.2, ∀ z ∈ o.2, A.chart p.1 x = A.chart q.1 y →
        A.chart p.1 x = A.chart q'.1 y' → A.chart p.1 x = A.chart o.1 z → A.chart p.1 x ∈ T →
          u' q o y z * u p q x y = u' q' o y' z * u p q' x y' := by
    intro p hp q hq q' hq' o ho x hx y hy y' hy' z hz e e' eo hm
    have a := hu2 p hp p hp q hq q' hq' x hx x hx y hy y' hy' rfl e e' hm
    rw [lift_self L hp hx, mul_one] at a
    have b := hu2' q hq q' hq' o ho o ho y hy y' hy' z hz z hz (e.symm.trans e')
      (e.symm.trans eo) (e.symm.trans eo) (e ▸ hm)
    rw [lift_self L'' ho hz, one_mul] at b
    rw [a, ← mul_assoc, b]
  choose piece hpiece point hpoint hchart using L'.exists_piece
  let mid : A.Index × Set (Coord n) → A.Index × Set (Coord n) → Coord n → Coord n → ℍ[ℝ] :=
    fun p o x z => if h : A.chart p.1 x ∈ R' then
      u' (piece _ h) o (point _ h) z * u p (piece _ h) x (point _ h) else 0
  refine ⟨mid, fun p hp o ho x hx z hz eo hm => ?_,
    fun p hp p' hp' o ho o' ho' x hx x' hx' z hz z' hz' e1 e2 e3 hm => ?_, ?_⟩
  · have hR := hT hm
    have hq := hpiece _ hR
    have hy := hpoint _ hR
    have e := hchart _ hR
    have a := lifts_mul (hu1' _ hq o ho _ hy z hz (e.trans eo) (e.symm ▸ hm))
      (hu1 p hp _ hq x hx _ hy e.symm hm)
    have hxr := ((L.isOpen_piece p hp).2 x hx).1
    have hyr := ((L'.isOpen_piece _ hq).2 _ hy).1
    have hzr := ((L''.isOpen_piece o ho).2 z hz).1
    rw [mul_assoc, ← mul_assoc (τ' _ _), ← hτ'.2.2 p.1 _ x _ hxr hyr e.symm, ← mul_assoc,
      ← mul_assoc, V.transition_comp p.1 _ o.1 x _ z hxr hyr hzr e.symm (e.trans eo),
      mul_assoc] at a
    simpa only [mid, dif_pos hR] using a
  · have hR := hT hm
    have hq := hpiece _ hR
    have hy := hpoint _ hR
    have e := hchart _ hR
    have hR' : A.chart p'.1 x' ∈ R' := e1 ▸ hR
    have hq' : piece _ hR' = piece _ hR ∧ point _ hR' = point _ hR := by
      simp only [← e1, and_self]
    simp only [mid, dif_pos hR, dif_pos hR', hq'.1, hq'.2]
    set q := piece _ hR
    set y := point _ hR
    rw [mul_assoc, hu2 p hp p' hp' q hq q hq x hx x' hx' y hy y hy e1 e.symm e.symm hm,
      lift_self L' hq hy, one_mul, ← mul_assoc]
    refine congrArg (· * u p q x y) ?_
    have b := hu2' q hq q hq o ho o' ho' y hy y hy z hz z' hz' rfl (e.trans e2) (e.trans e3)
      (e.symm ▸ hm)
    rwa [lift_self L' hq hy, mul_one] at b
  · intro p hp o ho U ψ hl r₀ hr₀
    obtain ⟨⟨hrU, hrp⟩, hψo, hrT⟩ := hr₀
    have hR := hT hrT
    have hq := hpiece _ hR
    have hy := hpoint _ hR
    have e := hchart _ hR
    set q := piece _ hR
    set y := point _ hR
    have hyr := ((L'.isOpen_piece q hq).2 y hy).1
    obtain ⟨U₁, φ, hU₁, hrU₁, hU₁d, hφ0, hφm, hφs, hφc⟩ :=
      A.exists_lift p.1 q.1 r₀ (hl.2.1 hrU) y hyr.1 e.symm
    obtain ⟨U₂, χ, hU₂, hyU₂, hU₂d, hχ0, hχm, hχs, hχc⟩ :=
      A.exists_lift q.1 o.1 y hyr.1 (ψ r₀) (hl.2.2.1 hrU) (e.trans (hl.2.2.2.2 r₀ hrU).symm)
    have hψ : ContinuousAt ψ r₀ := hl.2.2.2.1.continuousOn.continuousAt (hl.1.mem_nhds hrU)
    have hφ : ContinuousAt φ r₀ := hφs.continuousOn.continuousAt (hU₁.mem_nhds hrU₁)
    have hχ : ContinuousAt χ (φ r₀) := by
      rw [hφ0]; exact hχs.continuousOn.continuousAt (hU₂.mem_nhds hyU₂)
    have hev : (fun r => χ (φ r)) =ᶠ[𝓝 r₀] ψ :=
      eventuallyEq_of_chart_eq hψ (hχ.comp hφ) ((L''.isOpen_piece o ho).2 _ hψo).1
        (show χ (φ r₀) = ψ r₀ by rw [hφ0, hχ0]) (by
          filter_upwards [hφ.eventually_mem (hU₂.mem_nhds (hφ0 ▸ hyU₂)), hl.1.mem_nhds hrU,
            hU₁.mem_nhds hrU₁] with r h1 h2 h3
          exact ⟨hχm h1, (hχc _ h1).trans ((hφc r h3).trans (hl.2.2.2.2 r h2).symm)⟩)
    have hqn : ∀ᶠ r in 𝓝 r₀, φ r ∈ q.2 := hφ.eventually_mem
      ((L'.isOpen_piece q hq).1.mem_nhds (hφ0 ▸ hy))
    set D := {r ∈ U ∩ p.2 | ψ r ∈ o.2 ∧ A.chart p.1 r ∈ T}
    have hA := (hu3 p hp q hq U₁ φ ⟨hU₁, hU₁d, hφm, hφs, hφc⟩) r₀
      ⟨⟨hrU₁, hrp⟩, hφ0 ▸ hy, hrT⟩
    have hid : Tendsto (fun r => r) (𝓝[D] r₀)
        (𝓝[{r ∈ U₁ ∩ p.2 | φ r ∈ q.2 ∧ A.chart p.1 r ∈ T}] r₀) := by
      refine tendsto_nhdsWithin_iff.2 ⟨nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hU₁.mem_nhds hrU₁),
        mem_nhdsWithin_of_mem_nhds hqn] with r hr h1 h2
      exact ⟨⟨h1, hr.1.2⟩, h2, hr.2.2⟩
    have hB := (hu3' q hq o ho U₂ χ ⟨hU₂, hU₂d, hχm, hχs, hχc⟩) (φ r₀)
      ⟨⟨hφ0 ▸ hyU₂, hφ0 ▸ hy⟩, by rw [hφ0, hχ0]; exact hψo, by rw [hφc r₀ hrU₁]; exact hrT⟩
    have hφt : Tendsto φ (𝓝[D] r₀)
        (𝓝[{t ∈ U₂ ∩ q.2 | χ t ∈ o.2 ∧ A.chart q.1 t ∈ T}] φ r₀) := by
      refine tendsto_nhdsWithin_iff.2 ⟨hφ.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hU₁.mem_nhds hrU₁),
        mem_nhdsWithin_of_mem_nhds hqn, hev.filter_mono nhdsWithin_le_nhds,
        mem_nhdsWithin_of_mem_nhds (hφ.eventually_mem (hU₂.mem_nhds (hφ0 ▸ hyU₂)))]
        with r hr h1 h2 h3 h4
      exact ⟨⟨h4, h2⟩, h3.symm ▸ hr.2.1, by rw [hφc r h1]; exact hr.2.2⟩
    have hlim := (hB.tendsto.comp hφt).mul (hA.tendsto.comp hid)
    show Tendsto (fun r => mid p o r (ψ r)) (𝓝[D] r₀) (𝓝 (mid p o r₀ (ψ r₀)))
    rw [show mid p o r₀ (ψ r₀) = u' q o y (ψ r₀) * u p q r₀ y from dif_pos hR]
    simp only [hφ0, hχ0] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hU₁.mem_nhds hrU₁),
      mem_nhdsWithin_of_mem_nhds hqn, hev.filter_mono nhdsWithin_le_nhds] with r hr h1 h2 h3
    have hRr := hT hr.2.2
    show u' q o (φ r) (χ (φ r)) * u p q r (φ r) = mid p o r (ψ r)
    simp only [mid, dif_pos hRr]
    rw [h3]
    exact indep p hp q hq _ (hpiece _ hRr) o ho r hr.1.2 (φ r) h2 _ (hpoint _ hRr) (ψ r) hr.2.1
      (hφc r h1).symm (hchart _ hRr).symm (hl.2.2.2.2 r hr.1.1).symm hr.2.2

variable {c c' c'' : MarkedConnection A U w} {τ τ' : FrameZeroForm A}

/-- A marked connection is isomorphic to itself. -/
theorem isIso_refl (c : MarkedConnection A U w) : c.IsIso c fun _ _ => 1 :=
  ⟨isBundleIso_refl _, carries_refl _, isCompatible_refl _⟩

/-- The inverse of an isomorphism of marked connections is one. -/
theorem isIso_symm (h : c.IsIso c' τ) : c'.IsIso c fun i x => star (τ i x) :=
  ⟨isBundleIso_star h.1, carries_symm h.1.1 h.1.2.1 h.2.1, isCompatible_symm h.1 h.2.2⟩

/-- The composite of two isomorphisms of marked connections is one. -/
theorem isIso_trans (h : c.IsIso c' τ) (h' : c'.IsIso c'' τ') :
    c.IsIso c'' fun i x => τ' i x * τ i x :=
  ⟨isBundleIso_trans h.1 h'.1, carries_trans h.1.1 h'.1.1 h.2.1 h'.2.1,
    isCompatible_trans h'.1 subset_rfl h.2.2 h'.2.2⟩

end GaugeAnalysis.BifoldConnection

end
