/-
The periodic classes of the finger and the meridian.
-/
import Mathlib.CategoryTheory.Sites.ConcreteSheafification
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Plus.AuxOctagon
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.ProductTipAnnulus
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.ProductTipRegion

/-!
# The periodic classes of the finger and the meridian

Between the finger and the meridian lie the annulus of the finger and the lens at its tip.  The
annulus once and the lens twice make a function that is, at both crossings, a constant plus a side
of each curve: a periodic domain with jump one across the finger, Euler measure zero and mean one
at both crossings.  Its multiples, with a constant where there is one circle in each family, are
the domains of the periodic classes at the meridian.

## Main definitions

* `KnotFloer.SurgeryFormula.fingerLens`: the lens between the finger and the meridian.
* `KnotFloer.SurgeryFormula.fingerPeriodic`: the periodic domain.

## Main results

* `KnotFloer.SurgeryFormula.IsFingerPush.exists_fingerClass`: a class for every jump.
* `KnotFloer.SurgeryFormula.IsFingerPush.hasMeridianClasses_pushed`: the periodic classes.
* `KnotFloer.SurgeryFormula.IsFingerPush.eq_of_periodic_pushed`: equal labels.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold3 FloerAnalysis FurtherProofs.RationalSurgery.FloerAnalysis
  FloerAnalysis.Surgery FurtherProofs.RationalSurgery.FloerAnalysis.Surgery HeegaardFloer
  HeegaardFloer.CurveFamily AlgebraicTopology
open FloerAnalysis.Isotopy (IsBand IsSideIndicator wave abs_wave_le periodic_wave)
open FloerAnalysis.Degeneration (Gen)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

/-- **Below a graph is a side of it** in open injective coordinates. -/
theorem isSideIndicator_graph {S : Type*} [TopologicalSpace S] {P : ℝ × ℝ → S} {A : Set (ℝ × ℝ)}
    (hA : IsOpen A) (hinj : InjOn P A) (hopen : ∀ U, IsOpen U → U ⊆ A → IsOpen (P '' U))
    (hcont : Continuous P) {C : Set S} {h : ℝ → ℝ} (hh : Continuous h)
    (hC : ∀ x ∈ A, P x ∈ C ↔ x.2 = h x.1) :
    IsSideIndicator (P '' A) C ((P '' {x ∈ A | x.2 < h x.1}).indicator 1) := by
  set Φ : ℝ × ℝ → ℝ × ℝ := fun x => (x.1, x.2 + h x.1)
  set Ψ : ℝ × ℝ → ℝ × ℝ := fun x => (x.1, x.2 - h x.1)
  have hΦ : Continuous Φ := continuous_fst.prodMk (continuous_snd.add (hh.comp continuous_fst))
  have hΨ : Continuous Ψ := continuous_fst.prodMk (continuous_snd.sub (hh.comp continuous_fst))
  have hl : LeftInverse Ψ Φ := fun x => by simp [Φ, Ψ]
  have hr : RightInverse Ψ Φ := fun x => by simp [Φ, Ψ]
  have hpre : ∀ U : Set (ℝ × ℝ), Φ '' U = Ψ ⁻¹' U :=
    congrFun (image_eq_preimage_of_inverse hl hr)
  have e1 : (P ∘ Φ) '' (Φ ⁻¹' A) = P '' A := by
    rw [image_comp, image_preimage_eq _ hr.surjective]
  have e2 : (P ∘ Φ) '' {x | x ∈ Φ ⁻¹' A ∧ 0 * x.1 + 1 * x.2 < 0} =
      P '' {x ∈ A | x.2 < h x.1} := by
    rw [image_comp, hpre]
    refine congrArg (P '' ·) (Set.ext fun x => ?_)
    simp [Φ, Ψ, sub_neg]
  have H := isSideIndicator_halfPlane (P := P ∘ Φ) (A := Φ ⁻¹' A) (C := C) (α := 0) (β := 1)
    (a := 0) (e := (0, 1)) (hA.preimage hΦ)
    (fun x hx y hy e => hl.injective (hinj hx hy e))
    (fun U hU hUA => by
      rw [image_comp]
      exact hopen _ (hpre U ▸ hU.preimage hΨ) (image_subset_iff.2 hUA))
    (fun x _ => (hcont.comp hΦ).continuousAt) (by simp) fun x hx => by
      rw [comp_apply, hC _ hx]
      simp [Φ]
  rwa [e1, e2] at H

/-- The indicator of a region is constant near every point off the curves. -/
theorem eventually_indicator_of_mem_regions {S : Type*} [TopologicalSpace S]
    [LocallyConnectedSpace S] {d : ℕ} {a b : Fin d → Set S} (hab : IsOpen (offCurves a b))
    {R : Set S} (hR : R ∈ regions a b) {z : S} (hz : z ∈ offCurves a b) :
    ∀ᶠ w in 𝓝 z, R.indicator (1 : S → ℤ) w = R.indicator 1 z := by
  obtain ⟨p, -, rfl⟩ := hR
  filter_upwards [hab.connectedComponentIn.mem_nhds (mem_connectedComponentIn hz)] with w hw
  by_cases h : z ∈ connectedComponentIn (offCurves a b) p
  · rw [indicator_of_mem h, indicator_of_mem (connectedComponentIn_eq h ▸ hw), Pi.one_apply,
      Pi.one_apply]
  · rw [indicator_of_notMem h, indicator_of_notMem]
    exact fun h' => h (by
      rw [connectedComponentIn_eq h', ← connectedComponentIn_eq hw]
      exact mem_connectedComponentIn hz)

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ}

/-- The lens between the finger and the meridian. -/
def fingerLens (a₀ δ₀ : ℝ) (q : ℕ) (i : ℤ) (ν : ℝ) (G : ℝ × ℝ → S) : Set S :=
  G '' {p | p.2 ∈ Ioo (0 : ℝ) 1 ∧ windowParam a₀ δ₀ q (i + 1) 0 < p.1 ∧
    p.1 < fingerEdge a₀ δ₀ q i ν p.2}

/-- The periodic domain of the finger: the annulus once and the lens twice. -/
def fingerPeriodic (F : WindingFrame S (t + 1)) (a₀ δ₀ : ℝ) (q : ℕ) (i : ℤ) (κ ν : ℝ)
    (G : ℝ × ℝ → S) (x : S) : ℤ :=
  (fingerAnnulus F a₀ δ₀ q i κ ν G).indicator 1 x +
    2 * (fingerLens a₀ δ₀ q i ν G).indicator 1 x

/-- A point of the band on or above the meridian is off the part below it. -/
theorem band_notMem_belowCore {F : WindingFrame S (t + 1)} {κ ν : ℝ}
    (hb : ∀ s, |lowHeight κ ν F.s₀ s| < 1) {s r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    F.band F.μ (s, r) ∉ belowCore F κ ν := by
  rintro ⟨s', θ, hθ, he⟩
  have h := ((F.isBand F.μ).injective (s, r) (s', θ) (abs_lt.2 ⟨by linarith [hr.1], hr.2⟩)
    (abs_lt.2 ⟨by linarith [(abs_lt.1 (hb s')).1, hθ.1], by linarith [hθ.2]⟩) he).1
  simp only at h
  linarith [hr.1, hθ.2]

namespace IsFingerPush

variable {F : WindingFrame S (t + 1)} {a₀ δ₀ κ ν : ℝ} {q : ℕ} {i : ℤ} {δ : Circle → S}
  {Z : Set S} {G : ℝ × ℝ → S} {e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S}
  (P : IsFingerPush F a₀ δ₀ q i κ ν δ Z G e) (hq : 0 < q) (hδ : 0 < δ₀) (hδ1 : δ₀ ≤ 1)
  (hν : 0 < ν) (hν' : ν < 1 / 8) {v : ℝ × ℝ} (hv : |v.1| + |v.2| ≤ 1 / 4) (hv0 : v ≠ 0)
  (hb : ∀ s, |lowHeight κ ν F.s₀ s| < 3 / 4) (hneg : ∀ s, lowHeight κ ν F.s₀ s < 0)

include P

/-- In the strip over the span the only circle of a family of waves is that at the meridian. -/
theorem mem_circleSet_window_iff {w : ℝ × ℝ} (hw : |w.1| + |w.2| ≤ 1 / 2) (γ : Circle → S)
    {p : ℝ × ℝ} (hp : |p.2| < 1) : G p ∈ circleSet (waveFamily F w γ) ↔ G p ∈ range γ := by
  refine ⟨fun h => ?_, fun h => mem_iUnion.2 ⟨F.μ, by rwa [waveFamily_self]⟩⟩
  obtain ⟨j, hj⟩ := mem_iUnion.1 h
  rcases eq_or_ne j F.μ with rfl | hj'
  · rwa [waveFamily_self] at hj
  · obtain ⟨x, hx⟩ := hj
    obtain ⟨s, rfl⟩ := Circle.exp_surjective x
    rw [waveFamily_exp w γ hj'] at hx
    exact absurd (hx ▸ band_mem_halfBands hj' ((abs_wave_le w s).trans hw)) (P.tunnels p hp)

/-- The domain vanishes on the middle halves of the tunnels. -/
theorem fingerPeriodic_eq_zero (hb1 : ∀ s, |lowHeight κ ν F.s₀ s| < 1) {x : S}
    (hx : x ∈ halfBands F) : fingerPeriodic F a₀ δ₀ q i κ ν G x = 0 := by
  have h1 : x ∉ fingerAnnulus F a₀ δ₀ q i κ ν G := by
    rintro (⟨⟨s, θ, hθ, rfl⟩, -⟩ | ⟨p, hp, rfl⟩)
    · obtain ⟨j, hj, p, hp, e⟩ := mem_iUnion₂.1 hx
      refine hj (F.band_disjoint j F.μ p (s, θ)
        ((show |p.2| ≤ 1 / 2 from hp).trans_lt (by norm_num)) ?_ e)
      exact abs_lt.2 ⟨by linarith [(abs_lt.1 (hb1 s)).1, hθ.1], by linarith [hθ.2]⟩
    · exact P.tunnels p (abs_lt.2 ⟨by linarith [hp.1.2.1], hp.1.2.2⟩) hx
  have h2 : x ∉ fingerLens a₀ δ₀ q i ν G := by
    rintro ⟨p, hp, rfl⟩
    exact P.tunnels p (abs_lt.2 ⟨by linarith [hp.1.1], hp.1.2⟩) hx
  simp [fingerPeriodic, indicator_of_notMem h1, indicator_of_notMem h2]

include hq hδ hδ1 hν hν'

/-- The places of the domain in the window. -/
theorem fingerPeriodic_window {p : ℝ × ℝ}
    (hp : p.1 ∈ Ioo (windowParam a₀ δ₀ q i (-(1 / 8) - ν / 2))
      (windowParam a₀ δ₀ q (i + 1) (-(1 / 24)))) (hp2 : p.2 ∈ Ioo (0 : ℝ) 1)
    (hne : p.1 ≠ fingerEdge a₀ δ₀ q i ν p.2)
    (hne' : p.1 ≠ windowParam a₀ δ₀ q (i + 1) 0) :
    fingerPeriodic F a₀ δ₀ q i κ ν G (G p) =
      1 + (if p.1 < fingerEdge a₀ δ₀ q i ν p.2 then 1 else 0) -
        if p.1 < windowParam a₀ δ₀ q (i + 1) 0 then 1 else 0 := by
  obtain ⟨h01, h12, h23, h34, -⟩ := fingerSpan_order (a₀ := a₀) (i := i) hq hδ hδ1 hν hν'
  obtain ⟨-, hmem, -⟩ := fingerEdge_spec (a₀ := a₀) (i := i) hq hδ hδ1 hν hν'
  set M := windowParam a₀ δ₀ q (i + 1) 0
  set g := fingerEdge a₀ δ₀ q i ν
  have h1 : ∀ {x : ℝ × ℝ}, x.2 ∈ Ioo (0 : ℝ) 1 → |x.2| < 1 := fun {x} hx =>
    abs_lt.2 ⟨by linarith [hx.1], hx.2⟩
  have hX : G p ∈ fingerAnnulus F a₀ δ₀ q i κ ν G ↔
      (p.1 < min (g p.2) M ∨ max (g p.2) M < p.1) := by
    refine ⟨fun h => ?_, fun h => Or.inr ⟨p, ⟨⟨hp, hp2⟩, h⟩, rfl⟩⟩
    rcases h with ⟨-, h⟩ | ⟨p', ⟨hp', h⟩, he⟩
    · exact absurd ⟨p, ⟨hp, hp2⟩, rfl⟩ h
    · rwa [P.eq_of_span hq hδ hδ1 hν hν' (Ioo_subset_Icc_self hp'.1) (h1 hp'.2)
        (Ioo_subset_Icc_self hp) (h1 hp2) he] at h
  have hL : G p ∈ fingerLens a₀ δ₀ q i ν G ↔ M < p.1 ∧ p.1 < g p.2 := by
    refine ⟨?_, fun h => ⟨p, ⟨hp2, h⟩, rfl⟩⟩
    rintro ⟨p', ⟨hp', h⟩, he⟩
    rwa [P.eq_of_span hq hδ hδ1 hν hν'
      ⟨by linarith [h.1], by linarith [h.2, (hmem p'.2).2]⟩ (h1 hp')
      (Ioo_subset_Icc_self hp) (h1 hp2) he] at h
  simp only [fingerPeriodic]
  rcases hne.lt_or_gt with h | h <;> rcases hne'.lt_or_gt with h' | h'
  · rw [indicator_of_mem (hX.2 (Or.inl (lt_min h h'))),
      indicator_of_notMem fun hm => h'.not_gt (hL.1 hm).1, if_pos h, if_pos h']
    simp
  · rw [indicator_of_notMem fun hm => (hX.1 hm).elim
      (fun hc => h'.not_gt (hc.trans_le (min_le_right _ _)))
      (fun hc => h.not_gt ((le_max_left _ _).trans_lt hc)),
      indicator_of_mem (hL.2 ⟨h', h⟩), if_pos h, if_neg h'.not_gt]
    simp
  · rw [indicator_of_notMem fun hm => (hX.1 hm).elim
      (fun hc => h.not_gt (hc.trans_le (min_le_left _ _)))
      (fun hc => h'.not_gt ((le_max_right _ _).trans_lt hc)),
      indicator_of_notMem fun hm => h'.not_gt (hL.1 hm).1, if_neg h.not_gt, if_pos h']
    simp
  · rw [indicator_of_mem (hX.2 (Or.inr (max_lt h h'))),
      indicator_of_notMem fun hm => h.not_gt (hL.1 hm).2, if_neg h.not_gt, if_neg h'.not_gt]
    simp

include hv hb hneg

omit hb hneg in
/-- **The lens is a region** of Euler characteristic one. -/
theorem fingerLens_mem_regions :
    fingerLens a₀ δ₀ q i ν G ∈ regions
        (range ∘ waveFamily F v (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)))
        (range ∘ waveFamily F 0 (F.core F.μ)) ∧
      eulerCharacteristic (fingerLens a₀ δ₀ q i ν G) = 1 := by
  have := F.isOfType.t2Space
  obtain ⟨h01, h12, h23, h34, -⟩ := fingerSpan_order (a₀ := a₀) (i := i) hq hδ hδ1 hν hν'
  obtain ⟨-, hmem, -, u₁, hu₁, hgu, -, -, hgu', hsign, -⟩ :=
    fingerEdge_spec (a₀ := a₀) (i := i) hq hδ hδ1 hν hν'
  set L₀ := windowParam a₀ δ₀ q i (-(1 / 8) - ν / 2)
  set R₀ := windowParam a₀ δ₀ q (i + 1) (-(1 / 24))
  set M := windowParam a₀ δ₀ q (i + 1) 0
  set g := fingerEdge a₀ δ₀ q i ν
  set low := graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)
  have hgc : Continuous g :=
    continuous_const.add (continuous_const.mul (cosineHump_spec (1 / 4) (1 / 2)).1.continuous)
  -- where the hump is above the meridian
  have hpos : ∀ u, |u| < 1 → (M < g u ↔ u ∈ Ioo u₁ (1 - u₁)) := by
    have key : ∀ u ∈ Icc (-1) (1 / 2 : ℝ), M < g u ↔ u₁ < u := fun u hu => by
      rcases eq_or_ne u u₁ with rfl | hne
      · simp [hgu]
      · have := hsign u hu hne
        constructor <;> intro h <;> nlinarith
    intro u hu
    obtain ⟨h1, h2⟩ := abs_lt.1 hu
    rcases le_or_gt u (1 / 2) with h | h
    · rw [key u ⟨h1.le, h⟩, mem_Ioo, iff_self_and]
      exact fun _ => by linarith [hu₁.2]
    · rw [show g u = g (1 - u) from (fingerEdge_one_sub ..).symm,
        key (1 - u) ⟨by linarith, by linarith⟩, mem_Ioo]
      exact ⟨fun h' => ⟨by linarith [hu₁.2], by linarith⟩, fun h' => by linarith [h'.2]⟩
  set O : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ Ioo L₀ R₀
  set T : Set (ℝ × ℝ) := {z | z.1 ∈ Ioo u₁ (1 - u₁) ∧ M < z.2 ∧ z.2 < g z.1}
  set K : Set (ℝ × ℝ) := (Icc u₁ (1 - u₁) ×ˢ Icc M (fingerTip a₀ δ₀ q i)) ∩ {z | z.2 ≤ g z.1}
  set Q : ℝ × ℝ → S := fun z => G (z.2, z.1)
  have hQc : Continuous Q := P.isBand.contMDiff.continuous.comp continuous_swap
  have h1 : ∀ {z : ℝ × ℝ}, z ∈ O → z.2 ∈ fingerSpan a₀ δ₀ q i ν ∧ |z.1| < 1 := fun {z} hz =>
    ⟨Ioo_subset_Icc_self hz.2, abs_lt.2 ⟨by linarith [hz.1.1], hz.1.2⟩⟩
  have hKO : K ⊆ O := fun z hz => ⟨⟨by linarith [hz.1.1.1, hu₁.1], by linarith [hz.1.1.2, hu₁.1]⟩,
    by linarith [hz.1.2.1], by linarith [hz.1.2.2]⟩
  have hTK : T ⊆ K := fun z hz => ⟨⟨Ioo_subset_Icc_self hz.1, hz.2.1.le,
    hz.2.2.le.trans (hmem _).2⟩, hz.2.2.le⟩
  obtain ⟨hconn, hχ⟩ := HS.euler_between (f := fun _ => M) continuous_const hgc
    (show u₁ < 1 - u₁ by linarith [hu₁.2]) fun u hu =>
      (hpos u (abs_lt.2 ⟨by linarith [hu.1, hu₁.1], by linarith [hu.2, hu₁.1]⟩)).2 hu
  have hcurve : ∀ z ∈ O, Q z ∈ offCurves (range ∘ waveFamily F v (⇑e ∘ low))
      (range ∘ waveFamily F 0 (F.core F.μ)) ↔ z.2 ≠ g z.1 ∧ z.2 ≠ M := fun z hz => by
    show ¬(Q z ∈ circleSet (waveFamily F v (⇑e ∘ low)) ∨
      Q z ∈ circleSet (waveFamily F 0 (F.core F.μ))) ↔ _
    rw [P.mem_circleSet_window_iff (hv.trans (by norm_num)) _ (h1 hz).2,
      P.mem_circleSet_window_iff (by simp) _ (h1 hz).2,
      P.mem_range_pushed_iff hq hδ hδ1 hν hν' (p := (z.2, z.1)) (h1 hz).1 (h1 hz).2,
      P.core_iff (z.2, z.1) (h1 hz).1 (h1 hz).2, not_or]
  have himg : fingerLens a₀ δ₀ q i ν G = Q '' T := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨p, ⟨hp, hp'⟩, rfl⟩
      exact ⟨(p.2, p.1), ⟨(hpos _ (abs_lt.2 ⟨by linarith [hp.1], hp.2⟩)).1 (hp'.1.trans hp'.2),
        hp'⟩, rfl⟩
    · rintro _ ⟨z, ⟨hz, hz'⟩, rfl⟩
      exact ⟨(z.2, z.1), ⟨⟨by linarith [hz.1, hu₁.1], by linarith [hz.2, hu₁.1]⟩, hz'⟩, rfl⟩
  rw [himg]
  obtain ⟨hreg, hχ'⟩ := HS.mem_regions_image (O := O) (R := T) (K := K) hQc.continuousOn
    (fun z hz z' hz' he => Prod.swap_injective (P.eq_of_span hq hδ hδ1 hν hν' (p := z.swap)
      (p' := z'.swap) (h1 hz).1 (h1 hz).2 (h1 hz').1 (h1 hz').2 he))
    (fun U hU hUO => by
      rw [show Q = G ∘ Prod.swap from rfl, image_comp, image_swap_eq_preimage_swap]
      exact P.isBand.isOpen_image (hU.preimage continuous_swap) fun p hp => (h1 (hUO hp)).2)
    ((isOpen_Ioo.preimage continuous_fst).inter ((isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt continuous_snd (hgc.comp continuous_fst))))
    ⟨(1 / 2, (M + g (1 / 2)) / 2), by
      have h := (hpos (1 / 2) (by norm_num)).2 ⟨hu₁.2, by linarith [hu₁.2]⟩
      exact ⟨⟨hu₁.2, by linarith [hu₁.2]⟩, show M < (M + g (1 / 2)) / 2 by linarith,
        show (M + g (1 / 2)) / 2 < g (1 / 2) by linarith⟩⟩
    hconn ((isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_le continuous_snd (hgc.comp continuous_fst)))
    hTK hKO (fun z hz => (hcurve z (hKO (hTK hz))).2 ⟨hz.2.2.ne, hz.2.1.ne'⟩)
    fun z hz hzn hoff => by
      obtain ⟨hne, hne'⟩ := (hcurve z (hKO hz)).1 hoff
      refine hzn ⟨(hpos _ (h1 (hKO hz)).2).1 ?_, lt_of_le_of_ne hz.1.2.1 hne'.symm,
        lt_of_le_of_ne hz.2 hne⟩
      exact (lt_of_le_of_ne hz.1.2.1 hne'.symm).trans_le hz.2
  exact ⟨hreg, hχ'.trans hχ⟩

variable [RiemannSurface S]

include hv0

omit [RiemannSurface S] in
/-- **At every crossing the multiples of the domain are sums of sides**: at the meridian the
constant, one side of the finger and one of the meridian less, and zero in the tunnels. -/
theorem isSideSum_fingerPeriodic (m : ℤ) {j k : Fin (t + 1)} {p : S}
    (hj : p ∈ range (waveFamily F v (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)) j))
    (hk : p ∈ range (waveFamily F 0 (F.core F.μ) k)) :
    HS.IsSideSum (waveFamily F v (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)))
      (waveFamily F 0 (F.core F.μ)) (fun x => m * fingerPeriodic F a₀ δ₀ q i κ ν G x) j k p
      (if j = F.μ then m else 0) (if j = F.μ then m else 0) (if j = F.μ then -m else 0) := by
  classical
  have hb1 : ∀ s, |lowHeight κ ν F.s₀ s| < 1 := fun s => (hb s).trans (by norm_num)
  obtain ⟨hdisj, -⟩ := P.pushed_core_pairs hq hδ hδ1 hν hν' hv hv0 hb fun s => (hneg s).ne
  obtain rfl : j = k := by_contra fun h => disjoint_left.1 (hdisj j k h) hj hk
  obtain ⟨h01, h12, h23, h34, -⟩ := fingerSpan_order (a₀ := a₀) (i := i) hq hδ hδ1 hν hν'
  obtain ⟨-, -, -, u₁, hu₁, -, -, -, -, -, honce⟩ :=
    fingerEdge_spec (a₀ := a₀) (i := i) hq hδ hδ1 hν hν'
  rcases eq_or_ne j F.μ with rfl | hjμ
  · simp only [if_true]
    set L₀ := windowParam a₀ δ₀ q i (-(1 / 8) - ν / 2)
    set R₀ := windowParam a₀ δ₀ q (i + 1) (-(1 / 24))
    set M := windowParam a₀ δ₀ q (i + 1) 0
    set g := fingerEdge a₀ δ₀ q i ν
    have hgc : Continuous g :=
      continuous_const.add (continuous_const.mul (cosineHump_spec (1 / 4) (1 / 2)).1.continuous)
    set O : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ Ioo L₀ R₀
    set Q : ℝ × ℝ → S := fun z => G (z.2, z.1)
    have hQc : Continuous Q := P.isBand.contMDiff.continuous.comp continuous_swap
    have h1 : ∀ {z : ℝ × ℝ}, z ∈ O → z.2 ∈ fingerSpan a₀ δ₀ q i ν ∧ |z.1| < 1 := fun {z} hz =>
      ⟨Ioo_subset_Icc_self hz.2, abs_lt.2 ⟨by linarith [hz.1.1], hz.1.2⟩⟩
    have hinj : InjOn Q O := fun z hz z' hz' he => Prod.swap_injective
      (P.eq_of_span hq hδ hδ1 hν hν' (p := z.swap) (p' := z'.swap) (h1 hz).1 (h1 hz).2
        (h1 hz').1 (h1 hz').2 he)
    have hopen : ∀ U, IsOpen U → U ⊆ O → IsOpen (Q '' U) := fun U hU hUO => by
      rw [show Q = G ∘ Prod.swap from rfl, image_comp, image_swap_eq_preimage_swap]
      exact P.isBand.isOpen_image (hU.preimage continuous_swap) fun p hp => (h1 (hUO hp)).2
    have hO : IsOpen O := isOpen_Ioo.prod isOpen_Ioo
    rw [waveFamily_self] at hj hk
    have hpO : p ∈ Q '' O := by
      obtain ⟨u, hu, heu, rfl⟩ :=
        P.mem_core_pushed hq hδ hδ1 hν hν' (fun s => (hneg s).ne) hb1 hk hj
      refine ⟨(u, M), ⟨?_, show L₀ < M by linarith, show M < R₀ by linarith⟩, rfl⟩
      rcases honce u hu heu with rfl | rfl <;>
        exact ⟨by linarith [hu₁.1, hu₁.2], by linarith [hu₁.1, hu₁.2]⟩
    refine ⟨Q '' O, (Q '' {z ∈ O | z.2 < g z.1}).indicator 1,
      (Q '' {z ∈ O | z.2 < M}).indicator 1, hopen O hO subset_rfl, hpO,
      by rwa [waveFamily_self], by rwa [waveFamily_self], ?_, ?_, ?_⟩
    · rw [waveFamily_self]
      exact isSideIndicator_graph hO hinj hopen hQc hgc fun z hz =>
        P.mem_range_pushed_iff hq hδ hδ1 hν hν' (p := (z.2, z.1)) (h1 hz).1 (h1 hz).2
    · rw [waveFamily_self]
      exact isSideIndicator_graph (h := fun _ => M) hO hinj hopen hQc continuous_const
        fun z hz => P.core_iff (z.2, z.1) (h1 hz).1 (h1 hz).2
    · rintro _ ⟨z, hz, rfl⟩ hA hB
      have hne : z.2 ≠ g z.1 := fun h => hA ((P.mem_circleSet_window_iff (hv.trans (by norm_num))
        _ (p := (z.2, z.1)) (h1 hz).2).2
          ((P.mem_range_pushed_iff hq hδ hδ1 hν hν' (p := (z.2, z.1)) (h1 hz).1 (h1 hz).2).2 h))
      have hne' : z.2 ≠ M := fun h => hB ((P.mem_circleSet_window_iff (by simp) _
        (p := (z.2, z.1)) (h1 hz).2).2 ((P.core_iff (z.2, z.1) (h1 hz).1 (h1 hz).2).2 h))
      have hmem : ∀ (h : ℝ → ℝ), Q z ∈ Q '' {y ∈ O | y.2 < h y.1} ↔ z.2 < h z.1 := fun h =>
        ⟨fun ⟨y, ⟨hy, hy'⟩, e⟩ => hinj hy hz e ▸ hy', fun h' => ⟨z, ⟨hz, h'⟩, rfl⟩⟩
      show m * fingerPeriodic F a₀ δ₀ q i κ ν G (G (z.2, z.1)) = _
      rw [P.fingerPeriodic_window hq hδ hδ1 hν hν' (p := (z.2, z.1)) hz.2 hz.1 hne hne']
      simp only [indicator_apply, Pi.one_apply, hmem g, hmem fun _ => M]
      split_ifs <;> ring
  · simp only [hjμ, if_false]
    obtain ⟨u, hu⟩ := hj
    obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    rw [waveFamily_exp _ _ hjμ] at hu
    subst hu
    set A : Set (ℝ × ℝ) := Ioo (s - 1) (s + 1) ×ˢ Ioo (-(1 / 2) : ℝ) (1 / 2)
    have hA : IsOpen A := isOpen_Ioo.prod isOpen_Ioo
    have h1 : ∀ {z : ℝ × ℝ}, z ∈ A → |z.2| < 1 := fun {z} hz =>
      abs_lt.2 ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩
    have hinj : InjOn (F.band j) A := fun z hz z' hz' he => (F.isBand j).eq_of_abs_lt (h1 hz)
      (h1 hz') he (abs_lt.2 ⟨by linarith [hz.1.1, hz'.1.2, Real.pi_gt_three],
        by linarith [hz.1.2, hz'.1.1, Real.pi_gt_three]⟩)
    have hopen : ∀ U, IsOpen U → U ⊆ A → IsOpen (F.band j '' U) := fun U hU hUA =>
      (F.isBand j).isOpen_image hU fun z hz => h1 (hUA hz)
    have hside : ∀ (w : ℝ × ℝ) (γ : Circle → S), |w.1| + |w.2| ≤ 1 / 4 →
        IsSideIndicator (F.band j '' A) (range (waveFamily F w γ j))
          ((F.band j '' {z ∈ A | z.2 < wave w z.1}).indicator 1) := fun w γ hw =>
      isSideIndicator_graph hA hinj hopen (F.isBand j).contMDiff.continuous
        (Isotopy.contDiff_wave w).continuous fun z hz => by
        rw [waveFamily_of_ne w γ hjμ]
        exact (F.isBand j).mem_range_graphCircle_iff (periodic_wave w)
          (fun x => ((abs_wave_le w x).trans hw).trans_lt (by norm_num)) (h1 hz)
    refine ⟨F.band j '' A, _, _, hopen A hA subset_rfl, ⟨(s, wave v s), ?_, rfl⟩,
      ⟨Circle.exp s, waveFamily_exp _ _ hjμ s⟩, hk, hside v _ hv, hside 0 _ (by simp), ?_⟩
    · obtain ⟨h', h''⟩ := abs_le.1 ((abs_wave_le v s).trans hv)
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · rintro _ ⟨z, hz, rfl⟩ - -
      simp only
      rw [P.fingerPeriodic_eq_zero hb1 (band_mem_halfBands hjμ
        (abs_le.2 ⟨hz.2.1.le, hz.2.2.le⟩))]
      ring

variable [Nonempty S]

/-- **A class for every jump**: a multiple of the periodic domain plus a constant, of index twice
its value on the annulus, and zero without a jump. -/
theorem exists_fingerClass :
    ∀ (y : Gen (waveFamily F v (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)))
      (waveFamily F 0 (F.core F.μ))) (n : ℤ), ∃ (φ : WhitneyClass
        (torus (range ∘ waveFamily F v (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀))))
        (torus (range ∘ waveFamily F 0 (F.core F.μ))) y.1 y.1) (m c : ℤ),
      IsDomain (range ∘ waveFamily F v (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)))
        (range ∘ waveFamily F 0 (F.core F.μ)) φ
        (fun x => m * fingerPeriodic F a₀ δ₀ q i κ ν G x + c) ∧
      IsMaslovIndex (range ∘ waveFamily F v (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)))
        (range ∘ waveFamily F 0 (F.core F.μ)) φ (2 * (m + c)) ∧
      (∀ θ, (∀ j, waveFamily F v (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)) F.μ
          (Circle.exp θ) ∉ range (waveFamily F 0 (F.core F.μ) j)) →
        HasJump (fun x => m * fingerPeriodic F a₀ δ₀ q i κ ν G x + c)
          (waveFamily F v (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)) F.μ) θ n) ∧
      (m = 0 → n = 0) ∧ (n = 0 → m = 0 ∧ c = 0) := by
  classical
  have hb1 : ∀ s, |lowHeight κ ν F.s₀ s| < 1 := fun s => (hb s).trans (by norm_num)
  have hne : ∀ s, lowHeight κ ν F.s₀ s ≠ 0 := fun s => (hneg s).ne
  have hmp := P.isMovePair_pushed hq hδ hδ1 hν hν' hv hv0 hb hne
  obtain ⟨hXr, hXχ⟩ := P.fingerAnnulus_mem_regions hq hδ hδ1 hν hν' (v := v)
    (hv.trans (by norm_num)) hb1 hneg
  obtain ⟨hLr, hLχ⟩ := P.fingerLens_mem_regions hq hδ hδ1 hν hν' hv
  obtain ⟨h01, h12, h23, h34, -⟩ := fingerSpan_order (a₀ := a₀) (i := i) hq hδ hδ1 hν hν'
  obtain ⟨-, hmem, htip, u₁, hu₁, hgu, -, -, hgu', -, honce⟩ :=
    fingerEdge_spec (a₀ := a₀) (i := i) hq hδ hδ1 hν hν'
  obtain ⟨hdisj, -⟩ := P.pushed_core_pairs hq hδ hδ1 hν hν' hv hv0 hb hne
  set M := windowParam a₀ δ₀ q (i + 1) 0
  set a := waveFamily F v (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀))
  rw [← waveFamily_core (F := F)] at hXr
  set b := waveFamily F 0 (F.core F.μ)
  set Pd := fingerPeriodic F a₀ δ₀ q i κ ν G
  set X := fingerAnnulus F a₀ δ₀ q i κ ν G with hX
  set L := fingerLens a₀ δ₀ q i ν G with hL
  have hvtip : Pd (G ((M + fingerTip a₀ δ₀ q i) / 2, 1 / 2)) = 2 := by
    simp only [Pd]
    rw [P.fingerPeriodic_window hq hδ hδ1 hν hν' (by constructor <;> linarith) (by norm_num)
      (by rw [htip]; intro h; simp only at h; linarith)
      (by intro h; simp only at h; linarith),
      if_pos (by rw [htip]; show (_ : ℝ) < _; linarith), if_neg (by simp only [not_lt]; linarith)]
    norm_num
  intro y n
  -- the diagram of the pair about a point of the annulus
  obtain ⟨p₀, hp₀off, -⟩ := id hXr
  set D := hmp.diagram (p₀ := p₀) hp₀off
  have ha : IsCurveFamily a := D.isCurveFamily_lower
  have hbf : IsCurveFamily b := D.isCurveFamily_upper
  have : CompactSpace S := F.isOfType.compactSpace
  have : ConnectedSpace S := F.isOfType.connectedSpace
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  have hopen : IsOpen (offCurves (range ∘ a) (range ∘ b)) :=
    (DomainBoundary.isClosed_curves ha).union (DomainBoundary.isClosed_curves hbf) |>.isOpen_compl
  have hloc : ∀ m : ℤ, ∀ z ∈ offCurves (range ∘ a) (range ∘ b),
      ∀ᶠ w in 𝓝 z, m * Pd w = m * Pd z := fun m z hz => by
    filter_upwards [eventually_indicator_of_mem_regions hopen hXr hz,
      eventually_indicator_of_mem_regions hopen hLr hz] with w h1 h2
    simp only [Pd, fingerPeriodic, ← hX, ← hL, h1, h2]
  have hconst : ∀ m : ℤ, ∀ z ∉ (⋃ k, range (a k)) ∪ ⋃ k, range (b k),
      ∀ w ∈ connectedComponentIn ((⋃ k, range (a k)) ∪ ⋃ k, range (b k))ᶜ z,
        m * Pd w = m * Pd z := fun m z hz w hw =>
    isPreconnected_connectedComponentIn.constant (f := fun x => m * Pd x)
      (fun x hx => (continuousWithinAt_const (b := m * Pd x)).congr_of_eventuallyEq
        (nhdsWithin_le_nhds (hloc m x (connectedComponentIn_subset _ _ hx))) rfl) hw
      (mem_connectedComponentIn hz)
  have hper : ∀ m : ℤ, IsPeriodicDomain univ (⋃ k, range (a k)) (⋃ k, range (b k)) ∅
      fun x => m * Pd x := fun m =>
    HS.isPeriodicDomain_of_isSideSum ha hbf (hconst m) (fun _ h => absurd h (notMem_empty _))
      fun p hp => by
        obtain ⟨j, hj⟩ := mem_iUnion.1 hp.1
        obtain ⟨k, hk⟩ := mem_iUnion.1 hp.2
        exact ⟨j, k, _, _, _,
          P.isSideSum_fingerPeriodic hq hδ hδ1 hν hν' hv hv0 hb hneg m hj hk⟩
  -- the means
  have hmean : ∀ (m : ℤ) (j k : Fin (t + 1)) (p : S), p ∈ range (a j) → p ∈ range (b k) →
      pointMeasureAt (range ∘ a) (range ∘ b) (fun x => m * Pd x) p =
        if j = F.μ then (m : ℚ) else 0 := fun m j k p hj hk => by
    rw [(P.isSideSum_fingerPeriodic hq hδ hδ1 hν hν' hv hv0 hb hneg m hj hk).pointMeasureAt_eq
      ha hbf (hconst m) (D.exists_isCrossingChart ⟨mem_iUnion.2 ⟨j, hj⟩, mem_iUnion.2 ⟨k, hk⟩⟩)]
    split_ifs <;> simp
  have hn : ∀ m : ℤ, pointMeasure (range ∘ a) (range ∘ b) (fun x => m * Pd x) y.1 = m := by
    intro m
    obtain ⟨⟨P', hP', hPy⟩, Q, hQ, hQy⟩ := y.2
    rw [pointMeasure, ← hPy, SymmetricProductSpace.points_mk, ← Fin.univ_val_map, Multiset.map_map]
    calc (Finset.univ.val.map ((pointMeasureAt (range ∘ a) (range ∘ b) fun x => m * Pd x) ∘ P')).sum
        = ∑ j, pointMeasureAt (range ∘ a) (range ∘ b) (fun x => m * Pd x) (P' j) := rfl
      _ = ∑ j, if j = F.μ then (m : ℚ) else 0 := Finset.sum_congr rfl fun j _ => by
          obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 (hQy.trans hPy.symm)
          refine hmean m j (σ j) _ (hP' j) ?_
          have e : P' j = Q (σ j) := by simpa using congrFun hσ j
          exact e ▸ hQ (σ j)
      _ = m := by simp
  -- the crossings at the meridian
  set c₁ := G (M, u₁)
  set c₂ := G (M, 1 - u₁)
  have hc : ∀ u, u = u₁ ∨ u = 1 - u₁ → G (M, u) ∈ range (a F.μ) ∧ G (M, u) ∈ range (b F.μ) := by
    intro u hu
    have hu1 : |u| < 1 := by
      rcases hu with rfl | rfl <;>
        exact abs_lt.2 ⟨by linarith [hu₁.1, hu₁.2], by linarith [hu₁.1, hu₁.2]⟩
    have hg : fingerEdge a₀ δ₀ q i ν u = M := by rcases hu with rfl | rfl <;> assumption
    have hMs : M ∈ fingerSpan a₀ δ₀ q i ν := ⟨by linarith, by linarith⟩
    simp only [a, b, waveFamily_self]
    exact ⟨(P.mem_range_pushed_iff hq hδ hδ1 hν hν' (p := (M, u)) hMs hu1).2 hg.symm,
      (P.core_iff (M, u) hMs hu1).2 rfl⟩
  have he : ∀ m : ℤ, eulerMeasure (range ∘ a) (range ∘ b) (fun x => m * Pd x) = 0 := by
    intro m
    have hfin : (circleSet a ∩ circleSet b).Finite :=
      FloerAnalysis.finite_curves_inter ha hbf D.crosses
    have htipL : G ((M + fingerTip a₀ δ₀ q i) / 2, 1 / 2) ∈ L :=
      ⟨_, ⟨by norm_num, show M < (M + _) / 2 by linarith,
        by rw [htip]; show (_ : ℝ) < _; linarith⟩, rfl⟩
    have hXL : X ≠ L := fun h => by
      have : Pd (G ((M + fingerTip a₀ δ₀ q i) / 2, 1 / 2)) = 3 := by
        simp only [Pd, fingerPeriodic, ← hX, ← hL, h, indicator_of_mem htipL, Pi.one_apply]
        norm_num
      omega
    have hdisjXL : Disjoint X L := disjoint_left.2 fun x hxX hxL => hXL (by
      obtain ⟨p, -, hp⟩ := id hXr
      obtain ⟨p', -, hp'⟩ := id hLr
      rw [← hp] at hxX ⊢
      rw [← hp'] at hxL ⊢
      exact (connectedComponentIn_eq hxX).trans (connectedComponentIn_eq hxL).symm)
    have hX' : ∀ p : S, p ∈ hfin.toFinset ↔ IsCrossing (range ∘ a) (range ∘ b) p := fun p =>
      hfin.mem_toFinset.trans (BP.isCrossing_iff D).symm
    rw [HS.eulerMeasure_eq_sub_sum (S := S) (a := range ∘ a) (b := range ∘ b)
      (R := fun c : Bool => if c then X else L)
      (fun c => by cases c <;> assumption)
      (fun c c' h => by cases c <;> cases c' <;> simp_all [eq_comm (a := L)])
      (v := fun c => if c then m else 2 * m)
      (fun c x hx => by
        cases c <;> simp only [Bool.false_eq_true, if_true, if_false] at hx ⊢
        · simp [Pd, fingerPeriodic, ← hX, ← hL, hx, hdisjXL.notMem_of_mem_right hx, mul_comm]
        · simp [Pd, fingerPeriodic, ← hX, ← hL, hx, hdisjXL.notMem_of_mem_left hx])
      (fun x _ hx => by
        by_cases h1 : x ∈ X
        · exact ⟨true, by simpa using h1⟩
        by_cases h2 : x ∈ L
        · exact ⟨false, by simpa using h2⟩
        simp [Pd, fingerPeriodic, ← hX, ← hL, h1, h2] at hx)
      (X := hfin.toFinset) hX']
    rw [← Finset.sum_subset (s₁ := {c₁, c₂}) (fun p hp => by
        rw [Set.Finite.mem_toFinset]
        rcases Finset.mem_insert.1 hp with rfl | hp
        · exact ⟨mem_iUnion.2 ⟨_, (hc _ (Or.inl rfl)).1⟩, mem_iUnion.2 ⟨_, (hc _ (Or.inl rfl)).2⟩⟩
        · rw [Finset.mem_singleton.1 hp]
          exact ⟨mem_iUnion.2 ⟨_, (hc _ (Or.inr rfl)).1⟩,
            mem_iUnion.2 ⟨_, (hc _ (Or.inr rfl)).2⟩⟩)
      fun p hp hpn => by
        obtain ⟨hpa, hpb⟩ := hfin.mem_toFinset.1 hp
        obtain ⟨j, hj⟩ := mem_iUnion.1 hpa
        obtain ⟨k, hk⟩ := mem_iUnion.1 hpb
        rw [hmean m j k p hj hk, if_neg]
        rintro rfl
        obtain rfl : k = F.μ := by_contra fun h => disjoint_left.1 (hdisj _ _ (Ne.symm h)) hj hk
        simp only [a, b, waveFamily_self] at hj hk
        obtain ⟨u, hu, heu, rfl⟩ := P.mem_core_pushed hq hδ hδ1 hν hν' hne hb1 hk hj
        rcases honce u hu heu with rfl | rfl
        · exact hpn (Finset.mem_insert_self _ _)
        · exact hpn (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))]
    rw [Finset.sum_pair, hmean m _ _ _ (hc _ (Or.inl rfl)).1 (hc _ (Or.inl rfl)).2,
      hmean m _ _ _ (hc _ (Or.inr rfl)).1 (hc _ (Or.inr rfl)).2, Fintype.sum_bool]
    · simp [hXχ, hLχ]
      ring
    · intro h
      have := congrArg Prod.snd (P.eq_of_span hq hδ hδ1 hν hν' (p := (M, u₁)) (p' := (M, 1 - u₁))
        ⟨by linarith, by linarith⟩ (abs_lt.2 ⟨by linarith [hu₁.1], by linarith [hu₁.2]⟩)
        ⟨by linarith, by linarith⟩ (abs_lt.2 ⟨by linarith [hu₁.2], by linarith [hu₁.1]⟩) h)
      simp only at this
      linarith [hu₁.2]
  -- the jump of the domain across the finger
  obtain ⟨N, hN, hjump⟩ := HS.exists_jump_of_isPeriodicDomain ha hbf D.crosses (hper 1) y.2
    (N := fun j => if j = F.μ then 1 else 0) fun j k p hj hk =>
      ⟨_, _, P.isSideSum_fingerPeriodic hq hδ hδ1 hν hν' hv hv0 hb hneg 1 hj hk⟩
  have hsq : N F.μ * N F.μ = 1 := by rcases hN F.μ with h | h <;> simp [h]
  -- the classes
  have hclass : ∀ m : ℤ, ∃ (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) y.1 y.1)
      (c : ℤ), IsDomain (range ∘ a) (range ∘ b) φ (fun x => m * Pd x + c) ∧
        IsMaslovIndex (range ∘ a) (range ∘ b) φ (2 * (m + c)) := by
    intro m
    obtain ⟨φ, c, hφ⟩ : ∃ (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) y.1 y.1)
        (c : ℤ), IsDomain (range ∘ a) (range ∘ b) φ (fun x => m * Pd x + c) := by
      rcases (Nat.succ_le_of_lt D.d_pos).eq_or_lt with hd | hd
      · exact PointedDiagram.exists_isDomain_add_of_isPeriodicDomain (D := D) hd.symm y.2 (hper m)
      · obtain ⟨φ, hφ⟩ :=
          PointedDiagram.exists_isDomain_of_isPeriodicDomain (D := D) hd y (hper m)
        exact ⟨φ, 0, by simp only [add_zero]; exact hφ⟩
    obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex ha hbf D.crosses φ
    refine ⟨φ, c, hφ, ?_⟩
    have hz : (μ : ℚ) = eulerMeasure (range ∘ a) (range ∘ b) (fun x => m * Pd x + c) +
        pointMeasure (range ∘ a) (range ∘ b) (fun x => m * Pd x + c) y.1 +
        pointMeasure (range ∘ a) (range ∘ b) (fun x => m * Pd x + c) y.1 :=
      D.maslovIndex_eq_measures y y hμ hφ
    have hcr : ∀ p ∈ SymmetricProductSpace.points y.1, IsCrossing (range ∘ a) (range ∘ b) p :=
      fun p hp => D.isCrossing_of_mem_points y hp
    rw [FloerAnalysis.eulerMeasure_add_const ha hbf D.crosses D.contMDiff_lower D.contMDiff_upper
        (HS.eq_regionValue_of_isPeriodicDomain (hper m)) c,
      pointMeasure_add_const (S := S) _ c hcr, he m, hn m,
      F.isOfType.eulerCharacteristic_eq_of_punctured] at hz
    have key : (μ : ℚ) = ((2 * (m + c) : ℤ) : ℚ) := by
      push_cast at hz ⊢
      linear_combination hz
    obtain rfl : μ = 2 * (m + c) := by exact_mod_cast key
    exact hμ
  rcases eq_or_ne n 0 with rfl | hn0
  · -- without a jump the constant class
    obtain ⟨φ, c, hφ, hμ⟩ := hclass 0
    obtain ⟨ψ, -, -, hψ, hμψ⟩ := exists_inverse_class ha hbf D.crosses y.2 y.2 φ
    refine ⟨juxtapose φ ψ, 0, 0, ?_, ?_, fun θ _ => ?_, fun _ => rfl, fun _ => ⟨rfl, rfl⟩⟩
    · have h := isDomain_juxtapose y.2 y.2 y.2 hφ (hψ _ hφ)
      rwa [show (fun x => (0 : ℤ) * Pd x + 0) =
        (fun x => (0 : ℤ) * Pd x + c) + -(fun x => (0 : ℤ) * Pd x + c) from funext fun x => by simp]
    · exact (isMaslovIndex_juxtapose ha hbf D.crosses y.2 y.2 y.2 hμ (hμψ _ hμ) _).2 (by simp)
    · exact Eventually.of_forall fun ε => by simp
  obtain ⟨φ, c, hφ, hμ⟩ := hclass (n * N F.μ)
  refine ⟨φ, n * N F.μ, c, hφ, hμ, fun θ hθ => ?_, fun h => absurd h ?_, fun h => absurd h hn0⟩
  · filter_upwards [hjump F.μ θ hθ] with ε hε
    simp only [one_mul] at hε ⊢
    linear_combination (n * N F.μ) * hε + n * hsq
  · exact mul_ne_zero hn0 fun h => by simp [h] at hsq

omit [RiemannSurface S] [Nonempty S] hv hv0 hb hneg in
/-- On a point missed by the band of the finger the domain is one below the meridian and zero
elsewhere. -/
theorem fingerPeriodic_of_mem {x : S} (hx : x ∈ Z) :
    fingerPeriodic F a₀ δ₀ q i κ ν G x = (belowCore F κ ν).indicator 1 x := by
  obtain ⟨h01, h12, h23, h34, -⟩ := fingerSpan_order (a₀ := a₀) (i := i) hq hδ hδ1 hν hν'
  obtain ⟨-, hmem, -⟩ := fingerEdge_spec (a₀ := a₀) (i := i) hq hδ hδ1 hν hν'
  have h2 : x ∉ fingerLens a₀ δ₀ q i ν G := by
    rintro ⟨p, hp, rfl⟩
    exact P.misses p ⟨by linarith [hp.2.1], by linarith [hp.2.2, (hmem p.2).2]⟩
      (abs_lt.2 ⟨by linarith [hp.1.1], hp.1.2⟩) hx
  have hin : ∀ p ∈ Ioo (windowParam a₀ δ₀ q i (-(1 / 8) - ν / 2))
      (windowParam a₀ δ₀ q (i + 1) (-(1 / 24))) ×ˢ Ioo (0 : ℝ) 1, G p ≠ x := fun p hp he =>
    P.misses p (Ioo_subset_Icc_self hp.1) (abs_lt.2 ⟨by linarith [hp.2.1], hp.2.2⟩) (he ▸ hx)
  have hiff : x ∈ fingerAnnulus F a₀ δ₀ q i κ ν G ↔ x ∈ belowCore F κ ν :=
    ⟨fun h => h.elim (fun h => h.1) fun ⟨p, hp, e⟩ => absurd e (hin p hp.1),
      fun h => Or.inl ⟨h, fun ⟨p, hp, e⟩ => hin p hp e⟩⟩
  simp only [fingerPeriodic, indicator_of_notMem h2, mul_zero, add_zero]
  by_cases h : x ∈ belowCore F κ ν
  · rw [indicator_of_mem h, indicator_of_mem (hiff.2 h)]
  · rw [indicator_of_notMem h, indicator_of_notMem (mt hiff.1 h)]

omit [RiemannSurface S] [Nonempty S] hv hv0 hb hneg in
/-- Between the foot of the finger and the meridian it vanishes beside the curve. -/
theorem fingerPeriodic_cut {p : ℝ × ℝ}
    (hp : p.1 ∈ Ioo (windowParam a₀ δ₀ q i (-(1 / 8) - ν)) (windowParam a₀ δ₀ q (i + 1) 0))
    (hp2 : |p.2| < 1 / 4) : fingerPeriodic F a₀ δ₀ q i κ ν G (G p) = 0 := by
  obtain ⟨h01, h12, h23, h34, -⟩ := fingerSpan_order (a₀ := a₀) (i := i) hq hδ hδ1 hν hν'
  obtain ⟨hout, hmem, -⟩ := fingerEdge_spec (a₀ := a₀) (i := i) hq hδ hδ1 hν hν'
  obtain ⟨hl, hu⟩ := abs_lt.1 hp2
  have h2 : |p.2| < 1 := hp2.trans (by norm_num)
  have hspan : p.1 ∈ fingerSpan a₀ δ₀ q i ν := ⟨by linarith [hp.1], by linarith [hp.2]⟩
  rcases le_or_gt p.2 0 with h | h
  · have hX : G p ∉ fingerAnnulus F a₀ δ₀ q i κ ν G := by
      rintro (⟨hm, -⟩ | ⟨p', ⟨hp', -⟩, he⟩)
      · rcases (P.mem_belowCore_iff hspan h2).1 hm with h' | h' <;> linarith [hp.1, hp.2]
      · have := congrArg Prod.snd (P.eq_of_span hq hδ hδ1 hν hν' (Ioo_subset_Icc_self hp'.1)
          (abs_lt.2 ⟨by linarith [hp'.2.1], hp'.2.2⟩) hspan h2 he)
        linarith [hp'.2.1]
    have hL : G p ∉ fingerLens a₀ δ₀ q i ν G := by
      rintro ⟨p', ⟨hp', h'⟩, he⟩
      have := congrArg Prod.snd (P.eq_of_span hq hδ hδ1 hν hν'
        ⟨by linarith [h'.1], by linarith [h'.2, (hmem p'.2).2]⟩
        (abs_lt.2 ⟨by linarith [hp'.1], hp'.2⟩) hspan h2 he)
      linarith [hp'.1]
    simp [fingerPeriodic, indicator_of_notMem hX, indicator_of_notMem hL]
  · have hg := hout p.2 h2 fun h' => by linarith [h'.1]
    rw [P.fingerPeriodic_window hq hδ hδ1 hν hν' ⟨by linarith [hp.1], by linarith [hp.2]⟩
      ⟨h, by linarith⟩ (by rw [hg]; exact hp.1.ne') hp.2.ne,
      if_neg (by rw [hg]; exact hp.1.not_gt), if_pos hp.2]
    norm_num

/-- **The periodic classes of the finger and the meridian**: for a point of the band below the
meridian and one off it, both missed by the band of the finger. -/
theorem hasMeridianClasses_pushed {p₀ p₁ : S} (hp₀ : p₀ ∈ belowCore F κ ν) (hp₀Z : p₀ ∈ Z)
    (hp₁ : p₁ ∉ belowCore F κ ν) (hp₁Z : p₁ ∈ Z)
    (y : Gen (waveFamily F v (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)))
      (waveFamily F 0 (F.core F.μ))) :
    HasMeridianClasses F (waveFamily F v (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)))
      (waveFamily F 0 (F.core F.μ)) p₀
      {G ((windowParam a₀ δ₀ q (i + 1) 0 + fingerTip a₀ δ₀ q i) / 2, 1 / 2), p₁} y := by
  classical
  intro n
  obtain ⟨h01, h12, h23, h34, -⟩ := fingerSpan_order (a₀ := a₀) (i := i) hq hδ hδ1 hν hν'
  obtain ⟨-, -, htip, -⟩ := fingerEdge_spec (a₀ := a₀) (i := i) hq hδ hδ1 hν hν'
  obtain ⟨φ, m, c, hφ, hμ, hjump, hm, hn⟩ :=
    P.exists_fingerClass hq hδ hδ1 hν hν' hv hv0 hb hneg y n
  have hv0' : fingerPeriodic F a₀ δ₀ q i κ ν G p₀ = 1 := by
    rw [P.fingerPeriodic_of_mem hq hδ hδ1 hν hν' hp₀Z, indicator_of_mem hp₀, Pi.one_apply]
  have hv1 : fingerPeriodic F a₀ δ₀ q i κ ν G p₁ = 0 := by
    rw [P.fingerPeriodic_of_mem hq hδ hδ1 hν hν' hp₁Z, indicator_of_notMem hp₁]
  refine ⟨φ, _, hφ, by simpa [hv0'] using hμ, hjump, fun hT p _ => ?_⟩
  have h1 := hT _ (Or.inl rfl)
  have h2 := hT p₁ (Or.inr rfl)
  simp only [hv0', hv1] at h1 h2
  rw [P.fingerPeriodic_window hq hδ hδ1 hν hν' (by constructor <;> linarith) (by norm_num)
    (by rw [htip]; intro h; simp only at h; linarith)
    (by intro h; simp only at h; linarith),
    if_pos (by rw [htip]; show (_ : ℝ) < _; linarith),
    if_neg (by simp only [not_lt]; linarith)] at h1
  obtain ⟨rfl, rfl⟩ := hn (hm (by linarith))
  simp

/-- **Equal labels of the periodic domains** at two points where the finger's domain has one
value. -/
theorem eq_of_periodic_pushed
    {y : Gen (waveFamily F v (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)))
      (waveFamily F 0 (F.core F.μ))}
    {χ : WhitneyClass
      (torus (range ∘ waveFamily F v (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀))))
      (torus (range ∘ waveFamily F 0 (F.core F.μ))) y.1 y.1} {g : S → ℤ}
    (hg : IsDomain (range ∘ waveFamily F v (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)))
      (range ∘ waveFamily F 0 (F.core F.μ)) χ g) {p p' : S}
    (hp : p ∈ tunnelOutside F
      (waveFamily F v (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)))
      (waveFamily F 0 (F.core F.μ)))
    (hp' : p' ∈ tunnelOutside F
      (waveFamily F v (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)))
      (waveFamily F 0 (F.core F.μ)))
    (h : fingerPeriodic F a₀ δ₀ q i κ ν G p = fingerPeriodic F a₀ δ₀ q i κ ν G p') :
    g p = g p' := by
  have hmp := P.isMovePair_pushed hq hδ hδ1 hν hν' hv hv0 hb fun s => (hneg s).ne
  have hX : IsPreconnected (circleSet (waveFamily F 0 (F.core F.μ)))ᶜ := by
    rw [waveFamily_core]; exact F.core_isPreconnected
  obtain ⟨s, s', -, -, hs, hs', -, -, hj, -⟩ :=
    exists_boundary_jumps hmp.isCurveFamily hmp.isCurveFamily' hg
  obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 (hs.trans hs'.symm)
  have hexp : Circle.exp (s F.μ) = Circle.exp (s' F.μ) := by
    have hk := congrFun hσ F.μ
    simp only [Function.comp_apply] at hk
    by_cases h : σ F.μ = F.μ
    · rw [h] at hk
      exact (hmp.isCurveFamily.injective F.μ hk).symm
    · exact absurd hk.symm fun h' =>
        disjoint_left.1 (hmp.isCurveFamily.disjoint h) ⟨_, rfl⟩ ⟨_, h'.symm⟩
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 hexp.symm
  obtain ⟨φ, m, c, hφ, -, hjump, -, -⟩ :=
    P.exists_fingerClass hq hδ hδ1 hν hν' hv hv0 hb hneg y (-k)
  have e := hmp.eq_on_tunnelOutside hX (isDomain_juxtapose y.2 y.2 y.2 hg hφ) (fun θ hθ => by
    have e := (hj F.μ θ hθ).add (hjump θ hθ)
    rwa [hk, DomainDetermines.crossCount_add_int_mul, add_neg_cancel] at e) hp hp'
  simp only [Pi.add_apply, h] at e
  linarith

end IsFingerPush

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
