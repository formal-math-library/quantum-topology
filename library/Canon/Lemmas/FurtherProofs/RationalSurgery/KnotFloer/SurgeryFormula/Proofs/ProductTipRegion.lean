/-
The bigon at the tip of the finger.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.ProductSteps
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.ProductTipCycle
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.StepLens

/-!
# The tip of the finger

In the coordinates about the finger the finger is the axis and the meridian a graph that rises
through it at the first crossing and falls back at the second, so between them they bound a lens
window.  Its lens, the tip of the finger, is the domain of a class of index one from the tuple of
tops through the first crossing to that through the second, and it misses what the band of the
finger misses.

## Main results

* `KnotFloer.SurgeryFormula.IsFingerPush.exists_lensWindow`: the window.
* `KnotFloer.SurgeryFormula.IsFingerPush.exists_tipClass`: the class of the tip.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery HeegaardFloer
open FloerAnalysis.Isotopy (IsBand IsBandFamily wave abs_wave_le topPoint topPoint_mem)
open FloerAnalysis.Degeneration (Gen)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

/-- The pushed segment is symmetric about the middle of the box. -/
theorem fingerEdge_one_sub (a₀ δ₀ : ℝ) (q : ℕ) (i : ℤ) (ν u : ℝ) :
    fingerEdge a₀ δ₀ q i ν (1 - u) = fingerEdge a₀ δ₀ q i ν u := by
  simp only [fingerEdge, cosineHump]
  rw [show 1 - u - 1 / 2 = -(u - 1 / 2) by ring, Real.cos_neg]

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ} {F : WindingFrame S (t + 1)}

/-- A tuple of tops with a point on both curves at the meridian lies on both tori. -/
theorem moveTuple_mem (v v' : ℝ × ℝ) {γ γ' : Circle → S} {p : S} (hp : p ∈ range γ)
    (hp' : p ∈ range γ') :
    moveTuple F v v' p ∈ torus (range ∘ waveFamily F v γ) ∩ torus (range ∘ waveFamily F v' γ') := by
  have hF : IsBandFamily (∅ : Set S) F.band :=
    ⟨F.isBand, F.band_disjoint, fun _ _ _ => notMem_empty _⟩
  have key : ∀ (u : ℝ × ℝ) (δ : Circle → S), p ∈ range δ →
      (∀ k, topPoint F.band v v' k ∈ range (Isotopy.bandCurve F.band u k)) →
      ∀ k, update (fun k => topPoint F.band v v' k) F.μ p k ∈ range (waveFamily F u δ k) := by
    intro u δ hδ htop k
    rcases eq_or_ne k F.μ with rfl | hk
    · rwa [update_self, waveFamily_self]
    · rw [update_of_ne hk, waveFamily_of_ne u δ hk]
      exact htop k
  exact ⟨⟨_, key v γ hp fun k => (topPoint_mem hF v v' k).1, rfl⟩,
    ⟨_, key v' γ' hp' fun k => (topPoint_mem hF v v' k).2, rfl⟩⟩

variable [RiemannSurface S] {a₀ δ₀ κ ν : ℝ} {q : ℕ} {i : ℤ} {δ : Circle → S} {Z : Set S}
  {G : ℝ × ℝ → S} {e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S}

omit [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] in
/-- The crossings of the finger with the meridian in the coordinates. -/
theorem fingerWindow_corner (hq : 0 < q) (hδ : 0 < δ₀) (hδ1 : δ₀ ≤ 1) (hν : 0 < ν)
    (hν' : ν < 1 / 8) {u : ℝ}
    (hu : fingerEdge a₀ δ₀ q i ν u = windowParam a₀ δ₀ q (i + 1) 0) :
    fingerWindow G a₀ δ₀ q i ν (u, 0) = G (windowParam a₀ δ₀ q (i + 1) 0, u) := by
  obtain ⟨h01, h12, h23, h34, -⟩ := fingerSpan_order (a₀ := a₀) (i := i) hq hδ hδ1 hν hν'
  obtain ⟨-, hN⟩ := fingerChart_spec (a₀ := a₀) (δ₀ := δ₀) (q := q) (i := i) (ν := ν)
    (by linarith)
  simp only [fingerWindow, zero_add, hu,
    (hN (windowParam a₀ δ₀ q (i + 1) 0) ⟨by linarith, by linarith⟩).1]

namespace IsFingerPush

variable (P : IsFingerPush F a₀ δ₀ q i κ ν δ Z G e) (hq : 0 < q) (hδ : 0 < δ₀) (hδ1 : δ₀ ≤ 1)
  (hν : 0 < ν) (hν' : ν < 1 / 8) {v : ℝ × ℝ} (hv : |v.1| + |v.2| ≤ 1 / 4) (hv0 : v ≠ 0)
  (hb : ∀ s, |lowHeight κ ν F.s₀ s| < 3 / 4) (hneg : ∀ s, lowHeight κ ν F.s₀ s ≠ 0)

include P hq hδ hδ1 hν hν'

omit [RiemannSurface S] in
/-- The coordinates about the finger miss what the band of the finger misses. -/
theorem fingerWindow_notMem {p : ℝ × ℝ} (hp : |p.1| < 1) :
    fingerWindow G a₀ δ₀ q i ν p ∉ Z := by
  obtain ⟨h01, h12, h23, h34, -⟩ := fingerSpan_order (a₀ := a₀) (i := i) hq hδ hδ1 hν hν'
  obtain ⟨⟨-, hM⟩, -⟩ := fingerChart_spec (a₀ := a₀) (δ₀ := δ₀) (q := q) (i := i) (ν := ν)
    (by linarith)
  exact P.misses _ (Ioo_subset_Icc_self (hM _).1) hp

variable [Nonempty S] {u₁ : ℝ} (hu₁ : u₁ ∈ Ioo (1 / 4 : ℝ) (1 / 2))
  (hgu : fingerEdge a₀ δ₀ q i ν u₁ = windowParam a₀ δ₀ q (i + 1) 0) {p₀ : S}
  (hp₀ : p₀ ∉ circleSet (waveFamily F v (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀))) ∪
    circleSet (waveFamily F 0 (F.core F.μ)))

include hv hv0 hb hneg hu₁ hgu

/-- **The lens window at the tip**: the finger is the axis and the meridian rises at the first
crossing and falls at the second. -/
theorem exists_lensWindow :
    ∃ r, IsLensWindow ((P.isMovePair_pushed hq hδ hδ1 hν hν' hv hv0 hb hneg).diagram hp₀)
      (fingerWindow G a₀ δ₀ q i ν) 0 1 r u₁ (1 - u₁) (fingerGraph a₀ δ₀ q i ν) F.μ F.μ := by
  obtain ⟨-, -, -, v₁, hv₁, hgv, hrise, hfall, -, hsign, honce⟩ :=
    fingerEdge_spec (a₀ := a₀) (i := i) hq hδ hδ1 hν hν'
  obtain ⟨hwin, hinj⟩ := P.fingerWindow_spec hq hδ hδ1 hν hν'
  obtain ⟨hsm, ⟨r, hr, hsmall⟩, hzero, hposi, -, hderiv⟩ :=
    fingerGraph_spec (a₀ := a₀) (i := i) hq hδ hδ1 hν hν'
  obtain rfl : u₁ = v₁ := (honce u₁ (abs_lt.2 ⟨by linarith [hu₁.1], by linarith [hu₁.2]⟩) hgu).elim
    id fun e => absurd e (by linarith [hu₁.2, hv₁.2])
  have h1 : ∀ s ∈ Ioo (0 : ℝ) 1, |s| < 1 := fun s hs =>
    abs_lt.2 ⟨by linarith [hs.1], hs.2⟩
  have hI : ∀ s ∈ Icc u₁ (1 - u₁), |s| < 1 := fun s hs =>
    abs_lt.2 ⟨by linarith [hs.1, hu₁.1], by linarith [hs.2, hu₁.1]⟩
  set B := waveFamily F v (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀))
  set C := waveFamily F 0 (F.core F.μ)
  obtain ⟨-, -, hfirst, -⟩ := fingerSpan_order (a₀ := a₀) (i := i) hq hδ hδ1 hν hν'
  have hcirc : ∀ (w : ℝ × ℝ) (c : Circle → S), |w.1| + |w.2| ≤ 1 / 2 → ∀ p : ℝ × ℝ, |p.1| < 1 →
      (fingerWindow G a₀ δ₀ q i ν p ∈ circleSet (waveFamily F w c) ↔
        fingerWindow G a₀ δ₀ q i ν p ∈ range c) := by
    intro w c hw p hp
    refine ⟨fun h => ?_, fun h => mem_iUnion.2 ⟨F.μ, by rwa [waveFamily_self]⟩⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 h
    rcases eq_or_ne j F.μ with rfl | hj'
    · rwa [waveFamily_self] at hj
    · obtain ⟨x, hx⟩ := hj
      obtain ⟨s, rfl⟩ := Circle.exp_surjective x
      rw [waveFamily_exp w c hj'] at hx
      have hm := band_mem_halfBands (F := F) hj' (p := (s, wave w s))
        ((abs_wave_le w s).trans hw)
      rw [hx] at hm
      exact absurd hm (P.tunnels _ hp)
  refine ⟨r,
    { loc := fun p hp => (hwin p (h1 _ hp.1)).1
      inj := hinj.mono fun p hp => h1 _ hp.1
      pos := fun p hp => (hwin p (h1 _ hp.1)).2
      lo_lt := by linarith [hu₁.1]
      lt := by linarith [hu₁.2]
      lt_hi := by linarith [hu₁.1]
      smooth := hsm
      zero_left := hzero _ hgu
      zero_right := hzero _ (by rw [fingerEdge_one_sub, hgu])
      rise := ?_
      fall := ?_
      sign := fun s hs => hposi s ?_
      small := fun s _ => (le_abs_self _).trans_lt (hsmall s)
      lower := fun p hp => (hcirc v _ (hv.trans (by norm_num)) p (h1 _ hp.1)).trans
        (P.fingerWindow_iff hq hδ hδ1 hν hν' (h1 _ hp.1)).1
      upper := fun p hp => (hcirc 0 _ (by simp) p (h1 _ hp.1)).trans
        (P.fingerWindow_iff hq hδ hδ1 hν hν' (h1 _ hp.1)).2
      axis := fun s hs => by
        show _ ∈ range (B F.μ)
        rw [show B F.μ = _ from waveFamily_self _ _]
        exact (P.fingerWindow_iff hq hδ hδ1 hν hν' (p := (s, 0)) (hI s hs)).1.2 rfl
      graph := fun s hs => by
        show _ ∈ range (C F.μ)
        rw [show C F.μ = _ from waveFamily_self _ _]
        exact (P.fingerWindow_iff hq hδ hδ1 hν hν'
          (p := (s, fingerGraph a₀ δ₀ q i ν s)) (hI s hs)).2.2 rfl }⟩
  · obtain ⟨c, hc, he⟩ := hderiv u₁
    rw [he]
    exact mul_pos hc hrise
  · obtain ⟨c, hc, he⟩ := hderiv (1 - u₁)
    rw [he]
    exact mul_neg_of_pos_of_neg hc hfall
  · rcases le_total s (1 / 2) with h | h
    · have := hsign s ⟨by linarith [hs.1, hu₁.1], h⟩ hs.1.ne'
      exact sub_pos.1 (pos_of_mul_pos_right this (by linarith [hs.1]))
    · have := hsign (1 - s) ⟨by linarith [hs.2, hu₁.1], by linarith⟩
        (show u₁ < 1 - s by linarith [hs.2]).ne'
      rw [fingerEdge_one_sub] at this
      exact sub_pos.1 (pos_of_mul_pos_right this (by linarith [hs.2]))

/-- **The class of the tip**: from the tops through the first crossing to the tops through the
second, of index one, with a domain that is zero on what the band misses and in the band short of
the meridian. -/
theorem exists_tipClass
    {θ : Gen (waveFamily F v (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)))
      (waveFamily F 0 (F.core F.μ))}
    (hθ : θ.1 = moveTuple F v 0 (G (windowParam a₀ δ₀ q (i + 1) 0, u₁))) {z₀ : S}
    (hz₀ : z₀ ∉ circleSet (waveFamily F v (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀))) ∪
      circleSet (waveFamily F 0 (F.core F.μ))) :
    ∃ (θ' : Gen (waveFamily F v (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)))
        (waveFamily F 0 (F.core F.μ)))
      (ψ : WhitneyClass
        (torus (range ∘ waveFamily F v (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀))))
        (torus (range ∘ waveFamily F 0 (F.core F.μ))) θ.1 θ'.1) (f : S → ℤ),
      θ'.1 = moveTuple F v 0 (G (windowParam a₀ δ₀ q (i + 1) 0, 1 - u₁)) ∧
      IsDomain (range ∘ waveFamily F v (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)))
        (range ∘ waveFamily F 0 (F.core F.μ)) ψ f ∧
      IsMaslovIndex (range ∘ waveFamily F v (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)))
        (range ∘ waveFamily F 0 (F.core F.μ)) ψ 1 ∧
      ∀ z, (z ∈ Z ∨ ∃ p : ℝ × ℝ, z = G p ∧ |p.2| < 1 ∧ p.1 ∈ fingerSpan a₀ δ₀ q i ν ∧
        p.1 ≤ windowParam a₀ δ₀ q (i + 1) 0) → f z = 0 := by
  obtain ⟨r, L⟩ := P.exists_lensWindow hq hδ hδ1 hν hν' hv hv0 hb hneg hu₁ hgu hz₀
  have hc₁ := fingerWindow_corner (G := G) hq hδ hδ1 hν hν' hgu
  have hc₂ := fingerWindow_corner (G := G) hq hδ hδ1 hν hν' (u := 1 - u₁)
    (by rw [fingerEdge_one_sub, hgu])
  have hI : |1 - u₁| < 1 := abs_lt.2 ⟨by linarith [hu₁.2], by linarith [hu₁.1]⟩
  obtain ⟨-, hh, -⟩ := L.corner_mem (θ := 1 - u₁) (Or.inr rfl)
  have hs0 := (P.fingerWindow_iff hq hδ hδ1 hν hν' (p := (1 - u₁, 0)) hI).1.2 rfl
  have hs0' := (P.fingerWindow_iff hq hδ hδ1 hν hν' (p := (1 - u₁, 0)) hI).2.2 hh.symm
  rw [hc₂] at hs0 hs0'
  let θ' : Gen (waveFamily F v (⇑e ∘ graphCircle (F.band F.μ) (lowHeight κ ν F.s₀)))
      (waveFamily F 0 (F.core F.μ)) := ⟨_, moveTuple_mem v 0 hs0 hs0'⟩
  obtain ⟨⟨ψ, hψ, hμ⟩, -⟩ := L.exists_class (x := θ) (y := θ')
    (R := (Finset.univ.erase F.μ).val.map fun k => topPoint F.band v 0 k)
    ((congrArg SymmetricProductSpace.points hθ).trans ((points_moveTuple F v 0 _).trans
      (congrArg (· ::ₘ _) hc₁.symm)))
    ((points_moveTuple F v 0 _).trans (congrArg (· ::ₘ _) hc₂.symm))
  refine ⟨θ', ψ, _, rfl, hψ, hμ, fun z hz => indicator_of_notMem ?_ _⟩
  rintro ⟨p, hp, rfl⟩
  have hp1 : |p.1| < 1 := abs_lt.2 ⟨by linarith [hp.1.1, hu₁.1], by linarith [hp.1.2, hu₁.1]⟩
  rcases hz with hz | ⟨p', he, hp', hs, hle⟩
  · exact P.fingerWindow_notMem hq hδ hδ1 hν hν' hp1 hz
  -- the lens lies beyond the meridian
  obtain ⟨h01, h12, h23, h34, -⟩ := fingerSpan_order (a₀ := a₀) (i := i) hq hδ hδ1 hν hν'
  obtain ⟨⟨-, hM⟩, hN⟩ := fingerChart_spec (a₀ := a₀) (δ₀ := δ₀) (q := q) (i := i) (ν := ν)
    (by linarith)
  set x := fingerChart a₀ δ₀ q i ν (p.2 + fingerScale a₀ δ₀ q i ν (fingerEdge a₀ δ₀ q i ν p.1))
  obtain ⟨hx, hsx, -⟩ := hM (p.2 + fingerScale a₀ δ₀ q i ν (fingerEdge a₀ δ₀ q i ν p.1))
  have h := congrArg Prod.fst (P.eq_of_span hq hδ hδ1 hν hν' (p := (x, p.1))
    (Ioo_subset_Icc_self hx) hp1 hs hp' he)
  simp only at h
  have hpos : p.2 < fingerScale a₀ δ₀ q i ν (windowParam a₀ δ₀ q (i + 1) 0) -
      fingerScale a₀ δ₀ q i ν (fingerEdge a₀ δ₀ q i ν p.1) := hp.2.2
  rcases hle.eq_or_lt with h' | h'
  · rw [← h', ← h, hsx] at hpos
    linarith
  · have := (hN x hx).2.2.2 _ ⟨by linarith, by linarith⟩ (h ▸ h')
    rw [hsx] at this
    linarith

end IsFingerPush

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
