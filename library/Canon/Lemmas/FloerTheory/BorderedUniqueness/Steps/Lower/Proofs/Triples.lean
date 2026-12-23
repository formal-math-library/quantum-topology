/-
Lemmas only: both halves of a slide of lower circles are lower triples, admissible with their
pieces.
-/
import Canon.Lemmas.BorderedFloer.Gluing.Velocity
import Canon.Lemmas.FloerAnalysis.HS.SlideCrossings
import Canon.Lemmas.FloerAnalysis.ISO.BandModelExists
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.SubTriple
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Map
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.SlideTriples
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Setting

/-!
# The triples of the halves

A small wave of the bands crosses the lower circles and a band sum at the zeros of the sine on the
cores only, where the band sum is the core, and it crosses the upper circles as the cores do.  So
wave and band sum, and lower circles and wave, are lower triples.  Both glued triples are
admissible, and with them the triples on the pieces, whose circles are among theirs.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.eventually_lowerTriples`: the triples of the halves.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function HeegaardFloer FloerAnalysis BorderedFloer BorderedFloer.Gluing
open Manifold3 (circleSet)
open FloerAnalysis.Isotopy (IsBandFamily bandCurve IsCircleWitness)
open FarFloer.Based hiding MultiDiagram
open FarFloer.Based.Isotopy (IsDiagramFamily isDiagramFamily_lower isDiagramFamily_upper)
open FloerTheory.BorderedUniqueness.Cap
open FloerTheory.BorderedUniqueness.Glue (fixedSide)

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

section Waves

variable {D : BasedDiagram} {Q : Set D.Surface} {G : Fin D.d → ℝ × ℝ → D.Surface}
  (hG : IsBandFamily (range D.w ∪ Q) G)
  (hcore : ∀ k, range (D.lower k) = range fun u => G k (u, 0)) {τ : ℝ}

include hG in
/-- A zero of the sine in a band is the one at `0` or the one at `π`. -/
theorem band_zero_cases (k : Fin D.d) {t : ℝ} (ht : Real.sin t = 0) :
    G k (t, 0) = G k (0, 0) ∨ G k (t, 0) = G k (π, 0) := by
  obtain ⟨n, rfl⟩ := Real.sin_eq_zero_iff.1 ht
  obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' n
  · left
    rw [show ((2 * m : ℤ) : ℝ) * π = 0 + m * (2 * π) by push_cast; ring,
      (hG.isBand k).periodic_int]
  · right
    rw [show ((2 * m + 1 : ℤ) : ℝ) * π = π + m * (2 * π) by push_cast; ring,
      (hG.isBand k).periodic_int]

include hG in
/-- A small wave is the circles of a diagram when the cores are the lower circles. -/
theorem isDiagramFamily_wave (hcore : ∀ k, range (D.lower k) = range fun u => G k (u, 0))
    (hτ : |τ| < 1) : IsDiagramFamily D (bandCurve G (τ, 0)) := by
  have h0 : IsDiagramFamily D (bandCurve G 0) := (isDiagramFamily_lower D).of_range_eq
    (fun k => (hG.isCircleSystem_waveGraph (v := 0) (by simp)).isSmoothEmbedding_circleDescent k)
    fun k => (hG.range_bandCurve_zero k).trans (hcore k).symm
  have hv : |((τ, 0) : ℝ × ℝ).1| + |((τ, 0) : ℝ × ℝ).2| < 1 := by simpa using hτ
  have hs := hG.isCircleSystem_waveGraph hv
  refine h0.move (finite_range D.w).isClosed subset_rfl
    (FloerAnalysis.Isotopy.isSmoothCircleIsotopy_mono
      (hG.isSmoothCircleIsotopy_bandCurve (v := 0) (by simp) hv) subset_union_left)
    hs.isSmoothEmbedding_circleDescent fun i j hij => ?_
  simp only [bandCurve, Manifold.range_circleDescent (hs.periodic _)]
  exact hs.disjoint hij

include hG hcore

/-- A small non-zero wave crosses the lower circles. -/
theorem crosses_wave_lower (hτ : |τ| < 1) (hτ0 : τ ≠ 0) :
    CurveFamily.Crosses (bandCurve G (τ, 0)) D.lower := by
  have hv : |((τ, 0) : ℝ × ℝ).1| + |((τ, 0) : ℝ × ℝ).2| < 1 := by simpa using hτ
  have hs := hG.isCircleSystem_waveGraph hv
  have hs₀ := hG.isCircleSystem_waveGraph (v := 0) (by simp)
  intro k l u u' e
  refine HS.transverse_of_range_eq (b := bandCurve G 0 l) (hs.isSmoothEmbedding_circleDescent k)
    (hs₀.isSmoothEmbedding_circleDescent l) (D.lower_isSmoothEmbedding l)
    ((hcore l).trans (hG.range_bandCurve_zero l).symm) (fun a b hab => ?_) e
  exact (hG.isTransverse_waveGraph hv (v' := 0) (by simp) fun h =>
    hτ0 (congrArg Prod.fst h)).velocity_circleDescent hs hs₀ k l a b hab

/-- **A small wave crosses a band sum**: they meet at zeros on the cores, where the band sum is
the core. -/
theorem crosses_wave_bandSum {B : Set D.Surface} {s j : Fin D.d} {ψ : ℝ × ℝ → D.Surface}
    {u₀ w₀ δ ε η : ℝ} (hψ : IsBandPath G B s j ψ u₀ w₀ δ) {c : Fin D.d → Circle → D.Surface}
    (hc : IsDiagramFamily D c) (hsum : IsBandSum G s j ψ u₀ w₀ ε η c) (hε : ε < δ) (hη : η < δ)
    (hτ0 : 0 < τ) (hτη : τ < η) : CurveFamily.Crosses (bandCurve G (τ, 0)) c := by
  have hδ1 : δ < 1 := by linarith [hψ.lt]
  have hτ1 : |τ| < 1 := by rw [abs_of_pos hτ0]; linarith
  intro k l u u' e
  obtain ⟨t, rfl⟩ := Circle.exp_surjective u
  rw [Finger.bandCurve_exp hG] at e
  simp only [FloerAnalysis.Isotopy.wave, zero_mul, add_zero] at e
  have hsin := bandSum_mem_graph hG hψ hsum hε hη hτ0 hτη
    (mem_iUnion.2 ⟨l, u', e.symm⟩)
  rw [hsin, mul_zero] at e
  obtain ⟨s', hs'⟩ := (hcore k).superset ⟨t, rfl⟩
  have hlow := D.isCurveFamily_lower
  have hcf := FloerAnalysis.Diag.isCurveFamily_of_isSmoothEmbedding hc.isSmoothEmbedding hc.disjoint
  -- near the meeting the band sum is on the lower circle
  obtain ⟨O, hO, hOo, htO⟩ := _root_.mem_nhds_iff.1
    ((eventually_mem_bandSum_iff hG hψ hsum hε hη k hsin).and
      ((isOpen_lt continuous_snd.abs continuous_const).mem_nhds
        (show |((t, (0 : ℝ))).2| < 1 by simp)))
  have hnear : ∀ᶠ z in 𝓝 u', c l z ∈ range (D.lower k) := by
    filter_upwards [((hc.isSmoothEmbedding l).isEmbedding.continuous.tendsto u').eventually
      (((hG.isBand k).isOpen_image hOo fun p hp => (hO hp).2).mem_nhds
        (e ▸ mem_image_of_mem (G k) htO))] with z hz
    obtain ⟨p, hp, he⟩ := hz
    have hp0 : p.2 = 0 := (hO hp).1.1 (mem_iUnion.2 ⟨l, z, he.symm⟩)
    rw [← he, hcore k]
    exact ⟨p.1, congrArg (G k) (Prod.ext rfl hp0.symm)⟩
  obtain ⟨r, hr⟩ := exists_real_mul_velocity (c' := D.lower k) (t := s')
    (D.lower_isSmoothEmbedding k).isEmbedding ((D.lower_isSmoothEmbedding k).contMDiff s')
    (hlow.velocity_ne_zero k s')
    ((hc.isSmoothEmbedding l).contMDiff u') (e.symm.trans hs'.symm) hnear
  have hr0 : r ≠ 0 := fun h => hcf.velocity_ne_zero l u' (by
    rw [hr, h, Complex.ofReal_zero, zero_mul])
  have hx := crosses_wave_lower hG hcore hτ1 hτ0.ne' k k (Circle.exp t) s' (by
    rw [Finger.bandCurve_exp hG, hs']
    simp [FloerAnalysis.Isotopy.wave, hsin])
  rw [hr, mul_left_comm, Complex.im_ofReal_mul]
  exact mul_ne_zero hr0 hx

/-- Small waves cross the upper circles. -/
theorem eventually_crosses_wave_upper :
    ∀ᶠ τ in 𝓝 (0 : ℝ), CurveFamily.Crosses (bandCurve G (τ, 0)) D.upper := by
  have hα := FloerAnalysis.Isotopy.isCircleSystem_comp_exp (K := (∅ : Set D.Surface))
    D.upper_isSmoothEmbedding D.upper_disjoint fun i => disjoint_empty _
  have hs₀ := hG.isCircleSystem_waveGraph (v := 0) (by simp)
  have hx₀ : CurveFamily.Crosses D.upper (bandCurve G 0) := fun i k u u' e => by
    refine HS.transverse_of_range_eq (D.upper_isSmoothEmbedding i) (D.lower_isSmoothEmbedding k)
      (hs₀.isSmoothEmbedding_circleDescent k) ((hG.range_bandCurve_zero k).trans (hcore k).symm)
      (fun a b hab => FloerAnalysis.Isotopy.crosses_swap D.transverse i k a b hab) e
  have h₀ := FloerAnalysis.Isotopy.isTransverse_comp_exp D.upper_isSmoothEmbedding
    hs₀.isSmoothEmbedding_circleDescent hx₀
  have hexp : ∀ k, bandCurve G 0 k ∘ Circle.exp = fun u => G k (u, 0) := fun k => funext fun u => by
    simp [Finger.bandCurve_exp hG, FloerAnalysis.Isotopy.wave]
  simp only [show ∀ k, Manifold.circleDescent (FloerAnalysis.Isotopy.waveGraph G 0 k) =
    bandCurve G 0 k from fun k => rfl, hexp] at h₀
  have hev := eventually_all.2 fun i => eventually_all.2 fun k =>
    (hG.isBand k).eventually_transverse_wave (hα.contMDiff i) (hα.periodic i) (h₀ i k)
  filter_upwards [((continuous_id.prodMk continuous_const).tendsto' (0 : ℝ) (0 : ℝ × ℝ) rfl
    ).eventually hev, (continuous_abs.tendsto' (0 : ℝ) 0 abs_zero).eventually_lt_const
      one_pos] with τ h hτ k i u u' hst
  refine FloerAnalysis.Isotopy.crosses_swap (a := D.upper) (b := bandCurve G (τ, 0))
    (fun i k u u' e => ?_) k i u u' hst
  have := FloerAnalysis.Isotopy.IsTransverse.velocity_circleDescent
    (α := fun i => D.upper i ∘ Circle.exp)
    (γ := FloerAnalysis.Isotopy.waveGraph G (τ, 0)) (fun i k => h i k) hα
    (hG.isCircleSystem_waveGraph (by simpa using hτ)) i k u u'
  simp only [Manifold.circleDescent_comp_exp] at this
  exact this e

end Waves

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W}
  {b b' : Fin (L.genus + H.genus) → Circle → GluedSurface L H}

/-- Some of the circles of a family of the glued diagram are the circles of one with the glued
basepoint. -/
theorem isPreconnected_compl_select {ι : Type*} (hb : IsDiagramFamily (gluedBased L H) b)
    (f : ι → Fin (L.genus + H.genus)) :
    IsPreconnected (⋃ k, range (b (f k)))ᶜ ∧ gluedBasepoint L H ∉ ⋃ k, range (b (f k)) := by
  have hsub : (⋃ k, range (b (f k))) ⊆ circleSet b :=
    iUnion_subset fun k => subset_iUnion (fun q => range (b q)) _
  refine ⟨?_, fun h => hb.w_notMem (0 : Fin 1) (hsub h)⟩
  have hC : IsPreconnected (circleSet b)ᶜ := isPreconnected_of_forall (gluedBasepoint L H)
    fun x hx => by
      obtain ⟨m, hm, -⟩ := hb.component x hx
      exact ⟨connectedComponentIn (circleSet b)ᶜ x, connectedComponentIn_subset _ _, hm,
        mem_connectedComponentIn hx, isPreconnected_connectedComponentIn⟩
  have hdense : Dense (circleSet b)ᶜ := dense_compl_iUnion_range (S := (gluedBased L H).Surface)
    (FloerAnalysis.Diag.isCurveFamily_of_isSmoothEmbedding hb.isSmoothEmbedding hb.disjoint)
  exact hC.subset_closure (compl_subset_compl.2 hsub)
    (by rw [hdense.closure_eq]; exact subset_univ _)

/-- The selected circles are families of the pieces. -/
theorem isDiagramFamily_select (hb : IsDiagramFamily (gluedBased L H) b) (i : Fin 2) :
    IsDiagramFamily (cappedBased L H i) (cappedSelect b i) ∧
      IsDiagramFamily (leftBased L H i) (leftSelect b i) := by
  constructor <;>
  · refine ⟨fun k => hb.isSmoothEmbedding _, fun k l h => hb.disjoint fun e => h ?_,
      fun _ h => (isPreconnected_compl_select hb _).2 h, fun p hp =>
        existsUnique_basepoint (isPreconnected_compl_select hb _).1
          (isPreconnected_compl_select hb _).2 p hp⟩
    simpa using (pieceLower L H i).injective e

/-- **A lower triple** from two glued families that cross each other and the upper circles. -/
theorem isLowerTriple_of_families (hb : IsDiagramFamily (gluedBased L H) b)
    (hb' : IsDiagramFamily (gluedBased L H) b') (hx : CurveFamily.Crosses b b')
    (hu : CurveFamily.Crosses b (gluedBased L H).upper)
    (hu' : CurveFamily.Crosses b' (gluedBased L H).upper)
    (h3 : circleSet b ∩ circleSet b' ∩ circleSet (gluedBased L H).upper = ∅) :
    IsLowerTriple b b' :=
  ⟨hb, hb', hx, hu, hu', h3, fun i => (isDiagramFamily_select hb i).1,
    fun i => (isDiagramFamily_select hb' i).1, fun i => (isDiagramFamily_select hb i).2,
    fun i => (isDiagramFamily_select hb' i).2⟩

/-- The triples on the pieces are admissible with the glued one. -/
theorem IsLowerTriple.isAdmissible_pieces (h : IsLowerTriple b b') (hadm : h.glued.IsAdmissible)
    (i : Fin 2) : (h.piece i).IsAdmissible ∧ (h.left i).IsAdmissible :=
  ⟨isAdmissible_cappedTriple (h.capped_fst i) (h.capped_snd i) _ _ _ _ _ hadm
      (fun _ => ⟨_, rfl⟩) (fun _ => ⟨_, rfl⟩) fun k =>
        ⟨pieceUpper L H (.inr k), (congrArg range (upper_pieceUpper L H (.inr k))).symm⟩,
    isAdmissible_leftTriple (h.left_fst i) (h.left_snd i) _ _ _ _ _ hadm
      (fun _ => ⟨_, rfl⟩) (fun _ => ⟨_, rfl⟩) fun k =>
        ⟨pieceUpper L H (.inl k), (congrArg range (upper_pieceUpper L H (.inl k))).symm⟩⟩

variable {Q : Set (GluedSurface L H)} {G : Fin (L.genus + H.genus) → ℝ × ℝ → GluedSurface L H}
  {s j : Fin (L.genus + H.genus)} {ψ : ℝ × ℝ → GluedSurface L H} {u₀ w₀ δ : ℝ}

/-- **Both halves are lower triples, admissible with all their pieces.** -/
theorem eventually_lowerTriples (hS : IsSlideSetting L H Q G s j ψ u₀ w₀ δ) :
    EventuallyHalved L H Q G s j ψ u₀ w₀ fun A hx τ =>
      ∃ (h₁ : IsLowerTriple (bandCurve G (τ, 0)) (slidLower A hx))
        (h₂ : IsLowerTriple (gluedBased L H).lower (bandCurve G (τ, 0))),
        (h₁.glued.IsAdmissible ∧ ∀ i, (h₁.piece i).IsAdmissible ∧ (h₁.left i).IsAdmissible) ∧
        (h₂.glued.IsAdmissible ∧ ∀ i, (h₂.piece i).IsAdmissible ∧ (h₂.left i).IsAdmissible) := by
  have hw : range (gluedBased L H).w ∪ Q ⊆ insert (gluedBasepoint L H) Q :=
    union_subset (range_subset_iff.2 fun _ => mem_insert _ _) (subset_insert _ _)
  have hG : IsBandFamily (range (gluedBased L H).w ∪ Q) G :=
    ⟨hS.bands.bands.isBand, hS.bands.bands.eq_of_apply_eq,
      fun k p hp h => hS.bands.bands.notMem k p hp (hw h)⟩
  have hcore : ∀ k, range ((gluedBased L H).lower k) = range fun u => G k (u, 0) :=
    fun k => (hS.bands.core k).symm
  have hψK : Disjoint (pathRect ψ δ 1) (range (gluedBased L H).w ∪ Q) :=
    hS.path_off.mono_right (union_subset_union_left _ Glue.range_w_subset_fixedSide)
  have hzero : ∀ k t, Real.sin t = 0 → G k (t, 0) ∉ circleSet (gluedBased L H).upper :=
    fun k t ht h => (band_zero_cases hG k ht).elim (fun e => (hS.zeros k).1 (e ▸ h))
      fun e => (hS.zeros k).2 (e ▸ h)
  filter_upwards [Ioo_mem_nhdsGT hS.path.pos] with ε ⟨_, hεδ⟩
  filter_upwards [Ioo_mem_nhdsGT hS.path.pos] with η ⟨hη, hηδ⟩ A hx hsum hwit
  filter_upwards [Ioo_mem_nhdsGT (lt_min hη (show (0 : ℝ) < 1 / 2 by norm_num)),
    (eventually_crosses_wave_upper hG hcore).filter_mono nhdsWithin_le_nhds] with τ ⟨hτ, hτm⟩ hMu
  obtain ⟨hτη, hτ1⟩ := lt_min_iff.1 hτm
  have hτa : |τ| < 1 := by rw [abs_of_pos hτ]; linarith
  set D' := gluedBased L (Glue.alphaDiagram A hx)
  have hc : IsDiagramFamily (gluedBased L H) (slidLower A hx) :=
    ⟨(isDiagramFamily_lower D').isSmoothEmbedding, (isDiagramFamily_lower D').disjoint,
      (isDiagramFamily_lower D').w_notMem, (isDiagramFamily_lower D').component⟩
  have hcu : CurveFamily.Crosses (slidLower A hx) (gluedBased L H).upper := D'.transverse
  have hM := isDiagramFamily_wave hG hcore hτa
  have hmem : ∀ {c : Fin (L.genus + H.genus) → Circle → GluedSurface L H},
      (∀ k t, G k (t, τ * Real.sin t) ∈ circleSet c → Real.sin t = 0) →
      ∀ p ∈ circleSet (bandCurve G (τ, 0)), p ∈ circleSet c →
        p ∉ circleSet (gluedBased L H).upper := fun hz p hp hpc h => by
    obtain ⟨k, hk⟩ := mem_iUnion.1 hp
    obtain ⟨t, rfl⟩ := (range_wave_eq hG k).subset hk
    have ht := hz k t hpc
    simp only [ht, mul_zero] at h
    exact hzero k t ht h
  have hlow : ∀ k t, G k (t, τ * Real.sin t) ∈ circleSet (gluedBased L H).lower →
      Real.sin t = 0 := fun k t h => by
    obtain ⟨k', hk'⟩ := mem_iUnion.1 h
    obtain ⟨u, hu⟩ := (hcore k').subset hk'
    have ht : |((t, τ * Real.sin t)).2| < 1 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one t)).trans_lt hτa
    obtain rfl := hG.eq_of_apply_eq k' k (u, 0) _ (by simp) ht hu
    exact (mul_eq_zero.1 ((hG.isBand k').injective (u, 0) _ (by simp) ht hu).1.symm).resolve_left
      hτ.ne'
  have h₁ : IsLowerTriple (bandCurve G (τ, 0)) (slidLower A hx) :=
    isLowerTriple_of_families hM hc
      (crosses_wave_bandSum hG hcore hS.path hc hsum hεδ hηδ hτ hτη) hMu hcu
      (eq_empty_of_forall_notMem fun p hp => hmem
        (fun _ _ h => bandSum_mem_graph hG hS.path hsum hεδ hηδ hτ hτη h) p hp.1.1 hp.1.2 hp.2)
  have h₂ : IsLowerTriple (gluedBased L H).lower (bandCurve G (τ, 0)) :=
    isLowerTriple_of_families (isDiagramFamily_lower _) hM
      (FloerAnalysis.Isotopy.crosses_swap (crosses_wave_lower hG hcore hτa hτ.ne'))
      (gluedBased L H).transverse hMu
      (eq_empty_of_forall_notMem fun p hp => hmem hlow p hp.1.2 hp.1.1 hp.2)
  have hadm₁ : h₁.glued.IsAdmissible :=
    isAdmissible_waveSlidTriple hG hτ hτ1 _ _ hS.path hψK hsum hεδ hηδ hτη hwit _ _ _ _
  have hadm₂ : h₂.glued.IsAdmissible :=
    isAdmissible_coreWaveTriple hG hτ hτ1 _ _ hcore hS.witness _ _ _
  exact ⟨h₁, h₂, ⟨hadm₁, h₁.isAdmissible_pieces hadm₁⟩, hadm₂, h₂.isAdmissible_pieces hadm₂⟩

end FloerTheory.BorderedUniqueness.Lower

end
