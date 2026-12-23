/-
Lemmas only: small pushes of the left circles of a node are middle families of an upper step.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.Witness
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Ends.CodeIdempotents
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Quotient.Shielded
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Proofs.WaveTop
import Canon.Lemmas.FloerAnalysis.HS.TranslateGenerators
import Canon.Lemmas.FloerAnalysis.HS.TranslateWindows
import Canon.Lemmas.FloerAnalysis.ISO.BandModelExists

/-!
# Middle families

Small waves of the left β-circles, beside the circles of any node of the right piece, are
isotopic to the glued upper circles of the node off its witness, so the middle diagram is
admissible.  Each crossing with a wave is the translate of a crossing with the circle, near it,
and does not depend on the node.  With the crossings of the right circles kept this makes the
generators of the middle diagram those of the glued diagram of the node, that is the pushed
pairs.

## Main results

* `FloerTheory.BorderedUniqueness.eventually_middle_node`: the middle families.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function HeegaardFloer FloerAnalysis BorderedFloer BorderedFloer.Gluing
open Manifold3 (circleSet)
open FloerAnalysis.Isotopy (IsBandFamily bandCurve waveGraph wave)
open FarFloer.Based.Isotopy (IsDiagramFamily withCircles isDiagramFamily_lower
  isAdmissible_withCircles)
open FloerTheory.BorderedUniqueness.Cap FloerTheory.BorderedUniqueness.Glue

noncomputable section

namespace FloerTheory.BorderedUniqueness

section Bands

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {n : Type*}
  [Finite n] {K Q : Set S} {G : n → ℝ × ℝ → S}

omit [RiemannSurface S] in
/-- Thinner bands keep off a closed set that misses the middle lines. -/
private theorem exists_scaledBands (hG : IsBandFamily K G) (hQ : IsClosed Q)
    (h0 : ∀ i s, G i (s, 0) ∉ Q) :
    ∃ r : ℝ, 0 < r ∧ IsBandFamily (K ∪ Q) fun i p => G i (p.1, r * p.2) := by
  choose τ hτ hmiss using fun i => HS.exists_pos_forall_notMem (hG.isBand i) hQ (h0 i)
  obtain ⟨r, hr, hr1, hrτ⟩ : ∃ r > (0 : ℝ), r ≤ 1 ∧ ∀ i, r ≤ τ i := by
    have h : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ≤ 1 ∧ ∀ i, r ≤ τ i :=
      Filter.Eventually.and (nhdsWithin_le_nhds (eventually_le_nhds one_pos))
        (eventually_all.2 fun i => nhdsWithin_le_nhds (eventually_le_nhds (hτ i)))
    obtain ⟨r, hh, hr⟩ := (h.and eventually_mem_nhdsWithin).exists
    exact ⟨r, hr, hh⟩
  have hlt : ∀ {p : ℝ × ℝ}, |p.2| < 1 → |r * p.2| < r := fun hp => by
    rw [abs_mul, abs_of_pos hr]
    exact (mul_lt_iff_lt_one_right hr).2 hp
  let e : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, r * p.2)
  have he : ContDiff ℝ ∞ e := contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)
  let E : Diffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (ℝ × ℝ) ∞ :=
    { toEquiv :=
        { toFun := e
          invFun := fun p => (p.1, r⁻¹ * p.2)
          left_inv := fun p => by simp [e, hr.ne']
          right_inv := fun p => by simp [e, hr.ne'] }
      contMDiff_toFun := he.contMDiff
      contMDiff_invFun := (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)).contMDiff }
  refine ⟨r, hr, fun i => ⟨(hG.isBand i).contMDiff.comp he.contMDiff,
    fun s t => (hG.isBand i).periodic s (r * t), fun p hp => ?_, fun p q hp hq h => ?_⟩,
    fun i j p q hp hq h => hG.eq_of_apply_eq i j _ _ ((hlt hp).trans_le hr1)
      ((hlt hq).trans_le hr1) h, fun i p hp hm => ?_⟩
  · exact IsLocalDiffeomorphAt.comp 𝓘(ℝ, ℂ) S (E.isLocalDiffeomorph p)
      ((hG.isBand i).isLocalDiffeomorphAt (e p) ((hlt hp).trans_le hr1))
  · obtain ⟨h2, hk⟩ := (hG.isBand i).injective _ _ ((hlt hp).trans_le hr1)
      ((hlt hq).trans_le hr1) h
    exact ⟨mul_left_cancel₀ hr.ne' h2, hk⟩
  · rcases hm with hm | hm
    · exact hG.notMem i _ ((hlt hp).trans_le hr1) hm
    · exact hmiss i _ _ ((hlt hp).trans_le (hrτ i)) hm

omit [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Finite n] in
/-- A wave in scaled bands is the wave of the scaled slope. -/
private theorem bandCurve_scaled (G : n → ℝ × ℝ → S) {r : ℝ} (hr : r ≠ 0) (v : ℝ) :
    bandCurve (fun i p => G i (p.1, r * p.2)) (v / r, 0) = bandCurve G (v, 0) :=
  funext fun i => congrArg Manifold.circleDescent (funext fun t => by
    simp [waveGraph, wave, ← mul_assoc, mul_div_cancel₀ _ hr])

end Bands

/-- Crossing depends only on the circles as point sets. -/
private theorem crosses_of_range {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [SigmaCompactSpace S] {n : ℕ}
    {a b b' : Fin n → Circle → S}
    (ha : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a i))
    (had : Pairwise fun i j => Disjoint (range (a i)) (range (a j)))
    (hb : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b i))
    (hbd : Pairwise fun i j => Disjoint (range (b i)) (range (b j)))
    (hb' : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b' i))
    (hbd' : Pairwise fun i j => Disjoint (range (b' i)) (range (b' j)))
    (h : CurveFamily.Crosses a b) (hr : ∀ i, range (b' i) = range (b i)) :
    CurveFamily.Crosses a b' := by
  have hexp : ∀ c : Circle → S, range (c ∘ Circle.exp) = range c := fun c =>
    Circle.exp_surjective.range_comp c
  have hα := FloerAnalysis.Isotopy.isCircleSystem_comp_exp (K := (∅ : Set S)) ha had
    fun i => disjoint_empty _
  have hγ := FloerAnalysis.Isotopy.isCircleSystem_comp_exp (K := (∅ : Set S)) hb' hbd'
    fun i => disjoint_empty _
  have ht := (FloerAnalysis.Isotopy.isTransverse_comp_exp ha hb h).of_range_eq
    (FloerAnalysis.Isotopy.isCircleSystem_comp_exp (K := (∅ : Set S)) hb hbd
      fun i => disjoint_empty _) hγ
    fun i => ⟨i, (hexp _).trans ((hr i).trans (hexp _).symm)⟩
  intro i j s t e
  have := ht.velocity_circleDescent hα hγ i j s t
    (by simpa [Manifold.circleDescent_comp_exp] using e)
  simpa [Manifold.circleDescent_comp_exp] using this

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W}

local instance : Nonempty (GluedSurface L H) := ⟨gluedBasepoint L H⟩

/-- Equal idempotents mean complementary arcs. -/
private theorem occupied_eq_compl {x : L.Generator} {y : H.Generator}
    (h : leftIdem L x = rightIdem H y) : L.occupied x = (H.occupied y)ᶜ := by
  have key : (0 : Fin 2) ∈ L.occupied x ↔ (1 : Fin 2) ∈ H.occupied y := by
    rw [leftIdem, rightIdem] at h
    by_cases h0 : (0 : Fin 2) ∈ L.occupied x <;> by_cases h1 : (1 : Fin 2) ∈ H.occupied y <;>
      simp [h0, h1] at h ⊢
  ext i
  rw [Finset.mem_compl]
  fin_cases i
  · exact key.trans (mem_occupied_iff_notMem y (by decide))
  · exact (mem_occupied_iff_notMem x (by decide)).trans (not_congr key)

/-- The wave in the left bands keeps to the interior of the left core. -/
private theorem range_wave_subset {B : Fin L.genus → ℝ × ℝ → GluedSurface L H}
    (hB : IsLeftBands L H B) {v : ℝ} (hv : |v| < 1) (l : Fin L.genus) :
    range (bandCurve B (v, 0) l) ⊆ interior (leftCore L H) := by
  rw [hB.bands.range_bandCurve]
  rintro _ ⟨t, rfl⟩
  exact not_not.1 (hB.bands.notMem l _ ((FloerAnalysis.Isotopy.abs_wave_le (v, 0) t).trans_lt
    (by simpa using hv)))

/-- The circles of a system are outside the interior of the left core. -/
private theorem notMem_interior_leftCore {c : Fin H.genus → Circle → GluedSurface L H}
    (h : IsRightSystem L H c) {j : Fin H.genus} {p : GluedSurface L H} (hp : p ∈ range (c j)) :
    p ∉ interior (leftCore L H) := fun hm => disjoint_left.1 h.notMem
  (leftCore_subset_fixedSide (interior_subset hm)) (mem_iUnion.2 ⟨j, hp⟩)

/-- A pushed family consists of disjoint embedded circles. -/
private theorem pushedWith_embedded {B : Fin L.genus → ℝ × ℝ → GluedSurface L H}
    (hB : IsLeftBands L H B) {c : Fin H.genus → Circle → GluedSurface L H}
    (h : IsRightSystem L H c) {v : ℝ} (hv : |v| < 1) :
    (∀ k, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (pushedWith L H B v c k)) ∧
      Pairwise fun i k =>
        Disjoint (range (pushedWith L H B v c i)) (range (pushedWith L H B v c k)) := by
  have hs := hB.bands.isCircleSystem_waveGraph (v := (v, 0)) (by simpa using hv)
  have hlr : ∀ l j, Disjoint (range (bandCurve B (v, 0) l)) (range (c j)) := fun l j =>
    disjoint_left.2 fun p hp hj => notMem_interior_leftCore h hj (range_wave_subset hB hv l hp)
  refine ⟨fun k => ?_, fun i k hik => ?_⟩
  · show Manifold.IsSmoothEmbedding _ _ _ (Sum.elim _ c (upperIndex L H k))
    rcases upperIndex L H k with l | j
    exacts [hs.isSmoothEmbedding_circleDescent l, h.isSmoothEmbedding j]
  · have hne := (upperIndex L H).injective.ne hik
    show Disjoint (range (Sum.elim _ c (upperIndex L H i)))
      (range (Sum.elim _ c (upperIndex L H k)))
    revert hne
    rcases upperIndex L H i with l | j <;> rcases upperIndex L H k with l' | j' <;> intro hne
    · simp only [Sum.elim_inl, bandCurve, Manifold.range_circleDescent (hs.periodic _)]
      exact hs.disjoint fun e => hne (e ▸ rfl)
    · exact hlr l j'
    · exact (hlr l' j).symm
    · exact h.disjoint fun e => hne (e ▸ rfl)

variable {B : Fin L.genus → ℝ × ℝ → GluedSurface L H} {Qw : Set (GluedSurface L H)}
  {c : Fin H.genus → Circle → GluedSurface L H}

/-- The left circles of one node can be pushed along the bands off the witness, beside the right
circles of any. -/
private theorem exists_isotopy (hB : IsLeftBands L H B) (hQ : Qw.Finite)
    (h₀ : IsRightNode L H Qw c) : ∃ τ > 0, ∀ {c'} (_ : IsRightNode L H Qw c') (v : ℝ), |v| < τ →
      IsSmoothCircleIsotopy (range (gluedBased L H).w ∪ Qw) (upperWith L H c')
        (pushedWith L H B v c') := by
  have hoff : ∀ l s, B l (s, 0) ∉ Qw := fun l s hs => by
    refine disjoint_left.1 h₀.witness.1 (Or.inr hs)
      (Or.inr (mem_iUnion.2 ⟨(upperIndex L H).symm (Sum.inl l), ?_⟩))
    show B l (s, 0) ∈ range (Sum.elim _ c (upperIndex L H _))
    rw [Equiv.apply_symm_apply, Sum.elim_inl, ← hB.core l, hB.bands.range_bandCurve_zero]
    exact mem_range_self s
  obtain ⟨r, hr, hB'⟩ := exists_scaledBands hB.bands hQ.isClosed hoff
  refine ⟨r, hr, fun {c'} h v hv => ?_⟩
  have hvr : |v / r| < 1 := by rwa [abs_div, abs_of_pos hr, div_lt_one hr]
  obtain ⟨F, hF, hF0, hF1, hFt⟩ :=
    hB'.isSmoothCircleIsotopy_bandCurve (v := ((0 : ℝ) / r, 0)) (v' := (v / r, 0)) (by simp)
      (by simpa using hvr)
  rw [bandCurve_scaled _ hr.ne'] at hF0 hF1
  have hI : ∀ {l t}, t ∈ Icc (0 : ℝ) 1 → ∀ u, F l (t, u) ∈ interior (leftCore L H) :=
    fun {l t} ht u => not_not.1 fun hn =>
      disjoint_left.1 ((hFt t ht).1 l).2 (mem_range_self u) (Or.inl hn)
  set FF : Fin (gluedBased L H).d → ℝ × Circle → GluedSurface L H := fun k =>
    Sum.elim F (fun j p => c' j p.2) (upperIndex L H k)
  have hrng : ∀ (a : Fin L.genus → Circle → GluedSurface L H) (t : ℝ),
      (range fun l => range fun u => F l (t, u)) = range (range ∘ a) →
      (range fun k => range fun u => FF k (t, u)) =
        range (range ∘ (Sum.elim a c' ∘ upperIndex L H)) := fun a t ha => by
    have h1 : (fun k => range fun u => FF k (t, u)) =
        Sum.elim (fun l => range fun u => F l (t, u)) (range ∘ c') ∘ upperIndex L H :=
      funext fun k => by
        show range (fun u => Sum.elim F (fun j p => c' j p.2) (upperIndex L H k) (t, u)) =
          Sum.elim (fun l => range fun u => F l (t, u)) (range ∘ c') (upperIndex L H k)
        rcases upperIndex L H k with l | j <;> rfl
    refine ((congrArg range h1).trans ((upperIndex L H).surjective.range_comp _)).trans ?_
    rw [Sum.elim_range, ha, ← Sum.elim_range, ← Sum.comp_elim]
    exact ((upperIndex L H).surjective.range_comp _).symm
  refine ⟨FF, fun k => ?_, ?_, hrng _ 1 hF1, fun t ht => ⟨fun k => ?_, fun i k hik => ?_⟩⟩
  · simp only [FF]
    rcases upperIndex L H k with l | j
    exacts [hF l, (h.system.isSmoothEmbedding j).contMDiff.comp
      (contMDiff_snd (I := 𝓘(ℝ, ℝ)) (J := 𝓡 1) (n := ∞))]
  · refine (hrng _ 0 hF0).trans (congrArg range (funext fun k => ?_))
    show range (Sum.elim (bandCurve B (0, 0)) c' (upperIndex L H k)) = _
    exact range_pushedWith_zero hB k
  · simp only [FF]
    rcases hk : upperIndex L H k with l | j
    · refine ⟨((hFt t ht).1 l).1,
        ((hFt t ht).1 l).2.mono_right (union_subset ?_ subset_union_right)⟩
      exact fun p hp => Or.inl (by
        obtain ⟨m, rfl⟩ := hp
        exact gluedBasepoint_notMem_leftCore)
    · refine ⟨h.system.isSmoothEmbedding j, ?_⟩
      refine (disjoint_union_right.1 h.witness.1).2.symm.mono_left ?_
      exact fun p hp => mem_iUnion.2 ⟨k, by
        show p ∈ range (Sum.elim _ c' (upperIndex L H k))
        rw [hk]
        exact hp⟩
  · have hne := (upperIndex L H).injective.ne hik
    simp only [FF]
    revert hne
    rcases upperIndex L H i with l | j <;> rcases upperIndex L H k with l' | j' <;> intro hne
    · exact (hFt t ht).2 fun e => hne (e ▸ rfl)
    · exact disjoint_left.2 fun p hp hj =>
        notMem_interior_leftCore h.system hj (by obtain ⟨u, rfl⟩ := hp; exact hI ht u)
    · exact disjoint_right.2 fun p hp hj =>
        notMem_interior_leftCore h.system hj (by obtain ⟨u, rfl⟩ := hp; exact hI ht u)
    · exact h.system.disjoint fun e => hne (e ▸ rfl)

/-- A pushed family on the isotopy is a family of circles with the witness. -/
private theorem pushedFamily (hB : IsLeftBands L H B) (hQ : Qw.Finite)
    (h : IsRightNode L H Qw c) {v : ℝ} (hv : |v| < 1)
    (hiso : IsSmoothCircleIsotopy (range (gluedBased L H).w ∪ Qw) (upperWith L H c)
      (pushedWith L H B v c))
    (hleft : ∀ i l s t, (gluedBased L H).lower i s = bandCurve B (v, 0) l t →
      (starRingEnd ℂ (velocity ((gluedBased L H).lower i) s) *
        velocity (bandCurve B (v, 0) l) t).im ≠ 0) :
    IsDiagramFamily (gluedBased L H) (pushedWith L H B v c) ∧
      CurveFamily.Crosses (gluedBased L H).lower (pushedWith L H B v c) ∧
        FloerAnalysis.Isotopy.IsCircleWitness (range (gluedBased L H).w) Qw
          (gluedBased L H).lower (pushedWith L H B v c) := by
  have hup := upper_gluedBased h.system h.crosses
  have hc₀ : IsDiagramFamily (gluedBased L H) (upperWith L H c) := by
    refine hup ▸ ⟨(gluedBased L h.diagram).upper_isSmoothEmbedding,
      (gluedBased L h.diagram).upper_disjoint,
      fun k hk => (gluedBased L h.diagram).w_notMem k (Or.inr hk),
      (gluedBased L h.diagram).upper_component⟩
  have hA : IsClosed (range (gluedBased L H).w ∪ Qw) :=
    ((finite_range (gluedBased L H).w).union hQ).isClosed
  obtain ⟨hemb, hdis⟩ := pushedWith_embedded hB h.system hv
  refine ⟨hc₀.move hA subset_union_left hiso hemb hdis, fun i k s t e => ?_,
    h.witness.move hA subset_rfl hiso⟩
  change (gluedBased L H).lower i s = Sum.elim _ c (upperIndex L H k) t at e
  show (_ * velocity (Sum.elim _ c (upperIndex L H k)) t).im ≠ 0
  rcases hk : upperIndex L H k with l | j <;> rw [hk] at e
  exacts [hleft i l s t e, h.crosses (lowerIndex L H i) j s t e]

/-- **Pushed left crossings.**  Small waves of the left circles cross the glued lower circles,
at translates of the crossings of the circles. -/
private theorem eventually_leftTranslate (hB : IsLeftBands L H B) (hQ : Qw.Finite)
    (h₀ : IsRightNode L H Qw c) {U : L.Surface → Set (GluedSurface L H)}
    (hU : ∀ p ∈ L.alphaSet ∩ L.betaSet, IsOpen (U p) ∧ left L H p ∈ U p ∧
      U p ⊆ interior (leftCore L H)) :
    ∀ᶠ v in 𝓝 (0 : ℝ),
      (∀ i l s t, (gluedBased L H).lower i s = bandCurve B (v, 0) l t →
        (starRingEnd ℂ (velocity ((gluedBased L H).lower i) s) *
          velocity (bandCurve B (v, 0) l) t).im ≠ 0) ∧
      ∃ T, BijOn T (circleSet (gluedBased L H).lower ∩ circleSet fun l => left L H ∘ L.beta l)
          (circleSet (gluedBased L H).lower ∩ circleSet (bandCurve B (v, 0))) ∧
        ∀ p ∈ circleSet (gluedBased L H).lower ∩ circleSet fun l => left L H ∘ L.beta l,
          (∀ q ∈ crossings L, left L H q = p → T p ∈ U q) ∧
          (∀ i, p ∈ range ((gluedBased L H).lower i) → T p ∈ range ((gluedBased L H).lower i)) ∧
          ∀ l, p ∈ range (left L H ∘ L.beta l) → T p ∈ range (bandCurve B (v, 0) l) := by
  classical
  have : CompactSpace (GluedSurface L H) := (gluedBased L H).isOfType.compactSpace
  have : Nonempty (Fin (gluedBased L H).d) := ⟨⟨0, (gluedBased L H).d_pos⟩⟩
  obtain ⟨τ₁, hτ₁, hiso⟩ := exists_isotopy hB hQ h₀
  -- at the slope zero
  have hup := upper_gluedBased h₀.system h₀.crosses
  obtain ⟨hemb₀, hdis₀⟩ := pushedWith_embedded hB h₀.system (v := 0) (by simp)
  have hx₀ : CurveFamily.Crosses (gluedBased L H).lower (pushedWith L H B 0 c) := by
    refine crosses_of_range (b := upperWith L H c) (gluedBased L H).lower_isSmoothEmbedding
      (gluedBased L H).lower_disjoint ?_ ?_ hemb₀ hdis₀ ?_ (range_pushedWith_zero hB)
    · exact fun i => hup ▸ (gluedBased L h₀.diagram).upper_isSmoothEmbedding i
    · exact hup ▸ (gluedBased L h₀.diagram).upper_disjoint
    · exact hup ▸ (gluedBased L h₀.diagram).transverse
  have hl₀ : ∀ i l s t, (gluedBased L H).lower i s = bandCurve B (0, 0) l t →
      (starRingEnd ℂ (velocity ((gluedBased L H).lower i) s) *
        velocity (bandCurve B (0, 0) l) t).im ≠ 0 := fun i l s t e => by
    have hk : pushedWith L H B 0 c ((upperIndex L H).symm (Sum.inl l)) = bandCurve B (0, 0) l := by
      show Sum.elim _ c (upperIndex L H ((upperIndex L H).symm (Sum.inl l))) = _
      rw [Equiv.apply_symm_apply]
      rfl
    exact hk ▸ hx₀ i ((upperIndex L H).symm (Sum.inl l)) s t (by rw [hk]; exact e)
  obtain ⟨hd₀, -, -⟩ := pushedFamily hB hQ h₀ (by simp) (hiso h₀ 0 (by simpa using hτ₁)) hl₀
  -- transversality
  have hα := FloerAnalysis.Isotopy.isCircleSystem_comp_exp (K := (∅ : Set (GluedSurface L H)))
    (gluedBased L H).lower_isSmoothEmbedding (gluedBased L H).lower_disjoint
      fun i => disjoint_empty _
  have htr := FloerAnalysis.Isotopy.isTransverse_comp_exp
    (gluedBased L H).lower_isSmoothEmbedding
    (hB.bands.isCircleSystem_waveGraph (v := (0, 0)) (by simp)).isSmoothEmbedding_circleDescent hl₀
  have hexpB : ∀ v : ℝ, ∀ l u, bandCurve B (v, 0) l (Circle.exp u) = B l (u, v * Real.sin u) :=
    fun v l u => by
      refine (Manifold.circleDescent_exp (γ := waveGraph B (v, 0) l)
        (fun s => by simp [waveGraph, wave, Real.sin_add_two_pi, (hB.bands.isBand l).periodic])
        u).trans ?_
      simp [waveGraph, wave]
  have hz : ∀ l, (fun u => B l (u, 0)) =
      Manifold.circleDescent (waveGraph B ((0 : ℝ), (0 : ℝ)) l) ∘ Circle.exp := fun l =>
    funext fun u => ((hexpB 0 l u).trans (by rw [zero_mul])).symm
  have hev := eventually_all.2 fun i => eventually_all.2 fun l =>
    (hB.bands.isBand l).eventually_transverse_wave (hα.contMDiff i) (hα.periodic i) fun σ θ e => by
      rw [show (fun t => B l (t, 0)) = _ from hz l]
      exact htr i l σ θ (e.trans (congrFun (hz l) θ))
  -- the translate, from bands of all circles at the slope zero
  have hR := FloerAnalysis.Isotopy.isCircleSystem_comp_exp (K := fixedSide L H)
    h₀.system.isSmoothEmbedding h₀.system.disjoint
      fun j => (h₀.system.notMem.mono_right (subset_iUnion (fun j => range (c j)) j)).symm
  obtain ⟨R, hR1, hR0, hRK, hRd⟩ := FloerAnalysis.Isotopy.exists_isBand hR.contMDiff hR.periodic
    hR.velocity_ne_zero hR.injective hR.disjoint (isClosed_fixedSide L H)
    fun j => disjoint_left.2 fun p ⟨s, hs⟩ hp => hR.notMem j s (hs ▸ hp)
  set GG : Fin (gluedBased L H).d → ℝ × ℝ → (gluedBased L H).Surface :=
    fun k => Sum.elim B R (upperIndex L H k)
  have hGG : IsBandFamily (range (gluedBased L H).w) GG :=
    isBandFamily_pushed hB.bands ⟨hR1, hRd, hRK⟩
  have hexp : ∀ k u, pushedWith L H B 0 c k (Circle.exp u) = GG k (u, 0) := fun k u => by
    show Sum.elim _ c (upperIndex L H k) (Circle.exp u) = Sum.elim B R (upperIndex L H k) (u, 0)
    rcases upperIndex L H k with l | j
    exacts [(hexpB 0 l u).trans (by rw [zero_mul]; rfl), (hR0 j u).symm]
  have hcrossL : ∀ q ∈ crossings L, q ∈ L.alphaSet ∩ L.betaSet := fun q hq =>
    inter_subset_inter_left _ sdiff_subset hq
  set U' : GluedSurface L H → Set (GluedSurface L H) := fun p =>
    {z | ∀ q ∈ crossings L, left L H q = p → z ∈ U q}
  have hU' : ∀ p ∈ circleSet (gluedBased L H).lower ∩ circleSet (pushedWith L H B 0 c),
      U' p ∈ 𝓝 p := by
    intro p hp
    by_cases hq : ∃ q ∈ crossings L, left L H q = p
    · obtain ⟨q, hq, rfl⟩ := hq
      refine mem_of_superset ((hU q (hcrossL q hq)).1.mem_nhds (hU q (hcrossL q hq)).2.1)
          fun z hz q' hq' he => ?_
      rwa [(left L H).injOn (mem_piece L H (notMem_disc L (crossings_notMem L hq')
        (Metric.ball_subset_ball (by norm_num)))) (mem_piece L H (notMem_disc L
          (crossings_notMem L hq) (Metric.ball_subset_ball (by norm_num)))) he]
    · exact mem_of_superset univ_mem fun z _ q hq' he => absurd ⟨q, hq', he⟩ hq
  obtain ⟨Qf, K, circ, lo, hi, ch, q, -, hfar⟩ :=
      HS.exists_farData (gluedBased L H).isCurveFamily_lower
    (withCircles (isDiagramFamily_lower (gluedBased L H)) hd₀ hx₀).isCurveFamily_upper hx₀
    (E := (∅ : Set (GluedSurface L H))) finite_empty (empty_subset _)
  obtain ⟨τ₂, hτ₂, htrans⟩ := HS.exists_translate (gluedBased L H).isCurveFamily_lower
    (withCircles (isDiagramFamily_lower (gluedBased L H)) hd₀ hx₀).isCurveFamily_upper hx₀
        hGG.isBand hexp hGG.eq_of_apply_eq hfar hU'
  filter_upwards [((continuous_id.prodMk continuous_const).tendsto' (0 : ℝ) (0 : ℝ × ℝ) rfl
      ).eventually hev, (continuous_abs.tendsto' (0 : ℝ) 0 abs_zero).eventually_lt_const
        (show (0 : ℝ) < min 1 (min τ₁ τ₂) by positivity)] with v hv hlt
  simp only [lt_min_iff] at hlt
  obtain ⟨hv1, hvτ₁, hvτ₂⟩ := hlt
  have hxl : ∀ i l s t, (gluedBased L H).lower i s = bandCurve B (v, 0) l t →
      (starRingEnd ℂ (velocity ((gluedBased L H).lower i) s) *
        velocity (bandCurve B (v, 0) l) t).im ≠ 0 := fun i l s t e => by
    have := FloerAnalysis.Isotopy.IsTransverse.velocity_circleDescent (S := GluedSurface L H)
      (α := fun i => (gluedBased L H).lower i ∘ Circle.exp)
      (γ := waveGraph B (v, 0)) (fun i l => hv i l) hα
      (hB.bands.isCircleSystem_waveGraph (by simpa using hv1)) i l s t
    have h1 : Manifold.circleDescent ((gluedBased L H).lower i ∘ Circle.exp) =
        (gluedBased L H).lower i := Manifold.circleDescent_comp_exp _
    refine Eq.trans_ne ?_ (this ((congrFun h1 s).trans e))
    exact congrArg (fun a : Circle → GluedSurface L H => (starRingEnd ℂ (velocity a s) *
      velocity (bandCurve B (v, 0) l) t).im) h1.symm
  refine ⟨hxl, ?_⟩
  obtain ⟨hdv, hxv, -⟩ := pushedFamily hB hQ h₀ hv1 (hiso h₀ v hvτ₁) hxl
  set hp : Fin (gluedBased L H).d → ℝ → ℝ := fun k s =>
    Sum.elim (fun _ => v * Real.sin s) (fun _ => 0) (upperIndex L H k)
  have hp' : ∀ k, hp k = (fun s => v * Real.sin s) ∨ hp k = fun _ => 0 := fun k => by
    simp only [hp]
    rcases upperIndex L H k with l | j
    exacts [Or.inl rfl, Or.inr rfl]
  obtain ⟨-, T, hT, hTU, hTidx⟩ := htrans hp
    (fun k => by
      rcases hp' k with e | e <;> rw [e]
      exacts [Real.differentiable_sin.const_mul _, differentiable_const _])
    (fun k => by rcases hp' k with e | e <;> rw [e] <;> intro s <;> simp [Real.sin_add_two_pi])
    (fun k s => by
      rcases hp' k with e | e <;> rw [e]
      · rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one s)).trans_lt hvτ₂
      · simpa using hτ₂)
    (fun k s => by
      rcases hp' k with e | e <;> rw [e]
      · rw [deriv_const_mul _ (Real.differentiable_sin s), Real.deriv_sin, abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one s)).trans_lt hvτ₂
      · simpa using hτ₂)
    (pushedWith L H B v c)
    (withCircles (isDiagramFamily_lower (gluedBased L H)) hdv hxv).isCurveFamily_upper
    fun k s => by
      show Sum.elim _ c (upperIndex L H k) (Circle.exp s) =
        Sum.elim B R (upperIndex L H k)
          (s, Sum.elim (fun _ => v * Real.sin s) (fun _ => 0) (upperIndex L H k))
      rcases upperIndex L H k with l | j
      exacts [hexpB v l s, (hR0 j s).symm]
  have hkl : ∀ {k l} (w : ℝ), upperIndex L H k = Sum.inl l →
      pushedWith L H B w c k = bandCurve B (w, 0) l := fun {k l} w hk => by
    show Sum.elim _ c (upperIndex L H k) = _
    rw [hk]
    rfl
  have hr₀ : ∀ {k l}, upperIndex L H k = Sum.inl l →
      range (pushedWith L H B 0 c k) = range (left L H ∘ L.beta l) := fun {k l} hk =>
    (congrArg range (hkl 0 hk)).trans (hB.core l)
  have hsub : ∀ p ∈ circleSet (gluedBased L H).lower ∩ circleSet (fun l => left L H ∘ L.beta l),
      p ∈ circleSet (gluedBased L H).lower ∩ circleSet (pushedWith L H B 0 c) := fun p hp => by
    obtain ⟨l, hl⟩ := mem_iUnion.1 hp.2
    refine ⟨hp.1, mem_iUnion.2 ⟨(upperIndex L H).symm (Sum.inl l), ?_⟩⟩
    exact (hr₀ ((upperIndex L H).apply_symm_apply _)).ge hl
  have hTl : ∀ p ∈ circleSet (gluedBased L H).lower ∩ circleSet (fun l => left L H ∘ L.beta l),
      ∀ l, p ∈ range (left L H ∘ L.beta l) → T p ∈ range (bandCurve B (v, 0) l) := fun p hp l hl =>
    hkl v ((upperIndex L H).apply_symm_apply _) ▸ (hTidx p (hsub p hp) _).2.1
      ((hr₀ ((upperIndex L H).apply_symm_apply _)).ge hl)
  refine ⟨T, ⟨fun p hp => ?_, hT.injOn.mono hsub, fun z hz => ?_⟩, fun p hp =>
    ⟨hTU p (hsub p hp), fun i => (hTidx p (hsub p hp) i).1, hTl p hp⟩⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hp.1
    obtain ⟨l, hl⟩ := mem_iUnion.1 hp.2
    exact ⟨mem_iUnion.2 ⟨i, (hTidx p (hsub p hp) i).1 hi⟩, mem_iUnion.2 ⟨l, hTl p hp l hl⟩⟩
  · obtain ⟨l, hl⟩ := mem_iUnion.1 hz.2
    set k := (upperIndex L H).symm (Sum.inl l)
    have hk : upperIndex L H k = Sum.inl l := Equiv.apply_symm_apply _ _
    have hzk : z ∈ range (pushedWith L H B v c k) := hkl v hk ▸ hl
    obtain ⟨p, hp, rfl⟩ := hT.surjOn ⟨hz.1, mem_iUnion.2 ⟨k, hzk⟩⟩
    obtain ⟨k', hk'⟩ := mem_iUnion.1 hp.2
    obtain rfl : k' = k := by
      by_contra hne
      exact disjoint_left.1 (hdv.disjoint hne) ((hTidx p hp k').2.1 hk') hzk
    exact ⟨p, ⟨hp.1, mem_iUnion.2 ⟨l, (hr₀ hk).le hk'⟩⟩, rfl⟩

/-- [MIDDLE] **The pushed families over nodes are middle families**: small waves of the left
circles, beside the circles of any node, keep the witness, and their generators are exactly the
pushed pairs. -/
theorem eventually_middle_node (hB : IsLeftBands L H B) (hQ : Qw.Finite)
    {U : L.Surface → Set (GluedSurface L H)}
    (hU : ∀ p ∈ L.alphaSet ∩ L.betaSet, IsOpen (U p) ∧ left L H p ∈ U p ∧
      U p ⊆ interior (leftCore L H))
    (hUd : (L.alphaSet ∩ L.betaSet).Pairwise (Disjoint on U)) :
    ∀ᶠ v in 𝓝 (0 : ℝ), ∀ {c : Fin H.genus → Circle → GluedSurface L H}
        (h : IsRightNode L H Qw c),
      ∃ (hd : IsDiagramFamily (gluedBased L H) (pushedWith L H B v c))
        (hx : CurveFamily.Crosses (gluedBased L H).lower (pushedWith L H B v c)),
      FloerAnalysis.Isotopy.IsCircleWitness (range (gluedBased L H).w) Qw
          (gluedBased L H).lower (pushedWith L H B v c) ∧
      (withCircles (isDiagramFamily_lower (gluedBased L H)) hd hx).IsAdmissible ∧
      (∀ z : (withCircles (isDiagramFamily_lower (gluedBased L H)) hd hx).Generator,
        ∃ (x : L.Generator) (y : h.diagram.Generator),
          leftIdem L x = rightIdem h.diagram y ∧ IsPushedPair L H U z.1 x.1 y.1) ∧
      ∀ (x : L.Generator) (y : h.diagram.Generator), leftIdem L x = rightIdem h.diagram y →
        ∃! z : (withCircles (isDiagramFamily_lower (gluedBased L H)) hd hx).Generator,
          IsPushedPair L H U z.1 x.1 y.1 := by
  classical
  by_cases hex : ∃ c₀, IsRightNode L H Qw c₀
  swap
  · exact Eventually.of_forall fun v c h => absurd ⟨c, h⟩ hex
  obtain ⟨c₀, h₀⟩ := hex
  obtain ⟨τ, hτ, hiso⟩ := exists_isotopy hB hQ h₀
  filter_upwards [eventually_leftTranslate hB hQ h₀ hU,
    (continuous_abs.tendsto' (0 : ℝ) 0 abs_zero).eventually_lt_const (lt_min one_pos hτ)]
    with v ⟨hxl, T, hT, hTp⟩ hlt
  obtain ⟨hv, hvτ⟩ := lt_min_iff.1 hlt
  intro c h
  obtain ⟨hd, hx, hwit⟩ := pushedFamily hB hQ h hv (hiso h v hvτ) hxl
  refine ⟨hd, hx, hwit,
    isAdmissible_withCircles (isDiagramFamily_lower (gluedBased L H)) hd hx hwit, ?_⟩
  -- the translate on the left, nothing on the right
  set IL := interior (leftCore L H)
  have hab : crossings L ⊆ L.alphaSet ∩ L.betaSet := inter_subset_inter_left _ sdiff_subset
  have hcrossIL : ∀ q ∈ crossings L, left L H q ∈ IL := fun q hq =>
    left_mem_interior_leftCore L H (notMem_disc L (crossings_notMem L hq)
      (Metric.closedBall_subset_ball (by norm_num)))
  set b₁ := upperWith L H c with hb₁
  set b₂ := pushedWith L H B v c with hb₂
  set T' : (gluedBased L H).Surface → (gluedBased L H).Surface :=
    fun p => if p ∈ IL then T p else p
  have hT₁ : ∀ {p}, p ∈ IL → T' p = T p := fun h => if_pos h
  have hT₀ : ∀ {p}, p ∉ IL → T' p = p := fun h => if_neg h
  have hinl : ∀ {k l}, upperIndex L H k = Sum.inl l →
      b₁ k = left L H ∘ L.beta l ∧ b₂ k = bandCurve B (v, 0) l := fun {k l} hk => by
    constructor <;> show Sum.elim _ _ (upperIndex L H k) = _ <;> rw [hk] <;> rfl
  have hinr : ∀ {k j}, upperIndex L H k = Sum.inr j → b₁ k = c j ∧ b₂ k = c j := fun {k j} hk => by
    constructor <;> show Sum.elim _ _ (upperIndex L H k) = _ <;> rw [hk] <;> rfl
  have hbetaIL : ∀ {l p}, p ∈ range (left L H ∘ L.beta l) → p ∈ IL := by
    rintro l _ ⟨s, rfl⟩
    exact left_mem_interior_leftCore L H (notMem_disc L (beta_notMem L l s)
      (Metric.closedBall_subset_ball (by norm_num)))
  have hcIL : ∀ j p, p ∈ range (c j) → p ∉ IL := fun j p => notMem_interior_leftCore h.system
  have hside : ∀ {p} k, p ∈ range (b₁ k) → p ∈ IL →
      ∃ l, upperIndex L H k = Sum.inl l ∧ p ∈ range (left L H ∘ L.beta l) := by
    intro p k hp hIL
    rcases hk : upperIndex L H k with l | j
    · exact ⟨l, rfl, (hinl hk).1 ▸ hp⟩
    · exact absurd hIL (hcIL j p ((hinr hk).1 ▸ hp))
  have hmem : ∀ p ∈ circleSet (gluedBased L H).lower ∩ circleSet b₁, p ∈ IL →
      p ∈ circleSet (gluedBased L H).lower ∩ circleSet (fun l => left L H ∘ L.beta l) :=
      fun p hp hIL => by
    obtain ⟨k, hk⟩ := mem_iUnion.1 hp.2
    obtain ⟨l, -, hl⟩ := hside k hk hIL
    exact ⟨hp.1, mem_iUnion.2 ⟨l, hl⟩⟩
  have hidx : ∀ p ∈ circleSet (gluedBased L H).lower ∩ circleSet b₁, ∀ k,
      (p ∈ range ((gluedBased L H).lower k) → T' p ∈ range ((gluedBased L H).lower k)) ∧
        (p ∈ range (b₁ k) → T' p ∈ range (b₂ k)) := fun p hp k => by
    by_cases hIL : p ∈ IL
    · rw [hT₁ hIL]
      obtain ⟨-, h1, h2⟩ := hTp p (hmem p hp hIL)
      refine ⟨h1 k, fun hk => ?_⟩
      obtain ⟨l, hkl, hl⟩ := hside k hk hIL
      exact (hinl hkl).2 ▸ h2 l hl
    · rw [hT₀ hIL]
      refine ⟨id, fun hk => ?_⟩
      rcases hl : upperIndex L H k with l | j
      · exact absurd (hbetaIL ((hinl hl).1 ▸ hk)) hIL
      · rw [(hinr hl).2]
        exact (hinr hl).1 ▸ hk
  have hTIL : ∀ p ∈ circleSet (gluedBased L H).lower ∩ circleSet b₁, p ∈ IL → T p ∈ IL :=
      fun p hp hIL => by
    obtain ⟨l, hl⟩ := mem_iUnion.1 (hmem p hp hIL).2
    exact range_wave_subset hB hv l ((hTp p (hmem p hp hIL)).2.2 l hl)
  have hbij : BijOn T' (circleSet (gluedBased L H).lower ∩ circleSet b₁)
      (circleSet (gluedBased L H).lower ∩ circleSet b₂) := by
    refine ⟨fun p hp => ?_, fun p hp p' hp' he => ?_, fun z ⟨hz1, hz2⟩ => ?_⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hp.1
      obtain ⟨k, hk⟩ := mem_iUnion.1 hp.2
      exact ⟨mem_iUnion.2 ⟨i, (hidx p hp i).1 hi⟩, mem_iUnion.2 ⟨k, (hidx p hp k).2 hk⟩⟩
    · by_cases h1 : p ∈ IL <;> by_cases h2 : p' ∈ IL
      · exact hT.injOn (hmem p hp h1) (hmem p' hp' h2) ((hT₁ h1).symm.trans (he.trans (hT₁ h2)))
      · rw [hT₁ h1, hT₀ h2] at he
        exact absurd (he ▸ hTIL p hp h1) h2
      · rw [hT₀ h1, hT₁ h2] at he
        exact absurd (he.symm ▸ hTIL p' hp' h2) h1
      · exact (hT₀ h1).symm.trans (he.trans (hT₀ h2))
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hz2
      rcases hl : upperIndex L H k with l | j
      · obtain ⟨p, hp, rfl⟩ := hT.surjOn ⟨hz1, mem_iUnion.2 ⟨l, (hinl hl).2 ▸ hk⟩⟩
        obtain ⟨l', hl'⟩ := mem_iUnion.1 hp.2
        refine ⟨p, ⟨hp.1, mem_iUnion.2 ⟨(upperIndex L H).symm (Sum.inl l'), ?_⟩⟩,
          hT₁ (hbetaIL hl')⟩
        rw [(hinl (Equiv.apply_symm_apply _ _)).1]
        exact hl'
      · have hzc : z ∈ range (c j) := (hinr hl).2 ▸ hk
        refine ⟨z, ⟨hz1, mem_iUnion.2 ⟨k, ?_⟩⟩, hT₀ (hcIL j z hzc)⟩
        rw [(hinr hl).1]
        exact hzc
  obtain ⟨e, he⟩ := HS.exists_generatorEquiv (A := range ∘ (gluedBased L H).lower) (B := range ∘ b₁)
    (C := range ∘ b₂) (gluedBased L H).lower_disjoint hd.disjoint hbij hidx
  -- the generators of the glued diagram of the node
  have hupη := upper_gluedBased h.system h.crosses
  obtain ⟨eg, heg⟩ := exists_generator_equiv L h.diagram
    (by simp only [AnalyticBorderedDiagram.genus]; omega)
  let u : (gluedBased L h.diagram).Generator ≃
      ↥(torus (range ∘ (gluedBased L H).lower) ∩ torus (range ∘ b₁)) :=
    Equiv.setCongr (by rw [hupη]; rfl)
  let ez := u.trans e
  have hpairs : ∀ g, IsPushedPair L H U (ez g).1 (eg g).1.1.1 (eg g).1.2.1 := by
    intro g t ht
    obtain ⟨⟨p, hp, hpg⟩, -⟩ := (u g).2
    have hval := he (u g) p hp hpg
    obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff (T' ∘ p) t).1 (hval.symm.trans ht.symm)
    have hrange : range p = left L H '' (eg g).1.1.1 ∪ right L H '' (eg g).1.2.1 := heg g p hpg
    set xs := (eg g).1.1.1
    set ys := (eg g).1.2.1
    have hpmem : ∀ m, p m ∈ circleSet (gluedBased L H).lower ∩ circleSet b₁ := fun m =>
      ⟨mem_iUnion.2 ⟨m, hp m⟩, HS.mem_iUnion_of_mk_mem (hpg ▸ (u g).2.2) m⟩
    have hTinj : Injective (T' ∘ p) := fun m m' hm => by
      by_contra hne
      exact disjoint_left.1 ((gluedBased L H).lower_disjoint hne) ((hidx _ (hpmem m) m).1 (hp m))
        ((congrArg (· ∈ range ((gluedBased L H).lower m')) hm).mpr
            ((hidx _ (hpmem m') m').1 (hp m')))
    have hl : ∀ {m x}, x ∈ xs → p m = left L H x → T' (p m) ∈ U x := fun {m x} hx hm => by
      have hxc := generator_subset L (eg g).1.1 hx
      have hIL : p m ∈ IL := hm ▸ hcrossIL x hxc
      rw [hT₁ hIL]
      exact (hTp _ (hmem _ (hpmem m) hIL)).1 x hxc hm.symm
    have hr' : ∀ {m}, p m ∈ right L H '' ys → p m ∉ IL ∧ T' (p m) = p m := by
      intro m hm
      obtain ⟨y, hy, hy'⟩ := hm
      have hyc := (generator_subset h.diagram (eg g).1.2 hy).2
      obtain ⟨j, s, hs⟩ := mem_iUnion.1 hyc
      have : p m ∈ range (c j) := ⟨s, by
        rw [← hy', ← hs]
        exact ((right L H).right_inv (h.system.mem_target j s).1).symm⟩
      exact ⟨hcIL j _ this, hT₀ (hcIL j _ this)⟩
    have htσ : ∀ k, t k = T' (p (σ k)) := fun k => congrFun hσ k
    refine ⟨fun x hx => ?_, fun w hw => ?_, fun k => ?_⟩
    · obtain ⟨m, hm⟩ := hrange.ge (Or.inl ⟨x, hx, rfl⟩)
      refine ⟨σ.symm m, ?_, fun k hk => ?_⟩
      · show t (σ.symm m) ∈ U x
        rw [htσ, Equiv.apply_symm_apply]
        exact hl hx hm
      change t k ∈ U x at hk
      rw [htσ] at hk
      rcases hrange.le (mem_range_self (σ k)) with ⟨x', hx', hxk⟩ | hyk
      · have : x' = x := by
          by_contra hne
          exact disjoint_left.1 (hUd (hab (generator_subset L (eg g).1.1 hx'))
            (hab (generator_subset L (eg g).1.1 hx)) hne) (hl hx' hxk.symm) hk
        subst this
        refine (Equiv.eq_symm_apply σ).2 (hTinj ?_)
        show T' (p (σ k)) = T' (p m)
        rw [hm, ← hxk]
      · obtain ⟨hn, he'⟩ := hr' hyk
        rw [he'] at hk
        exact absurd ((hU x (hab (generator_subset L (eg g).1.1 hx))).2.2 hk) hn
    · obtain ⟨m, hm⟩ := hrange.ge (Or.inr hw)
      refine ⟨σ.symm m, ?_⟩
      rw [htσ, Equiv.apply_symm_apply, (hr' (hm ▸ hw)).2, hm]
    · rw [htσ]
      rcases hrange.le (mem_range_self (σ k)) with ⟨x', hx', hxk⟩ | hyk
      · exact Or.inl ⟨x', hx', hl hx' hxk.symm⟩
      · exact Or.inr ((hr' hyk).2.symm ▸ hyk)
  refine ⟨fun z => ?_, fun x y hxy => ?_⟩
  · refine ⟨(eg (ez.symm z)).1.1, (eg (ez.symm z)).1.2,
      leftIdem_eq_rightIdem (eg (ez.symm z)).2, ?_⟩
    have := hpairs (ez.symm z)
    rwa [Equiv.apply_symm_apply] at this
  · set g := eg.symm ⟨(x, y), occupied_eq_compl hxy⟩ with hg
    have hgx : (eg g).1 = (x, y) := by rw [hg, Equiv.apply_symm_apply]
    refine ⟨ez g, ?_, fun z hz => ?_⟩
    · have := hpairs g
      rwa [hgx] at this
    · obtain ⟨g', rfl⟩ := ez.surjective z
      have hp' := hpairs g'
      have hy : ∀ {y' : h.diagram.Generator}, ∀ q ∈ crossings L,
          Disjoint (U q) (right L H '' y'.1) := fun {y'} q hq => by
        refine disjoint_left.2 fun w hw ⟨v, hv, hvw⟩ => ?_
        obtain ⟨j, s, hs⟩ := mem_iUnion.1 (generator_subset h.diagram y' hv).2
        refine hcIL j w ⟨s, ?_⟩ ((hU q (hab hq)).2.2 hw)
        rw [← hvw, ← hs]
        exact ((right L H).right_inv (h.system.mem_target j s).1).symm
      have hUc : (crossings L).Pairwise (Disjoint on U) := hUd.mono hab
      have hxs : (eg g').1.1.1 = x.1 := subset_antisymm
        (hp'.left_eq hUc (generator_subset L _) (generator_subset L x) hy hz)
        (hz.left_eq hUc (generator_subset L x) (generator_subset L _) hy hp')
      have hys : ∀ {x₁ x₂ : L.Generator} {y₁ y₂ : h.diagram.Generator},
          IsPushedPair L H U (ez g').1 x₁.1 y₁.1 → IsPushedPair L H U (ez g').1 x₂.1 y₂.1 →
            y₁.1 ⊆ y₂.1 := by
        intro x₁ x₂ y₁ y₂ h₁ h₂ v hv
        obtain ⟨t, ht⟩ := SymmetricProductSpace.mk_surjective (ez g').1
        obtain ⟨k, hk⟩ := (h₁ t ht).2.1 ⟨v, hv, rfl⟩
        rcases (h₂ t ht).2.2 k with ⟨q, hq, hkq⟩ | ⟨v', hv', hvk⟩
        · exact absurd ⟨v, hv, hk.symm⟩
            (disjoint_left.1 (hy q (generator_subset L x₂ hq)) hkq)
        · have hsrc : ∀ {w}, w ∈ crossings h.diagram → w ∈ (right L H).source := fun {w} hw => by
            obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hw.2
            exact (right L H).map_target (h.system.mem_target j s).1
          rwa [(right L H).injOn (hsrc (generator_subset h.diagram y₁ hv))
            (hsrc (generator_subset h.diagram y₂ hv')) (hk.symm.trans hvk.symm)]
      have hgg : g' = g := eg.injective (Subtype.ext (hgx ▸ Prod.ext (Subtype.ext hxs)
        (Subtype.ext (subset_antisymm (hys hp' hz) (hys hz hp')))))
      rw [hgg]

end FloerTheory.BorderedUniqueness

end
