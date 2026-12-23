/-
Lemmas only: the slide of lower circles on the capped pieces, matched.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.Witness
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Matched
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Partners
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.Triples
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.Units
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.UnitsSelf

/-!
# The slide on the capped pieces

The bands and the witness of a slide are bands and a witness of each capped piece, and the
α-circle slid over is on both.  On a piece with the circle slid the band sum is one of the piece,
so there partners and pairs make a matched slide.  On a piece without it the slid circles have the
points of the lower circles and the slide is not seen.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.eventually_cappedMatched`: the slide is matched on each
  capped piece.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function HeegaardFloer FloerAnalysis BorderedFloer BorderedFloer.Gluing
open Manifold3 (circleSet)
open FloerAnalysis.Isotopy (IsBandFamily bandCurve IsCircleWitness)
open FarFloer.Based hiding MultiDiagram
open FarFloer.Based.Isotopy (IsDiagramFamily withCircles withTriple isDiagramFamily_lower
  isDiagramFamily_upper)
open FloerTheory.BorderedUniqueness.Cap
open FloerTheory.BorderedMoves (AlphaCurves BetaCurves)

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

section Mono

variable {D : BasedDiagram} {G : Fin D.d → ℝ × ℝ → D.Surface} {v : ℝ × ℝ}
  {c : Fin D.d → Circle → D.Surface} {hM : IsDiagramFamily D (bandCurve G v)}
  {hc : IsDiagramFamily D c} {hMβ : CurveFamily.Crosses (bandCurve G v) D.upper}
  {hcβ : CurveFamily.Crosses c D.upper} {E : Type} {σ : D.Generator ≃ WaveGenerator hM hMβ}
  {e : D.Generator ⊕ (E ⊕ E) ≃ SlidGenerator hc hcβ} {U U' : D.Surface → Set D.Surface}
  {s j : Fin D.d} {w₀ η : ℝ}

/-- Partners near the crossings are near in larger sets about these. -/
theorem IsSlidePartners.mono (h : IsSlidePartners σ e U s j w₀ η)
    (hj : range (D.lower j) = range fun u => G j (u, 0))
    (hU : ∀ p ∈ circleSet D.lower ∩ circleSet D.upper, U p ⊆ U' p) :
    IsSlidePartners σ e U' s j w₀ η := by
  refine ⟨fun x => ?_, fun i => ?_⟩
  · obtain ⟨he, π', p, y, hxp, hxy, hpy⟩ := h.partner x
    exact ⟨he, π', p, y, hxp, hxy, fun k => ⟨(hpy k).1, (hpy k).2.1,
      hU _ ⟨mem_iUnion.2 ⟨k, (hpy k).1.1⟩, mem_iUnion.2 ⟨_, (hpy k).1.2⟩⟩ (hpy k).2.2⟩⟩
  · obtain ⟨w, w', u, u', p, hw, hww, hw', hu, hu', hm, hm', hwU, hwU', hn, hn', hrest⟩ :=
      h.pair i
    have hlow : ∀ x, G j (x, 0) ∈ circleSet D.lower := fun x =>
      mem_iUnion.2 ⟨j, hj.symm.subset ⟨x, rfl⟩⟩
    exact ⟨w, w', u, u', p, hw, hww, hw', hu, hu', hm, hm', hwU, hwU',
      hU _ ⟨hlow w, hwU⟩ hn, hU _ ⟨hlow w', hwU'⟩ hn', hrest⟩

end Mono

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W}

local instance : Nonempty (GluedSurface L H) := ⟨gluedBasepoint L H⟩

/-- A witness of glued circles and the upper circles serves those selected on a capped piece. -/
theorem isCircleWitness_cappedSelect {n : ℕ} {b Q : Set (GluedSurface L H)}
    {d : Fin n → Circle → GluedSurface L H} (h : IsCircleWitness b Q d (gluedBased L H).upper)
    {c : Fin (L.genus + H.genus) → Circle → GluedSurface L H} (i : Fin 2)
    (hd : Pairwise fun k l => Disjoint (range (cappedSelect c i k)) (range (cappedSelect c i l)))
    (hsub : ∀ k, range (c k) ∈ range (range ∘ d)) :
    IsCircleWitness b Q (cappedSelect c i) (cappedBased L H i).upper := by
  refine isCircleWitness_of_subfamilies h hd (cappedBased L H i).upper_disjoint ?_ ?_
  · rintro _ ⟨k, rfl⟩
    exact hsub _
  · rintro _ ⟨k, rfl⟩
    exact ⟨pieceUpper L H (.inr k), congrArg range (upper_pieceUpper L H (.inr k))⟩

section Setting

variable {Q : Set (GluedSurface L H)} {G : Fin (L.genus + H.genus) → ℝ × ℝ → GluedSurface L H}
  {s j : Fin (L.genus + H.genus)} {ψ : ℝ × ℝ → GluedSurface L H} {u₀ w₀ δ : ℝ}

/-- [MATCHED-PIECES] on each capped piece the slide is matched, the partners near the crossings. -/
theorem eventually_cappedMatched (hS : IsSlideSetting L H Q G s j ψ u₀ w₀ δ)
    {U : GluedSurface L H → Set (GluedSurface L H)}
    (hU : ∀ p ∈ circleSet (gluedBased L H).lower ∩ circleSet (gluedBased L H).upper, U p ∈ 𝓝 p) :
    EventuallyHalved L H Q G s j ψ u₀ w₀ fun A hx τ =>
      ∀ (i : Fin 2)
        (hM : IsDiagramFamily (cappedBased L H i) (cappedSelect (bandCurve G (τ, 0)) i))
        (hc : IsDiagramFamily (cappedBased L H i) (cappedSelect (slidLower A hx) i))
        (hMu : CurveFamily.Crosses (cappedSelect (bandCurve G (τ, 0)) i) (cappedBased L H i).upper)
        (hcu : CurveFamily.Crosses (cappedSelect (slidLower A hx) i) (cappedBased L H i).upper)
        (hMc : CurveFamily.Crosses (cappedSelect (bandCurve G (τ, 0)) i)
          (cappedSelect (slidLower A hx) i))
        (hlM : CurveFamily.Crosses (cappedBased L H i).lower
          (bandCurve (fun k => G (pieceLower L H i (.inr k))) (τ, 0)))
        (hlu : CurveFamily.Crosses (cappedBased L H i).lower (cappedBased L H i).upper)
        (h₁ : circleSet (cappedSelect (bandCurve G (τ, 0)) i) ∩
          circleSet (cappedSelect (slidLower A hx) i) ∩ circleSet (cappedBased L H i).upper = ∅)
        (h₂ : circleSet (cappedBased L H i).lower ∩
          circleSet (cappedSelect (bandCurve G (τ, 0)) i) ∩
          circleSet (cappedBased L H i).upper = ∅),
      ∃ (E : Type) (_ : Fintype E)
        (σ : (cappedBased L H i).Generator ≃ WaveGenerator (D := cappedBased L H i)
          (G := fun k => G (pieceLower L H i (.inr k))) (v := (τ, 0)) hM hMu)
        (e : (cappedBased L H i).Generator ⊕ (E ⊕ E) ≃ SlidGenerator hc hcu),
        IsSlideMatched σ e hMc hlM hlu h₁ h₂ ∧
        ∀ x, (e (.inl x)).1 = x.1 ∧ ∃ (p y : Fin H.genus → GluedSurface L H),
          x.1 = SymmetricProductSpace.mk p ∧ (σ x).1 = SymmetricProductSpace.mk y ∧
          ∀ k, y k ∈ U (p k) ∧ ∃ m, p k ∈ range ((cappedBased L H i).upper m) ∧
            y k ∈ range ((cappedBased L H i).upper m) := by
  classical
  -- the setting on the pieces
  let g : ∀ i : Fin 2, Fin H.genus → ℝ × ℝ → GluedSurface L H :=
    fun i k => G (pieceLower L H i (.inr k))
  have hinj : ∀ i, Injective fun k => pieceLower L H i (.inr k) :=
    fun i => (pieceLower L H i).injective.comp Sum.inr_injective
  have hg : ∀ i, IsBandFamily (range (cappedBased L H i).w ∪ Q) (g i) := fun i =>
    ⟨fun k => hS.bands.bands.isBand _,
      fun k l p q hp hq e => hinj i (hS.bands.bands.eq_of_apply_eq _ _ p q hp hq e),
      fun k p hp h => hS.bands.bands.notMem _ p hp (h.elim
        (fun h => range_subset_iff.2 (fun _ => mem_insert _ _) h) fun h => Or.inr h)⟩
  have hcore : ∀ i k, range ((cappedBased L H i).lower k) = range fun u => g i k (u, 0) :=
    fun i k => (congrArg range (lower_pieceLower L H i k)).symm.trans (hS.bands.core _).symm
  have hup : ∀ i, circleSet (cappedBased L H i).upper ⊆ circleSet (gluedBased L H).upper :=
    fun i => iUnion_subset fun k =>
      (congrArg range (upper_pieceUpper L H (.inr k))).symm.subset.trans
        (subset_iUnion (fun q => range ((gluedBased L H).upper q)) _)
  have hlow : ∀ i, (cappedBased L H i).lower = cappedSelect (gluedBased L H).lower i :=
    fun i => funext fun k => (lower_pieceLower L H i k).symm
  have hwit : ∀ i, IsCircleWitness (range (cappedBased L H i).w) Q (cappedBased L H i).lower
      (cappedBased L H i).upper := fun i => by
    rw [hlow]
    exact isCircleWitness_cappedSelect hS.witness i
      (fun k l h => (gluedBased L H).lower_disjoint fun e => h (hinj i e)) fun k => ⟨k, rfl⟩
  have hzero : ∀ i k, g i k (0, 0) ∉ circleSet (cappedBased L H i).upper ∧
      g i k (π, 0) ∉ circleSet (cappedBased L H i).upper := fun i k =>
    ⟨fun h => (hS.zeros _).1 (hup i h), fun h => (hS.zeros _).2 (hup i h)⟩
  have hK : ∀ i, Disjoint (pathRect ψ δ 1) (range (cappedBased L H i).w ∪ Q) := fun i =>
    hS.path_off.mono_right (union_subset_union_left _ Glue.range_w_subset_fixedSide)
  obtain ⟨a, ha⟩ := hS.target
  have hj : ∀ i, ∃ j', pieceLower L H i (.inr j') = j := fun i =>
    ⟨finSumFinEquiv (.inr a), (lowerIndex L H).symm_apply_eq.2 (by
      simp [ha, lowerPlace, cappedIndex])⟩
  choose j' hj' using hj
  have hpath : ∀ i s', pieceLower L H i (.inr s') = s →
      IsBandPath (g i) (circleSet (cappedBased L H i).upper) s' (j' i) ψ u₀ w₀ δ := fun i s' e =>
    have hψ := hS.path
    { ne := fun h => hψ.ne (e.symm.trans ((congrArg (fun k => pieceLower L H i (.inr k)) h).trans
        (hj' i)))
      positive := fun k => hψ.positive _
      pos := hψ.pos
      lt := hψ.lt
      start := hψ.start
      chart := hψ.chart
      apply_start := fun x y hx hy => by
        simp only [g, e]
        exact hψ.apply_start x y hx hy
      apply_end := fun x y hx hy => by
        simp only [g, hj' i]
        exact hψ.apply_end x y hx hy
      apply_between := fun x y hx hy hy' k => hψ.apply_between x y hx hy hy' _
      disjoint := hψ.disjoint.mono_right (hup i)
      gap := fun u hu h => hψ.gap u hu (hup i (by simpa only [g, e] using h)) }
  -- one system of neighbourhoods
  have hV : ∀ i, ∃ V : GluedSurface L H → Set (GluedSurface L H),
      (∀ p ∈ circleSet (cappedBased L H i).lower ∩ circleSet (cappedBased L H i).upper,
        V p ∈ 𝓝 p) ∧
      ∀ s', pieceLower L H i (.inr s') = s →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ),
        ∀ c, IsBandSum (g i) s' (j' i) ψ u₀ w₀ ε η c →
        ∀ (hc : IsDiagramFamily (cappedBased L H i) c)
          (hcβ : CurveFamily.Crosses c (cappedBased L H i).upper),
          IsCircleWitness (range (cappedBased L H i).w) Q c (cappedBased L H i).upper →
          ∀ᶠ τ in 𝓝[>] (0 : ℝ),
          ∀ (hM : IsDiagramFamily (cappedBased L H i) (bandCurve (g i) (τ, 0)))
            (hMβ : CurveFamily.Crosses (bandCurve (g i) (τ, 0)) (cappedBased L H i).upper)
            (hMc : CurveFamily.Crosses (bandCurve (g i) (τ, 0)) c)
            (hlM : CurveFamily.Crosses (cappedBased L H i).lower (bandCurve (g i) (τ, 0)))
            (hlu : CurveFamily.Crosses (cappedBased L H i).lower (cappedBased L H i).upper)
            (h₁ : circleSet (bandCurve (g i) (τ, 0)) ∩ circleSet c ∩
              circleSet (cappedBased L H i).upper = ∅)
            (h₂ : circleSet (cappedBased L H i).lower ∩ circleSet (bandCurve (g i) (τ, 0)) ∩
              circleSet (cappedBased L H i).upper = ∅)
            (E : Type) (σ : (cappedBased L H i).Generator ≃ WaveGenerator hM hMβ)
            (e : (cappedBased L H i).Generator ⊕ (E ⊕ E) ≃ SlidGenerator hc hcβ),
            IsSlidePartners σ e V s' (j' i) w₀ η →
            (∀ p, ¬ Relation.TransGen (SlideStep σ e) p p) →
              IsSlideMatched σ e hMc hlM hlu h₁ h₂ := fun i => by
    by_cases hs : ∃ s', pieceLower L H i (.inr s') = s
    · obtain ⟨s', e⟩ := hs
      obtain ⟨V, hV, hev⟩ := eventually_isSlideMatched_of_partners (hg i) (hcore i) (hwit i)
        (hzero i) (hpath i s' e) (hK i)
      exact ⟨V, hV, fun s'' e' => hinj i (e'.trans e.symm) ▸ hev⟩
    · exact ⟨fun _ => univ, fun _ _ => univ_mem, fun s' e => absurd ⟨s', e⟩ hs⟩
  choose V hV hmatched using hV
  have hlow' : ∀ i, circleSet (cappedBased L H i).lower ⊆ circleSet (gluedBased L H).lower :=
    fun i => iUnion_subset fun k => (congrArg range (lower_pieceLower L H i k)).symm.subset.trans
      (subset_iUnion (fun q => range ((gluedBased L H).lower q)) _)
  set U' : GluedSurface L H → Set (GluedSurface L H) := fun p => ⋂ i,
    if p ∈ circleSet (cappedBased L H i).lower ∩ circleSet (cappedBased L H i).upper
    then U p ∩ V i p else univ
  have hU' : ∀ p, U' p ∈ 𝓝 p := fun p => iInter_mem.2 fun i => by
    split_ifs with h
    exacts [inter_mem (hU p ⟨hlow' i h.1, hup i h.2⟩) (hV i p h), univ_mem]
  have hUV : ∀ i, ∀ p ∈ circleSet (cappedBased L H i).lower ∩
      circleSet (cappedBased L H i).upper, U' p ⊆ U p ∩ V i p :=
    fun i p hp => (iInter_subset _ i).trans (if_pos hp).subset
  -- the slid circles on the glued surface
  have hslid : ∀ (A : AlphaCurves H 1) (hx : A.Crosses (BetaCurves.self H)),
      IsDiagramFamily (gluedBased L H) (slidLower A hx) ∧
      CurveFamily.Crosses (slidLower A hx) (gluedBased L H).upper :=
    fun A hx =>
    let D' := gluedBased L (Glue.alphaDiagram A hx)
    ⟨⟨(isDiagramFamily_lower D').isSmoothEmbedding, (isDiagramFamily_lower D').disjoint,
      (isDiagramFamily_lower D').w_notMem, (isDiagramFamily_lower D').component⟩, D'.transverse⟩
  have hpiece : ∀ i, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ),
      ∀ (A : AlphaCurves H 1) (hx : A.Crosses (BetaCurves.self H)),
      IsBandSum G s j ψ u₀ w₀ ε η (slidLower A hx) →
      IsCircleWitness (range (gluedBased L H).w) Q (gluedBased L (Glue.alphaDiagram A hx)).lower
        (gluedBased L H).upper →
      ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      ∀ (hM : IsDiagramFamily (cappedBased L H i) (bandCurve (g i) (τ, 0)))
        (hc : IsDiagramFamily (cappedBased L H i) (cappedSelect (slidLower A hx) i))
        (hMu : CurveFamily.Crosses (bandCurve (g i) (τ, 0)) (cappedBased L H i).upper)
        (hcu : CurveFamily.Crosses (cappedSelect (slidLower A hx) i) (cappedBased L H i).upper)
        (hMc : CurveFamily.Crosses (bandCurve (g i) (τ, 0)) (cappedSelect (slidLower A hx) i))
        (hlM : CurveFamily.Crosses (cappedBased L H i).lower (bandCurve (g i) (τ, 0)))
        (hlu : CurveFamily.Crosses (cappedBased L H i).lower (cappedBased L H i).upper)
        (h₁ : circleSet (bandCurve (g i) (τ, 0)) ∩
          circleSet (cappedSelect (slidLower A hx) i) ∩ circleSet (cappedBased L H i).upper = ∅)
        (h₂ : circleSet (cappedBased L H i).lower ∩
          circleSet (bandCurve (g i) (τ, 0)) ∩ circleSet (cappedBased L H i).upper = ∅),
      ∃ (E : Type) (_ : Fintype E)
        (σ : (cappedBased L H i).Generator ≃ WaveGenerator hM hMu)
        (e : (cappedBased L H i).Generator ⊕ (E ⊕ E) ≃ SlidGenerator hc hcu),
        IsSlideMatched σ e hMc hlM hlu h₁ h₂ ∧
        ∀ x, (e (.inl x)).1 = x.1 ∧ ∃ (p y : Fin H.genus → GluedSurface L H),
          x.1 = SymmetricProductSpace.mk p ∧ (σ x).1 = SymmetricProductSpace.mk y ∧
          ∀ k, y k ∈ U (p k) ∧ ∃ m, p k ∈ range ((cappedBased L H i).upper m) ∧
            y k ∈ range ((cappedBased L H i).upper m) := fun i => by
    by_cases hs : ∃ s', pieceLower L H i (.inr s') = s
    · -- the piece has the circle slid
      obtain ⟨s', rfl⟩ := hs
      filter_upwards [hmatched i s' rfl, eventually_slidePartners (hg i) (hcore i) (hwit i)
        (hpath i s' rfl) (hK i) (U := U') fun p _ => hU' p] with ε hmε hpε
      filter_upwards [hmε, hpε] with η hmη hpη A hx hsum hwitA
      obtain ⟨hcg, hxg⟩ := hslid A hx
      have hcU : CurveFamily.Crosses (cappedSelect (slidLower A hx) i) (cappedBased L H i).upper :=
        fun k l u t e => by
          have hu : (gluedBased L H).upper (pieceUpper L H (.inr l)) =
            (cappedBased L H i).upper l := upper_pieceUpper L H _
          rw [← hu] at e ⊢
          exact hxg _ _ u t e
      have hsumi : IsBandSum (g i) s' (j' i) ψ u₀ w₀ ε η (cappedSelect (slidLower A hx) i) :=
        { pos := hsum.pos
          isSmoothEmbedding := fun k => hsum.isSmoothEmbedding _
          disjointCircles := hsum.disjointCircles.comp_of_injective (hinj i)
          range_other := fun k hk => hsum.range_other _ fun e => hk (hinj i e)
          range_slid := by
            simp only [g, hj' i]
            exact hsum.range_slid }
      have hci := (isDiagramFamily_select hcg i).1
      filter_upwards [hmη _ hsumi hci hcU (isCircleWitness_cappedSelect hwitA i hci.disjoint
          fun k => ⟨(lowerIndex L (Glue.alphaDiagram A hx)).symm (lowerIndex L H k),
            congrArg range (congrArg (lowerCircle L (Glue.alphaDiagram A hx))
              (Equiv.apply_symm_apply _ _))⟩),
        hpη _ hsumi hci hcU] with τ hm hp
      intro hM hc hMu hcu hMc hlM hlu h₁ h₂
      obtain ⟨E, hE, σ, e, hpart, hacyc⟩ := hp hM hMu
      refine ⟨E, hE, σ, e, hm hM hMu hMc hlM hlu h₁ h₂ E σ e
        (hpart.mono (hcore i _) fun p hp => (hUV i p hp).trans inter_subset_right) hacyc,
        fun x => ?_⟩
      obtain ⟨he, π', p, y, hxp, hxy, hpy⟩ := hpart.partner x
      exact ⟨he, p, y, hxp, hxy, fun k =>
        ⟨(hUV i (p k) ⟨mem_iUnion.2 ⟨k, (hpy k).1.1⟩, mem_iUnion.2 ⟨π' k, (hpy k).1.2⟩⟩
          (hpy k).2.2).1, π' k, (hpy k).1.2, (hpy k).2.1.2⟩⟩
    · -- the piece does not have it
      refine Eventually.of_forall fun ε => Eventually.of_forall fun η A hx hsum _ => ?_
      filter_upwards [eventually_isSlideMatched_self (hg i) (fun k => hS.path.positive _)
        (hcore i) (hwit i) (hzero i) (U := U') fun p _ => hU' p] with τ hτ
      intro hM hc hMu hcu hMc hlM hlu h₁ h₂
      obtain ⟨σ, e, hm, hpart⟩ := hτ _
        (fun k => (hsum.range_other _ fun e => hs ⟨k, e⟩).trans (hcore i k).symm)
        hM hc hMu hcu hMc hlM hlu h₁ h₂
      refine ⟨Empty, inferInstance, σ, e, hm, fun x => ?_⟩
      obtain ⟨he, π', p, y, hxp, hxy, hpy⟩ := hpart x
      exact ⟨he, p, y, hxp, hxy, fun k =>
        ⟨(hUV i (p k) ⟨mem_iUnion.2 ⟨k, (hpy k).1.1⟩, mem_iUnion.2 ⟨π' k, (hpy k).1.2⟩⟩
          (hpy k).2.2).1, π' k, (hpy k).1.2, (hpy k).2.1.2⟩⟩
  filter_upwards [eventually_all.2 hpiece] with ε hε
  filter_upwards [eventually_all.2 hε] with η hη A hx hsum hwitA
  filter_upwards [eventually_all.2 fun i => hη i A hx hsum hwitA] with τ hτ
  exact hτ

end Setting

end FloerTheory.BorderedUniqueness.Lower

end
