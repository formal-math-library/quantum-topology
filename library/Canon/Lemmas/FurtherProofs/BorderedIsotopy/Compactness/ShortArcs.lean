/-
What short arcs of the strip bound, for twisted curves.
-/
import Canon.Lemmas.Analysis.ShortArcPropagation
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Compactness.Density
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Compactness.Fill

/-!
# Short arcs under a twisted curve

The sheets of the moving map over a short arc of the strip stay near finitely many centres.  If such
an arc cuts off a part of the strip over which the edge of the moving map lies in one family of
curves or near a closed part of it, up to one diffeomorphism of the twist, what the curve does over
that part stays near the centres and the closed part.

## Main results

* `BorderedFloer.Isotopy.IsDensity.exists_near_centres`: the sheets over an arc.
* `BorderedFloer.Isotopy.IsCurveData.near_of_arc`: what an arc bounds.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal Real
open Set Filter MeasureTheory HeegaardFloer FloerAnalysis BorderedRiemannSurface Metric

noncomputable section

namespace BorderedFloer.Isotopy

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z} {G : Type*}
  [NormedAddCommGroup G] {e : H.Surface → G} {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 2) X] {J : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ}

/-- **The sheets over an arc stay near `g` centres**, at most the length of the arc away. -/
theorem IsDensity.exists_near_centres [NormedSpace ℝ G] [CompleteSpace G] {B : Set ℂ}
    {ρ : ℂ → ℝ≥0∞} (hρ : IsDensity H e Pm Pp u v B ρ)
    (h : IsCurveData H J x y ρs Pm Pp E u v) {c : ℂ} {s : ℝ} (hs : 0 ≤ s) {I : Set ℝ}
    (hI : I.OrdConnected) {θ₀ : ℝ} (hθ₀ : θ₀ ∈ I)
    (hreg : ∀ θ ∈ I, (circleMap c s θ).re ∈ Ioo (0 : ℝ) 1 ∧ circleMap c s θ ∉ B) :
    ∃ a : Fin H.genus → H.Surface, ∀ θ ∈ I, ∀ q ∉ Pm ∪ Pp, v q = circleMap c s θ →
      ∃ j, edist (e (H.moving Pm Pp u v q)) (e (a j)) ≤ ∫⁻ t in Ioo (min θ θ₀) (max θ θ₀),
        {z : ℂ | z.re ∈ Ioo (0 : ℝ) 1}.indicator ρ (circleMap c s t) * ENNReal.ofReal s := by
  have := h.source.2
  set S₀ := {z : ℂ | z.re ∈ Ioo (0 : ℝ) 1}
  set m := H.moving Pm Pp u v
  set F : ℝ → Set X := fun t => {q | q ∉ Pm ∪ Pp ∧ v q = circleMap c s t}
  set L : ℝ → ℝ≥0∞ := fun t => S₀.indicator ρ (circleMap c s t) * ENNReal.ofReal s
  obtain ⟨r₀, hr₀, τ₀, -, hfib₀⟩ := hρ.exists_sheets _ (hreg θ₀ hθ₀).1 (hreg θ₀ hθ₀).2
  refine ⟨fun j => m (τ₀ j (circleMap c s θ₀)), fun θ hθ q hqP hq => ?_⟩
  have hloc : ∀ t₀ ∈ I, ∀ᶠ p in 𝓝[I ×ˢ I] (t₀, t₀), p.1 ≤ p.2 →
      (∀ q ∈ F p.1, ∃ q' ∈ F p.2, edist (e (m q)) (e (m q')) ≤ ∫⁻ t in Ioo p.1 p.2, L t) ∧
        ∀ q ∈ F p.2, ∃ q' ∈ F p.1, edist (e (m q)) (e (m q')) ≤ ∫⁻ t in Ioo p.1 p.2, L t := by
    intro t₀ ht₀
    -- one short piece lies in one disc of sheets
    obtain ⟨r, hr, τ, hτ, hfib⟩ := hρ.exists_sheets _ (hreg t₀ ht₀).1 (hreg t₀ ht₀).2
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1
      ((continuous_circleMap c s).continuousAt.eventually_mem (ball_mem_nhds _ hr) :
        ∀ᶠ t in 𝓝 t₀, circleMap c s t ∈ ball (circleMap c s t₀) r)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (prod_mem_nhds (ball_mem_nhds t₀ hδ)
      (ball_mem_nhds t₀ hδ)), self_mem_nhdsWithin] with p hp hpI hle
    have hseg : Icc p.1 p.2 ⊆ ball t₀ δ ∩ I := fun t ht =>
      ⟨((convex_ball t₀ δ).ordConnected).out hp.1 hp.2 ht, hI.out hpI.1 hpI.2 ht⟩
    have hmove : ∀ j, edist (e (m (τ j (circleMap c s p.1)))) (e (m (τ j (circleMap c s p.2)))) ≤
        ∫⁻ t in Ioo p.1 p.2, L t := fun j => by
      rw [edist_comm]
      have hin := fun t (ht : t ∈ Icc p.1 p.2) => hτ j _ (hball t (hseg ht).1)
      refine Analysis.ShortArc.edist_le_lintegral (f := fun t => e (m (τ j (circleMap c s t)))) hle
        (fun t ht => ?_) (fun t ht => ?_) fun t ht => ?_
      · exact ((hin t ht).2.2.1.continuousAt.comp_of_eq (continuous_circleMap c s).continuousAt
          rfl).continuousWithinAt
      · exact (hin t (Ioo_subset_Icc_self ht)).2.2.1.comp t (differentiable_circleMap c s t)
      · obtain ⟨hint, hv, hdiff, hbound⟩ := hin t (Ioo_subset_Icc_self ht)
        have hd : HasDerivAt (fun t => e (m (τ j (circleMap c s t))))
            (fderiv ℝ (fun a => e (m (τ j a))) (circleMap c s t) (circleMap 0 s t * Complex.I)) t :=
          hdiff.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_circleMap c s t)
        rw [hd.deriv]
        refine (ContinuousLinearMap.le_opENorm _ _).trans ?_
        show _ ≤ S₀.indicator ρ (circleMap c s t) * ENNReal.ofReal s
        rw [indicator_of_mem (show circleMap c s t ∈ S₀ from
          (hreg t (hseg (Ioo_subset_Icc_self ht)).2).1)]
        refine mul_le_mul' hbound (le_of_eq ?_)
        rw [← ofReal_norm]
        simp [abs_of_nonneg hs]
    have h1 : p.1 ∈ Icc p.1 p.2 := left_mem_Icc.2 hle
    have h2 : p.2 ∈ Icc p.1 p.2 := right_mem_Icc.2 hle
    have hnP : ∀ j, ∀ t ∈ Icc p.1 p.2, τ j (circleMap c s t) ∈ F t := fun j t ht =>
      ⟨fun hp => (𝓡∂ 2).disjoint_interior_boundary.le_bot
        ⟨(hτ j _ (hball t (hseg ht).1)).1, h.isStripMap.subset_boundary hp⟩,
        (hτ j _ (hball t (hseg ht).1)).2.1⟩
    constructor
    · rintro q ⟨hqP, hq⟩
      obtain ⟨j, rfl⟩ := hfib _ (hball _ (hseg h1).1) q hqP hq
      exact ⟨_, hnP j _ h2, hmove j⟩
    · rintro q ⟨hqP, hq⟩
      obtain ⟨j, rfl⟩ := hfib _ (hball _ (hseg h2).1) q hqP hq
      exact ⟨_, hnP j _ h1, by rw [edist_comm]; exact hmove j⟩
  obtain ⟨q', ⟨hq'P, hq'⟩, hd⟩ := Analysis.ShortArc.edist_fibres_le (F := F)
    (f := fun p => e (m p)) (h := L) hI hloc hθ hθ₀ q ⟨hqP, hq⟩
  obtain ⟨j, hj⟩ := hfib₀ _ (mem_ball_self hr₀) q' hq'P hq'
  refine ⟨j, ?_⟩
  dsimp only
  rwa [← hj]

/-- **What an arc bounds.**  Let the moving map, carried back by one diffeomorphism of the twist,
take the edge over a closed disc into `A` or near `F`, and the sheets over the circle near `g`
centres, for a radius that fills `A` up to `F`.  Then on a piece of the interior over the disc it is
constant or stays near the centres and `F`. -/
theorem IsCurveData.near_of_arc {V : Set H.Surface}
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (h : IsCurveData H J x y ρs Pm Pp E u v) {A F : Set H.Surface} {δ ε : ℝ}
    (hfill : ∀ (c : Fin H.genus → H.Surface) (K : Set H.Surface), IsClosed K →
      Disjoint K H.baseRay → K ⊆ closure (K \ (H.alphaSet ∪ H.betaSet)) →
      (∀ s ∈ K, s ∉ A → (∀ i, δ ≤ dist (e s) (e (c i))) → (∀ a ∈ F, δ ≤ dist (e s) (e a)) →
        K ∈ 𝓝 s) →
      ∀ s ∈ K, (∃ i, dist (e s) (e (c i)) ≤ ε) ∨ ∃ a ∈ F, dist (e s) (e a) ≤ ε)
    (z₀ : ℂ) {c : ℂ} {s : ℝ}
    (hedge : ∀ q ∈ (𝓡∂ 2).boundary X, q ∉ Pm ∪ Pp → v q ∈ closedBall c s →
      H.twist.inv z₀ (H.moving Pm Pp u v q) ∈ A ∨
        ∃ a ∈ F, dist (e (H.twist.inv z₀ (H.moving Pm Pp u v q))) (e a) < δ)
    {a : Fin H.genus → H.Surface}
    (harc : ∀ q ∉ Pm ∪ Pp, (v q).re ∈ Ioo (0 : ℝ) 1 → dist (v q) c = s →
      ∃ j, dist (e (H.twist.inv z₀ (H.moving Pm Pp u v q))) (e (a j)) < δ) (p : X) :
    let C := connectedComponentIn ((𝓡∂ 2).interior X ∩ v ⁻¹' ball c s) p
    (∀ r ∈ C, H.moving Pm Pp u v r = H.moving Pm Pp u v p) ∨ ∀ r ∈ C,
      (∃ i, dist (e (H.twist.inv z₀ (H.moving Pm Pp u v r))) (e (a i)) ≤ ε) ∨
        ∃ b ∈ F, dist (e (H.twist.inv z₀ (H.moving Pm Pp u v r))) (e b) ≤ ε := by
  intro C
  have := h.source.1
  have := h.source.2
  have : T2Space H.Surface := RiemannSurface.toT2Space
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 2) X
  have hin := h.isInsideCurve hJ
  set m := H.moving Pm Pp u v
  have hm : Continuous m := h.continuous_moving
  have hPQ : IsClosed (Pm ∪ Pp) := h.isStripMap.finite.isClosed
  set O := (𝓡∂ 2).interior X ∩ v ⁻¹' ball c s
  have hO : IsOpen O := (h.continuous.2.mono fun r hr => hin.notMem_punctures hr)
    |>.isOpen_inter_preimage isOpen_interior isOpen_ball
  have hCo : IsOpen C := hO.connectedComponentIn
  have hCO : C ⊆ O := connectedComponentIn_subset O p
  -- locally constant somewhere means constant
  by_cases hex : ∃ r ∈ C, ∀ᶠ r' in 𝓝 r, m r' = m r
  · obtain ⟨r₀, hr₀, hev₀⟩ := hex
    have heq := hin.eqOn_component_of_eventually_eq mem_connectedComponent hev₀
    have hsub : C ⊆ connectedComponent r₀ :=
      isPreconnected_connectedComponentIn.subset_connectedComponent hr₀
    have hp : p ∈ C := mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨r₀, hr₀⟩)
    exact .inl fun r hr => (heq (hsub hr)).trans (heq (hsub hp)).symm
  right
  have hopen : ∀ r ∈ C, ∀ N ∈ 𝓝 r, m '' N ∈ 𝓝 (m r) := fun r hr =>
    ((hin.local_cases fun hb => (𝓡∂ 2).disjoint_interior_boundary.le_bot
      ⟨(hCO hr).1, hb⟩).resolve_left fun hev => hex ⟨r, hr, hev⟩).2.1
  -- the diffeomorphism of the twist
  let Φ : H.Surface ≃ₜ H.Surface :=
    { toFun := H.twist.inv z₀
      invFun := H.twist z₀
      left_inv := H.twist.toFun_inv z₀
      right_inv := H.twist.inv_toFun z₀
      continuous_toFun := (H.twist.contMDiff_inv_apply z₀).continuous
      continuous_invFun := (H.twist.contMDiff_apply z₀).continuous }
  have hΦ : ∀ r ∈ C, ∀ N ∈ 𝓝 r, (Φ ∘ m) '' N ∈ 𝓝 (Φ (m r)) := fun r hr N hN => by
    rw [image_comp]
    exact Φ.isOpenMap.image_mem_nhds (hopen r hr N hN)
  have hcont : Continuous (Φ ∘ m) := Φ.continuous.comp hm
  set K := (Φ ∘ m) '' closure C
  have hKc : IsClosed K := (isClosed_closure.isCompact.image hcont).isClosed
  have himg : IsOpen ((Φ ∘ m) '' C) := isOpen_iff_mem_nhds.2 fun _ ⟨r, hr, hur⟩ =>
    hur ▸ hΦ r hr C (hCo.mem_nhds hr)
  have hdense : K ⊆ closure (K \ (H.alphaSet ∪ H.betaSet)) := by
    refine (image_closure_subset_closure_image hcont).trans
      (closure_minimal (fun z hz => ?_) isClosed_closure)
    have hd : Dense (H.alphaSet ∪ H.betaSet)ᶜ := interior_eq_empty_iff_dense_compl.1
      (Strips.interior_curves_eq_empty H.1)
    have hmono : (Φ ∘ m) '' C ∩ (H.alphaSet ∪ H.betaSet)ᶜ ⊆ K \ (H.alphaSet ∪ H.betaSet) :=
      fun w hw => ⟨image_mono subset_closure hw.1, hw.2⟩
    exact closure_mono hmono (hd.open_subset_closure_inter himg hz)
  have hbase : Disjoint K H.baseRay := disjoint_left.2 fun _ ⟨r, _, hr⟩ hz => by
    subst hr
    have hsup : ∀ b ∈ H.baseRay, b ∉ H.twist.support := fun b hb hs =>
      disjoint_left.1 H.twist.disjoint_support hs (DomainFiniteness.baseRay_subset H.1 hb).1
    have h1 : m r = Φ (m r) :=
      (H.twist.toFun_inv z₀ (m r)).symm.trans (H.twist.toFun_of_notMem z₀ _ (hsup _ hz))
    rw [Function.comp_apply, ← h1] at hz
    refine h.avoids r ?_
    by_cases hrP : r ∈ Pm ∪ Pp
    · rwa [show m r = u r from TwistedDiagram.moving_of_mem hrP] at hz
    · rw [show m r = H.twist (v r) (u r) from TwistedDiagram.moving_of_notMem hrP] at hz
      have h2 : u r = H.twist (v r) (u r) := by
        by_contra hne
        exact hsup _ hz (H.twist.apply_mem_support _ (not_not.1 fun hs =>
          hne (H.twist.toFun_of_notMem _ _ hs).symm))
      rwa [h2]
  have hK := hfill a K hKc hbase hdense ?_
  · exact fun r hr => hK _ ⟨r, subset_closure hr, rfl⟩
  rintro _ ⟨r, hr, rfl⟩ hzA hfar hfarF
  by_cases hrC : r ∈ C
  · exact mem_of_superset (hΦ r hrC C (hCo.mem_nhds hrC)) (image_mono subset_closure)
  exfalso
  have hfreq : ∃ᶠ r' in 𝓝 r, r' ∈ C := mem_closure_iff_frequently.1 hr
  have hrP : r ∉ Pm ∪ Pp := by
    intro hrp
    have hne : ∃ᶠ r' in 𝓝[≠] r, r' ∈ C := frequently_nhdsWithin_iff.2
      (hfreq.mono fun r' hr' => ⟨hr', fun e' => hrC ((show r' = r from e') ▸ hr')⟩)
    have hbd : ∀ r' ∈ C, |(v r').im - c.im| < s := fun r' hr' => by
      have h1 := Complex.abs_im_le_norm (v r' - c)
      rw [Complex.sub_im] at h1
      exact h1.trans_lt (mem_ball_iff_norm.1 (hCO hr').2)
    rcases hrp with hrm | hrp
    · obtain ⟨r', hr', hlt⟩ := (hne.and_eventually
        ((h.tendsto.1 r hrm).eventually_lt_atBot (c.im - s))).exists
      linarith [(abs_lt.1 (hbd r' hr')).1]
    · obtain ⟨r', hr', hlt⟩ := (hne.and_eventually
        ((h.tendsto.2 r hrp).eventually_gt_atTop (c.im + s))).exists
      linarith [(abs_lt.1 (hbd r' hr')).2]
  have hvc : v r ∈ closedBall c s := closure_ball_subset_closedBall
    (((h.continuous.2.continuousAt (hPQ.isOpen_compl.mem_nhds hrP)).continuousWithinAt).mem_closure
      hr fun r' hr' => (hCO hr').2)
  by_cases hb : r ∈ (𝓡∂ 2).boundary X
  · rcases hedge r hb hrP hvc with h1 | ⟨b, hb, h1⟩
    exacts [hzA h1, (hfarF b hb).not_gt h1]
  have hri : r ∈ (𝓡∂ 2).interior X := by rwa [← (𝓡∂ 2).compl_boundary]
  rcases (mem_closedBall.1 hvc).lt_or_eq with hlt | heq
  · have hrO : r ∈ O := ⟨hri, hlt⟩
    obtain ⟨r', hr'C, hr'⟩ := (mem_closure_iff.1 hr) (connectedComponentIn O r)
      hO.connectedComponentIn (mem_connectedComponentIn hrO)
    refine hrC (show r ∈ connectedComponentIn O p from ?_)
    rw [connectedComponentIn_eq hr', ← connectedComponentIn_eq hr'C]
    exact mem_connectedComponentIn hrO
  · obtain ⟨j, hj⟩ := harc r hrP (h.isStripMap.re_mem_Ioo fun hb' => hb hb') heq
    exact (hfar j).not_gt hj

end BorderedFloer.Isotopy
