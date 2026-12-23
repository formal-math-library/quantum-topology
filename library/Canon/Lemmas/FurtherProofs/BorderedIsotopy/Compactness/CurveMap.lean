/-
The tautological maps of twisted curves with bounded multiplicities.
-/
import Canon.Lemmas.BorderedFloer.Strips.Compactness.Convergence
import Canon.Lemmas.BorderedFloer.Strips.Generic.Translate
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Adjunction.BoundaryFibres
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Ramification.Basic
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Translate
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.TupleFamily

/-!
# Tautological maps of twisted curves

Where the parts of a twisted curve over a disc have small images, the tuples of its tautological map
at nearby points are matched closely, as for the curves of the diagram.

## Main definitions

* `BorderedFloer.Isotopy.IsCurveMap`: the tautological maps of curves with bounded multiplicities.

## Main results

* `BorderedFloer.Isotopy.IsCurveMap.translate_of_eq`: translates.
* `BorderedFloer.Isotopy.isMatched_map_of_image_small`,
  `BorderedFloer.Isotopy.isMatched_of_image_small`: small images give matched tuples.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer Metric FloerAnalysis BorderedRiemannSurface

noncomputable section

namespace BorderedFloer.Isotopy

open Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} (H : TwistedDiagram Z)

/-- The map is the tautological map of an embedded twisted curve none of whose multiplicities
exceeds `M`. -/
def IsCurveMap (J : H.StructureFamily) (x y : H.Generator)
    (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) (M : ℕ)
    (w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)) : Prop :=
  ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 2) X)
    (Pm Pp E : Set X) (u : X → H.Surface) (v : X → ℂ) (n : H.Surface → ℤ),
    H.IsCurve J x y ρs Pm Pp E u v ∧ H.IsDomain Pm Pp u v n ∧
      (∀ a ∉ H.alphaSet ∪ H.betaSet, n a ≤ M) ∧ IsTautological H.1 Pm Pp u v w

variable {H} {J : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
  {G : Type*} [NormedAddCommGroup G] {e : H.Surface → G}

/-- Inside there are no punctures. -/
theorem IsCurveData.notMem_of_mem_interior {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 2) X] {Pm Pp E : Set X} {u : X → H.Surface} {v : X → ℂ}
    (h : IsCurveData H J x y ρs Pm Pp E u v) {q : X} (hq : q ∈ (𝓡∂ 2).interior X) :
    q ∉ Pm ∪ Pp ∪ E :=
  fun hP => disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary hq (h.punctures.2.1 hP)

/-- The windings of a translate. -/
theorem TwistedDiagram.IsDomain.translate {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 2) X] {Pm Pp E : Set X} {u : X → H.Surface} {v : X → ℂ}
    {n : H.Surface → ℤ} (hn : H.IsDomain Pm Pp u v n)
    (h : IsSimpleCurve H J x y ρs Pm Pp E u v) (r : ℝ) :
    H.IsDomain Pm Pp u (fun q => v q + r * Complex.I) n := by
  have : T2Space H.Surface := RiemannSurface.toT2Space
  obtain ⟨w, hw, hwn⟩ := hn
  refine ⟨_, by simpa using hw.translate (-r), fun a ha => hasWindingAt_translate (hwn a ha)
    (fun z hz hza => ha ?_) (-r)⟩
  rcases le_total 0 z.re with h0 | h0
  · exact .inl ((h.points_mem hw hz).1 h0 a hza)
  · exact .inr ((h.points_mem hw hz).2 h0 a hza)

/-- **Translates.**  The translate of the tautological map of a curve, for any twist that is moved
with it. -/
theorem IsCurveMap.translate_of_eq {H : AnalyticBorderedDiagram Z} {T T' : Twist H}
    {c : IsConnected (H.alphaSet ∪ T.support)ᶜ ∧
      IsConnected ({H.puncture} ∪ H.betaSet ∪ T.support)ᶜ}
    {c' : IsConnected (H.alphaSet ∪ T'.support)ᶜ ∧
      IsConnected ({H.puncture} ∪ H.betaSet ∪ T'.support)ᶜ}
    {f : ∀ a ∈ H.alphaSet, a ∈ T.bot 0 '' H.betaSet → a ∉ T.support}
    {f' : ∀ a ∈ H.alphaSet, a ∈ T'.bot 0 '' H.betaSet → a ∉ T'.support}
    {J : H.StructureFamily} {x y : H.Generator} {M : ℕ}
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hw : IsCurveMap ⟨H, T, c, f⟩ J x y ρs M w) {τ : ℝ} (hT : ∀ z, T' (z - τ * Complex.I) = T z) :
    IsCurveMap ⟨H, T', c', f'⟩ J x y ρs M (translate τ w) := by
  obtain ⟨X, _, _, Pm, Pp, E, u, v, n, h, hn, hM, hwT⟩ := hw
  exact ⟨X, _, _, Pm, Pp, E, u, _, n, h.translate_of_eq (r := -τ) fun z => by
    rw [← hT z]
    congr 1
    push_cast
    ring, hn.translate (isSimpleCurve_of_isCurve h) (-τ), hM, hwT.translate τ⟩

/-- The translate of a tautological map for the shifted twist. -/
theorem IsCurveMap.translate {M : ℕ}
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hw : IsCurveMap H J x y ρs M w) (τ : ℝ) :
    IsCurveMap (H.shift (-τ)) J x y ρs M (FloerAnalysis.translate τ w) :=
  hw.translate_of_eq fun z => by simp [Twist.shift]

/-- Where a continuous family of maps takes the parts of a curve over the disc about a point to
small sets, it takes the tuples at nearby points to closely matched ones. -/
theorem isMatched_map_of_image_small {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 2) X] {Pm Pp E : Set X} {u : X → H.Surface} {v : X → ℂ}
    (h : H.IsCurve J x y ρs Pm Pp E u v)
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hT : IsTautological H.1 Pm Pp u v w) (he : Continuous e) {Φ : ℂ × H.Surface → H.Surface}
    (hΦ : Continuous Φ) {δ ε : ℝ} (hδ : 0 < δ) {p : ℝ × ℝ} (hp : p ∈ closedStrip)
    (hsmall : ∀ P : Set X, IsPreconnected P → P ⊆ (𝓡∂ 2).interior X →
      MapsTo v P (ball (p.1 + p.2 * Complex.I) δ) → ∀ q ∈ P, ∀ r ∈ P,
        dist (e (Φ (v q, u q))) (e (Φ (v r, u r))) ≤ ε)
    {p' : ℝ × ℝ} (hp' : p' ∈ closedStrip) (hpp : dist p p' < δ / 4) :
    IsMatched e ε
      (SymmetricProductSpace.map (fun a => Φ (p.1 + p.2 * Complex.I, a)) (stripForm w p))
      (SymmetricProductSpace.map (fun a => Φ (p'.1 + p'.2 * Complex.I, a)) (stripForm w p')) := by
  have := h.source.1
  have := h.source.2
  have hc := isSimpleCurve_of_isCurve h
  have hv := hc.isStripMap
  obtain ⟨B₁, hB₁, hsheet⟩ := hv.exists_sheets
  rw [hc.ncard_bot] at hsheet
  obtain ⟨B₂, hB₂, hfib⟩ := hT
  set ι : ℝ × ℝ → ℂ := fun q => q.1 + q.2 * Complex.I with hι
  have hιre : ∀ q, (ι q).re = q.1 := fun q => by simp [hι]
  have hιinj : Function.Injective ι := fun q q' h => Prod.ext
    (by simpa [hι] using congrArg Complex.re h) (by simpa [hι] using congrArg Complex.im h)
  set O : Set ℂ := (ball (ι p) δ ∩ {z | z.re ∈ Ioo (0 : ℝ) 1}) \ (B₁ ∪ ι '' B₂)
  have hBfin : (B₁ ∪ ι '' B₂).Finite := hB₁.union (hB₂.image ι)
  have hbase : IsOpen (ball (ι p) δ ∩ {z : ℂ | z.re ∈ Ioo (0 : ℝ) 1}) :=
    isOpen_ball.inter (isOpen_Ioo.preimage Complex.continuous_re)
  have hOo : IsOpen O := hbase.sdiff hBfin.isClosed
  have hOc : IsPreconnected O := SurfaceHomogeneous.isPreconnected_diff_finite hbase
    (((convex_ball _ _).inter ((convex_halfSpace_gt Complex.reLm.isLinear 0).inter
      (convex_halfSpace_lt Complex.reLm.isLinear 1))).isPreconnected) hBfin
  -- over `O` the tuple consists of the distinct values on the fibre
  have hnodup : ∀ q : ℝ × ℝ, ι q ∈ O →
      (SymmetricProductSpace.points (stripForm w q)).Nodup ∧
        ∀ a, a ∈ SymmetricProductSpace.points (stripForm w q) ↔
          ∃ r, r ∉ Pm ∪ Pp ∧ v r = ι q ∧ u r = a := fun q hq => by
    have hre : q.1 ∈ Ioo (0 : ℝ) 1 := hιre q ▸ hq.1.2
    obtain ⟨s, hs, hsw⟩ := hfib q (fun h' => hq.2 (.inr ⟨q, h', rfl⟩)) hre
    refine ⟨?_, fun a => ?_⟩
    · rw [hsw]
      refine (Finset.nodup _).map_on fun a ha b hb hab => ?_
      obtain ⟨ha1, ha2⟩ := (hs a).1 ha
      obtain ⟨hb1, hb2⟩ := (hs b).1 hb
      have hE : ∀ r, r ∉ Pm ∪ Pp → v r = ι q → r ∈ (Pm ∪ Pp ∪ E)ᶜ := fun r hr hvr hmem => by
        rcases hmem with hmem | hmem
        · exact hr hmem
        · have h1 := hc.re_east hmem
          rw [hvr, hιre] at h1
          exact hre.2.ne h1
      exact h.embedded (hE a ha1 ha2) (hE b hb1 hb2) (Prod.ext hab (ha2.trans hb2.symm))
    · rw [hsw]
      simp only [Multiset.mem_map, Finset.mem_val, hs]
      exact ⟨fun ⟨r, ⟨h1, h2⟩, h3⟩ => ⟨r, h1, h2, h3⟩, fun ⟨r, h1, h2, h3⟩ => ⟨r, ⟨h1, h2⟩, h3⟩⟩
  set F : ℝ × ℝ → SymmetricProductSpace H.Surface H.genus := fun q =>
    SymmetricProductSpace.map (fun a => Φ (ι q, a)) (stripForm w q)
  have key : ∀ q q' : ℝ × ℝ, ι q ∈ O → ι q' ∈ O → IsMatched e ε (F q) (F q') := by
    intro q q' hq hq'
    obtain ⟨γ, hγ⟩ := ((hOo.isConnected_iff_isPathConnected).1 ⟨⟨_, hq⟩, hOc⟩).joinedIn _ hq _ hq'
    set π : ℝ → ℝ × ℝ := fun t => ((γ.extend t).re, (γ.extend t).im)
    have hπι : ∀ t, ι (π t) = γ.extend t := fun t => by simp [hι, π]
    have hπO : ∀ t, ι (π t) ∈ O := fun t => by
      rw [hπι]
      obtain ⟨t', ht'⟩ : γ.extend t ∈ range γ := γ.extend_range ▸ mem_range_self t
      exact ht' ▸ hγ t'
    have hπc : Continuous π := (Complex.continuous_re.comp γ.continuous_extend).prodMk
      (Complex.continuous_im.comp γ.continuous_extend)
    have hF : ContinuousOn (fun t => stripForm w (π t)) (Icc 0 1) :=
      (StripDisc.continuousOn_stripForm w).comp hπc.continuousOn fun t _ =>
        ⟨Ioo_subset_Icc_self (hιre (π t) ▸ (hπO t).1.2), mem_univ _⟩
    obtain ⟨P₀, hP₀⟩ := SymmetricProductSpace.mk_surjective (stripForm w (π 0))
    obtain ⟨T, hTc, -, hTmk⟩ := SymmetricProductSpace.exists_continuousOn_ordering
      (convex_Icc (0 : ℝ) 1) hF (fun t _ => (hnodup _ (hπO t)).1)
      (left_mem_Icc.2 zero_le_one) hP₀
    have hπ01 : π 0 = q ∧ π 1 = q' :=
      ⟨hιinj ((hπι 0).trans γ.extend_zero), hιinj ((hπι 1).trans γ.extend_one)⟩
    have hmk : ∀ t ∈ Icc (0 : ℝ) 1,
        SymmetricProductSpace.mk (fun i => Φ (ι (π t), T t i)) = F (π t) := fun t ht => by
      simp only [F, ← hTmk t ht, SymmetricProductSpace.map_mk]
      rfl
    refine ⟨_, _, (hmk 0 (left_mem_Icc.2 zero_le_one)).trans (by rw [hπ01.1]),
      (hmk 1 (right_mem_Icc.2 zero_le_one)).trans (by rw [hπ01.2]), fun i => ?_⟩
    -- the points over the path with these values form a continuous path
    have : Nonempty X := ⟨(((hnodup _ (hπO 0)).2 (T 0 i)).1
      (by rw [← hTmk 0 (left_mem_Icc.2 zero_le_one), SymmetricProductSpace.mem_points_mk]
          exact ⟨i, rfl⟩)).choose⟩
    choose! L hL using fun t (ht : t ∈ Icc (0 : ℝ) 1) => ((hnodup _ (hπO t)).2 (T t i)).1
      (by rw [← hTmk t ht, SymmetricProductSpace.mem_points_mk]; exact ⟨i, rfl⟩)
    have hLc : ContinuousOn L (Icc 0 1) := fun t ht => by
      obtain ⟨r, hr, ch, φ, hs⟩ := hsheet (ι (π t)) (hπO t).1.2 fun h' => (hπO t).2 (.inl h')
      set σ : Fin H.genus → ℂ → X := fun j z => insideParam (ch j) (φ j z)
      have hσc : ∀ j, ∀ z ∈ ball (ι (π t)) r, ContinuousAt (σ j) z := fun j z hz =>
        (continuousAt_insideParam (hs.mem_insideTarget j z hz).2).comp
          ((hs.differentiableOn j).differentiableAt (isOpen_ball.mem_nhds hz)).continuousAt
      have hσi : ∀ j, ∀ z ∈ ball (ι (π t)) r, σ j z ∈ (𝓡∂ 2).interior X := fun j z hz =>
        insideParam_mem_interior (hs.chart j) (hs.mem_insideTarget j z hz)
      have hσn : ∀ j, ∀ z ∈ ball (ι (π t)) r, σ j z ∉ Pm ∪ Pp := fun j z hz hp' =>
        hc.notMem_of_mem_interior (hσi j z hz) (.inl hp')
      obtain ⟨hLn, hLv, hLu⟩ := hL t ht
      obtain ⟨j, hj⟩ := hs.fibre _ (mem_ball_self hr) _ hLn hLv
      have hιπ : Continuous fun s => ι (π s) := by simp only [hπι]; exact γ.continuous_extend
      have hev : ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] t, L s = σ j (ι (π s)) := by
        have hball : ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] t, ι (π s) ∈ ball (ι (π t)) r :=
          nhdsWithin_le_nhds (hιπ.continuousAt.eventually (ball_mem_nhds _ hr))
        -- the other sheets have other values
        have hne : ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] t, ∀ j', σ j' (ι (π t)) ≠ σ j (ι (π t)) →
            u (σ j' (ι (π s))) ≠ T s i := by
          refine eventually_all.2 fun j' => ?_
          by_cases hjj : σ j' (ι (π t)) = σ j (ι (π t))
          · exact Eventually.of_forall fun _ h' => absurd hjj h'
          have h1 : Tendsto (fun s => (u (σ j' (ι (π s))), T s i)) (𝓝[Icc (0 : ℝ) 1] t)
              (𝓝 (u (σ j' (ι (π t))), T t i)) :=
            (((h.continuous.1.continuousAt.comp (hσc j' _ (mem_ball_self hr))).tendsto.comp
              (hιπ.continuousAt.mono_left nhdsWithin_le_nhds)).prodMk_nhds
              (((continuous_apply i).continuousAt.comp_continuousWithinAt (hTc t ht))))
          have h2 : u (σ j' (ι (π t))) ≠ T t i := fun h' => hjj <| by
            show σ j' (ι (π t)) = insideParam (ch j) (φ j (ι (π t)))
            rw [← hj]
            have hmem : ∀ r', r' ∉ Pm ∪ Pp → v r' = ι (π t) → r' ∈ (Pm ∪ Pp ∪ E)ᶜ :=
              fun r' hr' hvr hh => by
              rcases hh with hh | hh
              · exact hr' hh
              · have h3 := hc.re_east hh
                rw [hvr] at h3
                exact (hπO t).1.2.2.ne h3
            exact h.embedded (hmem _ (hσn j' _ (mem_ball_self hr))
              (hs.section_eq j' _ (mem_ball_self hr))) (hmem _ hLn hLv)
              (Prod.ext (h'.trans hLu.symm)
                ((hs.section_eq j' _ (mem_ball_self hr)).trans hLv.symm))
          exact (h1.eventually (isClosed_diagonal.isOpen_compl.mem_nhds h2)).mono
            fun s hs' _ he' => hs' he'
        filter_upwards [hball, hne, self_mem_nhdsWithin] with s hs1 hs2 hs3
        obtain ⟨hn', hv', hu'⟩ := hL s hs3
        obtain ⟨j', hj'⟩ := hs.fibre _ hs1 _ hn' hv'
        by_cases hjj : σ j' (ι (π t)) = σ j (ι (π t))
        · obtain ⟨W, -, hWd, hWm⟩ := hs.separated
          obtain rfl : j' = j := by
            by_contra hne'
            exact disjoint_left.1 (hWd hne') (hWm j' _ (mem_ball_self hr))
              (show σ j' (ι (π t)) ∈ W j from hjj ▸ hWm j _ (mem_ball_self hr))
          exact hj'
        · exact absurd (hu' ▸ congrArg u hj'.symm) (hs2 j' hjj)
      refine (((hσc j _ (mem_ball_self hr)).comp (f := fun s => ι (π s))
        hιπ.continuousAt).continuousWithinAt).congr_of_eventuallyEq hev hj
    have hLi : ∀ t ∈ Icc (0 : ℝ) 1, L t ∈ (𝓡∂ 2).interior X := fun t ht => by
      obtain ⟨hLn, hLv, -⟩ := hL t ht
      rw [← (𝓡∂ 2).compl_boundary]
      intro hb
      rcases hv.boundary _ hb hLn with h' | h' <;> rw [hLv] at h'
      · exact (hπO t).1.2.1.ne' h'
      · exact (hπO t).1.2.2.ne h'
    have := hsmall (L '' Icc 0 1) (isPreconnected_Icc.image _ hLc)
      (image_subset_iff.2 hLi) (mapsTo_image_iff.2 fun t ht => by
        rw [Function.comp_apply, (hL t ht).2.1]
        exact (hπO t).1.1)
      _ (mem_image_of_mem _ (left_mem_Icc.2 zero_le_one))
      _ (mem_image_of_mem _ (right_mem_Icc.2 zero_le_one))
    rwa [(hL 0 (left_mem_Icc.2 zero_le_one)).2.2, (hL 1 (right_mem_Icc.2 zero_le_one)).2.2,
      (hL 0 (left_mem_Icc.2 zero_le_one)).2.1, (hL 1 (right_mem_Icc.2 zero_le_one)).2.1] at this
  -- both points are limits of points over `O`
  set D : Set (ℝ × ℝ) := closedStrip ∩ ι ⁻¹' O
  have hcl : ∀ q ∈ closedStrip, dist p q < δ / 4 → q ∈ closure D := fun q hq hqd => by
    rw [mem_closure_iff_nhds]
    intro U hU
    obtain ⟨η, hη, hηU⟩ := Metric.mem_nhds_iff.1 hU
    set η' := min η (δ / 4)
    have hη' : 0 < η' := lt_min hη (by positivity)
    obtain ⟨q', ⟨hq1, hq2⟩, hqB⟩ : ((ball q η' ∩ Ioo (0 : ℝ) 1 ×ˢ univ) \
        ι ⁻¹' (B₁ ∪ ι '' B₂)).Nonempty := by
      have hop : IsOpen (ball q η' ∩ Ioo (0 : ℝ) 1 ×ˢ univ) :=
        isOpen_ball.inter (isOpen_Ioo.prod isOpen_univ)
      have hne : (ball q η' ∩ Ioo (0 : ℝ) 1 ×ˢ univ).Nonempty := by
        have : q ∈ closure (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := by
          rw [closure_prod_eq, closure_Ioo zero_ne_one, closure_univ]
          exact hq
        exact mem_closure_iff_nhds.1 this _ (ball_mem_nhds q hη')
      exact ((infinite_of_mem_nhds hne.some (hop.mem_nhds hne.some_mem)).sdiff
        (hBfin.preimage hιinj.injOn)).nonempty
    refine ⟨q', hηU (ball_subset_ball (min_le_left _ _) hq1),
      ⟨⟨Ioo_subset_Icc_self hq2.1, mem_univ _⟩, ⟨mem_ball.2 ?_, by
        show (ι q').re ∈ Ioo (0 : ℝ) 1
        rw [hιre]
        exact hq2.1⟩, hqB⟩⟩
    have h1 : dist q' p < δ / 2 := by
      have := dist_triangle q' q p
      rw [dist_comm q p] at this
      linarith [mem_ball.1 hq1, min_le_right η (δ / 4)]
    rw [dist_eq_norm,
      show ι q' - ι p = ((q'.1 - p.1 : ℝ) : ℂ) + ((q'.2 - p.2 : ℝ) : ℂ) * Complex.I by
      simp [hι]; ring]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real]
    have h2 := Prod.dist_eq (x := q') (y := p)
    simp only [Real.dist_eq] at h2
    have h3 : |q'.1 - p.1| ≤ dist q' p := h2 ▸ le_max_left _ _
    have h4 : |q'.2 - p.2| ≤ dist q' p := h2 ▸ le_max_right _ _
    simp only [Real.norm_eq_abs]
    linarith
  have hp0 := hcl p hp (by rw [dist_self]; positivity)
  have hp1 := hcl p' hp' hpp
  have hF : ContinuousOn F closedStrip :=
    (SymmetricProductSpace.continuous_map_family hΦ).comp_continuousOn (f := fun q =>
      (ι q, stripForm w q)) (((Complex.continuous_ofReal.comp continuous_fst).add
        ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)).continuousOn.prodMk
          (StripDisc.continuousOn_stripForm w))
  have hcont : ContinuousOn (fun r : (ℝ × ℝ) × (ℝ × ℝ) => (F r.1, F r.2))
      (closedStrip ×ˢ closedStrip) :=
    (hF.comp continuousOn_fst fun r hr => hr.1).prodMk (hF.comp continuousOn_snd fun r hr => hr.2)
  have := ((hcont (p, p') ⟨hp, hp'⟩).mono (Set.prod_mono inter_subset_left inter_subset_left :
    D ×ˢ D ⊆ _)).mem_closure_image (by rw [closure_prod_eq]; exact ⟨hp0, hp1⟩)
  refine (isClosed_setOf_isMatched he ε).closure_subset_iff.2 ?_ this
  rintro _ ⟨r, hr, rfl⟩
  exact key r.1 r.2 hr.1.2 hr.2.2

/-- Where the parts of a curve over the disc about a point have small image, the tuples at nearby
points are matched closely. -/
theorem isMatched_of_image_small {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 2) X] {Pm Pp E : Set X} {u : X → H.Surface} {v : X → ℂ}
    (h : H.IsCurve J x y ρs Pm Pp E u v)
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hT : IsTautological H.1 Pm Pp u v w) (he : Continuous e) {δ ε : ℝ} (hδ : 0 < δ)
    {p : ℝ × ℝ} (hp : p ∈ closedStrip)
    (hsmall : ∀ P : Set X, IsPreconnected P → P ⊆ (𝓡∂ 2).interior X →
      MapsTo v P (ball (p.1 + p.2 * Complex.I) δ) → ∀ q ∈ P, ∀ r ∈ P, dist (e (u q)) (e (u r)) ≤ ε)
    {p' : ℝ × ℝ} (hp' : p' ∈ closedStrip) (hpp : dist p p' < δ / 4) :
    IsMatched e ε (stripForm w p) (stripForm w p') := by
  simpa only [SymmetricProductSpace.map_id'] using
    isMatched_map_of_image_small h hT he continuous_snd hδ hp hsmall hp' hpp

end BorderedFloer.Isotopy
