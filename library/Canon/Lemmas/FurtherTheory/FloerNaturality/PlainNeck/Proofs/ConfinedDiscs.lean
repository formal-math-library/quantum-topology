/-
The discs of long necks between generators with bounded domains are confined.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.PlainNeck.Proofs.NeckBounds
import Canon.Lemmas.FurtherTheory.FloerNaturality.PlainNeck.Proofs.NeckStrips
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.Proofs.NeckTurns

/-!
# The discs of a long neck are confined

Let the domains of index at most one between generators of `G` be bounded, and let the discs of such
index meet the centre of the neck only in the crossing tuples of the setup.  Along necks whose
parameters tend to zero the outer parts of such discs of the models tend to a disc of the diagram
with their index and multiplicity, which takes up all their crossings near the centre.  So, with one
radius for all short parameters, the discs are confined: at each time one point is in the torus,
near the cross, and the others keep a distance from the centre, or the time is in a small square
about a crossing.

Nothing is asked of generators outside `G`, so the statement serves one structure of a diagram that
is strongly admissible for that structure only.

## Main definitions

* `FurtherTheory.FloerNaturality.SeesCrossings S G`: the crossing tuples of the setup.

## Main results

* `FurtherTheory.FloerNaturality.exists_frequently_isConfinedStrip`: sequences of discs.
* `FurtherTheory.FloerNaturality.exists_eventually_isConfinedStrip`: the discs of all short necks.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer MeasureTheory

open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace FurtherTheory.FloerNaturality

open FloerAnalysis FloerAnalysis.Stab FurtherProofs.NeckTriangles

variable {D : PointedDiagram} {A : AnalyticData D} {J : MinusContinuation.DiagramPath D}

/-- The crossing tuples of the setup are all tuples with a point at its centre that are taken by
non-constant discs of index at most one between generators of `G`. -/
def SeesCrossings (S : StabSetup D A J) (G : Set D.Generator) : Prop :=
  ∀ x ∈ G, ∀ y ∈ G,
    ∀ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1) (μ : ℤ),
    IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ → μ ≤ 1 →
    ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      x.1 y.1 φ, (∃ z z', u z ≠ u z') →
    ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), S.coord.point 0 ∈ points (stripForm u z) →
      stripForm u z ∈ S.crossings

variable {S : StabSetup D A J} {G : Set D.Generator} {B : ℝ} {K : ℝ≥0} {χ : AngleTorus → ℝ}
  {O O' : Set (SymmetricProductSpace D.Surface D.d)}

/-- The generators have no point in the disc of the setup. -/
theorem notMem_source_of_generator (S : StabSetup D A J) (g : D.Generator) {a : D.Surface}
    (ha : a ∈ points g.1) : a ∉ (S.coord.coord 0).source := fun hs => by
  obtain ⟨p, hp, hpx⟩ := g.2.1
  rw [← hpx] at ha
  obtain ⟨j, rfl⟩ := mem_points_mk.1 ha
  obtain ⟨s, hs'⟩ := hp j
  exact disjoint_left.1 S.disjoint hs (Or.inl (Or.inl (mem_iUnion.2 ⟨j, s, hs'⟩)))

/-- **Some disc of a sequence is confined**, with one radius for infinitely many members. -/
theorem exists_frequently_isConfinedStrip (hk1 : D.k = 1) (hcr : SeesCrossings S G)
    (hχ : ∀ e ∈ crossNbhd (3 / 2), χ e = 1) (hO : IsOpen O') (hξ : ∀ ξ ∈ S.crossings, ξ ∈ O')
    {x y : D.Generator} (hx : x ∈ G) (hy : y ∈ G) {k : Fin D.k → ℕ} {M : ℕ} {t δ ε : ℕ → ℝ}
    (ht : Tendsto t atTop (𝓝 0)) (hδ0 : ∀ n, 0 < δ n) (hδ : Tendsto δ atTop (𝓝 0))
    (hε : ∀ n, ε n < Real.pi / 4) (U : ∀ n, NeckDisc S B K χ O x y k M (t n) (δ n) (ε n))
    {μ : ℕ → ℤ} (hμ1 : ∀ n, μ n ≤ 1)
    (hμ : ∀ n, IsMaslovIndex (range ∘ (modelDiagram D (U n).c (U n).target (U n).disjoint).lower)
      (range ∘ (modelDiagram D (U n).c (U n).target (U n).disjoint).upper) (U n).class' (μ n))
    (hmult : ∀ n, ∀ p ∈ (oldMap (U n).c).source,
      p ∈ connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ D.upper)) (D.w S.index) →
      IsClassMultiplicity (range ∘ (modelDiagram D (U n).c (U n).target (U n).disjoint).lower)
        (range ∘ (modelDiagram D (U n).c (U n).target (U n).disjoint).upper) (oldMap (U n).c p)
        (U n).class' (k S.index)) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 4 ∧ ∃ᶠ n in atTop,
      IsConfinedStrip S.coord O' (t n) r (U n).c (U n).β (stripForm (U n).disc) := by
  classical
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  have : Subsingleton (Fin D.k) := Fin.subsingleton_iff_le_one.2 hk1.le
  have hv := fun n => isNeckStrip_neckDisc (U n) hχ (hε n) (hmult n)
  rcases Nat.eq_zero_or_pos (k S.index) with h0 | hk
  · exact ⟨1 / 4, by norm_num, le_rfl, Frequently.of_forall fun n =>
      (hv n).isConfinedStrip_of_count_eq_zero h0 (fun a ha => notMem_source_of_generator S x ha)
        (fun a ha => notMem_source_of_generator S y ha) O'⟩
  obtain ⟨N, e, T⟩ := A.exists_isStripTarget
  have he := T.isClosedEmbedding.isEmbedding.isInducing
  obtain ⟨ψ, m, c, B', w, p, hψ, hgap, hwin, hp, hp0, hp1, hchain, hindex⟩ :=
    S.exists_index_chain hk1 hχ T hδ0 hδ U μ hμ
  have ht' : Tendsto (t ∘ ψ) atTop (𝓝 0) := ht.comp hψ.tendsto_atTop
  have hcirc : Disjoint (S.coord.coord 0).source
      (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper) :=
    S.disjoint.mono_right fun z hz => Or.inl hz
  -- an annulus in the region of the basepoint
  set W₀ : Set D.Surface := (S.coord.coord 0).source ∩
    S.coord.coord 0 ⁻¹' {ζ : ℂ | 0 < ‖ζ‖ ∧ ‖ζ‖ < 2} with hW₀
  have hW₀o : IsOpen W₀ := (S.coord.coord 0).isOpen_inter_preimage
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const))
  have hW₀ne : W₀.Nonempty := by
    have hζ : (1 : ℂ) ∈ (S.coord.coord 0).target := by
      rw [S.target, mem_ball_zero_iff]
      norm_num
    refine ⟨_, (S.coord.coord 0).map_target hζ, ?_⟩
    rw [mem_preimage, (S.coord.coord 0).right_inv hζ]
    norm_num
  obtain ⟨-, hpos, hfull⟩ := PointedDiagram.chain_count_of_index S.good.1 S.good.2 he
    (W₀ := fun _ => W₀) (fun _ => hW₀o) (fun _ => hW₀ne)
    (fun i q hq => by rw [Subsingleton.elim i S.index]; exact S.source_subset hq.1)
    (fun _ q hq s ⟨j, hj⟩ => S.mem_nearDiagonal _ ⟨q, mem_points_mk.2 ⟨j, hj⟩, hq.1⟩)
    (Z := fun n => (U (ψ n)).centre) (δ := fun n => 2 * δ (ψ n))
    (O := fun n => (U (ψ n)).offSquares) (v := fun n => (U (ψ n)).outer)
    (fun n z hz i => lt_of_lt_of_le
        (lt_mul_of_one_lt_left (hδ0 (ψ n)) one_lt_two : δ (ψ n) < 2 * δ (ψ n))
      (not_lt.1 fun h => hz.2 (mem_iUnion.2 ⟨i, mem_ball.2 h⟩)))
    (fun n => (U (ψ n)).isStripSolution_outer hχ) (x := x) (y := y) (k := k)
    (fun i q hq => by
      rw [Subsingleton.elim i S.index]
      exact (eventually_ncard_outerPart_le (fun n => hv (ψ n)) ht' (fun n => hδ0 (ψ n)) hq.1
        hq.2.1 hq.2.2).mono fun n ⟨h1, h2, h3⟩ => ⟨h2.subset h1, (ncard_le_ncard h1 h2).trans h3⟩)
    hgap hwin hp hp0 hp1 hchain fun u φ ν n hu hug hν hn => by
      choose hW hcls using fun j => (⟨(hu j).2.1, (hu j).2.2.1⟩ :
        ∃ hW, Quot.mk _ ⟨u j, hW⟩ = φ j)
      obtain ⟨i, hi⟩ := (hindex u hW ν (fun j => n j S.index) hug
        (fun j => (hcls j).symm ▸ hν j) fun j => (hcls j).symm ▸ hn j S.index).exists
      rw [Fintype.sum_subsingleton _ S.index, Fintype.sum_subsingleton _ S.index]
      exact hi.symm.trans_le (sub_le_sub (hμ1 (ψ i)) le_rfl)
  obtain rfl := hpos ((Nat.succ_le_of_lt hk).trans
    (Finset.single_le_sum (fun i _ => Nat.zero_le (k i)) (Finset.mem_univ S.index)))
  obtain ⟨u, φ, hu, hne, hug, hφ, hφk⟩ := (hfull 0).1
  obtain ⟨hw, hlim, havoid⟩ := hwin 0
  have hφp : IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (S.coord.point 0) φ
      (k S.index) := by
    have hq := S.source_subset (S.coord.point_mem 0)
    obtain ⟨f, hf⟩ := exists_isDomain φ
    exact (hf _ (connectedComponentIn_subset _ _ hq) _).2
      (((hf _ (D.w_notMem S.index) _).1 (hφk S.index)).trans (hf.eq_of_mem_connectedComponentIn
        (fun i => (D.isClosed_circles i).1) (fun i => (D.isClosed_circles i).2)
        (D.w_notMem S.index) hq).symm)
  obtain ⟨r, hr, hr4, hev⟩ := exists_confined_of_window S.good.1 hcirc S.mem_nearDiagonal
    (fun n => hv (ψ n)) ht' (fun n => hδ0 (ψ n)) he hw hlim havoid hu hug hφp S.target hO
    fun z hz hzp => by
      have hξz := hcr x hx y hy φ 1 hφ le_rfl u hu hne z hz (by rwa [hug z hz])
      rw [hug z hz] at hξz
      exact ⟨hξ _ hξz, (S.points_crossing _ hξz).2⟩
  exact ⟨r, hr, hr4, fun h => (hev.and (hψ.tendsto_atTop.eventually h)).exists.elim
    fun n hn => hn.2 hn.1⟩

/-- **The discs of long necks are confined**: the discs of index at most one between generators of
`G`, with one radius for all short parameters. -/
theorem exists_eventually_isConfinedStrip (S : StabSetup D A J) (hk1 : D.k = 1) {N : ℕ}
    (h : HasLowDomainBound D G N) (hcr : SeesCrossings S G) (B : ℝ) (K : ℝ≥0)
    (hχ : ∀ e ∈ crossNbhd (3 / 2), χ e = 1) (O : Set (SymmetricProductSpace D.Surface D.d))
    (hO : IsOpen O') (hξ : ∀ ξ ∈ S.crossings, ξ ∈ O') :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 4 ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ (c : BoundaryCoordinates D.Surface 1)
      (hc : (c.coord 0).target = ball 0 4)
      (hdis : Disjoint (c.coord 0).source
        (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w))
      (β : ℂ → ℝ) (A' : AnalyticData (modelDiagram D c hc hdis))
      (J' : MinusContinuation.DiagramPath (modelDiagram D c hc hdis))
      (Θ : OpenPartialHomeomorph (SymmetricProductSpace (D.Surface ⊕ AngleTorus) (D.d + 1))
        (SymmetricProductSpace (ModelSurface c) (D.d + 1))),
      IsNeckModel S B K χ O t c hc hdis β A' J' Θ →
      ∀ x ∈ G, ∀ y ∈ G, ∀ (φ : WhitneyClass (torus (range ∘ (modelDiagram D c hc hdis).lower))
          (torus (range ∘ (modelDiagram D c hc hdis).upper))
          (modelGenerator hc hdis x).1 (modelGenerator hc hdis y).1) (μ : ℤ),
        IsMaslovIndex (range ∘ (modelDiagram D c hc hdis).lower)
          (range ∘ (modelDiagram D c hc hdis).upper) φ μ → μ ≤ 1 →
        ∀ u ∈ moduliSpace 𝓘(ℝ, Fin (modelDiagram D c hc hdis).d → ℂ) J'
          (torus (range ∘ (modelDiagram D c hc hdis).lower))
          (torus (range ∘ (modelDiagram D c hc hdis).upper))
          (modelGenerator hc hdis x).1 (modelGenerator hc hdis y).1 φ,
          IsConfinedStrip S.coord O' t r c β (stripForm u) := by
  classical
  have : Finite D.Generator := D.finite_generator
  have : Subsingleton (Fin D.k) := Fin.subsingleton_iff_le_one.2 hk1.le
  have key : ∀ (x y : D.Generator) (k : Fin (N + 1)), ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 4 ∧
      ∀ᶠ t : ℝ in 𝓝[>] 0, x ∈ G → y ∈ G → ∀ (c : BoundaryCoordinates D.Surface 1)
        (hc : (c.coord 0).target = ball 0 4)
        (hdis : Disjoint (c.coord 0).source
          (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w))
        (β : ℂ → ℝ) (A' : AnalyticData (modelDiagram D c hc hdis))
        (J' : MinusContinuation.DiagramPath (modelDiagram D c hc hdis))
        (Θ : OpenPartialHomeomorph (SymmetricProductSpace (D.Surface ⊕ AngleTorus) (D.d + 1))
          (SymmetricProductSpace (ModelSurface c) (D.d + 1))),
        IsNeckModel S B K χ O t c hc hdis β A' J' Θ →
        ∀ (φ : WhitneyClass (torus (range ∘ (modelDiagram D c hc hdis).lower))
            (torus (range ∘ (modelDiagram D c hc hdis).upper))
            (modelGenerator hc hdis x).1 (modelGenerator hc hdis y).1) (μ : ℤ),
          IsMaslovIndex (range ∘ (modelDiagram D c hc hdis).lower)
            (range ∘ (modelDiagram D c hc hdis).upper) φ μ → μ ≤ 1 →
          (∀ p ∈ (oldMap c).source,
            p ∈ connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ D.upper))
              (D.w S.index) →
            IsClassMultiplicity (range ∘ (modelDiagram D c hc hdis).lower)
              (range ∘ (modelDiagram D c hc hdis).upper) (oldMap c p) φ (k : ℕ)) →
          ∀ u ∈ moduliSpace 𝓘(ℝ, Fin (modelDiagram D c hc hdis).d → ℂ) J'
            (torus (range ∘ (modelDiagram D c hc hdis).lower))
            (torus (range ∘ (modelDiagram D c hc hdis).upper))
            (modelGenerator hc hdis x).1 (modelGenerator hc hdis y).1 φ,
            IsConfinedStrip S.coord O' t r c β (stripForm u) := by
    intro x y k
    by_contra hbad
    have hseq : ∀ n : ℕ, ∃ (t : ℝ) (μ : ℤ), t < 1 / ((n : ℝ) + 4) ∧ 0 < t ∧ x ∈ G ∧ y ∈ G ∧
        μ ≤ 1 ∧ ∃ U : NeckDisc S B K χ O x y (fun _ => (k : ℕ)) N t (1 / ((n : ℝ) + 4))
            (1 / ((n : ℝ) + 4)),
          IsMaslovIndex (range ∘ (modelDiagram D U.c U.target U.disjoint).lower)
            (range ∘ (modelDiagram D U.c U.target U.disjoint).upper) U.class' μ ∧
          (∀ p ∈ (oldMap U.c).source,
            p ∈ connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ D.upper))
              (D.w S.index) →
            IsClassMultiplicity (range ∘ (modelDiagram D U.c U.target U.disjoint).lower)
              (range ∘ (modelDiagram D U.c U.target U.disjoint).upper) (oldMap U.c p) U.class'
              (k : ℕ)) ∧
          ¬ IsConfinedStrip S.coord O' t (1 / ((n : ℝ) + 4)) U.c U.β (stripForm U.disc) := by
      intro n
      have hn : (0 : ℝ) < 1 / ((n : ℝ) + 4) := by positivity
      have hn4 : 1 / ((n : ℝ) + 4) ≤ 1 / 4 := by
        gcongr
        exact le_add_of_nonneg_left (Nat.cast_nonneg _)
      have hb := fun h => hbad ⟨_, hn, hn4, h⟩
      by_contra hG
      obtain ⟨t, hbt, ⟨ht1, ht0⟩, ht⟩ := ((Filter.not_eventually.1 hb).and_eventually
        ((((eventually_lt_nhds hn).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin).and
          (eventually_neck_bounds S h B K χ O k hn hn))).exists
      simp only [not_forall] at hbt
      obtain ⟨hx, hy, c, hc, hdis, β, A', J', Θ, hM, φ, μ, hμ, hμ1, hmult, u, hu, hnot⟩ := hbt
      obtain ⟨harea, ⟨F, hFc, hF, hFd⟩, Z, hZ⟩ :=
        ht c hc hdis β A' J' Θ hM x hx y hy φ μ hμ hμ1 hmult u hu
      have hw : ∀ i, IsClassMultiplicity (range ∘ (modelDiagram D c hc hdis).lower)
          (range ∘ (modelDiagram D c hc hdis).upper) (oldMap c (D.w i)) φ (k : ℕ) := fun i => by
        rw [Subsingleton.elim i S.index]
        exact hmult _ (oldPiece_source_subset c (mem_oldPiece_source c hc
          ((notMem_coord_source D c hdis).2.2 S.index))) (mem_connectedComponentIn (D.w_notMem _))
      exact hG ⟨t, μ, ht1, ht0, hx, hy, hμ1,
        ⟨c, hc, hdis, β, A', J', Θ, hM, φ, hw, u, hu, harea, F, hFc, hF, hFd, Z, hZ⟩,
        hμ, hmult, hnot⟩
    choose t μ ht1 ht0 hx hy hμ1 U hμ hmult hnot using hseq
    have hlim : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 4)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    obtain ⟨r, hr, -, hfreq⟩ := exists_frequently_isConfinedStrip hk1 hcr hχ hO hξ (hx 0) (hy 0)
      (squeeze_zero (fun n => (ht0 n).le) (fun n => (ht1 n).le) hlim) (fun n => by positivity) hlim
      (fun n => by
        have : 1 / ((n : ℝ) + 4) ≤ 1 / 4 := by
          gcongr
          exact le_add_of_nonneg_left (Nat.cast_nonneg _)
        linarith [Real.pi_gt_three]) U hμ1 hμ hmult
    obtain ⟨n, hn, hrn⟩ := (hfreq.and_eventually (hlim.eventually_le_const hr)).exists
    exact hnot n (hn.mono hrn)
  choose r hr hr4 hev using key
  have hle : ∀ {a : ℝ}, 0 < a → ∀ᶠ ρ : ℝ in 𝓝[>] 0, ρ ≤ a := fun ha =>
    (eventually_le_nhds ha).filter_mono nhdsWithin_le_nhds
  obtain ⟨ρ, ⟨hρ4, hρ⟩, hρ0⟩ := (((hle (by norm_num : (0 : ℝ) < 1 / 4)).and
    (eventually_all.2 fun x => eventually_all.2 fun y => eventually_all.2 fun k =>
      hle (hr x y k))).and self_mem_nhdsWithin).exists
  refine ⟨ρ, hρ0, hρ4, ?_⟩
  filter_upwards [eventually_all.2 fun x => eventually_all.2 fun y =>
    eventually_all.2 fun k => hev x y k] with t ht c hc hdis β A' J' Θ hM x hx y hy φ μ hμ hμ1 u hu
  obtain ⟨k, hk, hmult⟩ := (h.isClassMultiplicity hM.isPath hx hy hμ hμ1 hu).2 S.index
  exact (ht x y ⟨k, Nat.lt_succ_of_le hk⟩ hx hy c hc hdis β A' J' Θ hM φ μ hμ hμ1 hmult u hu).mono
    (hρ x y _)

end FurtherTheory.FloerNaturality

end
