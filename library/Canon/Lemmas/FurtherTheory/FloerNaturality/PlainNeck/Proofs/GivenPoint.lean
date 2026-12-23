/-
A point of stabilisation in general position.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.PlainNeck.Proofs.ConfinedDiscs
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.Proofs.ModelSetup

/-!
# Points of stabilisation in general position

Let a path have finitely many discs of index one up to translation between some generators, and no
non-constant ones of lower index.  Off a finite set every point outside the circles is met by these
discs in finitely many tuples of distinct points without a further marked point.  Such a point, with
a small coordinate, is a point of stabilisation.

## Main results

* `FurtherTheory.FloerNaturality.isShrunkCoordinate_div`: coordinates shrunk from one.
* `FurtherTheory.FloerNaturality.exists_finite_crossings`: the crossing tuples of a given point.
* `FurtherTheory.FloerNaturality.exists_guard`: a small coordinate and an open set about the
  basepoints that avoid given tuples.
* `FurtherTheory.FloerNaturality.exists_stabSetup_of_point`: the point of stabilisation.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer

open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherTheory.FloerNaturality

open FloerAnalysis FloerAnalysis.Stab FloerAnalysis.Degeneration

/-- A coordinate can be shrunk into a neighbourhood of its centre. -/
theorem exists_isShrunkCoordinate_subset {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [RiemannSurface X] (c₀ : BoundaryCoordinates X 1) (h₀ : (c₀.coord 0).target = ball 0 4)
    {U : Set X} (hU : U ∈ 𝓝 (c₀.point 0)) :
    ∃ (c : BoundaryCoordinates X 1) (l : ℝ), IsShrunkCoordinate c c₀ l ∧
      c.point 0 = c₀.point 0 ∧ (c.coord 0).source ⊆ U := by
  have hmem : (0 : ℂ) ∈ (c₀.coord 0).target := by
    rw [h₀]
    exact mem_ball_self (by norm_num)
  have hsymm : (c₀.coord 0).symm 0 = c₀.point 0 := by
    rw [← c₀.coord_point 0]
    exact (c₀.coord 0).left_inv (c₀.point_mem 0)
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1
    ((c₀.coord 0).continuousAt_symm hmem |>.preimage_mem_nhds (hsymm.symm ▸ hU))
  obtain ⟨c, hc, hp⟩ := exists_isShrunkCoordinate c₀ h₀ (l := min 1 (r / 4))
    (lt_min one_pos (by positivity)) (min_le_left _ _)
  refine ⟨c, _, hc, hp, fun x hx => ?_⟩
  obtain ⟨hx₀, hlt⟩ := (hc.mem_source x).1 hx
  have hx' : c₀.coord 0 x ∈ ball (0 : ℂ) r := mem_ball_zero_iff.2
    (hlt.trans_le (by linarith [min_le_right 1 (r / 4)]))
  exact (c₀.coord 0).left_inv hx₀ ▸ hrU hx'

/-- Of two coordinates shrunk from one the smaller is shrunk from the larger. -/
theorem isShrunkCoordinate_div {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [RiemannSurface X] {c c₀ c₁ : BoundaryCoordinates X 1} {l l₁ : ℝ}
    (h : IsShrunkCoordinate c c₁ l) (h₀ : IsShrunkCoordinate c₀ c₁ l₁) (hl : l ≤ l₁) :
    IsShrunkCoordinate c c₀ (l / l₁) := by
  have hl₁ := h₀.pos
  have hnorm : ∀ x ∈ (c₀.coord 0).source, ‖c₁.coord 0 x‖ = l₁ * ‖c₀.coord 0 x‖ := fun x hx => by
    rw [h₀.coord_eq x hx, norm_mul, Complex.norm_real, Real.norm_of_nonneg hl₁.le]
  have hsub : ∀ x ∈ (c.coord 0).source, x ∈ (c₀.coord 0).source := fun x hx => by
    obtain ⟨hx₁, hlt⟩ := (h.mem_source x).1 hx
    exact (h₀.mem_source x).2 ⟨hx₁, by linarith⟩
  refine ⟨div_pos h.pos hl₁, (div_le_one hl₁).2 hl, h.target, h₀.target, fun x => ?_,
    fun x hx => ?_⟩
  · rw [← mul_div_assoc, lt_div_iff₀' hl₁]
    refine ⟨fun hx => ⟨hsub x hx, hnorm x (hsub x hx) ▸ ((h.mem_source x).1 hx).2⟩,
      fun ⟨hx, hlt⟩ => (h.mem_source x).2 ⟨((h₀.mem_source x).1 hx).1, (hnorm x hx).trans_lt hlt⟩⟩
  · have hl₁' : (l₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hl₁.ne'
    rw [Complex.ofReal_div, div_mul_eq_mul_div, eq_div_iff hl₁', mul_comm,
      ← h₀.coord_eq x (hsub x hx), h.coord_eq x hx]

variable {D : PointedDiagram} {A : AnalyticData D} {J : MinusContinuation.DiagramPath D}
  {G : Set D.Generator}

/-- **Crossing tuples at given points.**  Off a finite set the discs of index at most one between
generators of `G` meet the divisor of a point off the circles in finitely many tuples, of distinct
points and without a further marked point. -/
theorem exists_finite_crossings (hJ : A.IsPath J)
    (hfin : ∀ x ∈ G, ∀ y ∈ G, Finite (Disc D.lower D.upper J x y))
    (hone : ∀ x ∈ G, ∀ y ∈ G, ∀ (φ : Cls D.lower D.upper x y) (μ : ℤ),
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        x.1 y.1 φ, (∃ z z', u z ≠ u z') → 1 ≤ μ) :
    ∃ F : Set D.Surface, F.Finite ∧ ∀ p ∉ F, p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) →
      (∀ x : SymmetricProductSpace D.Surface D.d, p ∈ points x → x ∈ A.nearDiagonal) →
      ∃ X : Finset (SymmetricProductSpace D.Surface D.d),
        (∀ ξ ∈ X, p ∈ points ξ ∧ (points ξ).Nodup ∧ ∀ a ∈ points ξ, a ∉ A.marked) ∧
        ∀ x ∈ G, ∀ y ∈ G, ∀ (φ : Cls D.lower D.upper x y) (μ : ℤ),
          IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ → μ ≤ 1 →
          ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
            (torus (range ∘ D.upper)) x.1 y.1 φ, (∃ z z', u z ≠ u z') →
          ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), p ∈ points (stripForm u z) →
            stripForm u z ∈ X := by
  classical
  obtain ⟨-, ⟨hBf, hBoff, hV, hdiag, hdiv, -, -⟩, -⟩ := A.exists_isNearlySymmetric
  -- the finitely many orbits and their representatives
  let Orb := Σ x : G, Σ y : G, Disc D.lower D.upper J x.1 y.1
  have : Finite D.Generator := D.finite_generator
  have (x y : G) : Finite (Disc D.lower D.upper J x.1 y.1) := hfin x.1 x.2 y.1 y.2
  have : Finite Orb := inferInstance
  choose rep hrep horb using fun O : Orb => O.2.2.2.2
  have hhol : ∀ O, Bubble.IsHolomorphicIn A.nearDiagonal (rep O) := fun O =>
    .of_mem_moduliSpace (fun s hs => hJ.2.1 s hs) (hrep O)
  have hmoff : ∀ q ∈ A.marked, (∀ k, q ∉ (range ∘ D.lower) k) ∧ ∀ k, q ∉ (range ∘ D.upper) k :=
    fun q hq => ⟨fun k hk => disjoint_left.1 hBoff hq (mem_iUnion.2 ⟨k, Or.inl hk⟩),
      fun k hk => disjoint_left.1 hBoff hq (mem_iUnion.2 ⟨k, Or.inr hk⟩)⟩
  refine ⟨(⋃ O, ⋃ ζ ∈ {ζ ∈ ball (0 : ℂ) 1 | ¬ (points (diskExtension (rep O) ζ)).Nodup},
      {q | q ∈ points (diskExtension (rep O) ζ)}) ∪
    ⋃ O, ⋃ b ∈ A.marked, ⋃ ξ ∈ {ξ ∈ range (rep O) | b ∈ points ξ}, {q | q ∈ points ξ},
    (finite_iUnion fun O => (finite_diagonalPreimage hV hdiag (fun s hs => hJ.2.1 s hs)
      (A.disjoint_closure.mono_left subset_closure) (hrep O)).biUnion
        fun ζ _ => Multiset.finite_toSet _).union
    (finite_iUnion fun O => hBf.biUnion fun b hb => (finite_crossing_tuples hV (hmoff b hb).1
      (hmoff b hb).2 (fun t ⟨j, hj⟩ => hdiv ⟨t, ⟨j, hj ▸ hb⟩, rfl⟩) (hrep O).2.1
      (hhol O)).1.biUnion fun ξ _ => Multiset.finite_toSet _), fun p hp hpoff hpV => ?_⟩
  obtain ⟨hpa, hpb⟩ := notMem_of_mem_offCurves hpoff
  -- the crossing tuples
  have hcr := fun O : Orb => finite_crossing_tuples hV hpa hpb
    (fun t ⟨j, hj⟩ => hpV _ (mem_points_mk.2 ⟨j, hj⟩)) (hrep O).2.1 (hhol O)
  have hXf : (⋃ O, {ξ ∈ range (rep O) | p ∈ points ξ}).Finite := finite_iUnion fun O => (hcr O).1
  refine ⟨hXf.toFinset, fun ξ hξ => ?_, fun x hx y hy φ μ hμ hμ1 u hu hne z hz hpu => ?_⟩
  · obtain ⟨O, hξu, hpξ⟩ := mem_iUnion.1 (hXf.mem_toFinset.1 hξ)
    refine ⟨hpξ, ?_, fun a ha haB => hp (Or.inr (mem_iUnion.2
      ⟨O, mem_biUnion haB (mem_biUnion ⟨hξu, ha⟩ hpξ)⟩))⟩
    obtain ⟨ζ, hζ, rfl⟩ := (hcr O).2 ξ hξu hpξ
    by_contra hnd
    exact hp (Or.inl (mem_iUnion.2 ⟨O, mem_biUnion ⟨hζ, hnd⟩ hpξ⟩))
  · obtain rfl : μ = 1 := le_antisymm hμ1 (hone x hx y hy φ μ hμ u hu hne)
    let O : Orb := ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨φ, hμ⟩, {v | IsTranslate u v}, u, hu, rfl⟩
    obtain ⟨c, hc, he⟩ := (show IsTranslate (rep O) u from
      (horb O).subset (IsTranslate.refl u)).exists_eq_comp_diskTranslation
    have hb : HeegaardFloer.stripMap (Complex.equivRealProdCLM.symm z) ∈ closedBall (0 : ℂ) 1 :=
      StripDisc.stripMap_mem_closedBall (by rw [StripDisc.re_equivRealProdCLM_symm]; exact hz.1)
    refine hXf.mem_toFinset.2 (mem_iUnion.2 ⟨O, ⟨diskTranslation c hc ⟨_, hb⟩, ?_⟩, hpu⟩)
    rw [StripDisc.stripForm_eq, diskExtension, dif_pos hb]
    exact (DFunLike.congr_fun he _).symm

/-- **A guard at a given point.**  For finitely many tuples without marked points a coordinate off
the basepoints has a smaller one whose disc meets them at most at its centre, with an open set about
the basepoints whose closure avoids the disc and the tuples. -/
theorem exists_guard (A : AnalyticData D) (c₀ : BoundaryCoordinates D.Surface 1)
    (h₀ : (c₀.coord 0).target = ball 0 4) (hw : c₀.point 0 ∉ range D.w)
    {X : Finset (SymmetricProductSpace D.Surface D.d)}
    (hX : ∀ ξ ∈ X, ∀ a ∈ points ξ, a ∉ A.marked) :
    ∃ (c : BoundaryCoordinates D.Surface 1) (l : ℝ) (G : Set D.Surface),
      IsShrunkCoordinate c c₀ l ∧ c.point 0 = c₀.point 0 ∧
      (∀ ξ ∈ X, ∀ a ∈ points ξ, a ∈ (c.coord 0).source → a = c.point 0) ∧ IsOpen G ∧
      range D.w ⊆ G ∧
      (∀ x : SymmetricProductSpace D.Surface D.d, (∃ a ∈ points x, a ∈ G) → x ∈ A.nearDiagonal) ∧
      Disjoint (closure G) (c.coord 0).source ∧ ∀ ξ ∈ X, ∀ a ∈ points ξ, a ∉ closure G := by
  have := SmoothEmbedding.isManifold_real D.Surface
  have : LocallyCompactSpace D.Surface := ChartedSpace.locallyCompactSpace ℂ D.Surface
  obtain ⟨-, ⟨-, -, hV, -, hdiv, -, -⟩, -⟩ := A.exists_isNearlySymmetric
  set p := c₀.point 0 with hp
  let others : Set D.Surface := (⋃ ξ ∈ X, {q | q ∈ points ξ}) \ {p}
  have hof : others.Finite :=
    (X.finite_toSet.biUnion fun ξ _ => Multiset.finite_toSet _).sdiff
  -- the open set about all basepoints
  choose W hWo hwW hWV using fun i => exists_isOpen_divisor_subset hV (w := D.w i)
    fun t ⟨j, hj⟩ => hdiv ⟨t, ⟨j, hj ▸ A.w_mem i⟩, rfl⟩
  have hwo : ∀ i, D.w i ∉ others ∪ {p} := by
    rintro i (⟨hq, -⟩ | hq)
    · obtain ⟨ξ, hξ, hq'⟩ := mem_iUnion₂.1 hq
      exact hX ξ hξ _ hq' (A.w_mem i)
    · exact hw ⟨i, hq⟩
  obtain ⟨L, hLc, hwL, hL⟩ := exists_compact_between (finite_range D.w).isCompact
    ((isOpen_iUnion hWo).inter (hof.union (finite_singleton p)).isClosed.isOpen_compl)
    (range_subset_iff.2 fun i => ⟨mem_iUnion.2 ⟨i, hwW i⟩, hwo i⟩)
  have hLU : closure (interior L) ⊆ L := hLc.isClosed.closure_subset_iff.2 interior_subset
  obtain ⟨c, l, hc, hcp, hcU⟩ := exists_isShrunkCoordinate_subset c₀ h₀
    ((hof.isClosed.union isClosed_closure).isOpen_compl.mem_nhds
      (show p ∈ (others ∪ closure (interior L))ᶜ from fun h => h.elim (fun h => h.2 rfl)
        fun h => (hL (hLU h)).2 (Or.inr rfl)))
  refine ⟨c, l, interior L, hc, hcp, fun ξ hξ a ha hac => ?_, isOpen_interior, hwL, ?_,
    disjoint_left.2 fun q hq hqc => hcU hqc (Or.inr hq), fun ξ hξ a ha haU => ?_⟩
  · by_contra hap
    exact hcU hac (Or.inl ⟨mem_biUnion hξ ha, fun h => hap (h.trans hcp.symm)⟩)
  · rintro x ⟨a, hax, ha⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hL (interior_subset ha)).1
    exact hWV i x ⟨a, hax, hi⟩
  · obtain ⟨-, hn⟩ := hL (hLU haU)
    by_cases hap : a = p
    · exact hn (Or.inr hap)
    · exact hn (Or.inl ⟨mem_biUnion hξ ha, hap⟩)

/-- A disc off a set lies in the component of its centre. -/
theorem source_subset_connectedComponentIn {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [RiemannSurface X] {c : BoundaryCoordinates X 1} (hc : (c.coord 0).target = ball 0 4)
    {F : Set X} (hF : (c.coord 0).source ⊆ F) {q : X} (hq : c.point 0 ∈ connectedComponentIn F q) :
    (c.coord 0).source ⊆ connectedComponentIn F q := by
  have hconn : IsPreconnected (c.coord 0).source := by
    rw [← (c.coord 0).symm_image_target_eq_source, hc]
    exact (convex_ball _ _).isPreconnected.image _ (hc ▸ (c.coord 0).continuousOn_symm)
  rw [connectedComponentIn_eq hq]
  exact hconn.subset_connectedComponentIn (c.point_mem 0) hF

/-- **A setup at a given point.**  A point of the region of a basepoint with a coordinate away from
the circles and the basepoints, and finitely many tuples of distinct points, one of them the given
point and none marked, form a point of stabilisation with a smaller coordinate. -/
theorem exists_stabSetup_of_point
    (hJ : haveI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
      A.IsPath J ∧ D.IsMinusRegular 3 J)
    (c₀ : BoundaryCoordinates D.Surface 1) (h₀ : (c₀.coord 0).target = ball 0 4)
    (hdis : Disjoint (c₀.coord 0).source
      (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)) {i₀ : Fin D.k}
    (hreg : c₀.point 0 ∈
      connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ D.upper)) (D.w i₀))
    (hnear : ∀ x : SymmetricProductSpace D.Surface D.d,
      (∃ a ∈ points x, a ∈ (c₀.coord 0).source) → x ∈ A.nearDiagonal)
    (X : Finset (SymmetricProductSpace D.Surface D.d))
    (hX : ∀ ξ ∈ X, c₀.point 0 ∈ points ξ ∧ (points ξ).Nodup ∧ ∀ a ∈ points ξ, a ∉ A.marked) :
    ∃ (S : StabSetup D A J) (l : ℝ), IsShrunkCoordinate S.coord c₀ l ∧
      S.coord.point 0 = c₀.point 0 ∧ S.crossings = X ∧ S.index = i₀ := by
  obtain ⟨c, l, G, hc, hcp, hXc, hGo, hwG, hGV, hGc, hXG⟩ := exists_guard A c₀ h₀
    (fun h => disjoint_left.1 hdis (c₀.point_mem 0) (Or.inr h)) fun ξ hξ => (hX ξ hξ).2.2
  have hsub : (c.coord 0).source ⊆ (c₀.coord 0).source := fun x hx => ((hc.mem_source x).1 hx).1
  exact ⟨{
    coord := c
    crossings := X
    target := hc.target
    index := i₀
    level := ((-1 : ℤ) : WithTop ℤ)
    good := hJ
    disjoint := hdis.mono_left hsub
    source_subset := source_subset_connectedComponentIn hc.target
      (fun q hq h => disjoint_left.1 hdis (hsub hq) (Or.inl h)) (hcp ▸ hreg)
    mem_nearDiagonal := fun x ⟨a, ha, hac⟩ => hnear x ⟨a, ha, hsub hac⟩
    points_crossing := fun ξ hξ => ⟨hcp ▸ (hX ξ hξ).1, (hX ξ hξ).2.1, hXc ξ hξ⟩
    notMem_marked := fun ξ hξ a ha _ => (hX ξ hξ).2.2 a ha
    guard := G
    isOpen_guard := hGo
    range_w_subset_guard := hwG
    guard_nearDiagonal := hGV
    disjoint_guard := hGc
    notMem_guard := hXG
    mem_crossings := fun x y φ μ _ _ hlevel u hu => by
      -- discs have non-negative multiplicities, so none has level `-1`
      obtain ⟨n, hn, -⟩ := existsUnique_mult φ (D.w_notMem i₀)
      have h := WithTop.coe_le_coe.1 (hlevel n hn)
      have h' := GLUA.isClassMultiplicity_nonneg A.toNearlySymmetricData hJ.1 hu (D.w_notMem i₀) hn
      omega }, l, hc, hcp, rfl, rfl⟩

end FurtherTheory.FloerNaturality

end
