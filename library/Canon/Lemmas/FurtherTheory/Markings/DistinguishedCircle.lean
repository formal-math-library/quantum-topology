/-
The choices of a first circle in a pair of pants of a standard marking.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.PantsRotation
import Canon.Lemmas.BordismPresentation.GenusZero.Planar.Piece
import Canon.Lemmas.BordismPresentation.Markings.PiecePush
import Canon.Lemmas.FurtherTheory.LegoGraph.ChartChange
import Canon.Lemmas.BordismPresentation.GenusZero.PantsParity

/-!
# The first circle of a pair of pants of a standard marking

A graph with one marked edge in a pair of pants orders its three circles.  A standard chart does
the same through the standard pair of pants, whose first circle is the left hole.  Here the
standard charts of one pair of pants of a seam marking are classified by their first circle: every
circle occurs, and two charts with one first circle differ by a map of the model which fixes the
three lowest points, keeps each standard seam and maps the triangle of seams into itself.  The
triangle is convex, so there the graph of one chart moves to that of the other with its ends held
fast: three seams determine the marked graph up to the cyclic choice of the marked edge.

## Main results

* `FurtherTheory.DistinguishedCircle.exists_chart_first`
* `FurtherTheory.DistinguishedCircle.exists_cyclic_change`
* `FurtherTheory.DistinguishedCircle.eqOn_vertices_of_first`
* `FurtherTheory.DistinguishedCircle.exists_graph_homotopy`
-/

open scoped Manifold ContDiff ComplexConjugate Topology
open Metric Set Filter
open Surface hiding holeCentre
open Surface.Planar BordismPresentation BordismPresentation.Markings
  BordismPresentation.GenusZero BordismPresentation.SeamOrientation

noncomputable section

namespace FurtherTheory.DistinguishedCircle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {X : ESurface I S} {M : Marking X} {φ φ' : ℂ → S}

/-- A standard seam lies in the open model with the three lowest points. -/
theorem seam_subset {s : Set ℂ} (hs : s ∈ standardSeams) :
    s ⊆ openHoledDisc 2 pantsHoles ∪ range corner := by
  rw [← PantsParity.range_edge] at hs
  obtain ⟨k, rfl⟩ := hs
  exact (edge_subset k).trans PantsParity.triangle_subset

/-- A standard seam is compact and connected. -/
theorem isCompact_seam {s : Set ℂ} (hs : s ∈ standardSeams) : IsCompact s ∧ IsPreconnected s := by
  have h : ∀ p q : ℂ, IsCompact (segment ℝ p q) ∧ IsPreconnected (segment ℝ p q) := fun p q => by
    rw [segment_eq_image_lineMap]
    exact ⟨isCompact_Icc.image AffineMap.lineMap_continuous,
      isPreconnected_Icc.image _ AffineMap.lineMap_continuous.continuousOn⟩
  simp only [standardSeams, mem_insert_iff, mem_singleton_iff] at hs
  rcases hs with rfl | rfl | rfl <;> exact h _ _

/-- The lowest point on a circle of a chart is the one distinguished point on its image. -/
theorem eq_vertex_of_mem (hφ : IsPieceChart X M.curves (M.points ∪ X.markedPoints) 2 pantsHoles φ)
    {C : Set ℂ} (hC : C ∈ circles 2 pantsHoles) {v : ℂ} (hv : v ∈ vertices 2 pantsHoles)
    (hvC : v ∈ C) {p : S} (hp : p ∈ M.points ∪ X.markedPoints) (hpC : p ∈ φ '' C) : p = φ v := by
  have hmem := hφ.2.2.2.2.2 hv
  have hin : φ v ∈ φ '' C := mem_image_of_mem φ hvC
  rcases (hφ.2.2.2.2.1 C hC).2 with hc | ⟨y, hy, he⟩
  · have key : ∀ q ∈ M.points ∪ X.markedPoints, q ∈ φ '' C → q ∈ M.points := fun q hq hqC =>
      hq.resolve_right fun h =>
        disjoint_left.1 (M.disjoint_boundary _ hc) hqC (X.markedPoints_subset h)
    exact (M.existsUnique_point _ hc).unique ⟨key p hp hpC, hpC⟩ ⟨key _ hmem hin, hin⟩
  · have key : ∀ q ∈ M.points ∪ X.markedPoints, q ∈ φ '' C →
        q ∈ X.markedPoints ∧ q ∈ connectedComponentIn (I.boundary S) y := fun q hq hqC =>
      ⟨hq.resolve_left fun h => by
        obtain ⟨c, hc, hqc⟩ := mem_sUnion.1 (M.points_subset h)
        exact disjoint_left.1 (M.disjoint_boundary c hc) hqc
          (connectedComponentIn_subset _ _ (he ▸ hqC)), he ▸ hqC⟩
    exact (X.existsUnique_markedPoint y hy).unique (key p hp hpC) (key _ hmem hin)

/-- Each of the three circles can be first: a standard chart can be turned so that the lowest
point of the left hole goes where it sent any given lowest point, and this only turns the
model. -/
theorem exists_chart_first (hφ : M.IsStandardChart φ) {v : ℂ}
    (hv : v ∈ vertices 2 pantsHoles) :
    ∃ σ : ℂ → ℂ, M.IsStandardChart (φ ∘ σ) ∧
      BijOn σ (openHoledDisc 2 pantsHoles) (openHoledDisc 2 pantsHoles) ∧ σ leftPoint = v := by
  obtain ⟨ρ, hc, hb, hbo, ho, h0, h1, h2, v0, v1, v2, hs⟩ := exists_pantsRotation
  have hCρ : ∀ C ∈ circles 2 pantsHoles, ρ '' C ∈ circles 2 pantsHoles := fun C hC => by
    rcases mem_pantsCircles.1 hC with rfl | rfl | rfl
    · exact h0 ▸ mem_pantsCircles.2 (Or.inr (Or.inr rfl))
    · exact h2 ▸ mem_pantsCircles.2 (Or.inl rfl)
    · exact h1 ▸ mem_pantsCircles.2 (Or.inr (Or.inl rfl))
  have hvρ : MapsTo ρ (vertices 2 pantsHoles) (vertices 2 pantsHoles) := by
    rw [PantsModel.vertices_eq]
    rintro z (rfl | rfl | rfl) <;> simp [v0, v1, v2]
  have hρ : ∀ {χ : ℂ → S}, M.IsStandardChart χ → M.IsStandardChart (χ ∘ ρ) :=
    fun hχ => isStandardChart_comp_symmetry hχ hc hb hbo ho hCρ hvρ hs
  rw [PantsModel.vertices_eq] at hv
  rcases hv with rfl | rfl | rfl
  · exact ⟨ρ, hρ hφ, hbo, v2⟩
  · exact ⟨id, hφ, bijOn_id _, rfl⟩
  · exact ⟨ρ ∘ ρ, hρ (hρ hφ), hbo.comp hbo, by simp [v2, v0]⟩

/-- Two standard charts of one pair of pants differ by a map of the model which turns its three
lowest points cyclically, carries the standard seams to the standard seams in the same way and is
positive on their triangle. -/
theorem exists_cyclic_change [FiniteDimensional ℝ E] (hφ : M.IsStandardChart φ)
    (hφ' : M.IsStandardChart φ')
    (he : φ' '' openHoledDisc 2 pantsHoles = φ '' openHoledDisc 2 pantsHoles) :
    ∃ (g : ℂ → ℂ) (j : Fin 3), ContinuousOn g (holedDisc 2 pantsHoles) ∧
      InjOn g (holedDisc 2 pantsHoles) ∧ EqOn (φ ∘ g) φ' (holedDisc 2 pantsHoles) ∧
      BijOn g (openHoledDisc 2 pantsHoles) (openHoledDisc 2 pantsHoles) ∧
      Positive g ∧ (∀ k, g (corner k) = corner (k + j)) ∧ ∀ k, g '' edge k = edge (k + j) := by
  obtain ⟨g, g', hgc, hgc', hm, hm', hl, hr, heq, ho⟩ := FurtherTheory.LegoGraph.exists_chartTransition hφ.1 hφ'.1 he.symm
  set K := holedDisc 2 pantsHoles
  set O := openHoledDisc 2 pantsHoles
  have hsubK : O ⊆ K := openHoledDisc_subset 2 _
  have hbO : BijOn g O O := by
    refine ⟨fun z hz => (ho z (hsubK hz)).2 hz, hl.injOn.mono hsubK, fun y hy => ?_⟩
    exact ⟨g' y, (ho _ (hm' (hsubK hy))).1 ((hr (hsubK hy)).symm ▸ hy), hr (hsubK hy)⟩
  have hvK : ∀ {v}, v ∈ vertices 2 pantsHoles → v ∈ K := fun hv =>
    PantsModel.carrier_eq.subset (PantsModel.vertices_subset hv).1
  have hgv : ∀ {v}, v ∈ vertices 2 pantsHoles → g v ∈ vertices 2 pantsHoles := by
    intro v hv
    obtain ⟨C, hC, hgC⟩ := (mem_pants_iff.1 (hm (hvK hv))).resolve_left fun h => by
      exact (PantsModel.vertices_subset hv).2
        (PantsModel.inner_eq ▸ (ho v (hvK hv)).1 h)
    obtain ⟨w, hw, hwC⟩ : ∃ w ∈ vertices 2 pantsHoles, w ∈ C := by
      rw [PantsModel.vertices_eq]
      rcases mem_pantsCircles.1 hC with rfl | rfl | rfl
      · exact ⟨outerPoint, by simp, by simp [outerPoint]⟩
      · exact ⟨leftPoint, by simp, by norm_num [leftPoint, Complex.norm_def, Complex.normSq_apply]⟩
      · exact ⟨rightPoint, by simp, by simp [rightPoint]⟩
    have hp : φ (g v) ∈ M.points ∪ X.markedPoints := by
      rw [show φ (g v) = φ' v from heq (hvK hv)]
      exact hφ'.1.2.2.2.2.2 hv
    have e := eq_vertex_of_mem hφ.1 hC hw hwC hp (mem_image_of_mem φ hgC)
    rwa [(hφ.1.2.2.2.2.1 C hC).1 hgC hwC e]
  have hK : ∀ {s}, s ∈ standardSeams → s ⊆ K := fun hs z hz => by
    rcases seam_subset hs hz with h | h
    · exact hsubK h
    · exact hvK (PantsParity.range_corner ▸ h)
  have hconn : ∀ {s}, s ∈ standardSeams → IsPreconnected s ∧ IsClosed s ∧ (s ∩ O).Nonempty := by
    intro s hs
    have h2 := (PantsModel.seams_subset isPantsSeams_standardSeams hs).2
    rw [PantsModel.inner_eq] at h2
    exact ⟨(isCompact_seam hs).2, (isCompact_seam hs).1.isClosed, h2⟩
  have hfin : (range corner).Finite := finite_range _
  have trap : ∀ {A s : Set ℂ}, IsPreconnected A → s ∈ standardSeams → (A ∩ (s ∩ O)).Nonempty →
      A ⊆ s ∪ range corner → A ⊆ s := by
    intro A s hA hs ⟨z, hzA, hzs, hzO⟩ hsub
    refine (isPreconnected_iff_subset_of_disjoint_closed.1 hA s (range corner \ s)
      (hconn hs).2.1 (hfin.sdiff.isClosed) (by rwa [union_sdiff_self]) ?_).resolve_right
      fun h => (h hzA).2 hzs
    simp
  have himg : ∀ {s}, s ∈ standardSeams → g '' s ∈ standardSeams := by
    intro s hs
    have hmem : φ' '' s ∈ seamsIn M.seams (φ '' O) := by
      rw [← he, hφ'.2]
      exact mem_image_of_mem _ hs
    rw [hφ.2] at hmem
    obtain ⟨t, ht, htm⟩ := hmem
    have e1 : φ '' (g '' s) = φ '' t := by
      rw [image_image]
      exact (image_congr fun z hz => heq (hK hs hz)).trans htm.symm
    have back : ∀ {a b : Set ℂ}, φ '' a = φ '' b → b ⊆ K → ∀ z ∈ a, z ∈ O → z ∈ b ∩ O := by
      intro a b e hb z hza hzO
      obtain ⟨y, hy, hyz⟩ := e.subset (mem_image_of_mem φ hza)
      have hyO : y ∈ O := mem_open_of_apply_mem hφ.1 (hb hy) (hyz ▸ mem_image_of_mem φ hzO)
      exact hφ.1.2.1 hyO hzO hyz ▸ ⟨hy, hyO⟩
    have hsub : g '' s ⊆ O ∪ range corner := by
      rintro _ ⟨z, hz, rfl⟩
      rcases seam_subset hs hz with h | h
      · exact Or.inl (hbO.mapsTo h)
      · exact Or.inr (PantsParity.range_corner ▸ hgv (PantsParity.range_corner ▸ h))
    have h1 : g '' s ⊆ t ∪ range corner := fun y hy => (hsub hy).imp
      (fun h => (back e1 (hK ht) y hy h).1) id
    have h2 : t ⊆ g '' s ∪ range corner := fun y hy => (seam_subset ht hy).imp
      (fun h => (back e1.symm ((hm.mono_left (hK hs)).image_subset) y hy h).1) id
    obtain ⟨z, hzs, hzO⟩ := (hconn hs).2.2
    have hgs := trap ((hconn hs).1.image g (hgc.mono (hK hs))) ht
      ⟨g z, mem_image_of_mem g hzs, back e1 (hK ht) _ (mem_image_of_mem g hzs) (hbO.mapsTo hzO)⟩
      h1
    have hclosed : IsClosed (g '' s) := by
      exact ((isCompact_seam hs).1.image_of_continuousOn (hgc.mono (hK hs))).isClosed
    have hts : t ⊆ g '' s := by
      obtain ⟨z, hzt, hzO⟩ := (hconn ht).2.2
      refine (isPreconnected_iff_subset_of_disjoint_closed.1 (hconn ht).1 (g '' s)
        (range corner \ g '' s) hclosed hfin.sdiff.isClosed (by rwa [union_sdiff_self])
        (by simp)).resolve_right fun h => (h hzt).2
          (back e1.symm ((hm.mono_left (hK hs)).image_subset) z hzt hzO).1
    exact hgs.antisymm hts ▸ ht
  have hfam : (fun s => g '' s) '' standardSeams = (fun s => id '' s) '' standardSeams := by
    rw [show (fun s : Set ℂ => id '' s) = id from funext fun s => image_id s, image_id]
    refine Set.eq_of_subset_of_ncard_le (image_subset_iff.2 fun s hs => himg hs) ?_
      (((Set.finite_singleton _).insert _).insert _)
    refine le_of_eq (Set.InjOn.ncard_image ?_).symm
    intro a ha b hb e
    exact hl.injOn.image_eq_image_iff (hK ha) (hK hb) |>.1 e
  have hor : ∀ z ∈ O, IsOrientationPreservingAt g z := by
    intro z hz
    have hopen : IsOpen (openHoledDisc 2 pantsHoles) :=
      PantsModel.inner_eq ▸ PantsModel.pants.isOpen_inner
    refine (Complex.isOrientationPreservingAt_or_conj hopen (hgc.mono hsubK) hbO.injOn
      hz).resolve_right fun h => ?_
    have h' : PreservesOrientationAt X.orientation (φ' ∘ conj) (conj z) := by
      have h2 := PreservesOrientationAt.comp_right (φ := φ) (g := g ∘ conj) (z := conj z)
        (by simpa using hφ.1.2.2.2.1 _ (hbO.mapsTo hz))
        ((h.conj Complex.conjCLE).congr (Eventually.of_forall fun w => by
          have e : Complex.conjCLE.symm w = conj w :=
            Complex.conjCLE.symm_apply_eq.2 (Complex.conj_conj w).symm
          simp [e]))
      refine h2.congr ?_
      have hnhds : ∀ᶠ w in 𝓝 (conj z), conj w ∈ O :=
        Complex.continuous_conj.continuousAt.eventually
          (by simpa using hopen.eventually_mem hz)
      exact hnhds.mono fun w hw => heq (hsubK hw)
    exact not_preservesOrientationAt_conj (hφ'.1.2.2.2.1 z hz) h'
  have htri : SeamOrientation.triangle ⊆ K := PantsParity.triangle_subset.trans
    (union_subset hsubK fun v hv => hvK (PantsParity.range_corner ▸ hv))
  have hcentre : centre ∈ O := by
    refine (PantsParity.triangle_subset centre_mem).resolve_right fun ⟨k, hk⟩ =>
      centre_notMem_edge (k + 1) (hk ▸ PantsParity.corner_mem_edge_iff.2 ?_)
    fin_cases k <;> decide
  have hpos : Positive g := positive_of_isOrientationPreservingAt (hgc.mono htri)
    (hl.injOn.mono htri) (hor _ hcentre)
  have hcorner : ∀ k, ∃ j, corner j = g (corner k) := fun k => by
    have := hgv (PantsParity.range_corner ▸ mem_range_self k)
    rwa [← PantsParity.range_corner] at this
  choose π hπ using hcorner
  have hπi : Function.Injective π := fun a b e => PantsParity.corner_injective <| hl.injOn
    (hvK (PantsParity.range_corner ▸ mem_range_self a))
    (hvK (PantsParity.range_corner ▸ mem_range_self b)) (by rw [← hπ, ← hπ, e])
  let σ : Equiv.Perm (Fin 3) := Equiv.ofBijective π (Finite.injective_iff_bijective.1 hπi)
  have hedge : ∀ k, g '' edge k = edge (σ k) := fun k => by
    simpa using PantsParity.edges_eq_of_seams (g' := g) (injOn_id _) σ
      (fun k => (hπ k).symm) hfam k
  have hdec : ∀ q : Equiv.Perm (Fin 3), (∃ i j, i ≠ j ∧ q = Equiv.swap i j) ∨
      ∃ j, ∀ k, q k = k + j := by decide
  rcases hdec σ with ⟨i, j, hij, hq⟩ | ⟨j, hq⟩
  · exact (not_positive_swap positive_id hpos hij fun k => by
      rw [hedge, hq, image_id]).elim
  · exact ⟨g, j, hgc, hl.injOn, heq, hbO, hpos,
      fun k => by rw [← hq, ← hπ]; rfl, fun k => by rw [hedge, hq]⟩

/-- The first circle determines the others: when the three circles of a pair of pants have three
distinguished points, two standard charts of it with one first point agree at the three lowest
points and on each standard seam as a set. -/
theorem eqOn_vertices_of_first [FiniteDimensional ℝ E] (hφ : M.IsStandardChart φ)
    (hφ' : M.IsStandardChart φ')
    (he : φ' '' openHoledDisc 2 pantsHoles = φ '' openHoledDisc 2 pantsHoles)
    (hfirst : φ' leftPoint = φ leftPoint) (hinj : InjOn φ (vertices 2 pantsHoles)) :
    EqOn φ' φ (vertices 2 pantsHoles) ∧
      ∀ s ∈ standardSeams, φ' '' s = φ '' s := by
  obtain ⟨g, j, -, -, heq, -, -, hc, hs⟩ := exists_cyclic_change hφ hφ' he
  have hv : ∀ k, corner k ∈ vertices 2 pantsHoles := fun k =>
    PantsParity.range_corner ▸ mem_range_self k
  have hvK : ∀ k, corner k ∈ holedDisc 2 pantsHoles := fun k =>
    PantsModel.carrier_eq ▸ (PantsModel.vertices_subset (hv k)).1
  have hj : j = 0 := by
    have h1 : φ (g (corner 0)) = φ (corner 0) := by
      rw [show φ (g (corner 0)) = φ' (corner 0) from heq (hvK 0)]
      exact hfirst
    rw [hc] at h1
    simpa using PantsParity.corner_injective (hinj (hv _) (hv _) h1)
  subst hj
  refine ⟨?_, fun s hs' => ?_⟩
  · rw [← PantsParity.range_corner]
    rintro _ ⟨k, rfl⟩
    simpa [hc] using (heq (hvK k)).symm
  · rw [← PantsParity.range_edge] at hs'
    obtain ⟨k, rfl⟩ := hs'
    have hsub : edge k ⊆ holedDisc 2 pantsHoles := fun z hz => by
      rcases PantsParity.triangle_subset (edge_subset k hz) with h | ⟨i, rfl⟩
      · exact openHoledDisc_subset 2 _ h
      · exact hvK i
    rw [← image_congr fun z hz => heq (hsub hz), image_comp, hs, add_zero]

/-- The loop of standard seams does not turn about a point outside their triangle. -/
theorem turns_point_of_notMem {z : ℂ} (hz : z ∉ SeamOrientation.triangle) :
    turns (fun u => point u - z) = 0 := by
  have hne : centre - z ≠ 0 := sub_ne_zero.2 fun e => hz (e ▸ centre_mem)
  rw [← turns_const hne]
  refine turns_eq_of_homotopy
    (fun p => toPlane ((1 - (p.1 : ℝ)) • ((gauge p.2)⁻¹ • (p.2 : ℂ))) - z)
    ((continuous_toPlane.comp ?_).sub continuous_const)
    (fun p e => hz (sub_eq_zero.1 e ▸ toPlane_smul_mem (unitInterval.symm p.1).2 p.2))
    (fun u => by simp [point]) fun u => by simp [centre]
  exact (by fun_prop : Continuous fun p : unitInterval × Circle => (1 - (p.1 : ℝ))).smul
    ((((continuous_gauge.comp continuous_subtype_val).inv₀ fun u : Circle =>
      (gauge_pos u.coe_ne_zero).ne').smul continuous_subtype_val).comp continuous_snd)

/-- A positive map which carries each standard seam onto a standard seam maps their triangle into
itself. -/
theorem mapsTo_triangle {g : ℂ → ℂ} (hg : Positive g)
    (hs : ∀ k, ∃ l, g '' edge k ⊆ edge l) :
    MapsTo g SeamOrientation.triangle SeamOrientation.triangle := by
  intro x hx
  by_contra hout
  have hmem : ∀ u, ∃ w, point w = g (point u) := fun u => by
    obtain ⟨k, hk⟩ := exists_form_eq_gauge (u : ℂ)
    obtain ⟨l, hl⟩ := hs k
    obtain ⟨w, -, hw⟩ := exists_point_eq (hl (mem_image_of_mem g (point_mem_edge hk)))
    exact ⟨w, hw⟩
  have hoff : ∀ u, g (point u) ≠ g x := fun u e => hout (by
    obtain ⟨w, hw⟩ := hmem u
    exact e ▸ hw ▸ point_mem_triangle w)
  have h1 : turns (fun u => g (point u) - g x) = 1 := by
    obtain ⟨w, hw, rfl⟩ := hx
    have hm : ∀ t : unitInterval, toPlane ((t : ℝ) • w) ∈ SeamOrientation.triangle := fun t =>
      mem_image_of_mem _ (by
        simp only [mem_ofPred_eq]
        rw [gauge_smul t.2.1]
        exact mul_le_one₀ t.2.2 (gauge_nonneg w) hw)
    rw [← hg.turns_centre]
    refine (turns_eq_of_homotopy (fun p => g (point p.2) - g (toPlane ((p.1 : ℝ) • w)))
      ((hg.continuous_loop.comp continuous_snd).sub (hg.continuousOn.comp_continuous
        (continuous_toPlane.comp (by fun_prop)) fun p => hm p.1)) (fun p e => ?_)
      (fun u => by simp [centre]) fun u => by simp).symm
    have h := congrArg ofPlane (hg.injOn (point_mem_triangle _) (hm _) (sub_eq_zero.1 e))
    simp only [point, ofPlane_toPlane] at h
    have hG := congrArg gauge h
    rw [gauge_point_eq, gauge_smul p.1.2.1] at hG
    have hw1 : gauge w ≤ 1 := hw
    have hp1 : (p.1 : ℝ) = 1 := by nlinarith [p.1.2.1, p.1.2.2]
    refine hoff p.2 ?_
    rw [point, h, hp1, one_smul]
  let e := (continuous_point.isClosedEmbedding injective_point).isEmbedding.toHomeomorph
  let τ : C(Circle, Circle) := ⟨fun u => e.symm ⟨_, hmem u⟩,
    e.symm.continuous.comp (hg.continuous_loop.subtype_mk hmem)⟩
  have hτ : ∀ u, point (τ u) = g (point u) := fun u =>
    congrArg Subtype.val (e.apply_symm_apply ⟨_, hmem u⟩)
  have hne : ∀ u, point u - g x ≠ 0 := fun u e' =>
    hout (sub_eq_zero.1 e' ▸ point_mem_triangle u)
  have h2 : turns (fun u => g (point u) - g x) =
      turns (fun u => point u - g x) * Circle.degree τ := by
    rw [← turns_comp (f := fun u => point u - g x) (continuous_point.sub continuous_const)
      hne τ]
    exact congrArg turns (funext fun u => by rw [Function.comp_apply, hτ])
  rw [h1, turns_point_of_notMem hout, zero_mul] at h2
  exact one_ne_zero h2

/-- In one pair of pants the marked graph depends on the seams and the first circle alone: a map
of the model which changes one standard chart to another and fixes the three lowest points moves
the segments from any point of the triangle of seams to those lowest points, inside the triangle
and holding their ends on the circles, back to these segments. -/
theorem exists_graph_homotopy {g : ℂ → ℂ} (hg : Positive g)
    (hc : ∀ k, g (corner k) = corner k) (hs : ∀ k, g '' edge k = edge k) {v : ℂ}
    (hv : v ∈ SeamOrientation.triangle) :
    ∃ F : Fin 3 → unitInterval × unitInterval → ℂ, ∀ k, Continuous (F k) ∧
      (∀ p, F k p ∈ SeamOrientation.triangle) ∧
      (∀ t : unitInterval, F k (0, t) = g (AffineMap.lineMap v (corner k) (t : ℝ))) ∧
      (∀ t : unitInterval, F k (1, t) = AffineMap.lineMap v (corner k) (t : ℝ)) ∧
      (∀ s, F k (s, 1) = corner k) ∧ ∀ s l, F k (s, 0) = F l (s, 0) := by
  have hconv : Convex ℝ SeamOrientation.triangle := by
    intro a ha b hb s t h0 h1 hst
    obtain ⟨a, ha', rfl⟩ := ha
    obtain ⟨b, hb', rfl⟩ := hb
    refine ⟨s • a + t • b, show SeamOrientation.gauge _ ≤ 1 from max_le ?_ (max_le ?_ ?_), ?_⟩
    iterate 3
      rw [form_add, form_smul, form_smul]
      exact (add_le_add (mul_le_mul_of_nonneg_left ((form_le_gauge _ a).trans ha') h0)
        (mul_le_mul_of_nonneg_left ((form_le_gauge _ b).trans hb') h1)).trans (by simp [hst])
    · apply Complex.ext <;> simp [toPlane] <;>
        (obtain rfl : t = 1 - s := (eq_sub_of_add_eq' hst)) <;> ring
  have hmem : ∀ (k : Fin 3) (t : unitInterval),
      AffineMap.lineMap v (corner k) (t : ℝ) ∈ SeamOrientation.triangle := fun k t => by
    have hk : corner k ∈ SeamOrientation.triangle := edge_subset (k + 1)
      (PantsParity.corner_mem_edge_iff.2 (by fin_cases k <;> decide))
    exact hconv.segment_subset hv hk
      (segment_eq_image_lineMap ℝ v (corner k) ▸ mem_image_of_mem _ t.2)
  refine ⟨fun k p => AffineMap.lineMap (g (AffineMap.lineMap v (corner k) (p.2 : ℝ)))
    (AffineMap.lineMap v (corner k) (p.2 : ℝ)) (p.1 : ℝ), fun k => ⟨?_, fun p => ?_,
      fun t => by simp, fun t => by simp, fun s => by simp [hc], fun s l => by simp⟩⟩
  · simp only [AffineMap.lineMap_apply_module]
    have hleg : Continuous fun p : unitInterval × unitInterval =>
        (1 - (p.2 : ℝ)) • v + (p.2 : ℝ) • corner k :=
      ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).smul
        continuous_const).add ((continuous_subtype_val.comp continuous_snd).smul continuous_const)
    have hs' : Continuous fun p : unitInterval × unitInterval => (p.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    refine ((continuous_const.sub hs').smul ?_).add (hs'.smul hleg)
    refine hg.continuousOn.comp_continuous hleg fun p => ?_
    simpa [AffineMap.lineMap_apply_module] using hmem k p.2
  · exact hconv.segment_subset (mapsTo_triangle hg (fun l => ⟨l, (hs l).subset⟩) (hmem k p.2))
      (hmem k p.2) (segment_eq_image_lineMap ℝ (g _) _ ▸ mem_image_of_mem _ p.1.2)

end FurtherTheory.DistinguishedCircle
