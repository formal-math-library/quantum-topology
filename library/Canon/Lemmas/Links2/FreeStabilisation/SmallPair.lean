/-
Small pairs of circles in a coordinate disc are free pairs, and the bigons between them.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Characters
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Handles.RegionCoordinates
import Canon.Lemmas.FloerAnalysis.Grid.TorusDiagram
import Canon.Lemmas.FloerAnalysis.Grid.TorusStates
import Canon.Lemmas.FloerAnalysis.LINK.FreeBigons
import Canon.Lemmas.Links2.AttachingCircles.Criteria
import Canon.Published2.FreeStabilisation.Generators

/-!
# Small pairs of circles

Two small circles in a holomorphic coordinate which meets no circle and no basepoint of a pointed
Heegaard diagram form a free pair.  Bigons without basepoints lead from their common point over `-1`
to the one over `1`, and not back.

## Main results

* `Published2.Links.FreeStabilisation.isFree_smallPair`: the small pair is free.
* `Published2.Links.FreeStabilisation.exists_isEmptyPolygon_smallPair`: a bigon.
* `Published2.Links.FreeStabilisation.not_isEmptyPolygon_smallPair`: there is none back.
-/

open Set Metric FloerAnalysis FloerAnalysis.Link HeegaardFloer Published2.FreeStabilisation

namespace Published2.Links.FreeStabilisation

variable {D : PointedDiagram}

/-- Some diagram has a generator and, next to a basepoint, a coordinate off the circles and the
basepoints. -/
theorem exists_coordinates_generator : ∃ (D : PointedDiagram) (c : BoundaryCoordinates D.Surface 1)
    (m : Fin D.k), (c.coord 0).target = ball 0 4 ∧ Disjoint (c.coord 0).source
      (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w) ∧
    c.point 0 ∈ connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ D.upper)) (D.w m) ∧
    Nonempty D.Generator := by
  let D := FloerAnalysis.Grid.torusDiagram ⟨1, Equiv.swap (0 : Fin 2) 1, by decide⟩ two_ne_zero
  obtain ⟨c, hc, hdis, hm⟩ :=
    FloerTheory.AbsoluteGrading.exists_regionCoordinates D ⟨0, DomainDetermines.one_le_k D⟩
  rw [iUnion_union_distrib] at hm
  exact ⟨D, c, _, hc, hdis, hm, ⟨FloerAnalysis.Grid.gridGenerators 2 1⟩⟩

/-- The new pair of circles whose lower circle misses the old upper circles, from its data. -/
abbrev pairOfData (P : BP.PairData D) : NewPair D where
  lower := P.a
  upper := P.b
  w := P.p
  lower_isPointedSet := (AttachingCircles.isPointedSet_diagram P.addPair).1
  upper_isPointedSet := (AttachingCircles.isPointedSet_diagram P.addPair).2
  transverse := P.addPair.transverse

variable {c : BoundaryCoordinates D.Surface 1} {τ l : ℝ} (hc : (c.coord 0).target = ball 0 4)
  (hdis : Disjoint (c.coord 0).source
    (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w))
  (h : IsFreeScale τ l)

/-- The small circles in a holomorphic coordinate off the circles and the basepoints of a diagram
form a free pair. -/
theorem isFree_smallPair : (pairOfData (freePairData hc hdis h)).IsFree := by
  refine ⟨(Nat.card_congr (Equiv.ofBijective _ (bijective_freeCommon hc hdis h))).symm.trans
    (Nat.card_eq_fintype_card.trans Fintype.card_bool), ?_⟩
  -- a closed disc in the coordinate which holds both circles
  obtain ⟨r, hr, hr4⟩ := exists_between (max_lt h.norm_lt.1 h.norm_lt.2.1)
  have hr0 : 0 < r := (mul_nonneg h.pos.le (add_nonneg (norm_nonneg _)
    (mul_nonneg (by norm_num) h.norm_lt.2.2.1.le))).trans_lt ((le_max_left _ _).trans_lt hr)
  have hm (z : closedBall (0 : ℂ) 1) : r * (z : ℂ) ∈ (c.coord 0).target := by
    rw [hc, mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    exact (mul_le_of_le_one_right hr0.le (mem_closedBall_zero_iff.1 z.2)).trans_lt hr4
  have hmem {k : ℂ} {R : ℝ} (hR : 0 < R) (hk : l * (‖k‖ + 3 / 2 * R) < r) :
      freePoint c l '' sphere k R ⊆
        range fun z : closedBall (0 : ℂ) 1 => (c.coord 0).symm (r * z) := by
    rintro _ ⟨e, he, rfl⟩
    refine ⟨⟨l * e / r, ?_⟩, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hr0.le, Real.norm_of_nonneg h.pos.le, div_le_one hr0]
      have := norm_le_norm_add_norm_sub' e k
      rw [mem_sphere_iff_norm.1 he] at this
      exact (mul_le_mul_of_nonneg_left (by linarith) h.pos.le).trans hk.le
    · exact congrArg (c.coord 0).symm (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hr0.ne'))
  have := isCompact_iff_compactSpace.1 (isCompact_closedBall (0 : ℂ) 1)
  refine ⟨fun z => (c.coord 0).symm (r * z), (Continuous.isClosedEmbedding
    ((c.coord 0).continuousOn_symm.comp_continuous (by fun_prop) hm) fun y z hyz => Subtype.ext
      (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr0.ne')
        ((c.coord 0).symm.injOn (hm y) (hm z) hyz))).isEmbedding, ?_, ?_⟩
  · refine insert_subset ⟨⟨0, mem_closedBall_self zero_le_one⟩, ?_⟩ (union_subset ?_ ?_)
    · change (c.coord 0).symm (r * 0) = c.point 0
      rw [mul_zero, ← c.coord_point 0, (c.coord 0).left_inv (c.point_mem 0)]
    · exact (range_freeLower c h).trans_subset
        (hmem h.norm_lt.2.2.1 ((le_max_left _ _).trans_lt hr))
    · exact (range_freeUpper c h).trans_subset
        (hmem h.norm_lt.2.2.2 ((le_max_right _ _).trans_lt hr))
  · exact hdis.mono_left (range_subset_iff.2 fun z => (c.coord 0).map_target (hm z))

/-- The generators of the diagram with the small pair, from an old one and a common point. -/
theorem tensor_freeCommon (x : D.Generator) (b : Bool) :
    (pairOfData (freePairData hc hdis h)).tensor x (freeCommon hc hdis h b) =
      freeGenerators hc hdis h (x, b) := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
  exact Subtype.ext (appendPoint_mk p _).symm

variable (hτ : 0 < τ)

include hτ

/-- **A bigon without basepoints** leads from the common point over `-1` to the one over `1`; its
class has index one. -/
theorem exists_isEmptyPolygon_smallPair (x : D.Generator) :
    ∃ (f : D.Surface → ℤ) (φ : WhitneyClass
        (torus (range ∘ (freePairData hc hdis h).addPair.lower))
        (torus (range ∘ (freePairData hc hdis h).addPair.upper))
        (freeGenerators hc hdis h (x, true)).1 (freeGenerators hc hdis h (x, false)).1),
      IsEmptyPolygon (range ∘ (freePairData hc hdis h).addPair.lower)
        (range ∘ (freePairData hc hdis h).addPair.upper) (freePairData hc hdis h).addPair.w 1
        (freeGenerators hc hdis h (x, true)).1 (freeGenerators hc hdis h (x, false)).1 f ∧
      IsWFree (range ∘ (freePairData hc hdis h).addPair.lower)
        (range ∘ (freePairData hc hdis h).addPair.upper) (freePairData hc hdis h).addPair.w φ ∧
      IsMaslovIndex (range ∘ (freePairData hc hdis h).addPair.lower)
        (range ∘ (freePairData hc hdis h).addPair.upper) φ 1 := by
  have hx := FarFloer.Signs.isDomain_refl x.2
  have hv : (Pi.single 1 1 : Fin 3 → ℤ) 1 + (Pi.single 1 1 : Fin 3 → ℤ) 2 =
      (0 : D.Surface → ℤ) (c.point 0) + 0 + (Pi.single 1 1 : Fin 3 → ℤ) 0 + true.toNat -
        false.toNat := by simp
  obtain ⟨φ, hφ⟩ := exists_free_class hc hdis h hτ hx 0 hv
  have hφ' : IsDomain _ _ φ ((freeRegion c τ l 1).indicator 1) := by
    rw [indicator_freeRegion_eq]
    simpa using hφ
  obtain ⟨hout, -, hin⟩ := freeDomain_values hc hdis h hτ hx 0 (Pi.single 1 1)
  have hw : IsWFree _ _ (freePairData hc hdis h).addPair.w φ := fun i n => by
    refine (hφ _ ((freePairData hc hdis h).addPair.w_notMem i) n).trans (Eq.congr_right ?_)
    refine i.cases ?_ fun j => ?_
    · exact hin 0 _ (point_mem_freeRegion hτ)
    · exact hout _ fun hs => notMem_of_mem_source hdis hs (Or.inr (mem_range_self j))
  obtain ⟨μ, hμ⟩ := (DiagramClasses.existsUnique_hasClassMaslovIndex
    (freePairData hc hdis h).addPair.isCurveFamily_lower
    (freePairData hc hdis h).addPair.isCurveFamily_upper
    (freePairData hc hdis h).addPair.crosses φ).exists
  obtain rfl : μ = 1 := by
    rw [isMaslovIndex_free hc hdis h hτ hx hv hφ (MaslovSplice.maslovIndex_refl
      D.isCurveFamily_lower D.isCurveFamily_upper D.crosses x.2) hμ]
    simp
  exact ⟨_, φ, ⟨isPolygonDomain_freeRegion hc hdis h hτ 1 φ hφ', φ, hφ', hw⟩, hw, hμ⟩

/-- **No bigon leads back**, if the region of the coordinate contains a basepoint. -/
theorem not_isEmptyPolygon_smallPair (x : D.Generator) {m : Fin D.k} (hm : c.point 0 ∈
      connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ D.upper)) (D.w m))
    (f : D.Surface → ℤ) :
    ¬ IsEmptyPolygon (range ∘ (freePairData hc hdis h).addPair.lower)
        (range ∘ (freePairData hc hdis h).addPair.upper) (freePairData hc hdis h).addPair.w 1
        (freeGenerators hc hdis h (x, false)).1 (freeGenerators hc hdis h (x, true)).1 f := by
  intro hf
  obtain ⟨⟨-, hf01, -⟩, φ, hφ, hw⟩ := hf
  obtain ⟨φ₀, g, e, v, hg, -, hv, hfd⟩ := exists_class_of_free hc hdis h hτ hφ
  obtain ⟨hout, -, hin⟩ := freeDomain_values hc hdis h hτ hg e v
  have hval : ∀ p ∈ offCurves (range ∘ (freePairData hc hdis h).addPair.lower)
      (range ∘ (freePairData hc hdis h).addPair.upper),
      f p = freeDomain c τ l (fun p => g p + e) v p :=
    fun p hp => ((hφ p hp _).1 ((hfd p hp _).2 rfl)).symm
  have hw0 : ∀ i, f ((freePairData hc hdis h).addPair.w i) = 0 := fun i =>
    (hw i _).1 ((hφ _ ((freePairData hc hdis h).addPair.w_notMem i) _).2 rfl)
  have hr (i : Fin 3) {p : D.Surface} (hp : p ∈ freeRegion c τ l i) : f p = v i :=
    (hval p (freeRegion_subset_offCurves hc hdis h hτ i hp)).trans (hin i p hp)
  have hv0 (i : Fin 3) : 0 ≤ v i := by
    obtain ⟨u⟩ := (closure_freeRegion hc h hτ i).2
    obtain ⟨p, hp⟩ := closure_nonempty_iff.1 ⟨_, (u.symm ⟨0, mem_closedBall_self zero_le_one⟩).2⟩
    rw [← hr i hp]
    obtain h1 | h1 := hf01 _ (freeRegion_subset_offCurves hc hdis h hτ i hp) <;> simp [h1]
  have e0 : v 0 = 0 := (hr 0 (point_mem_freeRegion hτ)).symm.trans (hw0 0)
  have e1 : g (D.w m) + e = 0 := (hout _ fun hs => notMem_of_mem_source hdis hs
    (Or.inr (mem_range_self m))).symm.trans
      ((hval _ ((freePairData hc hdis h).addPair.w_notMem m.succ)).symm.trans (hw0 m.succ))
  have e2 : g (c.point 0) = g (D.w m) :=
    BP.eq_on_regions (eventually_and_hasCorners_of_isDomain hg).1 _ (D.w_notMem m) _ hm
  have e3 := hv0 1
  have e4 := hv0 2
  simp at hv
  omega

end Published2.Links.FreeStabilisation
