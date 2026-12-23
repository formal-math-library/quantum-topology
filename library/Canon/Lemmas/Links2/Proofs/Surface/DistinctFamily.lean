/-
Distinct curves in minimal position: the version of the proofs and the official one.
-/
import Canon.Lemmas.Links2.Proofs.Surface.CurveHomotopic
import Canon.Lemmas.Links2.Proofs.Surface.MinimalFamily
import Canon.Lemmas.Surface.PlaneChartsCurve
import Canon.Published2.DistinctCurves
import Canon.Surface.ConjugacyProblem.Proofs.Twist.Family

/-!
# Distinct curves in minimal position

`NormalSurfaces.Conjugacy.IsDistinctFamily` is about smooth closed curves on a marked surface: they
are a minimal family, none of them is freely homotopic to a constant curve, and no two of them are
freely homotopic, in either direction.  The official `Published2.CurvePosition.AreDistinct` is about
sets of points and allows smooth curves that are tangent where they cross.  It asks in addition that
of any three curves two are disjoint, where the proofs only exclude points common to three curves.

## Main results

* `Published2.Links.CurvePosition.isHomotopic_range_iff`: smooth curves are freely homotopic up to
  direction exactly when their sets of points are homotopic curves.
* `Published2.Links.CurvePosition.isContractibleCurve_range_iff`: a smooth curve is freely homotopic
  to a constant one exactly when its set of points is a contractible curve.
* `Published2.Links.CurvePosition.areDistinct_range_iff`: transverse curves are distinct in the
  official sense exactly when they are so in the sense of the proofs and of any three of them two
  are disjoint.
* `Published2.Links.CurvePosition.isDistinctFamily_iff`: transverse curves are distinct in the sense
  of the proofs exactly when any two of them are distinct in the official sense and no point lies on
  three of them.
-/

open Set Topology Surface
open scoped Manifold ContDiff

namespace Published2.Links.CurvePosition

open Canon (SimpleClosedCurve)
open Published2.CurvePosition

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]

/-- The curve as a continuous map of the circle. -/
private noncomputable def circleMap (a : SimpleClosedCurve (𝓡 2) F) : C(Circle, F) :=
  ⟨Links.Surface.onCircle a, (Links.Surface.contMDiff_onCircle a).continuous⟩

/-- The value of the curve at the angle `2πt`. -/
private theorem circleMap_exp (a : SimpleClosedCurve (𝓡 2) F) (t : ℝ) :
    circleMap a (Circle.exp (2 * Real.pi * t)) = a t :=
  Links.Surface.onCircle_exp a t

/-- The map of the circle has the same points. -/
private theorem range_circleMap (a : SimpleClosedCurve (𝓡 2) F) :
    range (circleMap a) = a.range :=
  Links.Surface.range_onCircle a

variable [T2Space F]

/-- In a Hausdorff surface the map of the circle is an embedding. -/
private theorem isEmbedding_circleMap (a : SimpleClosedCurve (𝓡 2) F) :
    IsEmbedding (circleMap a) :=
  ((circleMap a).continuous.isClosedEmbedding (Links.Surface.injective_onCircle a)).isEmbedding

/-- **Homotopic curves.**  Two smooth simple closed curves are freely homotopic up to direction
exactly when their sets of points are homotopic simple closed curves in the official sense. -/
theorem isHomotopic_range_iff {a b : SimpleClosedCurve (𝓡 2) F} :
    CurveHomotopy.IsHomotopic a.range b.range ↔ a.IsHomotopicTo b := by
  constructor
  · intro h
    obtain ⟨δ, hδ, hδb, h⟩ := (Links.Surface.curveHomotopic_iff.2 h).exists_param
      (isEmbedding_circleMap a) (range_circleMap a)
    obtain ⟨r, rfl⟩ := exists_reparam_of_range_eq (isEmbedding_circleMap b) hδ
      ((range_circleMap b).trans hδb.symm)
    rcases Circle.homotopic_id_or_inv_of_injective (r : C(Circle, Circle)) r.injective with hr | hr
    · exact ⟨1, .inl rfl, .of_homotopic (h.trans (.comp (.refl _) hr)) (circleMap_exp a)
        fun t => by simpa using circleMap_exp b t⟩
    · exact ⟨-1, .inr rfl, .of_homotopic (h.trans (.comp (.refl _) hr)) (circleMap_exp a)
        fun t => by simpa [Circle.invMap, Circle.exp_neg] using circleMap_exp b (-t)⟩
  · rintro ⟨ε, rfl | rfl, h⟩
    · exact ⟨circleMap a, circleMap b, isEmbedding_circleMap a, isEmbedding_circleMap b,
        range_circleMap a, range_circleMap b, h.homotopic (circleMap_exp a) fun t => by
          simpa using circleMap_exp b t⟩
    · refine ⟨circleMap a, (circleMap b).comp (Homeomorph.inv Circle : C(Circle, Circle)),
        isEmbedding_circleMap a, (isEmbedding_circleMap b).comp (Homeomorph.inv Circle).isEmbedding,
        range_circleMap a, ?_, h.homotopic (circleMap_exp a) fun t => ?_⟩
      · exact ((Homeomorph.inv Circle).surjective.range_comp _).trans (range_circleMap b)
      · simpa [Circle.exp_neg] using circleMap_exp b (-t)

/-- **Contractible curves.**  A smooth simple closed curve is freely homotopic to a constant one
exactly when its set of points is a contractible curve in the official sense. -/
theorem isContractibleCurve_range_iff {a : SimpleClosedCurve (𝓡 2) F} :
    IsContractibleCurve a.range ↔ ∃ z, LoopHomotopic a.toFun fun _ => z := by
  constructor
  · intro h
    obtain ⟨z, hz⟩ := ((isContractibleCurve_iff_forall_parametrisation _).1 h).2 (circleMap a)
      (isEmbedding_circleMap a) (range_circleMap a)
    exact ⟨z, .of_homotopic hz (circleMap_exp a) fun _ => rfl⟩
  · rintro ⟨z, h⟩
    exact ⟨circleMap a, isEmbedding_circleMap a, range_circleMap a, z,
      h.homotopic (circleMap_exp a) fun _ => rfl⟩

section Marked

variable {G : ℕ} {M : NormalSurfaces.Conjugacy.MarkedSurface G} {ι : Type}
  {e : ι → SimpleClosedCurve (𝓡 2) M.carrier}

/-- **Essential curves.**  A smooth simple closed curve on a closed surface is essential exactly when
it is not freely homotopic to a constant curve. -/
theorem isEssentialCurve_range_iff {a : SimpleClosedCurve (𝓡 2) M.carrier} :
    IsEssentialCurve a.range ↔ ∀ z, ¬ LoopHomotopic a.toFun fun _ => z := by
  have hs : IsSimpleClosedCurve a.range :=
    ⟨_, isEmbedding_circleMap a, range_circleMap a⟩
  have hp : Port.HasPlaneCharts M.carrier := fun x =>
    ⟨(chartAt (EuclideanSpace ℝ (Fin 2)) x).trans
      Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.toOpenPartialHomeomorph, by simp⟩
  rw [← not_exists, ← isContractibleCurve_range_iff]
  exact ⟨fun h h' => h.2.1 (h'.boundsDisk_of_hasPlaneCharts hp),
    fun h => ⟨hs, fun h' => h h'.isContractibleCurve, not_isPeripheralLoop_of_compactSpace _⟩⟩

/-- **Distinct curves in minimal position.**  Smooth simple closed curves on a marked surface are
pairwise transverse and distinct in the official sense exactly when they are a distinct family in the
sense of the proofs and of any three of them two are disjoint. -/
theorem areDistinct_range_iff :
    ((Pairwise fun i j => (e i).IsTransverse (e j)) ∧ AreDistinct fun i => (e i).range) ↔
      NormalSurfaces.Conjugacy.IsDistinctFamily e ∧ ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
        Disjoint (e i).range (e j).range ∨ Disjoint (e j).range (e k).range ∨
          Disjoint (e i).range (e k).range := by
  obtain ⟨o⟩ := M.nonempty_orientation
  constructor
  · rintro ⟨ht, hm, hn, hd, h3⟩
    exact ⟨⟨(isMinimalFamily_iff o e).2 ⟨ht, hm⟩, fun i => isEssentialCurve_range_iff.1 (hn i),
      fun i j hij h => hd i j hij (isHomotopic_range_iff.2 h)⟩, h3⟩
  · rintro ⟨⟨hm, hn, hd⟩, h3⟩
    obtain ⟨ht, hm⟩ := (isMinimalFamily_iff o e).1 hm
    exact ⟨ht, hm, fun i => isEssentialCurve_range_iff.2 (hn i),
      fun i j hij h => hd i j hij (isHomotopic_range_iff.1 h), h3⟩

/-- Smooth simple closed curves on a marked surface are a distinct family in the sense of the proofs
exactly when they are pairwise transverse, no point lies on three of them, and any two of them are
distinct in the official sense. -/
theorem isDistinctFamily_iff :
    NormalSurfaces.Conjugacy.IsDistinctFamily e ↔
      (Pairwise fun i j => (e i).IsTransverse (e j)) ∧
        (∀ i j k, i ≠ j → j ≠ k → i ≠ k → (e i).range ∩ (e j).range ∩ (e k).range = ∅) ∧
        ∀ i j, AreDistinct fun k : ({i, j} : Set ι) => (e k).range := by
  obtain ⟨o⟩ := M.nonempty_orientation
  constructor
  · rintro ⟨hm, hn, hd⟩
    obtain ⟨ht, hm⟩ := (isMinimalFamily_iff o e).1 hm
    have hv : ∀ {i j : ι} {a b : ({i, j} : Set ι)}, a ≠ b → (a : ι) ≠ b := Subtype.coe_ne_coe.2
    exact ⟨ht, hm.inter_eq_empty, fun i j =>
      { isSimpleClosedCurve := fun a => hm.isSimpleClosedCurve a
        crossAt := fun a b hab => hm.crossAt a b (hv hab)
        inter_eq_empty := fun a b c hab hbc hac =>
          hm.inter_eq_empty a b c (hv hab) (hv hbc) (hv hac)
        inMinimalPosition := fun a b hab => hm.inMinimalPosition a b (hv hab)
        isEssentialCurve := fun a => isEssentialCurve_range_iff.2 (hn a)
        not_isHomotopic := fun a b hab h => hd a b (hv hab) (isHomotopic_range_iff.1 h)
        exists_disjoint := by
          rintro ⟨a, rfl | rfl⟩ ⟨b, rfl | rfl⟩ ⟨c, rfl | rfl⟩ hab hbc hac <;> simp_all }⟩
  · rintro ⟨ht, h3, h⟩
    have hl : ∀ i j : ι, i ∈ ({i, j} : Set ι) := fun i j => .inl rfl
    have hr : ∀ i j : ι, j ∈ ({i, j} : Set ι) := fun i j => .inr rfl
    have hv : ∀ {i j : ι}, i ≠ j → (⟨i, hl i j⟩ : ({i, j} : Set ι)) ≠ ⟨j, hr i j⟩ :=
      fun hij h => hij (congrArg Subtype.val h)
    exact ⟨(isMinimalFamily_iff o e).2 ⟨ht,
      { isSimpleClosedCurve := fun i => (h i i).isSimpleClosedCurve ⟨i, hl i i⟩
        crossAt := fun i j hij => (h i j).crossAt _ _ (hv hij)
        inter_eq_empty := h3
        inMinimalPosition := fun i j hij => (h i j).inMinimalPosition _ _ (hv hij) }⟩,
      fun i => isEssentialCurve_range_iff.1 ((h i i).isEssentialCurve ⟨i, hl i i⟩),
      fun i j hij h' => (h i j).not_isHomotopic _ _ (hv hij) (isHomotopic_range_iff.2 h')⟩

end Marked

end Published2.Links.CurvePosition
