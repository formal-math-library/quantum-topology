/-
A stabilised triple is admissible.
-/
import Canon.Lemmas.FloerAnalysis.ISO.MultiSplit
import Canon.Lemmas.FloerAnalysis.SURG.TriangleExtension
import Canon.Lemmas.FloerAnalysis.Stab.Admissible
import Canon.Lemmas.FurtherProofs.FloerNaturality.References.TippedFamily
import Canon.Lemmas.FurtherProofs.NeckTriangles.Classes.Parts
import Canon.Lemmas.FurtherProofs.NeckTriangles.TorusDiagram

/-!
# Admissibility of a stabilised triple

A multi-periodic domain of the model of a stabilised triple restricts to multi-periodic domains of
the triple and, less its value at the neck, of the torus.  So the model is admissible when these two
are.

## Main results

* `FurtherProofs.NeckTriangles.exists_periodicParts`: the restrictions.
* `FurtherProofs.NeckTriangles.isAdmissible_modelMultiDiagram`: admissibility.
-/

open Set Metric Filter Topology Manifold3 HeegaardFloer FloerAnalysis FloerAnalysis.Stab
  FloerTheory.AbsoluteGrading

noncomputable section

namespace FurtherProofs.NeckTriangles

variable {D : MultiDiagram 3} {c : BoundaryCoordinates D.Surface 1}
  (hc : (c.coord 0).target = ball 0 4)
  (hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w))
  {δ : Fin 3 → Circle → AngleTorus} (hδ : IsTorusSystem δ)

/-- A point of the old piece on a circle of the model is on one of the triple. -/
theorem mem_circleSet_of_oldMap {i : Fin 3} {p : D.Surface} (hp : p ∈ (oldMap c).source)
    (h : oldMap c p ∈ circleSet ((modelMultiDiagram D c hc hdis hδ).curve i)) :
    p ∈ circleSet (D.curve i) := by
  have hd := disjoint_circleSet hdis hδ i
  rcases (circleSet_modelMultiDiagram hc hdis hδ i).subset h with ⟨q, hq, e⟩ | h
  · refine (oldMap c).injOn ?_ hp e ▸ hq
    rw [oldMap_source]
    exact notMem_small_disc c (disjoint_right.1 hd.1 hq)
  · exact absurd h (oldMap_notMem_newMap_image c hp hd.2 hc)

/-- A point of the torus on a circle of the model is on one of the torus. -/
theorem mem_circleSet_of_newMap {i : Fin 3} {y : AngleTorus} (hy : y ∈ (newMap c).source)
    (h : newMap c y ∈ circleSet ((modelMultiDiagram D c hc hdis hδ).curve i)) :
    y ∈ circleSet fun _ : Fin 1 => δ i := by
  have hd := disjoint_circleSet hdis hδ i
  rcases (circleSet_modelMultiDiagram hc hdis hδ i).subset h with ⟨q, hq, e⟩ | ⟨q, hq, e⟩
  · refine absurd (coord_of_oldMap_eq_newMap c ?_ hy e).1 (disjoint_right.1 hd.1 hq)
    rw [oldMap_source]
    exact notMem_small_disc c (disjoint_right.1 hd.1 hq)
  · refine (newMap c).injOn ?_ hy e ▸ hq
    rw [newMap_source c hc]
    exact notMem_small_disc torusCoordinates (disjoint_right.1 hd.2 hq)

/-- **The restrictions of a multi-periodic domain** of the model. -/
theorem exists_periodicParts {g : ModelSurface c → ℤ}
    (hg : (modelMultiDiagram D c hc hdis hδ).IsMultiPeriodicDomain g) :
    ∃ (f : D.Surface → ℤ) (f₂ : AngleTorus → ℤ) (n : ℤ), D.IsMultiPeriodicDomain f ∧
      (torusMultiDiagram (by norm_num) hδ).IsMultiPeriodicDomain (fun y => f₂ y - n) ∧
      (∀ p ∈ (oldMap c).source, g (oldMap c p) = f p) ∧
      (∀ y ∈ (newMap c).source, g (newMap c y) = f₂ y) ∧
      (∀ p ∈ (c.coord 0).source, f p = n) ∧ ∀ y ∈ (torusCoordinates.coord 0).source, f₂ y = n := by
  let M := modelMultiDiagram D c hc hdis hδ
  have hM : ∀ q ∉ (circleSet (M.curve 0) ∪ circleSet (M.curve 1) ∪ circleSet (M.curve 2) :
      Set (ModelSurface c)), ∀ᶠ r in 𝓝 q, g r = g q := fun q hq => by
    refine Surgery.eventually_eq_of_continuousOn ((isClosed_familySet M.isCurveFamily_curve 0).union
      ((Set.toFinite _).isClosed_biUnion fun l _ =>
        isClosed_familySet M.isCurveFamily_curve l)).isOpen_compl (hg.isSplit 0).continuousOn ?_
    rintro (h | h)
    · exact hq (Or.inl (Or.inl h))
    · obtain ⟨j, hj, h⟩ := mem_iUnion₂.1 h
      fin_cases j
      exacts [absurd rfl hj, hq (Or.inl (Or.inr h)), hq (Or.inr h)]
  obtain ⟨f, f₂, hfc, hf₂c, hf, hf₂, -, hf₂l⟩ := exists_domainParts hc hdis hδ 0 1 2 hM
  replace hf₂c : ∀ y ∈ (torusCoordinates.coord 0).source, f₂ y = f (c.point 0) := fun y hy => by
    refine ((isPreconnected_coord_source torusCoordinates_target).constant (fun z hz =>
      (continuousAt_const.congr ((hf₂l z fun h => ?_).mono fun _ h => h.symm)).continuousWithinAt)
      hy (torusCoordinates.point_mem 0)).trans hf₂c
    rcases h with (h | h) | h
    exacts [disjoint_left.1 (disjoint_circleSet hdis hδ 0).2 hz h,
      disjoint_left.1 (disjoint_circleSet hdis hδ 1).2 hz h,
      disjoint_left.1 (disjoint_circleSet hdis hδ 2).2 hz h]
  refine ⟨f, f₂, f (c.point 0), fun i => isPeriodicDomain_of_isSplit (fun p => ?_) ?_,
    fun i => isPeriodicDomain_of_isSplit (fun y => ?_) ?_, hf, hf₂, hfc, hf₂c⟩
  · by_cases hpc : p ∈ (c.coord 0).source
    · exact ⟨_, (c.coord 0).open_source, hpc, fun _ => f (c.point 0), 0, continuousOn_const,
        continuousOn_const, fun x hx => by simp [hfc x hx.1]⟩
    · have hp : p ∈ (oldMap c).source := by
        rw [oldMap_source]
        exact notMem_small_disc c hpc
      exact exists_split_at (oldMap c) (fun x hx h => mem_circleSet_of_oldMap hc hdis hδ hx h)
        (fun x hx h => by
          obtain ⟨j, hj, h⟩ := mem_iUnion₂.1 h
          exact mem_iUnion₂.2 ⟨j, hj, mem_circleSet_of_oldMap hc hdis hδ hx h⟩)
        (hg.isSplit i) (fun x hx => (hf x hx).symm) hp
  · rintro _ ⟨m, rfl⟩
    have hw : D.w m ∈ (oldMap c).source := by
      rw [oldMap_source]
      exact notMem_small_disc c ((curve_notMem_coord_source hdis).2 m)
    exact (hf _ hw).symm.trans ((hg 0).2.1 _ (mem_range_self m))
  · by_cases hyc : y ∈ (torusCoordinates.coord 0).source
    · exact ⟨_, (torusCoordinates.coord 0).open_source, hyc, 0, 0, continuousOn_const,
        continuousOn_const, fun x hx => by simp [hf₂c x hx.1]⟩
    · have hy : y ∈ (newMap c).source := by
        rw [newMap_source c hc]
        exact notMem_small_disc torusCoordinates hyc
      obtain ⟨U, hU, hyU, u, v, hu, hv, huv⟩ := exists_split_at (newMap c)
        (fun x hx h => mem_circleSet_of_newMap hc hdis hδ hx h) (fun x hx h => by
          obtain ⟨j, hj, h⟩ := mem_iUnion₂.1 h
          exact mem_iUnion₂.2 ⟨j, hj, mem_circleSet_of_newMap hc hdis hδ hx h⟩)
        (hg.isSplit i) (fun x hx => (hf₂ x hx).symm) hy
      exact ⟨U, hU, hyU, fun x => u x - f (c.point 0), v, hu.sub continuousOn_const, hv,
        fun x hx => by rw [huv x hx]; ring⟩
  · rintro _ ⟨-, rfl⟩
    exact sub_eq_zero.2 (hf₂c _ (torusCoordinates.point_mem 0))

/-- **The model is admissible** when the triple and the circles of the torus are. -/
theorem isAdmissible_modelMultiDiagram (hD : D.IsAdmissible)
    (hT : (torusMultiDiagram (by norm_num) hδ).IsAdmissible) :
    (modelMultiDiagram D c hc hdis hδ).IsAdmissible := by
  refine FloerNaturality.isAdmissible_of_nonneg fun g hg hpos => ?_
  obtain ⟨f, f₂, n, hfp, hf₂p, hf, hf₂, hfc, hf₂c⟩ := exists_periodicParts hc hdis hδ hg
  have hold : ∀ p ∈ (oldMap c).source, p ∉ (⋃ i, ⋃ k, range (D.curve i k)) → 0 ≤ f p :=
    fun p hp h => hf p hp ▸ hpos _ fun h' => h <| by
      obtain ⟨i, hi⟩ := mem_iUnion.1 h'
      exact mem_iUnion.2 ⟨i, mem_circleSet_of_oldMap hc hdis hδ hp hi⟩
  have hcoord : ∀ p ∈ (c.coord 0).source, p ∉ (⋃ i, ⋃ k, range (D.curve i k)) := fun p hp h => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact disjoint_left.1 (disjoint_circleSet hdis hδ i).1 hp hi
  have hn : 0 ≤ n := by
    obtain ⟨⟨h₁, h₂⟩, -⟩ := neck_coord c hc
    exact hfc _ h₂ ▸ hold _ h₁ (hcoord _ h₂)
  have h0 : ∀ p ∉ (⋃ i, ⋃ k, range (D.curve i k)), f p = 0 := fun p hp => by
    by_contra hne
    obtain ⟨-, q, hq, hlt⟩ := hD f hfp ⟨p, hp, hne⟩
    refine hlt.not_ge ?_
    by_cases hqc : q ∈ (c.coord 0).source
    · exact hfc q hqc ▸ hn
    · refine hold q ?_ hq
      rw [oldMap_source]
      exact notMem_small_disc c hqc
  obtain rfl : n = 0 := (hfc _ (c.point_mem 0)).symm.trans (h0 _ (hcoord _ (c.point_mem 0)))
  have h0' : ∀ y ∉ (⋃ i, ⋃ k, range ((torusMultiDiagram (by norm_num) hδ).curve i k)), f₂ y = 0 :=
    fun y hy => by
    by_contra hne
    obtain ⟨-, z, hz, hlt⟩ := hT _ hf₂p ⟨y, hy, fun h => hne (by simpa using h)⟩
    refine hlt.not_ge ?_
    by_cases hzc : z ∈ (torusCoordinates.coord 0).source
    · exact (sub_eq_zero.2 (hf₂c z hzc)).ge
    · have hz' : z ∈ (newMap c).source := by
        rw [newMap_source c hc]
        exact notMem_small_disc torusCoordinates hzc
      rw [sub_zero, ← hf₂ z hz']
      refine hpos _ fun h' => hz ?_
      obtain ⟨i, hi⟩ := mem_iUnion.1 h'
      exact mem_iUnion.2 ⟨i, mem_circleSet_of_newMap hc hdis hδ hz' hi⟩
  intro q hq
  rcases mem_oldMap_target_or c q with hqt | hqt
  · rw [← (oldMap c).right_inv hqt, hf _ ((oldMap c).map_target hqt)]
    refine h0 _ fun h => hq ?_
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact mem_iUnion.2 ⟨i, (circleSet_modelMultiDiagram hc hdis hδ i).superset
      (Or.inl ⟨_, hi, (oldMap c).right_inv hqt⟩)⟩
  · rw [← (newMap c).right_inv hqt, hf₂ _ ((newMap c).map_target hqt)]
    refine h0' _ fun h => hq ?_
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact mem_iUnion.2 ⟨i, (circleSet_modelMultiDiagram hc hdis hδ i).superset
      (Or.inr ⟨_, hi, (newMap c).right_inv hqt⟩)⟩

end FurtherProofs.NeckTriangles

end
