/-
The stabilisation of a multi-diagram at a coordinate disc.
-/
import Canon.FloerAnalysis.MultiDiagram
import Canon.Lemmas.FloerAnalysis.Stab.ModelDiagram
import Canon.Lemmas.FurtherProofs.NeckTriangles.ThinCircle

/-!
# The model of a stabilised multi-diagram

A multi-diagram, a coordinate at a point whose disc of radius four avoids all circles and
basepoints, and one circle of the torus for each family give a multi-diagram on the sewn surface:
the old circles, and the circle of the torus as the last one of each family.

## Main definitions

* `FurtherProofs.NeckTriangles.circleUnion`: the points of all circles.
* `FurtherProofs.NeckTriangles.modelMultiDiagram`: the stabilised multi-diagram.

## Main results

* `FurtherProofs.NeckTriangles.disjoint_pair`: the disc avoids the circles of a pair.
-/

open Set Metric
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerAnalysis FloerAnalysis.Stab BoundaryCoordinates HeegaardFloer

variable {n : ℕ}

/-- The points of all the circles of a multi-diagram. -/
def circleUnion (D : MultiDiagram n) : Set D.Surface := ⋃ i, ⋃ m, range (D.curve i m)

variable {D : MultiDiagram n} {c : BoundaryCoordinates D.Surface 1}
  (hc : (c.coord 0).target = ball 0 4)
  (hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w))

include hdis in
/-- The old circles and basepoints avoid the coordinate disc. -/
theorem curve_notMem_coord_source :
    (∀ i m t, D.curve i m t ∉ (c.coord 0).source) ∧ ∀ m, D.w m ∉ (c.coord 0).source :=
  ⟨fun i m t h => Set.disjoint_left.1 hdis h
      (Or.inl (mem_iUnion₂.2 ⟨i, m, mem_range_self t⟩)),
    fun m h => Set.disjoint_left.1 hdis h (Or.inr ⟨m, rfl⟩)⟩

include hdis in
/-- The disc avoids the circles of a pair of families and the basepoints. -/
theorem disjoint_pair {i j : Fin n} (hij : i ≠ j) :
    Disjoint (c.coord 0).source (Manifold3.circleSet (D.pair i j hij).lower ∪
      Manifold3.circleSet (D.pair i j hij).upper ∪ range (D.pair i j hij).w) := by
  refine hdis.mono_right ?_
  rintro p ((h | h) | h)
  · exact Or.inl (mem_iUnion.2 ⟨i, h⟩)
  · exact Or.inl (mem_iUnion.2 ⟨j, h⟩)
  · exact Or.inr h

variable (D c) in
/-- **The model of the stabilised multi-diagram**: on the sewn surface the old circles, and one
circle of the torus as the last one of each family. -/
def modelMultiDiagram {δ : Fin n → Circle → AngleTorus} (hδ : IsTorusSystem δ) :
    MultiDiagram n where
  two_le := D.two_le
  genus := D.genus + 1
  k := D.k
  d := D.d + 1
  d_add_one := by have := D.d_add_one; omega
  d_pos := Nat.succ_pos _
  Surface := ModelSurface c
  topology := inferInstance
  chartedSpace := inferInstance
  riemannSurface := inferInstance
  nonemptySurface := inferInstance
  isOfType := isOfType_modelSurface c D.isOfType
  curve i := Fin.snoc (fun m => oldMap c ∘ D.curve i m) (newMap c ∘ δ i)
  w := oldMap c ∘ D.w
  curve_isSmoothEmbedding i := by
    have h2 := D.two_le
    obtain ⟨j, hij⟩ : ∃ j : Fin n, i ≠ j := by
      have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 h2
      exact (exists_ne i).imp fun _ h => h.symm
    exact isSmoothEmbedding_modelCircles (D := D.pair i j hij) hc
      (fun m t => by
        rw [oldMap_source]
        exact notMem_small_disc c ((curve_notMem_coord_source hdis).1 i m t))
      (D.curve_isSmoothEmbedding i) (hδ.notMem i) (hδ.injective i) (hδ.contMDiff i)
      (hδ.velocity_ne_zero i)
  curve_disjoint i := by
    have h2 := D.two_le
    obtain ⟨j, hij⟩ : ∃ j : Fin n, i ≠ j := by
      have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 h2
      exact (exists_ne i).imp fun _ h => h.symm
    exact disjoint_modelCircles (D := D.pair i j hij) hc
      (fun m t => by
        rw [oldMap_source]
        exact notMem_small_disc c ((curve_notMem_coord_source hdis).1 i m t))
      (D.curve_disjoint i) (hδ.notMem i)
  transverse i j hij := crosses_modelCircles (D := D.pair i j hij) hc
    ((curve_notMem_coord_source hdis).1 i) ((curve_notMem_coord_source hdis).1 j)
    (D.transverse i j hij) (hδ.notMem i) (hδ.notMem j) (hδ.transverse i j hij)
  no_triple_point i j l hij hjl hil m m' m'' := by
    refine eq_empty_of_forall_notMem ?_
    rintro p ⟨⟨⟨s, hs⟩, s', hs'⟩, s'', hs''⟩
    have hold : ∀ i m t, D.curve i m t ∈ (oldMap c).source := fun i m t => by
      rw [oldMap_source]
      exact notMem_small_disc c ((curve_notMem_coord_source hdis).1 i m t)
    have hnew : ∀ i t, δ i t ∈ (newMap c).source := fun i t => by
      rw [newMap_source c hc]
      exact notMem_small_disc torusCoordinates (hδ.notMem i t)
    have hmix : ∀ i m t i' t', oldMap c (D.curve i m t) ≠ newMap c (δ i' t') :=
      fun i m t i' t' h => oldMap_notMem_newMap_image c (hold i m t)
        (T := range (δ i')) (Set.disjoint_right.2 (forall_mem_range.2 (hδ.notMem i'))) hc
        ⟨_, mem_range_self t', h.symm⟩
    revert hs hs' hs''
    refine Fin.lastCases ?_ (fun m => ?_) m <;> refine Fin.lastCases ?_ (fun m' => ?_) m' <;>
      refine Fin.lastCases ?_ (fun m'' => ?_) m'' <;>
      simp only [Fin.snoc_last, Fin.snoc_castSucc, Function.comp_apply] <;> intro hs hs' hs''
    · have h1 := (newMap c).injOn (hnew i s) (hnew j s') (hs.trans hs'.symm)
      have h2 := (newMap c).injOn (hnew i s) (hnew l s'') (hs.trans hs''.symm)
      exact (hδ.no_triple_point i j l hij hjl hil).subset
        ⟨⟨⟨s, rfl⟩, ⟨s', h1.symm⟩⟩, ⟨s'', h2.symm⟩⟩
    · exact hmix _ _ _ _ _ (hs''.trans hs.symm)
    · exact hmix _ _ _ _ _ (hs'.trans hs.symm)
    · exact hmix _ _ _ _ _ (hs'.trans hs.symm)
    · exact hmix _ _ _ _ _ (hs.trans hs'.symm)
    · exact hmix _ _ _ _ _ (hs.trans hs'.symm)
    · exact hmix _ _ _ _ _ (hs.trans hs''.symm)
    · have h1 := (oldMap c).injOn (hold i m s) (hold j m' s') (hs.trans hs'.symm)
      have h2 := (oldMap c).injOn (hold i m s) (hold l m'' s'') (hs.trans hs''.symm)
      exact (D.no_triple_point i j l hij hjl hil m m' m'').subset
        ⟨⟨⟨s, rfl⟩, ⟨s', h1.symm⟩⟩, ⟨s'', h2.symm⟩⟩
  w_injective m m' h := by
    have hw : ∀ m, D.w m ∈ (oldMap c).source := fun m => by
      rw [oldMap_source]
      exact notMem_small_disc c ((curve_notMem_coord_source hdis).2 m)
    exact D.w_injective ((oldMap c).injOn (hw m) (hw m') h)
  w_notMem m i h := by
    have h2 := D.two_le
    obtain ⟨j, hij⟩ : ∃ j : Fin n, i ≠ j := by
      have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 h2
      exact (exists_ne i).imp fun _ h => h.symm
    exact oldMap_w_notMem_modelCircles (D := D.pair i j hij) hc (disjoint_pair hdis hij)
      (hδ.notMem i) (hδ.notMem j) m (Or.inl h)
  component i p hp := by
    have h2 := D.two_le
    obtain ⟨j, hij⟩ : ∃ j : Fin n, i ≠ j := by
      have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 h2
      exact (exists_ne i).imp fun _ h => h.symm
    have e := iUnion_range_modelCircles (D.pair i j hij) c (D.curve i) (δ i)
    change p ∉ ⋃ m, range (modelCircles (D.pair i j hij) c (D.curve i) (δ i) m) at hp
    change ∃! m, oldMap c (D.w m) ∈ connectedComponentIn
      (⋃ m, range (modelCircles (D.pair i j hij) c (D.curve i) (δ i) m))ᶜ p
    rw [e] at hp ⊢
    exact existsUnique_mem_component c hc
      (isClosed_iUnion_of_finite fun m => ((D.pair i j hij).isClosed_circles m).1)
      (hdis.mono_right fun x hx => Or.inl (mem_iUnion.2 ⟨i, hx⟩))
      (curve_notMem_coord_source hdis).2 (hδ.isClosed_range i)
      (Set.disjoint_right.2 (forall_mem_range.2 (hδ.notMem i))) (hδ.isPreconnected_compl i)
      (D.component i) hp

/-- The pair of the lower and the upper circle is the model of the stabilised pair. -/
theorem pair_modelMultiDiagram_thinTriple {D : MultiDiagram 3} {c : BoundaryCoordinates D.Surface 1}
    (hc : (c.coord 0).target = ball 0 4)
    (hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w)) {h : ℝ} (h0 : h ≠ 0)
    (hh : |h| ≤ 1) :
    (modelMultiDiagram D c hc hdis (isTorusSystem_thinTriple h0 hh)).pair 0 2 (by decide) =
      modelDiagram (D.pair 0 2 (by decide)) c hc (disjoint_pair hdis (by decide)) :=
  rfl

end FurtherProofs.NeckTriangles

end
