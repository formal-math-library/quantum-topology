/-
Lemmas only: data of a multi-diagram with given marked points and metric, near a given open set.
-/
import Canon.Lemmas.FloerApplications.Based.MultiData

/-!
# Data of a multi-diagram with given marked points

A multi-diagram has finitely many points off the circles that meet every region of the complement
of all the circles.  The regions are open, so these points can be moved within their regions off a
given set with empty interior.  Conversely every finite set off the circles that holds the
basepoints and meets every region is the set of marked points of some data, with any given
Hermitian metric, and the open set about the diagonal can be taken inside a given one.

## Main results

* `FloerTheory.BorderedUniqueness.exists_finite_marks`: the points.
* `FloerTheory.BorderedUniqueness.exists_multiData_marked`: the data.
-/

open Set HeegaardFloer FarFloer.Based
open FloerAnalysis (exists_isNearlySymmetric_disjoint_closure)
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerTheory.BorderedUniqueness

/-- Finitely many points off the circles and off a set with empty interior meet every
region of the complement of all the circles. -/
theorem exists_finite_marks {n : ℕ} (D : MultiDiagram n) {X : Set D.Surface}
    (hXi : interior X = ∅) :
    ∃ Q : Set D.Surface, Q.Finite ∧ Disjoint Q X ∧
      Disjoint Q (⋃ i, ⋃ c, range (D.curve i c)) ∧
      ∀ p ∉ ⋃ i, ⋃ c, range (D.curve i c),
        ∃ z ∈ Q, z ∈ connectedComponentIn (⋃ i, ⋃ c, range (D.curve i c))ᶜ p := by
  obtain ⟨Δ⟩ := nonempty_multiAnalyticData D
  obtain ⟨J, hJ⟩ := Δ.exists_isNearlySymmetric
  have hpos : 0 < n := by linarith [D.two_le]
  have hfin : Δ.marked.Finite := (hJ ⟨0, hpos⟩ ⟨0, hpos⟩).1.1
  have hoff : ∀ z ∈ Δ.marked, z ∈ (⋃ i, ⋃ c, range (D.curve i c))ᶜ := fun z hz h => by
    obtain ⟨i, c, hc⟩ := mem_iUnion₂.1 h
    exact disjoint_left.1 (hJ i i).1.2.1 hz (mem_iUnion.2 ⟨c, Or.inl hc⟩)
  have hopen : IsOpen (⋃ i, ⋃ c, range (D.curve i c))ᶜ :=
    (isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun c =>
      (isCompact_range ((D.isCurveFamily_curve i).continuous c)).isClosed).isOpen_compl
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  set K := fun z => connectedComponentIn (⋃ i, ⋃ c, range (D.curve i c))ᶜ z with hK
  have hmove : ∀ z : Δ.marked, ∃ z', z' ∈ K z ∧ z' ∉ X := fun z => by
    by_contra! h
    have hsub : K z ⊆ interior X :=
      (hopen.connectedComponentIn).subset_interior_iff.2 fun x hx => h x hx
    rw [hXi] at hsub
    exact hsub (mem_connectedComponentIn (hoff z z.2))
  choose f hf hfX using hmove
  have := hfin.to_subtype
  refine ⟨range f, finite_range f, disjoint_left.2 ?_, disjoint_left.2 ?_, fun p hp => ?_⟩
  · rintro _ ⟨z, rfl⟩
    exact hfX z
  · rintro _ ⟨z, rfl⟩
    exact connectedComponentIn_subset _ _ (hf z)
  · obtain ⟨z, hz, hzp⟩ := Δ.meetsEveryRegion p hp
    exact ⟨f ⟨z, hz⟩, mem_range_self _, (connectedComponentIn_eq hzp).symm ▸ hf ⟨z, hz⟩⟩

/-- A finite set off the circles that holds the basepoints and meets every region is the set of
marked points of data with a given Hermitian metric, whose open set about the diagonal lies in a
given one. -/
theorem exists_multiData_marked {n : ℕ} (D : MultiDiagram n) {M : Set D.Surface}
    (hM : M.Finite) (hw : range D.w ⊆ M)
    (hoff : Disjoint M (⋃ i, ⋃ c, range (D.curve i c)))
    (hmeet : ∀ p ∉ ⋃ i, ⋃ c, range (D.curve i c),
      ∃ z ∈ M, z ∈ connectedComponentIn (⋃ i, ⋃ c, range (D.curve i c))ᶜ p)
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
      fun p : D.Surface => TangentSpace 𝓘(ℝ, ℂ) p)
    (hg : ∀ (p : D.Surface) (v w : ℂ), g.inner p (Complex.I * v) (Complex.I * w) = g.inner p v w)
    {O : Set (SymmetricProductSpace D.Surface D.d)} (hO : IsOpen O)
    (hOd : SymmetricProductSpace.mk '' {p : Fin D.d → D.Surface | ¬ Function.Injective p} ⊆ O)
    (hOM : SymmetricProductSpace.mk '' {p : Fin D.d → D.Surface | ∃ k, p k ∈ M} ⊆ O) :
    ∃ Δ : MultiAnalyticData D, Δ.marked = M ∧ Δ.metric = g ∧ Δ.nearDiagonal ⊆ O := by
  have hM' : ∀ i k, Disjoint M (range (D.curve i k)) := fun i k =>
    hoff.mono_right fun x hx => mem_iUnion₂.2 ⟨i, k, hx⟩
  have hsep : ∀ i, ∃ V : Set (SymmetricProductSpace D.Surface D.d),
      (∃ J, IsNearlySymmetric (range ∘ D.curve i) (range ∘ D.curve i) M V g J) ∧
      Disjoint (closure V) (torus (range ∘ D.curve i) ∪ torus (range ∘ D.curve i)) := fun i =>
    exists_isNearlySymmetric_disjoint_closure
      (fun k => (isCompact_range ((D.isCurveFamily_curve i).continuous k)).isClosed)
      (fun k => (isCompact_range ((D.isCurveFamily_curve i).continuous k)).isClosed)
      (D.curve_disjoint i) (D.curve_disjoint i) hM
      (disjoint_iUnion_right.2 fun k => disjoint_union_right.2 ⟨hM' i k, hM' i k⟩) g hg
  choose V hJ hdis using hsep
  have hdis' : ∀ i, Disjoint (closure (O ∩ ⋂ l, V l)) (torus (range ∘ D.curve i)) := fun i =>
    ((hdis i).mono_left (closure_mono (inter_subset_right.trans (iInter_subset V i)))).mono_right
      subset_union_left
  have hdiag : SymmetricProductSpace.mk ''
      {p : Fin D.d → D.Surface | ¬ Function.Injective p} ⊆ O ∩ ⋂ l, V l :=
    subset_inter hOd <| subset_iInter fun l => (hJ l).choose_spec.1.2.2.2.1
  exact ⟨⟨M, O ∩ ⋂ l, V l, g, ⟨_, fun i j => ⟨⟨hM,
    disjoint_iUnion_right.2 fun k => disjoint_union_right.2 ⟨hM' i k, hM' j k⟩,
    hO.inter (isOpen_iInter_of_finite fun l => (hJ l).choose_spec.1.2.2.1), hdiag,
    subset_inter hOM (subset_iInter fun l => (hJ l).choose_spec.1.2.2.2.2.1),
    disjoint_union_right.2 ⟨(hdis' i).mono_left subset_closure,
      (hdis' j).mono_left subset_closure⟩, hg⟩,
    ComplexStructurePath.isNearlySymmetricPathFor_smul_I hdiag g⟩⟩,
    hmeet, fun m => hw (mem_range_self m), hdis'⟩, rfl, rfl, inter_subset_left⟩

end FloerTheory.BorderedUniqueness

end
