/-
The triple with a handle: general position, duality and intersection numbers.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.IntersectionForm
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Stabilisation.Setting
import Canon.Lemmas.Surface.TorusType

/-!
# The triple with a handle

The old circles on the sewn surface, each family with one circle of the handle more, are three
attaching families in general position at the old basepoint.  Dual families stay dual, so that
the triple is subordinate to a link whose components are as many as the circles of a family.  Old
circles keep their intersection numbers, new ones have those of the torus, and an old and a new
circle do not meet.

## Main results

* `FloerTheory.AbsoluteGrading.IsHandleTriple.isPointedTriple`: the handle on the torus.
* `FloerTheory.AbsoluteGrading.IsHandleSetting.isPointedTriple`: general position.
* `FloerTheory.AbsoluteGrading.IsHandleSetting.isTwoHandleTriple`: the dual case.
* `FloerTheory.AbsoluteGrading.algebraicIntersection_oldMap`,
  `FloerTheory.AbsoluteGrading.algebraicIntersection_newMap`: the intersection numbers.
-/

open Set Function Metric FloerAnalysis FloerAnalysis.Stab HeegaardFloer Manifold3
open FloerTheory.GradingAgreement (IsDualPair)
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FloerTheory.AbsoluteGrading

/-- A sign of crossing is not zero exactly when the frame of the velocities is not degenerate. -/
theorem crossingSign_ne_zero_iff {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    {γ γ' : Circle → S} {s t : Circle} :
    crossingSign γ γ' s t ≠ 0 ↔ (conj (velocity γ s) * velocity γ' t).im ≠ 0 := by
  rw [crossingSign, Ne, Ne, ← sign_eq_zero_iff (α := ℝ)]
  cases SignType.sign (conj (velocity γ s) * velocity γ' t).im <;> simp

/-- The circles of a handle are a pointed triple on the torus at the puncture. -/
theorem IsHandleTriple.isPointedTriple {δ : Fin 3 → Circle → AngleTorus} (h : IsHandleTriple δ) :
    IsPointedTriple (fun _ : Fin 1 => δ 0) (fun _ => δ 1) (fun _ => δ 2) torusCenter := by
  have hset : ∀ i, circleSet (fun _ : Fin 1 => δ i) = range (δ i) := fun i => iUnion_const _
  have hfam : ∀ i, IsAttachingFamily (fun _ : Fin 1 => δ i) torusCenter := fun i => by
    refine ⟨fun _ => ?_, fun j k hjk => absurd (Subsingleton.elim j k) hjk, ?_, ?_⟩
    · have := SmoothEmbedding.isManifold_real AngleTorus
      exact SmoothEmbedding.isSmoothEmbedding_comp_circle (ι := id) contMDiff_id
        (fun x => by rw [mfderiv_id]; exact injective_id) (fun _ => rfl) (h.injective i)
        (h.contMDiff i) (h.velocity_ne_zero i)
    · rw [hset]
      exact h.isPreconnected_compl i
    · rw [hset]
      rintro ⟨t, ht⟩
      exact h.notMem i t (ht ▸ torusCoordinates.point_mem 0)
  have htr : ∀ i j, i ≠ j → IsTransversePair (fun _ : Fin 1 => δ i) (fun _ => δ j) :=
    fun i j hij _ _ s t e => crossingSign_ne_zero_iff.2 (h.transverse i j hij s t e)
  exact ⟨Surface.isOfType_torus, hfam 0, hfam 1, hfam 2, htr 0 1 (by decide), htr 0 2 (by decide),
    htr 1 2 (by decide), by rw [hset, hset, hset]; exact h.triple⟩

variable {D : PointedDiagram} {C : BoundaryCoordinates D.Surface 1} {z : D.Surface}
  {a b c : Fin D.d → Circle → D.Surface} {δ : Fin 3 → Circle → AngleTorus}

/-- A circle of the torus off the coordinate at the puncture is in the new piece. -/
theorem mem_newMap_source (hc : (C.coord 0).target = ball 0 4) {y : AngleTorus}
    (hy : y ∉ (torusCoordinates.coord 0).source) : y ∈ (newMap C).source := by
  rw [newMap_source C hc]
  exact notMem_small_disc torusCoordinates hy

/-- A point off the coordinate disc is in the old piece. -/
theorem mem_oldMap_source {x : D.Surface} (hx : x ∉ (C.coord 0).source) :
    x ∈ (oldMap C).source := by
  rw [oldMap_source]
  exact notMem_small_disc C hx

/-- An old and a new circle do not meet. -/
theorem disjoint_range_oldMap_newMap (hc : (C.coord 0).target = ball 0 4)
    {γ : Circle → D.Surface} (hγ : ∀ t, γ t ∈ (oldMap C).source) {η : Circle → AngleTorus}
    (hη : ∀ t, η t ∉ (torusCoordinates.coord 0).source) :
    Disjoint (range (oldMap C ∘ γ)) (range (newMap C ∘ η)) := by
  rw [range_comp (newMap C) η]
  exact disjoint_left.2 (forall_mem_range.2 fun t =>
    oldMap_notMem_newMap_image C (hγ t) (disjoint_right.2 (forall_mem_range.2 hη)) hc)

/-- Old circles keep their intersection number. -/
theorem algebraicIntersection_oldMap {γ γ' : Circle → D.Surface}
    (hγ : ∀ t, γ t ∈ (oldMap C).source) (hγ' : ∀ t, γ' t ∈ (oldMap C).source) :
    algebraicIntersection (oldMap C ∘ γ) (oldMap C ∘ γ') = algebraicIntersection γ γ' := by
  have hset : {p : Circle × Circle | (oldMap C ∘ γ) p.1 = (oldMap C ∘ γ') p.2} =
      {p | γ p.1 = γ' p.2} :=
    Set.ext fun p => ⟨(oldMap C).injOn (hγ _) (hγ' _), congrArg _⟩
  simp only [algebraicIntersection, crossingSign, velocity_oldMap_comp C hγ,
    velocity_oldMap_comp C hγ', hset]

/-- New circles have the intersection number of the torus. -/
theorem algebraicIntersection_newMap (hc : (C.coord 0).target = ball 0 4)
    {η η' : Circle → AngleTorus} (hη : ∀ t, η t ∉ (torusCoordinates.coord 0).source)
    (hη' : ∀ t, η' t ∉ (torusCoordinates.coord 0).source) :
    algebraicIntersection (newMap C ∘ η) (newMap C ∘ η') = algebraicIntersection η η' := by
  have hset : {p : Circle × Circle | (newMap C ∘ η) p.1 = (newMap C ∘ η') p.2} =
      {p | η p.1 = η' p.2} :=
    Set.ext fun p =>
      ⟨(newMap C).injOn (mem_newMap_source hc (hη _)) (mem_newMap_source hc (hη' _)), congrArg _⟩
  simp only [algebraicIntersection, crossingSign, velocity_newMap_comp C hc hη,
    velocity_newMap_comp C hc hη', hset]

/-- An old and a new circle have intersection number zero, in either order. -/
theorem algebraicIntersection_mixed (hc : (C.coord 0).target = ball 0 4)
    {γ : Circle → D.Surface} (hγ : ∀ t, γ t ∈ (oldMap C).source) {η : Circle → AngleTorus}
    (hη : ∀ t, η t ∉ (torusCoordinates.coord 0).source) :
    algebraicIntersection (oldMap C ∘ γ) (newMap C ∘ η) = 0 ∧
      algebraicIntersection (newMap C ∘ η) (oldMap C ∘ γ) = 0 :=
  ⟨algebraicIntersection_eq_zero_of_disjoint (disjoint_range_oldMap_newMap hc hγ hη),
    algebraicIntersection_eq_zero_of_disjoint (disjoint_range_oldMap_newMap hc hγ hη).symm⟩

/-- An attaching family with a circle of the handle more is an attaching family. -/
theorem isAttachingFamily_modelCircles (hc : (C.coord 0).target = ball 0 4)
    {g : Fin D.d → Circle → D.Surface} (hg : IsAttachingFamily g z)
    (hgs : ∀ i t, g i t ∉ (C.coord 0).source) (hz : z ∉ (C.coord 0).source)
    (h : IsHandleTriple δ) (k : Fin 3) :
    IsAttachingFamily (modelCircles D C g (δ k)) (oldMap C z) := by
  have hgo : ∀ i t, g i t ∈ (oldMap C).source := fun i t => mem_oldMap_source (hgs i t)
  have hgd : Disjoint (C.coord 0).source (circleSet g) :=
    disjoint_right.2 fun x hx => by
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
      exact hgs i t
  have hgc : IsClosed (circleSet g) :=
    isClosed_iUnion_of_finite fun i => (isCompact_range (hg.1 i).contMDiff.continuous).isClosed
  have hTs : Disjoint (torusCoordinates.coord 0).source (range (δ k)) :=
    disjoint_right.2 (forall_mem_range.2 (h.notMem k))
  have hTc : IsClosed (range (δ k)) := by
    have := h.isPointedTriple
    obtain ⟨-, h0, h1, h2, -⟩ := this
    match k with
    | 0 => exact (isCompact_range (h0.1 0).contMDiff.continuous).isClosed
    | 1 => exact (isCompact_range (h1.1 0).contMDiff.continuous).isClosed
    | 2 => exact (isCompact_range (h2.1 0).contMDiff.continuous).isClosed
  have hU : circleSet (modelCircles D C g (δ k)) =
      oldMap C '' circleSet g ∪ newMap C '' range (δ k) := iUnion_range_modelCircles D C g (δ k)
  have hzU : oldMap C z ∉ oldMap C '' circleSet g ∪ newMap C '' range (δ k) := by
    rintro (⟨x, hx, he⟩ | hz')
    · refine hg.2.2.2 ?_
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
      exact (oldMap C).injOn (hgo i t) (mem_oldMap_source hz) he ▸ hx
    · exact oldMap_notMem_newMap_image C (mem_oldMap_source hz) hTs hc hz'
  refine ⟨fun i => isSmoothEmbedding_modelCircles hc hgo hg.1 (h.notMem k) (h.injective k)
    (h.contMDiff k) (h.velocity_ne_zero k) i,
    disjoint_modelCircles hc hgo hg.2.1 (h.notMem k), ?_, hU ▸ hzU⟩
  rw [hU]
  have hmem : ∀ p ∉ oldMap C '' circleSet g ∪ newMap C '' range (δ k), oldMap C z ∈
      connectedComponentIn (oldMap C '' circleSet g ∪ newMap C '' range (δ k))ᶜ p := fun p hp =>
    (existsUnique_mem_component C (w := fun _ : Unit => z) hc hgc hgd (fun _ => hz) hTc hTs
      (h.isPreconnected_compl k) (fun q hq => ⟨(), hg.2.2.1.subset_connectedComponentIn hq
        subset_rfl hg.2.2.2, fun _ _ => rfl⟩) hp).exists.choose_spec
  have heq : (oldMap C '' circleSet g ∪ newMap C '' range (δ k))ᶜ =
      connectedComponentIn (oldMap C '' circleSet g ∪ newMap C '' range (δ k))ᶜ (oldMap C z) :=
    Subset.antisymm (fun p hp => by
      rw [← connectedComponentIn_eq (hmem p hp)]
      exact mem_connectedComponentIn hp) (connectedComponentIn_subset _ _)
  rw [heq]
  exact isPreconnected_connectedComponentIn

namespace IsHandleSetting

variable (h : IsHandleSetting C z a b c δ)
include h

/-- The old circles lie in the old piece. -/
theorem mem_source (i : Fin D.d) (t : Circle) :
    a i t ∈ (oldMap C).source ∧ b i t ∈ (oldMap C).source ∧ c i t ∈ (oldMap C).source :=
  ⟨mem_oldMap_source (h.notMem_source i t).1, mem_oldMap_source (h.notMem_source i t).2.1,
    mem_oldMap_source (h.notMem_source i t).2.2⟩

/-- **The triple with a handle** is in general position at the old basepoint. -/
theorem isPointedTriple :
    IsPointedTriple (modelCircles D C a (δ 0)) (modelCircles D C b (δ 1))
      (modelCircles D C c (δ 2)) (oldMap C z) := by
  obtain ⟨hS, ha, hb, hc, hab, hac, hbc, ht⟩ := h.triple
  have hna := fun i t => (h.notMem_source i t).1
  have hnb := fun i t => (h.notMem_source i t).2.1
  have hnc := fun i t => (h.notMem_source i t).2.2
  have hx : ∀ {g g' : Fin D.d → Circle → D.Surface}, IsTransversePair g g' →
      (∀ i t, g i t ∉ (C.coord 0).source) → (∀ i t, g' i t ∉ (C.coord 0).source) →
      ∀ k l, k ≠ l → IsTransversePair (modelCircles D C g (δ k)) (modelCircles D C g' (δ l)) :=
    fun hgg hg hg' k l hkl i j s t e => crossingSign_ne_zero_iff.2 <|
      crosses_modelCircles h.target hg hg'
        (fun i j s t e => crossingSign_ne_zero_iff.1 (hgg i j s t e)) (h.handle.notMem k)
        (h.handle.notMem l) (h.handle.transverse k l hkl) i j s t e
  refine ⟨isOfType_modelSurface C hS,
    isAttachingFamily_modelCircles h.target ha hna h.basepoint_notMem h.handle 0,
    isAttachingFamily_modelCircles h.target hb hnb h.basepoint_notMem h.handle 1,
    isAttachingFamily_modelCircles h.target hc hnc h.basepoint_notMem h.handle 2,
    hx hab hna hnb 0 1 (by decide), hx hac hna hnc 0 2 (by decide),
    hx hbc hnb hnc 1 2 (by decide), ?_⟩
  have hT : ∀ k, Disjoint (torusCoordinates.coord 0).source (range (δ k)) := fun k =>
    disjoint_right.2 (forall_mem_range.2 (h.handle.notMem k))
  simp only [circleSet, iUnion_range_modelCircles]
  refine eq_empty_of_forall_notMem fun q hq => ?_
  obtain ⟨⟨h0, h1⟩, h2⟩ := hq
  rcases h0 with ⟨x, hx0, rfl⟩ | ⟨y, hy0, rfl⟩
  · obtain ⟨i, u, rfl⟩ := mem_iUnion.1 hx0
    have hxs := (h.mem_source i u).1
    have hback : ∀ {g : Fin D.d → Circle → D.Surface} {k},
        (∀ i t, g i t ∈ (oldMap C).source) →
        oldMap C (a i u) ∈ oldMap C '' (⋃ i, range (g i)) ∪ newMap C '' range (δ k) →
        a i u ∈ circleSet g := fun hg hm => by
      rcases hm with ⟨x, hx, he⟩ | hm
      · obtain ⟨j, v, rfl⟩ := mem_iUnion.1 hx
        exact (oldMap C).injOn (hg j v) hxs he ▸ hx
      · exact absurd hm (oldMap_notMem_newMap_image C hxs (hT _) h.target)
    exact ht.subset ⟨⟨hx0, hback (fun i t => (h.mem_source i t).2.1) h1⟩,
      hback (fun i t => (h.mem_source i t).2.2) h2⟩
  · have hys : y ∈ (newMap C).source :=
      mem_newMap_source h.target fun hs => disjoint_left.1 (hT 0) hs hy0
    have hback : ∀ {g : Fin D.d → Circle → D.Surface} {k},
        (∀ i t, g i t ∈ (oldMap C).source) →
        newMap C y ∈ oldMap C '' (⋃ i, range (g i)) ∪ newMap C '' range (δ k) →
        y ∈ range (δ k) := fun {g k} hg hm => by
      rcases hm with ⟨x, hx, he⟩ | ⟨_, ⟨v, rfl⟩, he⟩
      · obtain ⟨j, v, rfl⟩ := mem_iUnion.1 hx
        exact absurd (he.symm ▸ mem_image_of_mem _ hy0)
          (oldMap_notMem_newMap_image C (hg j v) (hT 0) h.target)
      · exact ⟨v, (newMap C).injOn (mem_newMap_source h.target (h.handle.notMem k v)) hys he⟩
    exact h.handle.triple.subset ⟨⟨hy0, hback (fun i t => (h.mem_source i t).2.1) h1⟩,
      hback (fun i t => (h.mem_source i t).2.2) h2⟩

/-- Dual families stay dual. -/
theorem isDualPair (hd : IsDualPair b c) :
    IsDualPair (modelCircles D C b (δ 1)) (modelCircles D C c (δ 2)) := by
  have hb := fun i t => (h.mem_source i t).2.1
  have hc := fun i t => (h.mem_source i t).2.2
  have hmix : ∀ i j, Disjoint (range (oldMap C ∘ b i)) (range (newMap C ∘ δ j)) := fun i j =>
    disjoint_range_oldMap_newMap h.target (hb i) (h.handle.notMem j)
  have hmix' : ∀ i j, Disjoint (range (oldMap C ∘ c i)) (range (newMap C ∘ δ j)) := fun i j =>
    disjoint_range_oldMap_newMap h.target (hc i) (h.handle.notMem j)
  refine ⟨fun i j hij => ?_, fun i => ?_, h.isPointedTriple.2.2.2.2.2.2.1⟩
  · induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => exact absurd rfl hij
      | cast j => simpa [modelCircles] using (hmix' j 1).symm
    | cast i =>
      induction j using Fin.lastCases with
      | last => simpa [modelCircles] using hmix i 2
      | cast j =>
        simp only [modelCircles, Fin.snoc_castSucc]
        refine disjoint_left.2 ?_
        rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
        exact disjoint_left.1 (hd.disjoint i j fun e => hij (congrArg Fin.castSucc e)) ⟨s, rfl⟩
          ⟨t, (oldMap C).injOn (hc j t) (hb i s) ht⟩
  · induction i using Fin.lastCases with
    | last =>
      obtain ⟨p, hp⟩ := h.handle.meet_once 1 2 (by decide)
      refine ⟨newMap C p, ?_⟩
      simp only [modelCircles, Fin.snoc_last, range_comp]
      rw [← (newMap C).injOn.image_inter
        (range_subset_iff.2 fun t => mem_newMap_source h.target (h.handle.notMem 1 t))
        (range_subset_iff.2 fun t => mem_newMap_source h.target (h.handle.notMem 2 t)), hp,
        image_singleton]
    | cast i =>
      obtain ⟨p, hp⟩ := hd.meet_once i
      refine ⟨oldMap C p, ?_⟩
      simp only [modelCircles, Fin.snoc_castSucc, range_comp]
      rw [← (oldMap C).injOn.image_inter (range_subset_iff.2 (hb i)) (range_subset_iff.2 (hc i)),
        hp, image_singleton]

/-- With dual families the triple is subordinate to a link of `d + 1` components. -/
theorem isTwoHandleTriple (hd : IsDualPair b c) :
    IsTwoHandleTriple (modelCircles D C a (δ 0)) (modelCircles D C b (δ 1))
      (modelCircles D C c (δ 2)) (oldMap C z) (D.d + 1) := by
  refine ⟨h.isPointedTriple, 1, Finset.univ, by simp,
    fun i j hij => (h.isDualPair hd).disjoint i j fun e => hij e.symm, fun i _ => ?_,
    fun i hi => absurd (Finset.mem_univ i) hi⟩
  obtain ⟨p, hp⟩ := (h.isDualPair hd).meet_once i
  rw [Equiv.Perm.one_apply, hp, ncard_singleton]

end IsHandleSetting

end FloerTheory.AbsoluteGrading

end
