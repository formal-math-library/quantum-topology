/-
Flat tangles of a marked surface: the notion of the proofs and the official one.
-/
import Canon.Lemmas.Links2.Proofs.MarkedSurface.UnmarkedCircle
import Canon.Lemmas.Links2.Proofs.StatedTangle.EmbeddedDiagram
import Canon.Lemmas.QuantumTrace.Lead.ArcHeights
import Canon.Lemmas.Topology.CircleMaps
import Canon.Other.Proofs.Skein.MarkedMulticurve
import Canon.Published2.FlatMulticurve

/-!
# Flat tangles

A tangle of framed curves over a marked surface lies flat in the sense of the proofs exactly when
its ends lie over boundary circles with marked points, its framing is vertical and the vertical
bands over its curves form an official flat tangle.  The multicurves of the proofs have their ends
over such circles.

## Main results

* `Published2.Links.MarkedSurface.isFlat_iff`
-/

noncomputable section

open Set Function Canon.Skein Published2.Links.StatedTangle
open scoped Manifold ContDiff

namespace Published2.Links.MarkedSurface

section Circle

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- A simple closed curve in an embedded diagram is one of its closed components. -/
theorem exists_range_eq_loop {α : Tangle F} (hα : α.IsEmbeddedDiagram) {γ : Circle → F}
    (hγ : Continuous γ) (hi : Injective γ) (hs : ∀ z, ∃ p : α.Param, (α.pointAt p).proj.1 = γ z) :
    ∃ i, range γ = range fun t => (α.loop i t).proj.1 := by
  obtain ⟨-, -, ill, ila, iaa⟩ := hα
  have hL (i) : Continuous fun t => (α.loop i t).proj.1 :=
    (contMDiff_shadow.comp (α.isTangleBand.loops.smooth i)).continuous
  have hA (j) : Continuous fun t : Icc (0 : ℝ) 1 => (α.arc j t).proj.1 :=
    ((contMDiff_shadow.comp_contMDiffOn (α.isTangleBand.smooth j)).continuousOn).domRestrict
  -- the closed components as embedded circles
  let e (i) : AddCircle (1 : ℝ) → F := Periodic.lift (f := fun t => (α.loop i t).proj.1)
    fun t => congrArg (fun p : FramedPoint F => p.proj.1) (α.isTangleBand.loops.periodic i t)
  have he (i) : Topology.IsClosedEmbedding (e i) := by
    refine Continuous.isClosedEmbedding (continuous_coinduced_dom.2 (hL i)) ?_
    rintro ⟨s⟩ ⟨t⟩ h
    obtain ⟨-, k, rfl⟩ := ill i i s t h
    have hk : ((k : ℝ) : AddCircle (1 : ℝ)) = 0 := (AddCircle.coe_eq_zero_iff 1).2 ⟨k, by simp⟩
    change (s : AddCircle (1 : ℝ)) = ((s + k : ℝ) : AddCircle (1 : ℝ))
    rw [AddCircle.coe_add, hk, add_zero]
  have hre (i) : range (e i) = range fun t => (α.loop i t).proj.1 :=
    (QuotientAddGroup.mk_surjective.range_comp (e i)).symm
  have ha (j) : Topology.IsClosedEmbedding fun t : Icc (0 : ℝ) 1 => (α.arc j t).proj.1 :=
    (hA j).isClosedEmbedding fun s t h => Subtype.ext (iaa j j s s.2 t t.2 h).2
  -- the curve lies in one component
  let P : Fin α.numLoops ⊕ Fin α.numArcs → Set F :=
    Sum.elim (fun i => range (e i)) fun j => range fun t : Icc (0 : ℝ) 1 => (α.arc j t).proj.1
  have hP (κ) : IsClosed (P κ) := by
    rcases κ with i | j
    exacts [(he i).isClosed_range, (ha j).isClosed_range]
  have hdisj {κ κ'} {x : F} (h : x ∈ P κ) (h' : x ∈ P κ') : κ = κ' := by
    rcases κ with i | j <;> rcases κ' with i' | j'
    · rw [show P (.inl i) = range (e i) from rfl, hre] at h
      rw [show P (.inl i') = range (e i') from rfl, hre] at h'
      obtain ⟨⟨s, rfl⟩, t, ht⟩ := h, h'
      exact congrArg _ (ill i i' s t ht.symm).1
    · rw [show P (.inl i) = range (e i) from rfl, hre] at h
      obtain ⟨⟨s, rfl⟩, t, ht⟩ := h, h'
      exact absurd ht.symm (ila i j' s t t.2)
    · rw [show P (.inl i') = range (e i') from rfl, hre] at h'
      obtain ⟨⟨t, rfl⟩, s, hs'⟩ := h, h'
      exact absurd hs' (ila i' j s t t.2)
    · obtain ⟨⟨s, rfl⟩, t, ht⟩ := h, h'
      exact congrArg _ (iaa j j' s s.2 t t.2 ht.symm).1
  have hcov (z) : ∃ κ, γ z ∈ P κ := by
    obtain ⟨⟨i, t⟩ | ⟨j, t⟩, h⟩ := hs z
    exacts [⟨.inl i, (hre i).ge ⟨t, h⟩⟩, ⟨.inr j, t, h⟩]
  obtain ⟨κ, hκ⟩ := hcov 1
  have hall : γ ⁻¹' P κ = univ := by
    refine (isClopen_iff.1 ⟨(hP κ).preimage hγ, ?_⟩).resolve_left
      (Nonempty.ne_empty ⟨1, hκ⟩)
    have : γ ⁻¹' P κ = (⋃ κ' ∈ {κ' | κ' ≠ κ}, γ ⁻¹' P κ')ᶜ := by
      ext z
      simp only [mem_preimage, mem_compl_iff, mem_iUnion, mem_ofPred_eq, exists_prop, not_exists,
        not_and]
      refine ⟨fun h κ' hne h' => hne (hdisj h' h), fun h => ?_⟩
      obtain ⟨κ', h'⟩ := hcov z
      by_contra hz
      exact h κ' (fun e => hz (e ▸ h')) h'
    rw [this, isOpen_compl_iff]
    exact (toFinite _).isClosed_biUnion fun κ' _ => (hP κ').preimage hγ
  rw [eq_univ_iff_forall] at hall
  rcases κ with i | j
  · refine ⟨i, ?_⟩
    let g : Circle → AddCircle (1 : ℝ) := fun z =>
      (he i).isEmbedding.toHomeomorph.symm ⟨γ z, hall z⟩
    have hg : ∀ z, e i (g z) = γ z := fun z =>
      congrArg Subtype.val ((he i).isEmbedding.toHomeomorph.apply_symm_apply ⟨γ z, hall z⟩)
    have hgc : Continuous g :=
      (he i).isEmbedding.toHomeomorph.symm.continuous.comp (hγ.subtype_mk _)
    let φ := AddCircle.homeomorphCircle (one_ne_zero (α := ℝ))
    have hsurj := Circle.surjective_of_continuous_of_injective (φ.continuous.comp hgc)
      (φ.injective.comp fun z w h => hi ((hg z).symm.trans ((congrArg (e i) h).trans (hg w))))
    rw [← hre]
    refine Subset.antisymm (range_subset_iff.2 fun z => hall z) ?_
    rintro _ ⟨x, rfl⟩
    obtain ⟨z, hz⟩ := hsurj (φ x)
    exact ⟨z, (hg z).symm.trans (congrArg (e i) (φ.injective hz))⟩
  · refine absurd ?_ (Circle.not_injective_of_continuous (f := fun z =>
      ((ha j).isEmbedding.toHomeomorph.symm ⟨γ z, hall z⟩ : Icc (0 : ℝ) 1).1) ?_)
    · intro z w h
      exact hi (congrArg Subtype.val
        ((ha j).isEmbedding.toHomeomorph.symm.injective (Subtype.ext h)))
    · exact continuous_subtype_val.comp
        ((ha j).isEmbedding.toHomeomorph.symm.continuous.comp (hγ.subtype_mk _))

/-- No curve in an embedded diagram bounds a disc exactly when no closed component is trivial. -/
theorem forall_not_boundsDisk_iff {α : Tangle F} (hα : α.IsEmbeddedDiagram) :
    (∀ C ⊆ range fun p => (α.pointAt p).proj.1, ¬ Surface.BoundsDisk C) ↔
      ∀ i, ¬ α.IsTrivialLoop i := by
  refine ⟨fun h i => h _ ?_, fun h C hC => ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact ⟨.inl (i, t), rfl⟩
  · rintro ⟨f, hf, rfl⟩
    obtain ⟨i, hi⟩ := exists_range_eq_loop hα
      (γ := fun z : Circle => f ⟨z, mem_closedBall_zero_iff.2 z.norm_coe.le⟩)
      (hf.continuous.comp (continuous_subtype_val.subtype_mk _))
      (fun z w e => Subtype.ext (Subtype.mk.inj (hf.injective e)))
      fun z => hC ⟨_, z.norm_coe, rfl⟩
    refine h i ⟨f, hf, hi ▸ ?_⟩
    ext x
    exact ⟨fun ⟨z, hz, e⟩ => ⟨⟨z, mem_sphere_zero_iff_norm.2 hz⟩, e⟩,
      fun ⟨z, e⟩ => ⟨_, z.norm_coe, e⟩⟩

end Circle

variable {S : Canon.MarkedSurface} {α : Canon.Skein.StatedTangle S.punctured}
  {T : Skein.StatedSurfaceTangle (𝓡∂ 2) S.punctured}

/-- A tangle with ends over boundary circles with marked points is positively ordered exactly when
the vertical bands over its curves are. -/
theorem isPositivelyOrdered_iff (h : IsVerticalBandsOf α T)
    (hα : ∀ q : α.End, HasMarkedCircle (α.endPoint q).proj.1) :
    α.IsPositivelyOrdered ↔ T.IsPositivelyOrdered (puncturedOrientation S) := by
  obtain ⟨r, hr, hp, hT⟩ := h
  have hm (x : S.punctured × ℝ) : x ∈ T.1.1 ↔
      ∃ p : α.Param, (α.pointAt p).proj.1 = x.1 ∧ |x.2 - (α.pointAt p).height| ≤ r := by
    rw [hT]
    exact mem_bandSystemSet_uprightBand hr
  have hend (x : S.punctured × ℝ) (hx : x ∈ T.1.1) (hb : x.1 ∈ (𝓡∂ 2).boundary S.punctured) :
      ∃ q : α.End, (α.endPoint q).proj.1 = x.1 ∧ |x.2 - (α.endPoint q).height| ≤ r := by
    obtain ⟨⟨i, t⟩ | ⟨j, t⟩, e, hd⟩ := (hm x).1 hx
    · exact absurd (e ▸ hb) (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
        (α.isTangleBand.loop_interior i t))
    · obtain ⟨b, hb⟩ := α.mem_endTimes_of_boundary j t.2 (e ▸ hb)
      refine ⟨(j, b), ?_⟩
      rw [Tangle.endPoint, hb]
      exact ⟨e, hd⟩
  have hmem (q : α.End) (z : ℝ) (h₁ : -r ≤ z - (α.endPoint q).height)
      (h₂ : z - (α.endPoint q).height ≤ r) : ((α.endPoint q).proj.1, z) ∈ T.1.1 :=
    (hm _).2 ⟨α.endParam q, rfl, abs_le.2 ⟨h₁, h₂⟩⟩
  refine ⟨fun h x hx y hy hxy => ?_, fun h p q hpq => ?_⟩
  · have hb : x.1 ∈ (𝓡∂ 2).boundary S.punctured ∧ y.1 ∈ (𝓡∂ 2).boundary S.punctured := by
      obtain ⟨ψ, hψ, v, -, w, -, hv, hw, -, e, e'⟩ := hxy
      exact ⟨e ▸ (hψ.2.2.2 v).2 hv, e' ▸ (hψ.2.2.2 w).2 hw⟩
    obtain ⟨p, ep, hdp⟩ := hend x hx hb.1
    obtain ⟨q, eq, hdq⟩ := hend y hy hb.2
    have hxm : HasMarkedCircle x.1 := ep ▸ hα p
    have hxy' := (boundaryPrecedes_iff hxm).2 hxy
    have hlt := h p q (by rwa [ep, eq])
    by_contra hle
    rw [not_lt] at hle
    rw [abs_le] at hdp hdq
    have hmp := hmem p ((α.endPoint q).height - r) (by linarith) (by linarith)
    have hmq := hmem q ((α.endPoint q).height - r) (by linarith) (by linarith)
    rw [hT, ep] at hmp
    rw [hT, eq] at hmq
    have e := hp.2.2.2 _ hmp _ hmq ?_ ?_ (connectedComponentIn_eq (sameBoundaryEdge hxy')) rfl
    · exact Canon.MarkedSurface.not_boundaryPrecedes_self hxm
        ((congrArg (fun z : S.punctured × ℝ => S.BoundaryPrecedes x.1 z.1) e).mpr hxy')
    all_goals rw [ModelWithCorners.boundary_of_boundaryless_right]
    exacts [⟨hb.1, mem_univ _⟩, ⟨hb.2, mem_univ _⟩]
  · exact h _ (hmem p (α.endPoint p).height (by simp [hr.le]) (by simp [hr.le])) _
      (hmem q (α.endPoint q).height (by simp [hr.le]) (by simp [hr.le]))
      ((boundaryPrecedes_iff (hα p)).1 hpq)

/-- The vertical bands over a tangle lie over its curves. -/
theorem image_fst (h : IsVerticalBandsOf α T) :
    Prod.fst '' T.1.1 = range fun p => (α.pointAt p).proj.1 := by
  obtain ⟨r, hr, -, hT⟩ := h
  rw [hT]
  ext x
  refine ⟨?_, ?_⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨p, hp, -⟩ := (mem_bandSystemSet_uprightBand hr).1 hy
    exact ⟨p, hp⟩
  · rintro ⟨p, rfl⟩
    exact ⟨(α.pointAt p).proj, (mem_bandSystemSet_uprightBand hr).2
      ⟨p, rfl, (by simp [FramedPoint.height, hr.le])⟩, rfl⟩

/-- A tangle with ends over boundary circles with marked points lies flat in the sense of the proofs
exactly when its framing points vertically upwards and given vertical bands over its curves are an
official flat tangle. -/
theorem isFlat_iff_of_isVerticalBandsOf (h : IsVerticalBandsOf α T)
    (hα : ∀ q : α.End, HasMarkedCircle (α.endPoint q).proj.1) :
    Canon.MarkedSurface.IsFlat α.toTangle ↔
      α.IsVertical ∧ Published2.IsFlat (puncturedOrientation S) T := by
  constructor
  · rintro ⟨he, hl, ho⟩
    obtain ⟨hd, h0⟩ := isEmbedded he h
    exact ⟨⟨he.1, he.2.1⟩, hd, h0, image_fst h ▸ (forall_not_boundsDisk_iff he).2 hl,
      (isPositivelyOrdered_iff h hα).1 ho⟩
  · rintro ⟨hv, -, h0, hl, ho⟩
    have he := isEmbeddedDiagram hv h h0
    exact ⟨he, (forall_not_boundsDisk_iff he).1 (image_fst h ▸ hl),
      (isPositivelyOrdered_iff h hα).2 ho⟩

/-- The ends of a tangle which is positively ordered in the sense of the proofs lie over boundary
circles with marked points. -/
theorem hasMarkedCircle_of_isPositivelyOrdered (h : α.IsPositivelyOrdered) (q : α.End) :
    HasMarkedCircle (α.endPoint q).proj.1 := by
  by_contra hq
  exact (h q q (boundaryPrecedes_iff_or.2
    (.inr ⟨rfl, α.isTangleBand.end_boundary q.1 q.2, hq⟩))).false

/-- **Flat tangles.**  A tangle lies flat in the sense of the proofs exactly when its ends lie over
boundary circles with marked points, its framing points vertically upwards and the vertical bands
over its curves form an official flat tangle. -/
theorem isFlat_iff : Canon.MarkedSurface.IsFlat α.toTangle ↔
    (∀ q : α.End, HasMarkedCircle (α.endPoint q).proj.1) ∧ α.IsVertical ∧
      ∃ T, IsVerticalBandsOf α T ∧ Published2.IsFlat (puncturedOrientation S) T := by
  refine ⟨fun h => ?_,
    fun ⟨hα, hv, T, hT, hf⟩ => (isFlat_iff_of_isVerticalBandsOf hT hα).2 ⟨hv, hf⟩⟩
  have hα := hasMarkedCircle_of_isPositivelyOrdered (α := α) h.2.2
  obtain ⟨T, hT, -⟩ := exists_isEmbedded h.1
  obtain ⟨hv, hf⟩ := (isFlat_iff_of_isVerticalBandsOf hT hα).1 h
  exact ⟨hα, hv, T, hT, hf⟩

end Published2.Links.MarkedSurface
