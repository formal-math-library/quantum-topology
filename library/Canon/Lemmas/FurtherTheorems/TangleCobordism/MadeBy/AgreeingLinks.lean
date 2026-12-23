/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Diagram.MarkedShadow.Regular
import Canon.Lemmas.Diagram.PlaneSymmetry
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Gluing.Frame
import Canon.Lemmas.FurtherTheorems.TangleCobordism.MadeBy.ArcLift
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Marks.Plane

/-!
# Links that agree off a region of the plane

The links of two frames may be the same oriented curves off a region of the plane.  Running along
one of them off the region, one runs along the other, and over the crossings off the region the two
frames have the same darts.

## Main definitions

* `FurtherTheorems.TangleCobordism.LinksAgreeOff`: two links are the same oriented curves off a region.
* `FurtherTheorems.TangleCobordism.IsSameDart`: two darts with the same place and direction.

## Main results

* `FurtherTheorems.TangleCobordism.LinksAgreeOff.exists_runs`: running along both links.
* `FurtherTheorems.TangleCobordism.LinksAgreeOff.exists_isSameDart`,
  `FurtherTheorems.TangleCobordism.IsSameDart.rot`: the darts over common crossings.
-/

open Set Function Diagram
open scoped Manifold ContDiff

namespace FurtherTheorems.TangleCobordism

variable {X Y : Σ P : PD, P.Orientation}

section Component

variable {n : ℕ} (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)

/-- The components of a link in space are closed. -/
theorem isClosed_range_component (i : Fin n) : IsClosed (range (L i)) := by
  rw [← (L.periodic i).image_Icc Real.two_pi_pos 0]
  exact (isCompact_Icc.image (L.contMDiff i).continuous).isClosed

/-- A connected part of a link lies on one component. -/
theorem exists_subset_range_component {A : Set (EuclideanSpace ℝ (Fin 3))} (hA : IsPreconnected A)
    (hne : A.Nonempty) (h : A ⊆ L.carrier) : ∃ i, A ⊆ range (L i) := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨i, s, rfl⟩ := mem_iUnion.1 (h hx)
  refine ⟨i, (isPreconnected_iff_subset_of_disjoint_closed.1 hA (range (L i))
    (⋃ k : {k // k ≠ i}, range (L k)) (isClosed_range_component L i)
    (isClosed_iUnion_of_finite fun k => isClosed_range_component L k) (fun x hx => ?_)
    ?_).resolve_right fun h2 => ?_⟩
  · obtain ⟨k, hk⟩ := mem_iUnion.1 (h hx)
    by_cases hki : k = i
    · exact Or.inl (hki ▸ hk)
    · exact Or.inr (mem_iUnion.2 ⟨⟨k, hki⟩, hk⟩)
  · refine eq_empty_of_forall_notMem ?_
    rintro _ ⟨-, ⟨v, rfl⟩, hw⟩
    obtain ⟨⟨k, hk⟩, w, hw⟩ := mem_iUnion.1 hw
    exact hk (L.injective hw).1
  · obtain ⟨⟨k, hk⟩, v, hv⟩ := mem_iUnion.1 (h2 hx)
    exact hk (L.injective hv).1

end Component

section Point

variable (F : Knot.Frame X)

/-- The place in space of a point of the link of a frame. -/
noncomputable def linkPoint (x : CirclePoint F.n) : EuclideanSpace ℝ (Fin 3) :=
  (F.link.periodic x.1).lift x.2

/-- The place of the point with a given parameter. -/
theorem linkPoint_circlePoint (i : Fin F.n) (θ : ℝ) :
    linkPoint F (circlePoint i θ) = F.link i θ :=
  (F.link.periodic i).lift_coe θ

/-- Different points of a link have different places. -/
theorem linkPoint_injective : Injective (linkPoint F) := by
  intro x y h
  obtain ⟨i, s, rfl⟩ := exists_circlePoint_eq x
  obtain ⟨j, t, rfl⟩ := exists_circlePoint_eq y
  rw [linkPoint_circlePoint, linkPoint_circlePoint] at h
  exact circlePoint_eq_iff.2 (F.link.injective h)

/-- The points are drawn below their places. -/
theorem vertProj_linkPoint (x : CirclePoint F.n) : vertProj (linkPoint F x) = planePoint F x := by
  obtain ⟨i, s, rfl⟩ := exists_circlePoint_eq x
  rw [linkPoint_circlePoint, planePoint_circlePoint, F.isProjectionOf.1]

end Point

/-- Off the region `U` of the plane the links of the frames `F` and `G` have the same points and run
through them in the same direction. -/
structure LinksAgreeOff (F : Knot.Frame X) (G : Knot.Frame Y) (U : Set (EuclideanSpace ℝ (Fin 2))) :
    Prop where
  /-- The first link is part of the second one and runs the same way. -/
  exists_eq : ∀ i s, F.diagram i s ∉ U → ∃ j t, G.link j t = F.link i s ∧
    SameRay ℝ (deriv (F.link i) s) (deriv (G.link j) t)
  /-- The second link is part of the first one. -/
  exists_eq' : ∀ j t, G.diagram j t ∉ U → ∃ i s, F.link i s = G.link j t

namespace LinksAgreeOff

variable {F : Knot.Frame X} {G : Knot.Frame Y} {U : Set (EuclideanSpace ℝ (Fin 2))}

/-- At a common point off the region the two links run in the same direction. -/
theorem sameRay (h : LinksAgreeOff F G U) {i : Fin F.n} {j : Fin G.n} {s t : ℝ}
    (hs : F.diagram i s ∉ U) (hst : G.link j t = F.link i s) :
    SameRay ℝ (deriv (F.link i) s) (deriv (G.link j) t) := by
  obtain ⟨k, u, hu, hr⟩ := h.exists_eq i s hs
  rwa [deriv_eq_of_sameParam G.link.periodic (G.link.injective (hu.trans hst.symm))] at hr

/-- The condition is symmetric. -/
theorem symm (h : LinksAgreeOff F G U) : LinksAgreeOff G F U where
  exists_eq j t ht := by
    obtain ⟨i, s, hs⟩ := h.exists_eq' j t ht
    refine ⟨i, s, hs, (h.sameRay ?_ hs.symm).symm⟩
    rwa [F.isProjectionOf.1, hs, ← G.isProjectionOf.1]
  exists_eq' i s hs := (h.exists_eq i s hs).imp fun _ => Exists.imp fun _ => And.left

/-- A piece of the first link off the region is a piece of the second one. -/
theorem exists_strictMonoOn (h : LinksAgreeOff F G U) {i : Fin F.n} {a b : ℝ} (hab : a < b)
    (hU : ∀ t ∈ Ioo a b, F.diagram i t ∉ U) : ∃ (j : Fin G.n) (ψ : ℝ → ℝ), Continuous ψ ∧
      StrictMonoOn ψ (Icc a b) ∧ ∀ t ∈ Icc a b, G.link j (ψ t) = F.link i t := by
  have hF : ∀ i, ContDiff ℝ ∞ (F.link i) := fun i => contMDiff_iff_contDiff.1 (F.link.contMDiff i)
  have hG : ∀ j, ContDiff ℝ ∞ (G.link j) := fun j => contMDiff_iff_contDiff.1 (G.link.contMDiff j)
  have hsub : F.link i '' Icc a b ⊆ G.link.carrier := by
    rw [← closure_Ioo hab.ne]
    refine (image_closure_subset_closure_image (hF i).continuous).trans
      (closure_minimal ?_ (isClosed_iUnion_of_finite (isClosed_range_component G.link)))
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨j, u, hu, -⟩ := h.exists_eq i t (hU t ht)
    exact mem_iUnion.2 ⟨j, u, hu⟩
  obtain ⟨j, hj⟩ := exists_subset_range_component G.link
    (isPreconnected_Icc.image _ (hF i).continuous.continuousOn)
    ((nonempty_Icc.2 hab.le).image _) hsub
  have hd : ∀ {n} (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
      (k : Fin n) t, deriv (L k) t ≠ 0 := fun L k t h0 => by
    refine L.mfderiv_ne_zero k t ?_
    rw [mfderiv_eq_fderiv]
    exact ContinuousLinearMap.ext_ring h0
  exact ⟨j, exists_strictMonoOn_of_image_subset (hF i) (hG j) Real.two_pi_pos (G.link.periodic j)
    (fun s t hst => (G.link.injective hst).2) (hd F.link i) (hd G.link j) hab.le hj
    fun t ht s hs => h.sameRay (hU t ht) hs⟩

/-- Running along the first link off the region one runs along the second link.  The points of the
set `S'` on the way are points of `S`. -/
theorem exists_runs (h : LinksAgreeOff F G U) {S : Set (CirclePoint F.n)}
    {S' : Set (CirclePoint G.n)} (hS : ∀ x x', linkPoint G x' = linkPoint F x →
      planePoint F x ∉ U → x' ∈ S' → x ∈ S) {x y : CirclePoint F.n}
    (hxy : Runs (planePoint F ⁻¹' U ∪ S) x y) : ∃ x' y', linkPoint G x' = linkPoint F x ∧
      linkPoint G y' = linkPoint F y ∧ Runs (planePoint G ⁻¹' U ∪ S') x' y' := by
  obtain ⟨i, s, rfl⟩ := exists_circlePoint_eq x
  obtain ⟨δ, hδ, rfl, hr⟩ := hxy
  have hs : s < s + δ := by linarith
  have hr' : ∀ t ∈ Ioo s (s + δ), circlePoint i t ∉ planePoint F ⁻¹' U ∪ S := fun t ht => by
    have := hr (t - s) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rwa [vadd_circlePoint, add_sub_cancel] at this
  obtain ⟨j, ψ, hψ, hm, he⟩ := h.exists_strictMonoOn hs fun t ht hU => hr' t ht (Or.inl (by
    rwa [mem_preimage, planePoint_circlePoint]))
  have he' : ∀ t ∈ Icc s (s + δ),
      linkPoint G (circlePoint j (ψ t)) = linkPoint F (circlePoint i t) := fun t ht => by
    rw [linkPoint_circlePoint, linkPoint_circlePoint, he t ht]
  have h0 := left_mem_Icc.2 hs.le
  have h1 := right_mem_Icc.2 hs.le
  refine ⟨circlePoint j (ψ s), circlePoint j (ψ (s + δ)), he' s h0, ?_, ?_⟩
  · rw [vadd_circlePoint]
    exact he' _ h1
  · have key := runs_of_lt (S := planePoint G ⁻¹' U ∪ S') (x := circlePoint j 0) (hm h0 h1 hs)
      fun θ hθ => ?_
    · simpa only [vadd_circlePoint, zero_add] using key
    · obtain ⟨t, ht, rfl⟩ := intermediate_value_Ioo hs.le hψ.continuousOn hθ
      have h2 := he' t (Ioo_subset_Icc_self ht)
      rw [vadd_circlePoint, zero_add]
      rintro (h3 | h3)
      · refine hr' t ht (Or.inl ?_)
        rwa [mem_preimage, ← vertProj_linkPoint, ← h2, vertProj_linkPoint]
      · exact hr' t ht (Or.inr (hS _ _ h2 (fun h4 => hr' t ht (Or.inl h4)) h3))

/-- The crossings of the second diagram off the region are crossings of the first one. -/
theorem mem_crossings (h : LinksAgreeOff F G U) {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∉ U)
    (hG : p ∈ G.diagram.crossings) : p ∈ F.diagram.crossings := by
  obtain ⟨j, j', t, t', rfl, ht, hne⟩ := hG
  obtain ⟨i, s, hs⟩ := h.exists_eq' j t hp
  obtain ⟨i', s', hs'⟩ := h.exists_eq' j' t' (by rwa [ht])
  refine ⟨i, i', s, s', ?_, ?_, fun he => hne (G.link.injective ?_)⟩
  · rw [F.isProjectionOf.1, hs, G.isProjectionOf.1]
  · rw [F.isProjectionOf.1, hs', ← ht, G.isProjectionOf.1]
  · rw [← hs, ← hs', PlaneDiagram.link_apply_eq_of_sameParam F.link he]

end LinksAgreeOff

/-- The dart `d'` of the frame `G` is at the place of the dart `d` of the frame `F` on the link, and
it leaves its crossing, or arrives at it, as `d` does. -/
structure IsSameDart (F : Knot.Frame X) (G : Knot.Frame Y) (d : X.1.Dart) (d' : Y.1.Dart) :
    Prop where
  /-- The darts are at one place. -/
  linkPoint_eq : linkPoint G (dartPoint G (.inl d')) = linkPoint F (dartPoint F (.inl d))
  /-- The darts have the same direction. -/
  out_eq : Y.2.out d' = X.2.out d

section Dart

variable {F : Knot.Frame X} {G : Knot.Frame Y} {U : Set (EuclideanSpace ℝ (Fin 2))}
  {d : X.1.Dart} {d' e' : Y.1.Dart}

/-- The places of darts are drawn at their crossings. -/
theorem planePoint_dartPoint (F : Knot.Frame X) (d : X.1.Dart) :
    planePoint F (dartPoint F (.inl d)) = F.dartPoint d :=
  planePoint_circlePoint F _ _

/-- The darts at one crossing are drawn at one point. -/
theorem dartPoint_eq_of_fst_eq (F : Knot.Frame X) {d e : X.1.Dart} (h : d.1 = e.1) :
    F.dartPoint d = F.dartPoint e :=
  F.isMarking.fst_eq_iff.1 h

/-- Darts at one place are drawn at one point. -/
theorem IsSameDart.dartPoint_eq (h : IsSameDart F G d d') : G.dartPoint d' = F.dartPoint d := by
  rw [← planePoint_dartPoint, ← planePoint_dartPoint, ← vertProj_linkPoint, h.linkPoint_eq,
    vertProj_linkPoint]

/-- The darts of the first frame at the crossings off the region are darts of the second one. -/
theorem LinksAgreeOff.exists_isSameDart (h : LinksAgreeOff F G U) (hd : F.dartPoint d ∉ U) :
    ∃ d', IsSameDart F G d d' := by
  obtain ⟨j, t, ht, -⟩ := h.exists_eq _ _ hd
  obtain ⟨d', h1, h2⟩ := exists_dartPoint_eq G (i := j) (s := t) (by
    rw [G.isProjectionOf.1, ht, ← F.isProjectionOf.1]
    exact h.symm.mem_crossings hd (F.isMarking.apply_mem_crossings d)) (X.2.out d)
  refine ⟨d', ?_, h2⟩
  rw [h1, linkPoint_circlePoint, ht]
  exact (linkPoint_circlePoint F _ _).symm

/-- Common darts leave their crossing in one direction of the plane. -/
theorem IsSameDart.sameRay_deriv (h : LinksAgreeOff F G U) (hd : F.dartPoint d ∉ U)
    (h' : IsSameDart F G d d') : SameRay ℝ (deriv (F.diagram (F.comp d)) (F.par d))
      (deriv (G.diagram (G.comp d')) (G.par d')) := by
  have key : ∀ {Z : Σ P : PD, P.Orientation} (H : Knot.Frame Z) i t,
      deriv (H.diagram i) t = vertProjL (deriv (H.link i) t) := fun H i t => by
    rw [show H.diagram i = fun s => vertProj (H.link i s) from funext (H.isProjectionOf.1 i)]
    exact deriv_vertProj_comp
      ((contMDiff_iff_contDiff.1 (H.link.contMDiff i)).differentiable (by simp) t)
  rw [key, key]
  exact (h.sameRay hd ((linkPoint_circlePoint G _ _).symm.trans
    (h'.linkPoint_eq.trans (linkPoint_circlePoint F _ _)))).map
      (vertProjL : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))

/-- Common darts leave their crossing in one direction of the plane. -/
theorem IsSameDart.sameRay_dartDir (h : LinksAgreeOff F G U) (hd : F.dartPoint d ∉ U)
    (h' : IsSameDart F G d d') : SameRay ℝ (F.dartDir d) (G.dartDir d') := by
  unfold Knot.Frame.dartDir
  rw [h'.out_eq]
  split_ifs
  · exact h'.sameRay_deriv h hd
  · exact (h'.sameRay_deriv h hd).neg

/-- The next darts at the crossings of common darts are common darts. -/
theorem IsSameDart.rot (h : LinksAgreeOff F G U) (hd : F.dartPoint d ∉ U)
    (h' : IsSameDart F G d d') : IsSameDart F G (X.1.rot d) (Y.1.rot d') := by
  have h1 : F.dartPoint (X.1.rot d) = F.dartPoint d := dartPoint_eq_of_fst_eq F rfl
  have h2 : F.dartPoint (X.1.rot d) ∉ U := by rwa [h1]
  obtain ⟨e', he'⟩ := h.exists_isSameDart h2
  suffices e' = Y.1.rot d' from this ▸ he'
  refine G.isMarking.eq_rot_of_planeDet_pos
    (G.isMarking.fst_eq_iff.2 (he'.dartPoint_eq.trans (h1.trans h'.dartPoint_eq.symm))) ?_
  obtain ⟨r, hr, h3⟩ := (h'.sameRay_deriv h hd).exists_pos_left (F.diagram.deriv_ne_zero _ _)
    (G.diagram.deriv_ne_zero _ _)
  obtain ⟨q, hq, h4⟩ := (he'.sameRay_deriv h h2).exists_pos_left (F.diagram.deriv_ne_zero _ _)
    (G.diagram.deriv_ne_zero _ _)
  have h5 := F.isMarking.planeDet_rot_pos d
  have h6 : Y.2.sgn d' = X.2.sgn d ∧ Y.2.sgn e' = X.2.sgn (X.1.rot d) := by
    simp only [PD.Orientation.sgn, h'.out_eq, he'.out_eq, and_self]
  rw [h6.1, h6.2, ← h3, ← h4, smul_comm _ r, smul_comm _ q, PlaneDiagram.planeDet_smul_smul]
  exact mul_pos (mul_pos hr hq) h5

/-- Common darts are on strands that pass alike. -/
theorem IsSameDart.isOver_eq (h : LinksAgreeOff F G U) (hd : F.dartPoint d ∉ U)
    (h' : IsSameDart F G d d') : Y.1.isOver d' = X.1.isOver d := by
  rw [Bool.eq_iff_iff, isOver_iff_of_dartPoint_eq G rfl rfl, isOver_iff_of_dartPoint_eq F rfl rfl,
    ← linkPoint_circlePoint, ← linkPoint_circlePoint, ← linkPoint_circlePoint,
    ← linkPoint_circlePoint]
  exact iff_of_eq (congrArg₂ (fun x y : EuclideanSpace ℝ (Fin 3) => x 2 < y 2)
    (h'.rot h hd).linkPoint_eq h'.linkPoint_eq)

end Dart

end FurtherTheorems.TangleCobordism
