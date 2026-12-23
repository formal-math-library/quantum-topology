/-
The region of a decomposed diagram is a quasi-polygon without its vertices.
-/
import Canon.Lemmas.FurtherNotions.SuturedFloer.DisjointStrips
import Canon.Lemmas.FurtherNotions.SuturedFloer.StripCorner

/-!
# Quasi-polygons

The region of a surface diagram is a closed subsurface with polygonal boundary that meets the
boundary of the surface in its vertices, and at every vertex an edge `A` meets an edge `B`.  In the
interior of the surface the vertices are absent.  So the region is there a compact polygon without
its vertices, which is the same as a compact part with finitely many half strips.

## Main definition and result

* `FurtherNotions.IsOpenPolygon`: a compact polygon without its vertices.
* `FurtherNotions.hasCorners_iff_isOpenPolygon`: these are the closed subsurfaces with corners.
-/

open scoped Manifold ContDiff Topology NNReal
open Set Topology Filter

noncomputable section

namespace FurtherNotions

universe u

variable {S : Type u} [TopologicalSpace S] {P A B : Set S}

/-- The subset `P` with the edges `A` and `B` is a compact polygon `K` without its vertices: every
vertex is a corner, in which a side in `A` meets a side in `B`. -/
def IsOpenPolygon (P A B : Set S) : Prop :=
  ∃ (K : Type u) (_ : TopologicalSpace K) (_ : CompactSpace K) (_ : T2Space K) (e : P → K),
    IsOpenEmbedding e ∧ (range e)ᶜ.Finite ∧ ∀ x ∉ range e,
      ∃ c : unitInterval × unitInterval → K, IsClosedEmbedding c ∧ range c ∈ 𝓝 x ∧ c 0 = x ∧
        ∀ q ≠ 0, ∃ s : P, e s = c q ∧ ((s : S) ∈ A ↔ q.1 = 0) ∧ ((s : S) ∈ B ↔ q.2 = 0)

/-- A compact polygon without its vertices has corners. -/
theorem IsOpenPolygon.hasCorners [T2Space S] (hP : IsClosed P) (h : IsOpenPolygon P A B) :
    HasCorners P A B := by
  obtain ⟨K, _, _, _, e, he, hfin, hc⟩ := h
  choose c hc hcx hc0 d hd hdA hdB using hc
  have := hfin.to_subtype
  let D (x : ↥(range e)ᶜ) (q : {q : unitInterval × unitInterval // q ≠ 0}) : P := d x x.2 q q.2
  have hD (x : ↥(range e)ᶜ) : e ∘ D x = c x x.2 ∘ Subtype.val := funext fun q => hd x x.2 q q.2
  have hr (x : ↥(range e)ᶜ) : range (D x) = e ⁻¹' range (c x x.2) := by
    ext s
    refine ⟨fun ⟨q, hq⟩ => ⟨q, hq ▸ (hd x x.2 q q.2).symm⟩, fun ⟨q, hq⟩ => ?_⟩
    have hq0 : q ≠ 0 := fun h0 => x.2 ⟨s, hq.symm.trans (h0 ▸ hc0 x x.2)⟩
    exact ⟨⟨q, hq0⟩, he.injective ((hd x x.2 q hq0).trans hq)⟩
  have hDc (x : ↥(range e)ᶜ) : IsClosedEmbedding (D x) := by
    have hcont : Continuous (D x) := he.isInducing.continuous_iff.2
      (hD x ▸ (hc x x.2).continuous.comp continuous_subtype_val)
    refine ⟨.of_comp hcont he.continuous (hD x ▸ (hc x x.2).isEmbedding.comp .subtypeVal), ?_⟩
    rw [hr]
    exact (hc x x.2).isClosed_range.preimage he.continuous
  let v (x : ↥(range e)ᶜ) (p : unitInterval × ℝ≥0) : S := D x (cornerStrip.symm p)
  have hv (x : ↥(range e)ᶜ) : range (v x) = Subtype.val '' range (D x) := by
    rw [← range_comp, ← cornerStrip.symm.surjective.range_comp (Subtype.val ∘ D x)]
    rfl
  refine ⟨range v, finite_range _, forall_mem_range.2 fun x => ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact hP.isClosedEmbedding_subtypeVal.comp ((hDc x).comp cornerStrip.symm.isClosedEmbedding)
  · rintro _ ⟨p, rfl⟩
    exact (D x _).2
  · ext p
    refine (hdA x x.2 _ (cornerStrip.symm p).2).trans ?_
    rw [← cornerStrip_fst_eq_zero_iff, Homeomorph.apply_symm_apply]
    rfl
  · ext p
    refine (hdB x x.2 _ (cornerStrip.symm p).2).trans ?_
    rw [← cornerStrip_fst_eq_one_iff, Homeomorph.apply_symm_apply]
    rfl
  · let U : Set K := ⋃ x : ↥(range e)ᶜ, interior (range (c x x.2))
    have hU : IsOpen U := isOpen_iUnion fun _ => isOpen_interior
    have hUe : Uᶜ ⊆ range e := fun y hy => not_not.1 fun h =>
      hy (mem_iUnion.2 ⟨⟨y, h⟩, mem_interior_iff_mem_nhds.2 (hcx y h)⟩)
    have hK : IsCompact (Subtype.val '' (e ⁻¹' Uᶜ) : Set S) :=
      (he.isInducing.isCompact_preimage' hU.isClosed_compl.isCompact hUe).image
        continuous_subtype_val
    refine hK.of_isClosed_subset isClosed_closure (closure_minimal ?_ hK.isClosed)
    rintro s ⟨hs, hsv⟩
    refine ⟨⟨s, hs⟩, fun hU => hsv ?_, rfl⟩
    obtain ⟨x, hx⟩ := mem_iUnion.1 hU
    refine mem_biUnion (mem_range_self x) (hv x ▸ ⟨⟨s, hs⟩, ?_, rfl⟩)
    rw [hr]
    exact (interior_subset hx : e ⟨s, hs⟩ ∈ _)

/-- The height on a half strip, between `0` and `1`, extended by zero. -/
theorem IsHalfStrip.exists_height [ChartedSpace ℂ S] (hP : IsSubsurface P) (hf : frontier P = A ∪ B)
    {v : unitInterval × ℝ≥0 → S} (hv : IsHalfStrip P A B v) : ∃ l : P → ℝ, Continuous l ∧
      (∀ p, l ⟨v p, hv.2.1 (mem_range_self p)⟩ = 1 - (1 + (p.2 : ℝ))⁻¹) ∧
      ∀ x : P, (x : S) ∉ range v → l x = 0 := by
  classical
  let l (x : P) : ℝ := if h : (x : S) ∈ range v then 1 - (1 + (h.choose.2 : ℝ))⁻¹ else 0
  have hlv (p) : l ⟨v p, hv.2.1 (mem_range_self p)⟩ = 1 - (1 + (p.2 : ℝ))⁻¹ := by
    have h : v p ∈ range v := mem_range_self p
    rw [show l _ = _ from dif_pos h, hv.1.injective h.choose_spec]
  have hl0 (x : P) (hx : (x : S) ∉ range v) : l x = 0 := dif_neg hx
  refine ⟨l, continuous_iff_isClosed.2 fun C hC => ?_, hlv, hl0⟩
  have hg : Continuous fun p : unitInterval × ℝ≥0 => 1 - (1 + (p.2 : ℝ))⁻¹ :=
    continuous_const.sub (Continuous.inv₀ (by fun_prop) fun p => by positivity)
  have h₁ : IsClosed (Subtype.val ⁻¹' (v '' ((fun p => 1 - (1 + (p.2 : ℝ))⁻¹) ⁻¹' C)) : Set P) :=
    (hv.1.isClosedMap _ (hC.preimage hg)).preimage continuous_subtype_val
  have h₂ := (hP.isOpen_strip hf hv.1.continuous hv.1.injective hv.2.1 hv.2.2.1
    hv.2.2.2).isClosed_compl
  have h₃ (x : P) (p) (hp : v p = x) : l x = 1 - (1 + (p.2 : ℝ))⁻¹ := by
    rw [← hlv p]
    exact congrArg l (Subtype.ext hp.symm)
  have h₄ (x : P) (p) (hp : v p = x) : l x ∈ C ↔ 1 - (1 + (p.2 : ℝ))⁻¹ ∈ C := by rw [h₃ x p hp]
  by_cases h0 : (0 : ℝ) ∈ C
  · convert h₁.union h₂ using 1
    ext x
    by_cases hx : (x : S) ∈ range v
    · obtain ⟨p, hp⟩ := hx
      refine ⟨fun hC => Or.inl ⟨p, (h₄ x p hp).1 hC, hp⟩, ?_⟩
      rintro (⟨q, hq, hqx⟩ | hx)
      · exact (h₄ x q hqx).2 hq
      · have hp0 : p.2 = 0 := nonpos_iff_eq_zero.1 (not_lt.1 fun h => hx ⟨p, h, hp⟩)
        have : l x = 0 := by simp [h₃ x p hp, hp0]
        exact (this ▸ h0 : l x ∈ C)
    · exact iff_of_true (hl0 x hx ▸ h0 : l x ∈ C) (Or.inr fun ⟨p, _, hp⟩ => hx ⟨p, hp⟩)
  · convert h₁ using 1
    ext x
    refine ⟨fun hC => ?_, fun ⟨q, hq, hqx⟩ => (h₄ x q hqx).2 hq⟩
    obtain ⟨p, hp⟩ : (x : S) ∈ range v := not_not.1 fun hx => h0 (hl0 x hx ▸ hC)
    exact ⟨p, (h₄ x p hp).1 hC, hp⟩

/-- A closed subsurface with corners is a compact polygon without its vertices. -/
theorem HasCorners.isOpenPolygon [ChartedSpace ℂ S] [T2Space S] (hP : IsSubsurface P)
    (hf : frontier P = A ∪ B) (h : HasCorners P A B) : IsOpenPolygon P A B := by
  classical
  obtain ⟨V, hV, hs, hd, hcpt⟩ := h.exists_disjoint hP hf
  have := hV.to_subtype
  have : LocallyCompactSpace S := ChartedSpace.locallyCompactSpace ℂ S
  have : LocallyCompactSpace P := hP.1.isClosedEmbedding_subtypeVal.locallyCompactSpace
  choose l hl hlv hl0 using fun v : V => (hs v v.2).exists_height hP hf
  -- the region in a product, and its vertices
  let E (x : P) : OnePoint P × (V → ℝ) := (x, fun v => l v x)
  let w (v : V) : OnePoint P × (V → ℝ) := (OnePoint.infty, Pi.single v 1)
  have hE : Continuous E := OnePoint.continuous_coe.prodMk (continuous_pi hl)
  -- the half strips as corners
  let f (p : unitInterval × ℝ≥0) : unitInterval × unitInterval := cornerStrip.symm p
  have hfe : IsEmbedding f := IsEmbedding.subtypeVal.comp cornerStrip.symm.isEmbedding
  have hfr : range f = {0}ᶜ := by
    rw [← Subtype.range_val (s := {0}ᶜ)]
    exact cornerStrip.symm.surjective.range_comp Subtype.val
  let Φ := OnePoint.equivOfIsEmbeddingOfRangeEq 0 f hfe hfr
  let j (v : V) (p : unitInterval × ℝ≥0) : P := ⟨v.1 p, (hs v v.2).2.1 (mem_range_self p)⟩
  have hj (v : V) : IsClosedEmbedding (j v) := .of_comp .subtypeVal (hs v v.2).1
  let c (v : V) (q : unitInterval × unitInterval) : OnePoint P × (V → ℝ) :=
    (OnePoint.map (j v) (Φ.symm q), Pi.single v (1 - maxCoord q))
  have hc (v : V) (p) : c v (f p) = E (j v p) := by
    refine Prod.ext (congrArg (OnePoint.map (j v)) (Φ.symm_apply_apply (p : OnePoint _)))
      (funext fun u => ?_)
    by_cases hu : u = v
    · subst hu
      exact (Pi.single_eq_same u _).trans
        ((congrArg (1 - ·) (maxCoord_ofStrip p)).trans (hlv u p).symm)
    · refine (Pi.single_eq_of_ne hu _).trans (hl0 u _ fun h => ?_).symm
      exact disjoint_left.1 (hd u.2 v.2 fun h => hu (Subtype.ext h)) h (mem_range_self p)
  have hc0 (v : V) : c v 0 = w v := by
    refine Prod.ext (congrArg (OnePoint.map (j v)) (Φ.symm_apply_apply OnePoint.infty)) ?_
    simp [c, w, maxCoord]
  have hf0 (q : unitInterval × unitInterval) : q = 0 ∨ q ∈ range f := by
    rw [hfr]
    exact em _
  have hcc (v : V) : Continuous (c v) := by
    refine Continuous.prodMk ((OnePoint.continuous_map (hj v).continuous ?_).comp Φ.symm.continuous)
      ((continuous_single v).comp (continuous_const.sub ?_))
    · rw [coclosedCompact_eq_cocompact, coclosedCompact_eq_cocompact]
      exact (hj v).tendsto_cocompact
    · unfold maxCoord
      fun_prop
  have hci (v : V) : Function.Injective (c v) := by
    intro q q' h
    rcases hf0 q with rfl | ⟨p, rfl⟩ <;> rcases hf0 q' with rfl | ⟨p', rfl⟩
    · rfl
    · rw [hc0, hc] at h
      exact absurd (congrArg Prod.fst h) (OnePoint.infty_ne_coe _)
    · rw [hc0, hc] at h
      exact absurd (congrArg Prod.fst h) (OnePoint.coe_ne_infty _)
    · rw [hc, hc] at h
      rw [(hj v).injective (OnePoint.coe_injective (congrArg Prod.fst h))]
  have hcK (v : V) (q) : c v q ∈ range E ∪ range w := by
    rcases hf0 q with rfl | ⟨p, rfl⟩
    · exact Or.inr ⟨v, (hc0 v).symm⟩
    · exact Or.inl ⟨_, (hc v p).symm⟩
  refine ⟨↥(range E ∪ range w), inferInstance, isCompact_iff_compactSpace.1 ?_, inferInstance,
    fun x => ⟨E x, Or.inl ⟨x, rfl⟩⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · have hC := hP.1.isClosedEmbedding_subtypeVal.isCompact_preimage hcpt
    convert (hC.image hE).union (isCompact_iUnion fun v => isCompact_range (hcc v)) using 1
    refine subset_antisymm (union_subset ?_ ?_) (union_subset ?_ ?_)
    · rintro _ ⟨x, rfl⟩
      by_cases hx : (x : S) ∈ ⋃ v ∈ V, range v
      · obtain ⟨v, hv, p, hp⟩ := mem_iUnion₂.1 hx
        refine Or.inr (mem_iUnion.2 ⟨⟨v, hv⟩, f p, (hc _ p).trans (congrArg E (Subtype.ext hp))⟩)
      · exact Or.inl ⟨x, subset_closure ⟨x.2, hx⟩, rfl⟩
    · rintro _ ⟨v, rfl⟩
      exact Or.inr (mem_iUnion.2 ⟨v, 0, hc0 v⟩)
    · exact (image_subset_range _ _).trans subset_union_left
    · exact iUnion_subset fun v => range_subset_iff.2 (hcK v)
  · exact .of_comp (hE.subtype_mk _) (continuous_fst.comp continuous_subtype_val)
      OnePoint.isOpenEmbedding_coe.isEmbedding
  · convert OnePoint.isClosed_infty.isOpen_compl.preimage
      (continuous_fst.comp (continuous_subtype_val (p := (· ∈ range E ∪ range w)))) using 1
    ext ⟨_, ⟨x, rfl⟩ | ⟨v, rfl⟩⟩
    · exact iff_of_true ⟨x, rfl⟩ (OnePoint.coe_ne_infty x)
    · exact iff_of_false (fun ⟨x, hx⟩ => OnePoint.coe_ne_infty x
        (congrArg (fun y => y.1.1) hx)) fun h => h rfl
  · refine (finite_range fun v => (⟨w v, Or.inr ⟨v, rfl⟩⟩ : ↥(range E ∪ range w))).subset ?_
    rintro ⟨_, ⟨x, rfl⟩ | ⟨v, rfl⟩⟩ hy
    · exact absurd ⟨x, rfl⟩ hy
    · exact ⟨v, rfl⟩
  · rintro ⟨_, ⟨x, rfl⟩ | ⟨v, rfl⟩⟩ hy
    · exact absurd ⟨x, rfl⟩ hy
    refine ⟨fun q => ⟨c v q, hcK v q⟩, ((hcc v).subtype_mk _).isClosedEmbedding fun q q' h =>
      hci v (congrArg Subtype.val h), ?_, Subtype.ext (hc0 v), fun q hq => ?_⟩
    · refine mem_of_superset ((isOpen_lt continuous_const ((continuous_apply v).comp
        (continuous_snd.comp continuous_subtype_val))).mem_nhds
          (show (0 : ℝ) < (w v).2 v by simp [w])) ?_
      rintro ⟨_, ⟨x, rfl⟩ | ⟨u, rfl⟩⟩ hy
      · obtain ⟨p, hp⟩ : (x : S) ∈ range v.1 := not_not.1 fun hx => hy.ne' (hl0 v x hx)
        exact ⟨f p, Subtype.ext ((hc v p).trans (congrArg E (Subtype.ext hp)))⟩
      · obtain rfl : v = u := not_not.1 fun h =>
          (show 0 < (w u).2 v from hy).ne' (Pi.single_eq_of_ne h _)
        exact ⟨0, Subtype.ext (hc0 v)⟩
    · let p := cornerStrip ⟨q, hq⟩
      have hp : f p = q := congrArg Subtype.val (cornerStrip.symm_apply_apply ⟨q, hq⟩)
      refine ⟨j v p, Subtype.ext (hp ▸ (hc v p).symm), ?_, ?_⟩
      · exact (Set.ext_iff.1 (hs v v.2).2.2.1 p).trans (cornerStrip_fst_eq_zero_iff ⟨q, hq⟩)
      · exact (Set.ext_iff.1 (hs v v.2).2.2.2 p).trans (cornerStrip_fst_eq_one_iff ⟨q, hq⟩)

/-- **Quasi-polygons.**  A closed subsurface with the edges `A` and `B` has corners exactly if it is
a compact polygon without its vertices, at each of which a side in `A` meets a side in `B`. -/
theorem hasCorners_iff_isOpenPolygon [ChartedSpace ℂ S] [T2Space S] (hP : IsSubsurface P)
    (hf : frontier P = A ∪ B) : HasCorners P A B ↔ IsOpenPolygon P A B :=
  ⟨fun h => h.isOpenPolygon hP hf, fun h => h.hasCorners hP.1⟩

end FurtherNotions
