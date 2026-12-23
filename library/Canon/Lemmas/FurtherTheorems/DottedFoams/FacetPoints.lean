/-
Points of facets and of seams of a foam.
-/
import Canon.Lemmas.GaugeAnalysis.WebsProbes.FoamModels

/-!
# Facets and seams

A point of a seam of a foam is no point of a facet: the derivative of a change of model would carry
three independent vectors into a plane.  On a cylinder the facets are over the edges and the seams
over the vertices.

## Main results

* `FurtherTheorems.DottedFoams.not_hasLocalModel_facet_of_seam`: the two models exclude each other.
* `FurtherTheorems.DottedFoams.cylinder_facet`, `cylinder_seam`: the inner points of a cylinder.
-/

open Set

noncomputable section

namespace FurtherTheorems.DottedFoams

open InstantonWeb GaugeAnalysis.WebsProbes

/-- Of three vectors on different rays two are linearly independent. -/
theorem exists_linearIndependent_pair {d : Fin 3 → Space} (hd : ∀ i, d i ≠ 0)
    (hne : ∀ i j, i ≠ j → ¬ SameRay ℝ (d i) (d j)) :
    ∃ i j, LinearIndependent ℝ ![d i, d j] := by
  by_contra! H
  have key : ∀ j, j ≠ 0 → ∃ c < (0 : ℝ), d j = c • d 0 := fun j hj => by
    have h := H 0 j
    rw [LinearIndependent.pair_iff' (hd 0)] at h
    push Not at h
    obtain ⟨c, hc⟩ := h
    refine ⟨c, lt_of_not_ge fun h0 => hne 0 j hj.symm ?_, hc.symm⟩
    rw [← hc]
    exact SameRay.sameRay_nonneg_smul_right _ h0
  obtain ⟨b, hb, h1⟩ := key 1 (by decide)
  obtain ⟨c, hc, h2⟩ := key 2 (by decide)
  refine hne 1 2 (by decide) ?_
  rw [h1, h2, show c • d 0 = (c / b) • b • d 0 by rw [smul_smul, div_mul_cancel₀ _ hb.ne]]
  exact SameRay.sameRay_nonneg_smul_right _ (div_pos_of_neg_of_neg hc hb).le

/-- **A point of a seam is no point of a facet.** -/
theorem not_hasLocalModel_facet_of_seam {X : Set SpaceTime} {q : SpaceTime} {d : Fin 3 → Space}
    (hd : ∀ i, d i ≠ 0) (hne : ∀ i j, i ≠ j → ¬ SameRay ℝ (d i) (d j))
    (h : HasLocalModel X q (seamModel d)) : ¬ HasLocalModel X q facetModel := fun h' => by
  obtain ⟨L, L', hL, hm, -⟩ := exists_linear_of_models h' h
    ((isClosed_eq ((PiLp.continuous_apply 2 _ 1).comp continuous_snd) continuous_const).inter
      (isClosed_eq ((PiLp.continuous_apply 2 _ 2).comp continuous_snd) continuous_const))
    (fun r _ v hv => ⟨by simp [hv.1], by simp [hv.2]⟩)
    fun r hr v ⟨l, t, ht, e⟩ => ⟨l, r * t, by positivity, by simp [e, smul_smul]⟩
  obtain ⟨i, j, hij⟩ := exists_linearIndependent_pair hd hne
  let x : Fin 3 → SpaceTime := ![(1, 0), (0, d i), (0, d j)]
  have hx : LinearIndependent ℝ x := by
    rw [LinearIndependent.pair_iff] at hij
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h1 : g 0 = 0 := by simpa [x, Fin.sum_univ_three] using congrArg Prod.fst hg
    have h2 := hij (g 1) (g 2) (by simpa [x, Fin.sum_univ_three] using congrArg Prod.snd hg)
    intro l
    fin_cases l
    exacts [h1, h2.1, h2.2]
  have hxs (l : Fin 3) : L (x l) ∈ facetModel := by
    refine hm ?_
    fin_cases l
    exacts [⟨0, 0, le_rfl, by simp [x]⟩, ⟨i, 1, zero_le_one, by simp [x]⟩,
      ⟨j, 1, zero_le_one, by simp [x]⟩]
  -- the coordinates of the plane are injective on the space spanned by the three vectors
  let T : SpaceTime →ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun v => ((L v).1, (L v).2 0)
      map_add' := fun v w => by simp
      map_smul' := fun r v => by simp }
  have hT : Disjoint (Submodule.span ℝ (range x)) (LinearMap.ker T) := by
    rw [Submodule.disjoint_def]
    intro v hv h0
    have hv' : L v ∈ facetModel := by
      refine Submodule.span_induction (p := fun v _ => L v ∈ facetModel) ?_ (by simp [facetModel])
        (fun v w _ _ hv hw => ?_) (fun r v _ hv => ?_) hv
      · rintro _ ⟨l, rfl⟩
        exact hxs l
      · exact ⟨by simp [hv.1, hw.1], by simp [hv.2, hw.2]⟩
      · exact ⟨by simp [hv.1], by simp [hv.2]⟩
    have h1 : ((L v).1, (L v).2 0) = ((0 : ℝ), (0 : ℝ)) := h0
    have h2 : L v = 0 := by
      refine Prod.ext (Prod.ext_iff.1 h1).1 ?_
      ext l
      fin_cases l
      exacts [(Prod.ext_iff.1 h1).2, hv'.1, hv'.2]
    rw [← hL v, h2, map_zero]
  simpa using (hx.map hT).fintype_card_le_finrank

/-- An edge is the component of each of its points. -/
theorem points_eq {K : Web} (e : K.Edge) {x : Space} (hx : x ∈ e.points) :
    e.points = connectedComponentIn (K.carrier \ K.vertices) x := by
  obtain ⟨y, -, hy⟩ := e.2
  have h : e.points = connectedComponentIn (K.carrier \ K.vertices) y := hy.symm
  rw [h] at hx ⊢
  exact connectedComponentIn_eq hx

/-- Over a point of an edge a cylinder is a smooth surface. -/
theorem cylinder_facet {K : Web} {x : Space} (hx : x ∈ K.carrier \ K.vertices) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) : HasLocalModel (Foam.cylinder K).carrier (t, x) facetModel :=
  ((K.smooth_edge x hx).line_prod t).congr (isOpen_Ioo.prod isOpen_univ)
    (V := Ioo (0 : ℝ) 1 ×ˢ univ) ⟨ht, mem_univ _⟩
    fun _ hy => ⟨fun h => ⟨Ioo_subset_Icc_self hy.1, h⟩, fun h => h.2⟩

/-- Over a vertex a cylinder has a seam. -/
theorem cylinder_seam {K : Web} {v : Space} (hv : v ∈ K.vertices) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) : ∃ d : Fin 3 → Space, (∀ i, d i ≠ 0) ∧
      (∀ i j, i ≠ j → ¬ SameRay ℝ (d i) (d j)) ∧
        HasLocalModel (Foam.cylinder K).carrier (t, v) (seamModel d) := by
  obtain ⟨d, hd, hne, -, hm⟩ := K.planar_vertex v hv
  exact ⟨d, hd, hne, (hm.line_prod t).congr (isOpen_Ioo.prod isOpen_univ)
    (V := Ioo (0 : ℝ) 1 ×ˢ univ) ⟨ht, mem_univ _⟩
    fun _ hy => ⟨fun h => ⟨Ioo_subset_Icc_self hy.1, h⟩, fun h => h.2⟩⟩

end FurtherTheorems.DottedFoams
