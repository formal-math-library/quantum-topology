/-
Foams of polygon steps with dots.
-/
import Canon.Lemmas.FoamCategories.Lasagna.LocalPieces
import Canon.Lemmas.LinkPoly.FoamEvaluation.CollarStar
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceFirstBlocks
import Canon.Lemmas.LinkPoly.FoamEvaluation.PolygonStepColouring
import Canon.Lemmas.LinkPoly.FoamEvaluation.SlabFoamCongr
import Canon.Lemmas.LinkPoly.FoamEvaluation.SlabFoamMap

/-!
# Dots on the foam of a polygon step

Dots at points of a foam decorate their facets by elementary symmetric polynomials.  On the foam of
a step round a polygon a dot at the centre is on the membrane and a dot at the middle of the wall
over a segment is on that wall, and the colour matrix of the undecorated step is multiplied by the
variables of their pigments.

* `FoamCat.dotted`: a foam with dots on chosen facets.
* `FoamCat.hasDots_dotted`: it has these dots, if their points lie on these facets alone.
* `FoamCat.numerator_dotted`, `FoamCat.colourMatrix_dotted`: their weights.
* `FoamCat.facet_membrane`, `FoamCat.facet_upper`, `FoamCat.facet_lower`: the facets of a step.
* `FoamCat.centre_dot`, `FoamCat.upper_dot`, `FoamCat.lower_dot`: the points of the dots.
-/

open GlFoam GlFoam.Triangulation LinkPoly.FoamEvaluation MvPolynomial

namespace FoamCat

section Dotted

variable {Γ Γ' : PlaneWeb} {N : ℕ} (W : FoamBetween Γ Γ')
  (dots : List (((ℝ × ℝ) × ℝ) × ℕ)) (site : Fin dots.length → Facet W.vertex)

open Classical in
/-- The foam with the decorations of the dots on the chosen facets. -/
noncomputable abbrev dotted : FoamBetween Γ Γ' where
  toFoam := W.toFoam
  decoration f := ∏ k ∈ Finset.univ.filter (fun k => site k = f),
    ⟨esymm (Fin (W.thickness f)) ℤ dots[k].2, esymm_isSymmetric _ _ _⟩
  embedded := W.embedded
  mem_slab := W.mem_slab
  lower_collar := W.lower_collar
  upper_collar := W.upper_collar
  boundary_mem_planes := W.boundary_mem_planes

/-- It has these dots, if their points lie on these facets alone. -/
theorem hasDots_dotted (h : ∀ k, dots[k].1 ∈ foamSupport W ∧
    ∀ t, dots[k].1 ∈ convexHull ℝ (Set.range (W.vertex t)) → W.toFoam.facet t = site k) :
    HasDots (dotted W dots site) dots := by
  refine ⟨site, h, fun f => ?_⟩
  show ((∏ k ∈ _, _ : MvPolynomial.symmetricSubalgebra (Fin (W.thickness f)) ℤ) :
    MvPolynomial (Fin (W.thickness f)) ℤ) = _
  rw [SubmonoidClass.coe_finsetProd]

/-- Dots of the first symmetric polynomial multiply by the sums of the variables of their
pigments. -/
theorem numerator_dotted (hone : ∀ k : Fin dots.length, dots[k].2 = 1)
    (c : Colouring N W.toFoam) :
    (dotted W dots site).numerator c = ∏ k, ∑ i ∈ c.1 (site k), X i := by
  classical
  let _ : Fintype (Facet W.vertex) := Fintype.ofFinite _
  unfold DecoratedFoam.numerator
  refine Eq.trans ?_ (Finset.prod_fiberwise Finset.univ site fun k => ∑ i ∈ c.1 (site k), X i)
  refine Finset.prod_congr (Finset.ext fun f => by simp) fun f _ => ?_
  rw [SubmonoidClass.coe_finsetProd, map_prod]
  refine Finset.prod_congr rfl fun k hk => ?_
  obtain rfl := (Finset.mem_filter.1 hk).2
  show rename _ (esymm _ ℤ dots[k].2) = _
  rw [hone k, esymm_one, map_sum]
  simp only [rename_X]
  conv_rhs => rw [← Finset.image_orderEmbOfFin_univ (c.1 (site k)) (c.2.1 (site k))]
  rw [Finset.sum_image fun a _ b _ h => (RelEmbedding.injective _) h]

/-- **Dots multiply the colour matrix.**  If the dots give the numerators of a decorated foam times
a function of the ends, the colour matrix is that of this foam times the function. -/
theorem colourMatrix_dotted (hone : ∀ k : Fin dots.length, dots[k].2 = 1)
    (hb : IsDualWeb N Γ) (ht : IsDualWeb N Γ')
    (g : (Fin Γ.numEdges → Finset (Fin N)) → (Fin Γ'.numEdges → Finset (Fin N)) →
      MvPolynomial (Fin N) ℤ)
    (hg : ∀ c : Colouring N W.toFoam, ∏ k, ∑ i ∈ c.1 (site k), X i =
      g (W.bottomPigments c) (W.topPigments c) * W.numerator c)
    (γ : Fin Γ.numEdges → Finset (Fin N)) (γ' : Fin Γ'.numEdges → Finset (Fin N)) :
    SlabFoam.colourMatrix N (dotted W dots site).toSlab γ γ' =
      algebraMap _ _ (g γ γ') * SlabFoam.colourMatrix N W.toSlab γ γ' := by
  classical
  unfold SlabFoam.colourMatrix
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c hc => ?_
  obtain ⟨-, hcb, hct⟩ := Finset.mem_filter.1 hc
  have hw := SlabFoam.transferWeight_congr_toFoam (W := (dotted W dots site).toSlab)
    (W' := W.toSlab) rfl (y := c) (y' := c) (fun t t' ht => congrArg c.pigments (Fin.ext ht))
    rfl rfl (hb.isFillable _ (SlabFoam.isColouring_bottomPigments _ c))
    (ht.isFillable _ (SlabFoam.isColouring_topPigments _ c))
  rw [hw, ← mul_assoc, ← map_mul]
  show algebraMap _ _ ((dotted W dots site).numerator c) * _ = _
  rw [numerator_dotted W dots site hone c, hg, ← hcb, ← hct]
  rfl

end Dotted

section Polygon

variable {n : ℕ} [NeZero n] {Γ Γ' : PlaneWeb} {m : ℕ} {P : Fin n → ℝ × ℝ} {C : ℝ × ℝ}
  (h : IsPolygonStep Γ Γ' m P C)

open Fin.NatCast in
/-- The membrane is one facet. -/
theorem facet_membrane (j : Fin n) :
    h.foam.facet (polygonMembrane Γ Γ' j) = h.membraneFacet := by
  have mid : ∀ j : Fin n,
      h.foam.facet (polygonMembrane Γ Γ' j) = h.foam.facet (polygonMembrane Γ Γ' (j + 1)) :=
    fun j => Quot.sound (regularAdj_of_spoke h.toFlowStep.isFanTriangulation _ _
      (by simp only [polygonVertex_membrane]; rfl) (by simp only [polygonVertex_membrane]; rfl))
  have key : ∀ k : ℕ, h.foam.facet (polygonMembrane Γ Γ' ((k : ℕ) : Fin n)) = h.membraneFacet := by
    intro k
    induction k with
    | zero => rw [Nat.cast_zero]; rfl
    | succ k ih => rw [Nat.cast_succ, ← mid, ih]
  simpa using key (j : ℕ)

/-- The wall over a segment of the second web is one facet. -/
theorem facet_upper (e : Fin Γ'.numEdges) (j : Fin 4) :
    h.foam.facet (polygonUpper Γ Γ' n (e, j)) = h.foam.facet (polygonUpper Γ Γ' n (e, 0)) := by
  have up : ∀ j : Fin 4, h.foam.facet (polygonUpper Γ Γ' n (e, j)) =
      h.foam.facet (polygonUpper Γ Γ' n (e, j + 1)) := fun j =>
    Quot.sound (regularAdj_of_spoke h.toFlowStep.isFanTriangulation _ _
      (by simp only [polygonVertex_upper]; fin_cases j <;> rfl)
      (by simp only [polygonVertex_upper]; fin_cases j <;> rfl))
  fin_cases j
  exacts [rfl, (up 0).symm, ((up 0).trans (up 1)).symm, (((up 0).trans (up 1)).trans (up 2)).symm]

/-- The wall under a segment of the first web is one facet. -/
theorem facet_lower (e : Fin Γ.numEdges) (j : Fin 4) :
    h.foam.facet (polygonLower Γ Γ' n (e, j)) = h.foam.facet (polygonLower Γ Γ' n (e, 0)) := by
  have low : ∀ j : Fin 4, h.foam.facet (polygonLower Γ Γ' n (e, j)) =
      h.foam.facet (polygonLower Γ Γ' n (e, j + 1)) := fun j =>
    Quot.sound (regularAdj_of_spoke h.toFlowStep.isFanTriangulation _ _
      (by simp only [polygonVertex_lower]; fin_cases j <;> rfl)
      (by simp only [polygonVertex_lower]; fin_cases j <;> rfl))
  fin_cases j
  exacts [rfl, (low 0).symm, ((low 0).trans (low 1)).symm,
    (((low 0).trans (low 1)).trans (low 2)).symm]

/-- **A dot at the centre is on the membrane.** -/
theorem centre_dot (D : MvPolynomial.symmetricSubalgebra (Fin m) ℤ) :
    (C, (1 / 2 : ℝ)) ∈ foamSupport (FoamBetween.polygonStep h D) ∧
      ∀ t, (C, (1 / 2 : ℝ)) ∈ convexHull ℝ (Set.range (polygonVertex Γ Γ' P C t)) →
        h.foam.facet t = h.membraneFacet := by
  refine ⟨Set.mem_iUnion.2 ⟨polygonMembrane Γ Γ' 0, subset_convexHull ℝ _ ⟨2, ?_⟩⟩, fun t ht => ?_⟩
  · show polygonVertex Γ Γ' P C _ 2 = _
    rw [polygonVertex_membrane]; rfl
  have off : ∀ (x : Fin Γ.numEdges ⊕ Fin Γ'.numEdges) (a b : ℝ × ℝ),
      ({a, b} : Set (ℝ × ℝ)) = {unionTail Γ Γ' x, unionHead Γ Γ' x} → C ∉ segment ℝ a b := by
    intro x a b hab hC
    rw [← convexHull_pair, hab] at hC
    rcases h.polygon x with ⟨k, hk⟩ | hsub
    · rw [hk, convexHull_pair, segment_eq_image'] at hC
      obtain ⟨u, -, hu⟩ := hC
      refine h.toFlowStep.centre_side k ?_
      rw [← hu]
      simp [det2]
      ring
    · rw [convexHull_pair] at hC
      obtain ⟨k, hk⟩ := (hsub ⟨h.centre_mem, hC⟩).1
      exact h.centre_ne_corner k hk.symm
  rcases polygonTriangle_cases Γ Γ' t with ⟨⟨e, j⟩, rfl⟩ | ⟨⟨e, j⟩, rfl⟩ | ⟨j, rfl⟩
  · rw [polygonVertex_lower] at ht
    exact absurd (wall_proj ht).1 (off (.inl e) _ _ (Set.pair_comm _ _))
  · rw [polygonVertex_upper] at ht
    exact absurd (wall_proj ht).1 (off (.inr e) _ _ rfl)
  · exact facet_membrane h j

/-- **A dot at the middle of an upper wall is on that wall.** -/
theorem upper_dot (D : MvPolynomial.symmetricSubalgebra (Fin m) ℤ) (e : Fin Γ'.numEdges) :
    ((1 / 2 : ℝ) • (Γ'.tail e + Γ'.head e), (3 / 4 : ℝ)) ∈
        foamSupport (FoamBetween.polygonStep h D) ∧
      ∀ t, ((1 / 2 : ℝ) • (Γ'.tail e + Γ'.head e), (3 / 4 : ℝ)) ∈
          convexHull ℝ (Set.range (polygonVertex Γ Γ' P C t)) →
        h.foam.facet t = h.foam.facet (polygonUpper Γ Γ' n (e, 0)) := by
  refine ⟨Set.mem_iUnion.2 ⟨polygonUpper Γ Γ' n (e, 0), subset_convexHull ℝ _ ⟨2, ?_⟩⟩,
    fun t ht => ?_⟩
  · show polygonVertex Γ Γ' P C _ 2 = _
    rw [polygonVertex_upper]
    show ((1 / 2 : ℝ) • (Γ'.tail e + Γ'.head e), (1 + 1 / 2 : ℝ) / 2) = _
    norm_num
  rcases polygonTriangle_cases Γ Γ' t with ⟨⟨e', j⟩, rfl⟩ | ⟨⟨e', j⟩, rfl⟩ | ⟨j, rfl⟩
  · rw [polygonVertex_lower] at ht
    have hz := (wall_proj ht).2
    rw [segment_eq_Icc (by norm_num)] at hz
    exact absurd hz.2 (by norm_num)
  · rw [polygonVertex_upper] at ht
    have hm := (wall_proj ht).1
    by_cases he : e' = e
    · subst he
      exact facet_upper h e' j
    have hmem : (1 / 2 : ℝ) • (Γ'.tail e + Γ'.head e) ∈ segment ℝ (Γ'.tail e) (Γ'.head e) :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
    obtain ⟨-, q | q⟩ := Γ'.meet e' e he ⟨hm, hmem⟩
    · exact absurd q (Γ'.segmentMiddle_ne e).1
    · exact absurd q (Γ'.segmentMiddle_ne e).2
  · rw [polygonVertex_membrane] at ht
    have hz : ((1 / 2 : ℝ) • (Γ'.tail e + Γ'.head e), (3 / 4 : ℝ)) ∈
        (Prod.snd ⁻¹' {(1 / 2 : ℝ)} : Set ((ℝ × ℝ) × ℝ)) :=
      convexHull_min (by rintro _ ⟨k, rfl⟩; fin_cases k <;> rfl)
        ((convex_singleton _).linear_preimage (LinearMap.snd ℝ (ℝ × ℝ) ℝ)) ht
    norm_num at hz

/-- **A dot at the middle of a lower wall is on that wall.** -/
theorem lower_dot (D : MvPolynomial.symmetricSubalgebra (Fin m) ℤ) (e : Fin Γ.numEdges) :
    ((1 / 2 : ℝ) • (Γ.tail e + Γ.head e), (1 / 4 : ℝ)) ∈
        foamSupport (FoamBetween.polygonStep h D) ∧
      ∀ t, ((1 / 2 : ℝ) • (Γ.tail e + Γ.head e), (1 / 4 : ℝ)) ∈
          convexHull ℝ (Set.range (polygonVertex Γ Γ' P C t)) →
        h.foam.facet t = h.foam.facet (polygonLower Γ Γ' n (e, 0)) := by
  refine ⟨Set.mem_iUnion.2 ⟨polygonLower Γ Γ' n (e, 0), subset_convexHull ℝ _ ⟨2, ?_⟩⟩,
    fun t ht => ?_⟩
  · show polygonVertex Γ Γ' P C _ 2 = _
    rw [polygonVertex_lower]
    show ((1 / 2 : ℝ) • (Γ.head e + Γ.tail e), (0 + 1 / 2 : ℝ) / 2) = _
    rw [add_comm (Γ.head e)]
    norm_num
  rcases polygonTriangle_cases Γ Γ' t with ⟨⟨e', j⟩, rfl⟩ | ⟨⟨e', j⟩, rfl⟩ | ⟨j, rfl⟩
  · rw [polygonVertex_lower] at ht
    have hm := (wall_proj ht).1
    by_cases he : e' = e
    · subst he
      exact facet_lower h e' j
    have hmem : (1 / 2 : ℝ) • (Γ.tail e + Γ.head e) ∈ segment ℝ (Γ.tail e) (Γ.head e) :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
    obtain ⟨-, q | q⟩ := Γ.meet e' e he ⟨segment_symm ℝ (Γ.head e') _ ▸ hm, hmem⟩
    · exact absurd q (Γ.segmentMiddle_ne e).1
    · exact absurd q (Γ.segmentMiddle_ne e).2
  · rw [polygonVertex_upper] at ht
    have hz := (wall_proj ht).2
    rw [segment_symm, segment_eq_Icc (by norm_num)] at hz
    exact absurd hz.1 (by norm_num)
  · rw [polygonVertex_membrane] at ht
    have hz : ((1 / 2 : ℝ) • (Γ.tail e + Γ.head e), (1 / 4 : ℝ)) ∈
        (Prod.snd ⁻¹' {(1 / 2 : ℝ)} : Set ((ℝ × ℝ) × ℝ)) :=
      convexHull_min (by rintro _ ⟨k, rfl⟩; fin_cases k <;> rfl)
        ((convex_singleton _).linear_preimage (LinearMap.snd ℝ (ℝ × ℝ) ℝ)) ht
    norm_num at hz

end Polygon

end FoamCat
