import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.DualSpineReading
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.RealisationSpace
import Canon.Lemmas.Links2.DualSpine.Centre

/-!
# The dual spine as a subcomplex

The proofs take the dual spine of a gluing of tetrahedra as a subcomplex of the second barycentric
subdivision, spanned by the vertices `TetrahedralGluing.dualSpineVertices`.  The official dual spine
`Published2.DualSpine.dualSpine` is a subset of the space of the gluing.  The space of the second
subdivision is the space of the gluing, and in it the two agree.

## Main results

* `Published2.Links.GluingSpine.cornerVertex_mem_dualSpineVertices_iff`: the vertices are those on
  the official dual spine.
* `Published2.Links.GluingSpine.mem_faces_dualSpine_iff`: the faces of `TetrahedralGluing.dualSpine`
  are those with all vertices on the official dual spine.
* `Published2.Links.GluingSpine.exists_homeomorph_dualSpineComplex`: the polyhedron
  `TetrahedralGluing.dualSpineComplex` is the official dual spine.
-/

open Canon.BarycentricChamber Equiv Topology

namespace Published2.Links.GluingSpine

variable {σ : Type} (K : TetrahedralGluing σ)

/-- The space of the second barycentric subdivision, as the space of the gluing: every tetrahedron
of the subdivision lies in its place. -/
noncomputable def place (p : (TetrahedralGluing.secondSubdivision K).space) : K.space :=
  K.flagMap (K.subdivision.flagMap p)

/-- A point of the first subdivision lies on the dual spine when it has no weight at the vertices of
the triangulation. -/
theorem flagMap_mem_dualSpine_iff (x : σ × Perm (Fin 4)) (y : stdSimplex ℝ (Fin 4)) :
    K.flagMap (Quot.mk _ ⟨x, y⟩) ∈ DualSpine.dualSpine K ↔ y 0 = 0 := by
  have hs : Antitone (ofCentred y) := (isSorted_iff.1 (isSorted_ofCentred y.2)).2
  have hy : ofCentred y 0 = y 0 + ofCentred y 1 := by simp [ofCentred, add_assoc]
  have he : ∀ k, (TetrahedralGluing.flagPoint ⟨x, y⟩).2 (x.2 k) = ofCentred y k :=
    TetrahedralGluing.flagPoint_apply ⟨x, y⟩
  refine (DualSpine.mk_mem_dualSpine_iff K x.1 (TetrahedralGluing.flagPoint ⟨x, y⟩).2).trans ?_
  generalize (TetrahedralGluing.flagPoint ⟨x, y⟩).2 = q at he
  constructor
  · rintro ⟨i, j, hij, h, hmax⟩
    obtain ⟨a, rfl⟩ := x.2.surjective i
    obtain ⟨b, rfl⟩ := x.2.surjective j
    have h0 := hmax (x.2 0)
    rw [he, he] at h h0
    have hab : a ≠ b := fun h => hij (congrArg x.2 h)
    have h1 : ofCentred y a ≤ ofCentred y 1 := by
      by_cases ha : a = 0
      · subst ha
        exact h ▸ hs (Fin.one_le_of_ne_zero (Ne.symm hab))
      · exact hs (Fin.one_le_of_ne_zero ha)
    have := y.2.1 0
    change 0 ≤ y 0 at this
    linarith
  · intro h
    refine ⟨x.2 0, x.2 1, x.2.injective.ne (by decide), ?_, fun k => ?_⟩
    · rw [he, he, hy, h, zero_add]
    · obtain ⟨k, rfl⟩ := x.2.surjective k
      rw [he, he]
      exact hs (Fin.zero_le k)

/-- A sorted coordinate vanishes when the weights at the centres from there on do. -/
theorem ofCentred_eq_zero_iff (y : stdSimplex ℝ (Fin 4)) (k : Fin 4) :
    ofCentred y k = 0 ↔ ∀ j, k ≤ j → y j = 0 := by
  have h (j : Fin 4) : 0 ≤ y j := y.2.1 j
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  constructor
  · intro hk j hj
    fin_cases k <;> fin_cases j <;> simp [ofCentred] at hk hj ⊢ <;> linarith
  · intro hk
    have h3 := hk 3 (Fin.le_last k)
    fin_cases k
    · simp [ofCentred, h3, hk 0 le_rfl, hk 1 (by decide), hk 2 (by decide)]
    · simp [ofCentred, h3, hk 1 le_rfl, hk 2 (by decide)]
    · simp [ofCentred, h3, hk 2 le_rfl]
    · simp [ofCentred, h3]

/-- **The vertices on the dual spine span it.** A point of a tetrahedron of the second subdivision
lies on the official dual spine exactly when it has weights at vertices in
`TetrahedralGluing.dualSpineVertices` only. -/
theorem place_mem_dualSpine_iff (x : (σ × Perm (Fin 4)) × Perm (Fin 4))
    (y : stdSimplex ℝ (Fin 4)) :
    place K (Quot.mk _ ⟨x, y⟩) ∈ DualSpine.dualSpine K ↔ ∀ j, y j ≠ 0 →
      K.secondSubdivision.cornerVertex (x, j) ∈ K.dualSpineVertices := by
  refine (flagMap_mem_dualSpine_iff K x.1 (TetrahedralGluing.flagPoint ⟨x, y⟩).2).trans ?_
  refine (ofCentred_eq_zero_iff y (x.2.symm 0)).trans (forall_congr' fun j => ?_)
  rw [← not_lt, not_imp_comm]
  refine imp_congr_right fun _ => Iff.trans ?_
    (TetrahedralGluing.cornerVertex_mem_dualSpineVertices_iff K (x := x.1) (ρ := x.2)).symm
  have h : 0 ∈ TetrahedralGluing.cellLabels x.2 j ↔ x.2.symm 0 ≤ j := by
    simp only [TetrahedralGluing.cellLabels, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and, ← Equiv.eq_symm_apply, exists_eq_right]
  rw [h, not_le]

/-- The vertices of the second subdivision that the proofs take for the dual spine are those which
lie on the official dual spine. -/
theorem cornerVertex_mem_dualSpineVertices_iff (x : (σ × Perm (Fin 4)) × Perm (Fin 4))
    (i : Fin 4) : K.secondSubdivision.cornerVertex (x, i) ∈ K.dualSpineVertices ↔
      place K (K.secondSubdivision.vertex x i) ∈ DualSpine.dualSpine K := by
  refine Iff.symm ((place_mem_dualSpine_iff K x _).trans ⟨fun h => h i ?_, fun h j hj => ?_⟩)
  · exact (Pi.single_eq_same (M := fun _ => ℝ) i 1).trans_ne one_ne_zero
  · obtain rfl : j = i := by
      by_contra hji
      exact hj (Pi.single_eq_of_ne (M := fun _ => ℝ) hji 1)
    exact h

/-- The faces of the dual spine of the proofs are the simplices of the second subdivision with all
vertices on the official dual spine. -/
theorem mem_faces_dualSpine_iff {s : Finset K.secondSubdivision.Vertices} :
    s ∈ K.dualSpine.faces ↔ s ∈ K.secondSubdivision.simplicialComplex.faces ∧
      ∀ x i, K.secondSubdivision.cornerVertex (x, i) ∈ s →
        place K (K.secondSubdivision.vertex x i) ∈ DualSpine.dualSpine K := by
  refine and_congr_right fun _ => ⟨fun h x i hx =>
    (cornerVertex_mem_dualSpineVertices_iff K x i).1 (h hx), fun h v hv => ?_⟩
  obtain ⟨⟨x, i⟩, hc⟩ := TetrahedralGluing.exists_cornerClass v.2
  obtain rfl : K.secondSubdivision.cornerVertex (x, i) = v := Subtype.ext hc
  exact (cornerVertex_mem_dualSpineVertices_iff K x i).2 (h x i hv)

/-- Barycentric subdivision maps continuously to the space of the gluing. -/
theorem continuous_flagMap {σ : Type} (G : TetrahedralGluing σ) : Continuous G.flagMap := by
  refine continuous_quot_lift _ (continuous_quot_mk.comp (continuous_sigma fun x => ?_))
  refine (continuous_sigmaMk (σ := fun _ : σ => stdSimplex ℝ (Fin 4)) (i := x.1)).comp
    (Continuous.subtype_mk (f := fun (y : stdSimplex ℝ (Fin 4)) v => ofCentred y (x.2.symm v))
      (continuous_pi fun v => ?_) _)
  have h : Continuous fun y : Fin 4 → ℝ => ofCentred y := by
    unfold ofCentred
    fun_prop
  exact (continuous_apply _).comp (h.comp continuous_subtype_val)

variable [Fintype K.secondSubdivision.Vertices] [DecidableEq K.secondSubdivision.Vertices]

/-- The weights of a point of the second subdivision lie on the dual spine of the proofs exactly
when the point lies on the official dual spine. -/
theorem vertexWeights_mem_dualSpineComplex_iff
    (p : Σ _ : (σ × Perm (Fin 4)) × Perm (Fin 4), stdSimplex ℝ (Fin 4)) :
    K.subdivision.vertexWeights p ∈ K.dualSpineComplex.space ↔
      place K (Quot.mk _ p) ∈ DualSpine.dualSpine K := by
  have hp : K.subdivision.vertexWeights p ∈ (SpineModels.realise
      K.secondSubdivision.simplicialComplex.toPreAbstractSimplicialComplex).space :=
    (K.subdivision.range_vertexWeights fun _ => rfl) ▸ Set.mem_range_self p
  rw [K.mem_space_dualSpineComplex_iff, and_iff_right hp, place_mem_dualSpine_iff]
  constructor
  · exact fun h j hj => h _ (by rwa [K.subdivision.vertexWeights_apply fun _ => rfl])
  · intro h v hv
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv
    rw [ite_ne_right_iff] at hi
    exact hi.1 ▸ h i hi.2

/-- **The dual spine of the proofs is the official one.** For a finite gluing, a homeomorphism from
the polyhedron of the second barycentric subdivision onto the space of the gluing puts every point
in its place, and it carries `TetrahedralGluing.dualSpineComplex` onto the official dual spine. -/
theorem exists_homeomorph_dualSpineComplex [Finite σ] :
    ∃ h : (SpineModels.realise
        K.secondSubdivision.simplicialComplex.toPreAbstractSimplicialComplex).space ≃ₜ K.space,
      (∀ p hp, h ⟨K.subdivision.vertexWeights p, hp⟩ = place K (Quot.mk _ p)) ∧
        ∀ z, h z ∈ DualSpine.dualSpine K ↔
          (z : K.secondSubdivision.Vertices → ℝ) ∈ K.dualSpineComplex.space := by
  obtain ⟨r, -⟩ := K.exists_homeomorph_secondSubdivision
  have := r.symm.isEmbedding.t2Space
  have hP : Function.Bijective (place K) :=
    Function.Bijective.comp ⟨K.orderMap_flagMap.injective, K.flagMap_orderMap.surjective⟩
      ⟨K.subdivision.orderMap_flagMap.injective, K.subdivision.flagMap_orderMap.surjective⟩
  let P : K.secondSubdivision.space ≃ₜ K.space :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hP)
      ((continuous_flagMap K).comp (continuous_flagMap K.subdivision))
  have hrange := K.subdivision.range_vertexWeights fun _ => rfl
  let w : K.secondSubdivision.space → (SpineModels.realise
      K.secondSubdivision.simplicialComplex.toPreAbstractSimplicialComplex).space :=
    Quot.lift (fun p => ⟨K.subdivision.vertexWeights p, hrange ▸ Set.mem_range_self p⟩)
      fun p q h => Subtype.ext (K.subdivision.vertexWeights_eq_of_glued h)
  have hw : Function.Bijective w := by
    constructor
    · rintro ⟨p⟩ ⟨q⟩ h
      exact K.subdivision.eq_of_vertexWeights_eq (fun _ => rfl) (congrArg Subtype.val h)
    · rintro ⟨z, hz⟩
      obtain ⟨p, rfl⟩ := hrange.symm.subset hz
      exact ⟨Quot.mk _ p, rfl⟩
  have hwc : Continuous w := by
    refine continuous_quot_lift _ (continuous_sigma fun x => Continuous.subtype_mk
      (continuous_pi fun v => continuous_finsetSum _ fun i _ => ?_) _)
    by_cases h : K.secondSubdivision.cornerVertex (x, i) = v
    · simp only [if_pos h]
      exact (continuous_apply i).comp continuous_subtype_val
    · simp only [if_neg h]
      exact continuous_const
  let W := hwc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective w hw)
  have h : ∀ p hp, (W.symm.trans P) ⟨K.subdivision.vertexWeights p, hp⟩ = place K (Quot.mk _ p) :=
    fun p hp => congrArg P (W.symm_apply_apply (Quot.mk _ p))
  refine ⟨W.symm.trans P, h, ?_⟩
  rintro ⟨z, hz⟩
  obtain ⟨p, rfl⟩ := hrange.symm.subset hz
  rw [h, vertexWeights_mem_dualSpineComplex_iff]

end Published2.Links.GluingSpine
