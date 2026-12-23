import Canon.Lemmas.Links3.Proofs.Hyperbolic.PolyhedronCentre
import Canon.Lemmas.Links3.Proofs.Hyperbolic.PolyhedronFaces

/-!
# The flags of a hyperbolic polyhedron

The proofs on hyperbolic polyhedra give a flag by its vertex, the other end of its edge and the
covector of its facet. These are the official flags, and the triangles of the flags are the official
simplices of the barycentric subdivision.
-/

open LowDimensionalTopology LowDimensionalTopology.Polyhedron Set
open _root_.Hyperbolic (UpperHalfSpace)
open scoped RealInnerProductSpace

namespace Published3.Links.PolyhedronFlags

open PolyhedronFaces

variable {A : Set E3}

/-- The faces of the flag with the vertex `v`, the edge from `v` to `w` and the facet of `a`. -/
def flagFaces (A : Set E3) (t : UpperHalfSpace × UpperHalfSpace × E3) : Fin 3 → Set E3 :=
  ![{klein t.1}, segment ℝ (klein t.1) (klein t.2.1), {p ∈ body A | ⟪t.2.2, p⟫ = 1}]

/-- The polyhedron has dimension `3`. -/
theorem isFace_body (h : IsPolyhedron A) : IsFace (body A) 3 (body A) := by
  have h0 : (0 : E3) ∈ body A := ⟨by simp, fun a _ => by simp⟩
  have ha : active A (0 : E3) = ∅ := eq_empty_iff_forall_notMem.2 fun a ha => by simpa using ha.2
  refine (isFace_iff h).2 ⟨0, h0, ?_, by simp [ha]⟩
  rw [face, ha]
  simp

/-- **Flags.** The flags of the proofs are the official flags of the polyhedron. -/
theorem bijOn_flagFaces (h : IsPolyhedron A) :
    BijOn (flagFaces A) {t | Polyhedron.IsFlag A t.1 t.2.1 t.2.2}
      {F | Published3.IsFlag (body A) F} := by
  have hmem : ∀ {v w x}, IsEdge A v w → IsVertex A (klein x) →
      klein x ∈ segment ℝ (klein v) (klein w) → x = v ∨ x = w := fun he hx hxs =>
    h.eq_or_eq_of_mem_face he hx ((h.isEdge_spec he).1.symm ▸ hxs)
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨v, w, a⟩ ⟨he, hav, haw, hc⟩
    refine ⟨isFace_body h, fun i => ?_, Fin.monotone_iff_le_succ.2 fun i => ?_⟩
    · fin_cases i
      exacts [(isFace_singleton_iff h).2 he.2.1, (isEdge_iff h).1 he,
        (isFace_two_iff h).2 ⟨a, hc, rfl⟩]
    · fin_cases i
      · exact singleton_subset_iff.2 (left_mem_segment ℝ _ _)
      · rintro _ ⟨α, β, hα, hβ, hab, rfl⟩
        exact ⟨convex_body A he.2.1.1.1 he.2.2.1.1.1 hα hβ hab,
          (subset_active_combo α β hab ⟨hav, haw⟩).2⟩
  · rintro ⟨v, w, a⟩ ⟨he, hav, haw, c, hc, hca⟩ ⟨v', w', a'⟩ ⟨he', hav', -⟩ hF
    obtain rfl : v = v' := klein_injective (singleton_injective (congrFun hF 0))
    have h1 : segment ℝ (klein v) (klein w) = segment ℝ (klein v) (klein w') := congrFun hF 1
    obtain rfl : w' = w :=
      (hmem he he'.2.2.1 (h1 ▸ right_mem_segment ℝ _ _)).resolve_left he'.1.symm
    have h2 : {p ∈ body A | ⟪a, p⟫ = 1} = {p ∈ body A | ⟪a', p⟫ = 1} := congrFun hF 2
    have hac : a ∈ active A c := hca.symm ▸ mem_singleton a
    have hac' : c ∈ {p ∈ body A | ⟪a', p⟫ = 1} := h2 ▸ ⟨hc, hac.2⟩
    obtain rfl : a' = a := mem_singleton_iff.1 (hca ▸ ⟨hav'.1, hac'.2⟩)
    rfl
  · rintro F ⟨-, hF, hmono⟩
    obtain ⟨x, hx, hF0⟩ := Published3.isFace_zero_iff.1 (hF 0)
    obtain ⟨u, rfl⟩ := exists_klein_eq hx.1.1
    have hu : IsVertex A (klein u) := (isFace_singleton_iff h).1 (hF0 ▸ hF 0)
    obtain ⟨v, w, hvw, hF1⟩ := (isFace_one_iff h).1 (hF 1)
    obtain ⟨a, ⟨c, hc, hca⟩, hF2⟩ := (isFace_two_iff h).1 (hF 2)
    have h01 : F 0 ⊆ F 1 := hmono (by decide)
    have h12 : F 1 ⊆ F 2 := hmono (by decide)
    have haA : a ∈ A := (hca.symm ▸ mem_singleton a : a ∈ active A c).1
    obtain ⟨w', he, hF1'⟩ : ∃ w', IsEdge A u w' ∧ F 1 = segment ℝ (klein u) (klein w') := by
      rcases hmem hvw hu (hF1 ▸ h01 (hF0 ▸ mem_singleton _)) with rfl | rfl
      · exact ⟨w, hvw, hF1⟩
      · obtain ⟨h1, h2, h3, e, he, h4, h5⟩ := hvw
        exact ⟨v, ⟨h1.symm, h3, h2, e, he, h5, h4⟩, hF1.trans (segment_symm ℝ _ _)⟩
    rw [hF1', hF2] at h12
    refine ⟨(u, w', a), ⟨he, ⟨haA, (h12 (left_mem_segment ℝ _ _)).2⟩,
      ⟨haA, (h12 (right_mem_segment ℝ _ _)).2⟩, c, hc, hca⟩, funext fun i => ?_⟩
    fin_cases i
    exacts [hF0.symm, hF1'.symm, hF2.symm]

open Classical in
/-- The hyperbolic centre of mass of the vertices of a face. -/
noncomputable def faceCentre (P F : Set E3) : E3 :=
  if hf : {x ∈ F | IsFace P 0 {x}}.Finite then KleinModel.centreOfMass hf.toFinset else 0

/-- The centre of a face is the centre of its vertices in the sense of the proofs. -/
theorem faceCentre_eq (h : IsPolyhedron A) {F : Set E3} {V : Finset UpperHalfSpace}
    (hV : ∀ x, x ∈ V ↔ IsVertex A (klein x) ∧ klein x ∈ F) :
    faceCentre (body A) F = klein (centre V) := by
  have hF : {x ∈ F | IsFace (body A) 0 {x}} = V.map ⟨klein, klein_injective⟩ := by
    ext y
    rw [mem_ofPred_eq, isFace_singleton_iff h]
    constructor
    · rintro ⟨hy, hv⟩
      obtain ⟨x, rfl⟩ := exists_klein_eq hv.1.1.1
      exact Finset.mem_coe.2 (Finset.mem_map_of_mem _ ((hV x).2 ⟨hv, hy⟩))
    · simp only [Finset.coe_map, mem_image, Function.Embedding.coeFn_mk, SetLike.mem_coe]
      rintro ⟨x, hx, rfl⟩
      exact ((hV x).1 hx).symm
  rw [faceCentre, dif_pos (hF ▸ Finset.finite_toSet _), PolyhedronCentre.klein_centre_eq]
  congr 1
  ext y
  rw [Finite.mem_toFinset, hF, Finset.mem_coe]

/-- **The triangles of the flags** of the proofs are the triangles of the official barycentric
subdivision of the boundary, with the hyperbolic centres of the faces as vertices. -/
theorem mem_flagTriangles_iff (h : IsPolyhedron A) (t : Finset UpperHalfSpace) :
    t ∈ flagTriangles A ↔ ∃ s ∈ boundarySubdivision (body A), s.card = 3 ∧
      klein '' t = {x | ∃ F ∈ s, faceCentre (body A) F = x} := by
  classical
  have hmem : ∀ {v w x}, IsEdge A v w → (x ∈ ({v, w} : Finset UpperHalfSpace) ↔
      IsVertex A (klein x) ∧ klein x ∈ segment ℝ (klein v) (klein w)) := fun {v w x} he => by
    rw [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl)
      exacts [⟨he.2.1, left_mem_segment ℝ _ _⟩, ⟨he.2.2.1, right_mem_segment ℝ _ _⟩]
    · exact fun hx => h.eq_or_eq_of_mem_face he hx.1 ((h.isEdge_spec he).1.symm ▸ hx.2)
  have key : ∀ u, Polyhedron.IsFlag A u.1 u.2.1 u.2.2 →
      range (fun i => faceCentre (body A) (flagFaces A u i)) =
        klein '' ({u.1, centre {u.1, u.2.1}, facetCentre A u.2.2} : Finset UpperHalfSpace) := by
    rintro ⟨v, w, a⟩ ⟨he, hav, -, hc⟩
    have h0 : faceCentre (body A) {klein v} = klein v := by
      rw [faceCentre_eq h (V := {v}), klein_centre (Finset.singleton_nonempty v)]
      · exact Finset.centerMass_singleton _ _ (UpperHalfSpace.toHyperboloid_zero_pos v).ne'
      · intro x
        rw [Finset.mem_singleton, mem_singleton_iff, klein_injective.eq_iff]
        exact ⟨fun hx => ⟨hx ▸ he.2.1, hx⟩, And.right⟩
    have h1 : faceCentre (body A) (segment ℝ (klein v) (klein w)) = klein (centre {v, w}) :=
      faceCentre_eq h fun x => hmem he
    have h2 : faceCentre (body A) {p ∈ body A | ⟪a, p⟫ = 1} = klein (facetCentre A a) := by
      rw [facetCentre, dif_pos (h.finite_facetVertices hc)]
      refine faceCentre_eq h fun x => ?_
      rw [Finite.mem_toFinset, (mem_facetVertices_iff h hc).2, isFace_singleton_iff h]
    rw [Finset.coe_insert, Finset.coe_pair, image_insert_eq, image_pair, ← h0, ← h1, ← h2]
    ext y
    simp [Fin.exists_fin_succ, flagFaces, eq_comm]
  have himage : ∀ {F : Fin 3 → {F : Set E3 // F ≠ body A ∧ ∃ k : ℕ, IsFace (body A) k F}}
      {s : Finset {F : Set E3 // F ≠ body A ∧ ∃ k : ℕ, IsFace (body A) k F}}, range F = s →
      {x | ∃ G ∈ s, faceCentre (body A) G = x} = range fun i => faceCentre (body A) (F i) := by
    intro F s hs
    ext x
    simp [← Finset.mem_coe, ← hs]
  constructor
  · rintro ⟨v, w, a, hf, rfl⟩
    have hF := (bijOn_flagFaces h).mapsTo (show (v, w, a) ∈ _ from hf)
    let F : Fin 3 → {F : Set E3 // F ≠ body A ∧ ∃ k : ℕ, IsFace (body A) k F} := fun i =>
      ⟨flagFaces A (v, w, a) i,
        fun e => i.2.ne ((hF.2.1 i).unique (e.symm ▸ isFace_body h)), i, hF.2.1 i⟩
    have hr : range F = Finset.univ.image F := by simp
    obtain ⟨hs, hc⟩ :=
      (mem_boundarySubdivision_and_card_iff three_ne_zero (isFace_body h)).2 ⟨F, hF, hr⟩
    exact ⟨_, hs, hc, ((himage hr).trans (key (v, w, a) hf)).symm⟩
  · rintro ⟨s, hs, hc, ht⟩
    obtain ⟨F, hF, hFs⟩ :=
      (mem_boundarySubdivision_and_card_iff three_ne_zero (isFace_body h)).1 ⟨hs, hc⟩
    obtain ⟨u, hu, hFu⟩ := (bijOn_flagFaces h).surjOn hF
    rw [himage hFs, show (fun i => faceCentre (body A) (F i)) =
      fun i => faceCentre (body A) (flagFaces A u i) from funext fun i => by rw [hFu], key u hu,
      image_eq_image klein_injective, Finset.coe_inj] at ht
    exact ⟨_, _, _, hu, ht⟩

end Published3.Links.PolyhedronFlags
