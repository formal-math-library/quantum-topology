/-
The homeomorphism between a finite complex and its barycentric subdivision.
-/
import Canon.Diagram.MoveBound.Proofs.HalvedComplex.Manifold
import Canon.Published2.BarycentricSubdivision.Homeomorph

/-!
# The homeomorphism of the barycentric subdivision

The proof on halved complexes takes a family `J` of nonempty subsets of a finite set that is closed
under nonempty subsets, numbers its members, and writes points of the polyhedron of the barycentric
subdivision as functions of these numbers.  The official points are functions of the simplices of a
complex all of whose points are vertices.  On its own vertices `J` is such a complex, the polyhedra
agree, and then the homeomorphism of the proof is the official one.

## Main definitions

* `Published2.Links.BarycentricSubdivision.vertexComplex`: the family `J` as a simplicial complex.

## Main results

* `Published2.Links.BarycentricSubdivision.exists_isCanonicalHomeomorph_iff`
-/

open AbstractSimplicialComplex DefectTQFT Function LowDimensionalTopology

namespace Published2.Links.BarycentricSubdivision

variable {V : Type*} {J : Finset (Finset V)}

/-- A family `J` of nonempty sets that is closed under nonempty subsets, as a simplicial complex on
its own vertices, the points `v` for which `{v}` belongs to `J`. -/
def vertexComplex (hne : ∀ s ∈ J, s.Nonempty) (hdown : ∀ s ∈ J, ∀ t ⊆ s, t.Nonempty → t ∈ J) :
    AbstractSimplicialComplex {v : V // {v} ∈ J} where
  faces := {s | s.map (.subtype _) ∈ J}
  isRelLowerSet_faces := fun s hs => ⟨Finset.map_nonempty.1 (hne _ hs), fun _ hts ht =>
    hdown _ hs _ (Finset.map_subset_map.2 hts) (ht.map)⟩
  singleton_mem v := by simpa using v.2

/-- Extension by zero. -/
private theorem extend_zero {A B : Type*} {i : A → B} (x : A → ℝ) {b : B} (hb : b ∉ Set.range i) :
    extend i x 0 b = 0 := by
  rw [extend_apply' _ _ _ hb, Pi.zero_apply]

/-- Points whose coordinates vanish outside the image of an injection are given by the others. -/
private theorem exists_homeomorph {A B : Type*} {i : A → B} (hi : Injective i) {S : Set (A → ℝ)}
    {T : Set (B → ℝ)} (h0 : ∀ y ∈ T, ∀ b ∉ Set.range i, y b = 0)
    (hST : ∀ x, x ∈ S ↔ extend i x 0 ∈ T) : ∃ e : S ≃ₜ T, ∀ x a, (e x).1 (i a) = x.1 a := by
  have hext : ∀ y ∈ T, extend i (y ∘ i) 0 = y := fun y hy => funext fun b => by
    by_cases hb : b ∈ Set.range i
    · obtain ⟨a, rfl⟩ := hb
      exact hi.extend_apply _ _ a
    · rw [extend_zero _ hb, h0 y hy b hb]
  refine ⟨{ toFun := fun x => ⟨extend i x.1 0, (hST _).1 x.2⟩
            invFun := fun y => ⟨y.1 ∘ i, (hST _).2 (by rw [hext _ y.2]; exact y.2)⟩
            left_inv := fun x => Subtype.ext (funext fun a => hi.extend_apply _ _ a)
            right_inv := fun y => Subtype.ext (hext _ y.2)
            continuous_toFun := continuous_induced_rng.2 <| continuous_pi fun b => ?_
            continuous_invFun := continuous_induced_rng.2 <| continuous_pi fun a =>
              (continuous_apply (i a)).comp continuous_subtype_val },
    fun x a => hi.extend_apply _ _ a⟩
  by_cases hb : b ∈ Set.range i
  · obtain ⟨a, rfl⟩ := hb
    simpa only [comp_def, hi.extend_apply] using
      (continuous_apply a).comp (continuous_subtype_val (p := (· ∈ S)))
  · simpa only [comp_def, extend_zero _ hb] using continuous_const

/-- Further coordinates zero do not matter for the standard simplex. -/
private theorem extend_mem_stdSimplex {A B : Type*} [Fintype A] [Fintype B] {i : A → B}
    (hi : Injective i) {x : A → ℝ} : extend i x 0 ∈ stdSimplex ℝ B ↔ x ∈ stdSimplex ℝ A := by
  have h : ∑ b, extend i x 0 b = ∑ a, x a := (Fintype.sum_of_injective i hi _ _
    (fun b hb => extend_zero x hb) fun a => (hi.extend_apply _ _ a).symm).symm
  refine and_congr ⟨fun H a => by simpa [hi.extend_apply] using H (i a), fun H b => ?_⟩ (by rw [h])
  by_cases hb : b ∈ Set.range i
  · obtain ⟨a, rfl⟩ := hb
    simpa [hi.extend_apply] using H a
  · exact (extend_zero x hb).ge

/-- **The homeomorphism of the subdivision.** Let `J` be a family of nonempty subsets of a finite
set that is closed under nonempty subsets, and `K` the simplicial complex that it forms on its own
vertices.  The polyhedra of `J` and of its subdivision in the proof are those of `K` by
homeomorphisms `f` and `e` that keep all coordinates, and a homeomorphism `h` from the polyhedron of
the subdivision of `K` onto that of `K` is the official canonical one exactly when it is that of the
proof after these identifications. -/
theorem exists_isCanonicalHomeomorph_iff [Fintype V] [DecidableEq V] (hne : ∀ s ∈ J, s.Nonempty)
    (hdown : ∀ s ∈ J, ∀ t ⊆ s, t.Nonempty → t ∈ J) :
    ∃ (e : Canon.geometricRealization (subdivisionComplex J) ≃ₜ
        (⋃ c ∈ (barycentricSubdivision
          (vertexComplex hne hdown).toPreAbstractSimplicialComplex).faces, closedFace c :
            Set (Finset {v : V // {v} ∈ J} → ℝ)))
      (f : (vertexComplex hne hdown).stdRealization ≃ₜ faceSpace J),
      (∀ z j s, s.map (.subtype _) = subdivisionFace J j → (e z).1 s = z.1 j) ∧
        (∀ x v, (f x).1 v.1 = x.1 v) ∧
          ∀ h, Published2.BarycentricSubdivision.IsCanonicalHomeomorph h ↔
            ∀ z, f (h (e z)) = subdivisionHomeo hne hdown z := by
  -- the members of `J` as simplices of `K`
  let i (j : Fin J.card) : Finset {v : V // {v} ∈ J} := (subdivisionFace J j).subtype _
  have hmem : ∀ s ∈ J, ∀ v ∈ s, {v} ∈ J := fun s hs v hv =>
    hdown s hs _ (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)
  have himap : ∀ j, (i j).map (.subtype _) = subdivisionFace J j := fun j =>
    Finset.subtype_map_of_mem (hmem _ (subdivisionFace_mem j))
  have hi : Injective i := fun j k h =>
    subdivisionFace_injective (by rw [← himap, ← himap, h])
  have hir : ∀ s, s ∈ Set.range i ↔ s ∈ (vertexComplex hne hdown).faces := fun s => by
    refine ⟨?_, fun hs => ?_⟩
    · rintro ⟨j, rfl⟩
      exact (congrArg (· ∈ J) (himap j)).mpr (subdivisionFace_mem j)
    · obtain ⟨j, hj⟩ := exists_subdivisionFace_eq (J := J) hs
      exact ⟨j, Finset.map_injective _ ((himap j).trans hj)⟩
  have hsub : ∀ j k, i j ⊆ i k ↔ subdivisionFace J j ⊆ subdivisionFace J k := fun j k => by
    rw [← himap, ← himap, Finset.map_subset_map]
  have h0' : ∀ y ∈ (⋃ c ∈ (barycentricSubdivision
      (vertexComplex hne hdown).toPreAbstractSimplicialComplex).faces, closedFace c :
        Set (Finset {v : V // {v} ∈ J} → ℝ)), ∀ s ∉ Set.range i, y s = 0 := fun y hy s hs => by
    obtain ⟨c, hc, -, hy0⟩ := Set.mem_iUnion₂.1 hy
    exact hy0 s fun h => hs ((hir s).2 (hc.2.1 s h))
  obtain ⟨e, he⟩ := exists_homeomorph hi (S := Canon.geometricRealization (subdivisionComplex J))
    h0' fun x => by
      rw [mem_realization_subdivision, Set.mem_iUnion₂]
      constructor
      · rintro ⟨hx, hc⟩
        refine ⟨({j | x j ≠ 0} : Finset _).image i, ⟨?_, fun s hs => ?_, ?_⟩,
          (extend_mem_stdSimplex hi).2 hx, fun s hs => ?_⟩
        · by_contra h
          have h' : ∀ j, x j = 0 := by simpa [Finset.filter_eq_empty_iff] using h
          simpa [h'] using hx.2
        · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hs
          exact (hir _).1 ⟨j, rfl⟩
        · rw [Finset.coe_image, Finset.coe_filter]
          rintro _ ⟨j, hj, rfl⟩ _ ⟨k, hk, rfl⟩ hjk
          refine (or_congr (hsub j k) (hsub k j)).2 ?_
          exact hc ⟨j, hj.2, rfl⟩ ⟨k, hk.2, rfl⟩ fun h => hjk (by rw [subdivisionFace_injective h])
        · by_cases h : s ∈ Set.range i
          · obtain ⟨j, rfl⟩ := h
            exact (hi.extend_apply _ _ j).trans (by_contra fun h => hs (by simpa using ⟨j, h, rfl⟩))
          · exact extend_zero x h
      · rintro ⟨c, hc, hx, hx0⟩
        refine ⟨(extend_mem_stdSimplex hi).1 hx, ?_⟩
        have hmem' : ∀ j, x j ≠ 0 → i j ∈ c := fun j hj =>
          by_contra fun h => hj ((hi.extend_apply x 0 j).symm.trans (hx0 _ h))
        rintro _ ⟨j, hj, rfl⟩ _ ⟨k, hk, rfl⟩ hjk
        refine (or_congr (hsub j k) (hsub k j)).1 ?_
        exact hc.2.2 (hmem' j hj) (hmem' k hk) fun h => hjk (by rw [hi h])
  have h0 : ∀ y ∈ faceSpace J, ∀ b ∉ Set.range fun v : {v : V // {v} ∈ J} => v.1, y b = 0 :=
    fun y hy b hb => by
      obtain ⟨-, s, hs, hy⟩ := hy
      exact by_contra fun h => hb ⟨⟨b, hmem s hs b (hy b h)⟩, rfl⟩
  obtain ⟨f, hf⟩ := exists_homeomorph (i := fun v : {v : V // {v} ∈ J} => v.1)
    Subtype.val_injective (S := (vertexComplex hne hdown).stdRealization) h0 fun x => by
      rw [Set.mem_iUnion₂]
      constructor
      · rintro ⟨s, hs, hx, hx0⟩
        refine ⟨(extend_mem_stdSimplex Subtype.val_injective).2 hx, _, hs, fun v hv => ?_⟩
        by_cases h : v ∈ Set.range (Subtype.val : {v : V // {v} ∈ J} → V)
        · obtain ⟨w, rfl⟩ := h
          rw [Subtype.val_injective.extend_apply] at hv
          exact Finset.mem_map_of_mem _ (by_contra fun h => hv (hx0 w h))
        · exact absurd (extend_zero x h) hv
      · rintro ⟨hx, s, hs, hx0⟩
        refine ⟨s.subtype _, (congrArg (· ∈ J) (Finset.subtype_map_of_mem (hmem s hs))).mpr hs,
          (extend_mem_stdSimplex Subtype.val_injective).1 hx, fun v hv => ?_⟩
        by_contra h
        exact hv (Finset.mem_subtype.2 (hx0 v (by rwa [Subtype.val_injective.extend_apply])))
  have key : ∀ z (v : {v : V // {v} ∈ J}), (∑ s, (e z).1 s • s.centroid ℝ fun v => (Pi.single v 1 :
      {v : V // {v} ∈ J} → ℝ)) v = (subdivisionHomeo hne hdown z).1 v := fun z v => by
    change _ = subdivisionMap J z.1 v
    rw [subdivisionMap, Finset.sum_filter, Finset.sum_apply]
    refine (Fintype.sum_of_injective i hi _ _ (fun s hs => ?_) fun j => ?_).symm
    · rw [h0' _ (e z).2 s hs, zero_smul, Pi.zero_apply]
    · have hc : (i j).card = (subdivisionFace J j).card := by rw [← himap j, Finset.card_map]
      have hv : v ∈ i j ↔ v.1 ∈ subdivisionFace J j := Finset.mem_subtype
      have hj : (i j).Nonempty :=
        Finset.map_nonempty.1 ((himap j).symm ▸ hne _ (subdivisionFace_mem j))
      rw [he, Finset.centroid_def, Finset.affineCombination_eq_linear_combination _ _ _
        (Finset.sum_centroidWeights_eq_one_of_nonempty ℝ _ hj)]
      simp [Finset.sum_apply, Pi.single_apply, div_eq_mul_inv, hc, hv]
  refine ⟨e, f, fun z j s hs => ?_, hf, fun h => e.surjective.forall.trans (forall_congr' fun z =>
    ⟨fun H => Subtype.ext (funext fun b => ?_), fun H => funext fun v => ?_⟩)⟩
  · rw [← he, Finset.map_injective _ (hs.trans (himap j).symm)]
  · by_cases hb : ∃ v : {v : V // {v} ∈ J}, v.1 = b
    · obtain ⟨v, rfl⟩ := hb
      rw [hf, H, key]
    · rw [h0 _ (f _).2 b hb, h0 _ (subdivisionHomeo hne hdown z).2 b hb]
  · rw [← hf, H, key]

end Published2.Links.BarycentricSubdivision
