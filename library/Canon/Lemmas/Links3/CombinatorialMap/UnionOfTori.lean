import Canon.Lemmas.CombinatorialMap.SurfaceMoves
import Canon.Lemmas.CombinatorialMap.Trivalent
import Canon.Published3.CombinatorialMap.UnionOfTori

/-!
# Triangulated surfaces whose components are tori

A component of a triangulated closed surface with `v` vertices and `f` triangles has `3 f / 2`
edges, so twice its Euler characteristic is `2 v - f`.
-/

universe u

namespace Published3.CombinatorialMap

variable {D V E F : Type u} [Finite D] (M : CombinatorialMapB D V E F)

/-- A set is `k` times as large as its image when every point of the image has `k` preimages. -/
theorem ncard_eq_mul_ncard_image {α β : Type*} [Finite α] (f : α → β) (S : Set α) (k : ℕ)
    (h : ∀ a ∈ S, {x ∈ S | f x = f a}.ncard = k) : S.ncard = k * (f '' S).ncard := by
  classical
  have := Fintype.ofFinite α
  rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card', Set.toFinset_image,
    Finset.card_eq_sum_card_image f, Finset.sum_const_nat (m := k), mul_comm]
  intro b hb
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
  rw [← h a (Set.mem_toFinset.1 ha), Set.ncard_eq_toFinset_card']
  congr 1
  ext x
  simp

/-- In a component there are twice as many darts as edges. -/
theorem ncard_component_eq_two_mul (c : M.Component) :
    {d | M.component d = c}.ncard = 2 * (M.edge '' {d | M.component d = c}).ncard := by
  refine ncard_eq_mul_ncard_image _ _ _ fun a ha => ?_
  have h : {x ∈ {d | M.component d = c} | M.edge x = M.edge a} = {a, M.flip a} := by
    ext x
    constructor
    · rintro ⟨_, hx⟩
      exact (M.edge_eq_iff a x).1 hx.symm
    · rintro (rfl | rfl)
      · exact ⟨ha, rfl⟩
      · exact ⟨(M.component_flip a).trans ha, M.edge_flip_apply a⟩
  rw [h, Set.ncard_pair (M.flip_ne a).symm]

/-- In a component of a triangulated surface there are three times as many darts as triangles. -/
theorem ncard_component_eq_three_mul (hM : M.dual.IsTrivalent) (c : M.Component) :
    {d | M.component d = c}.ncard = 3 * (M.face '' {d | M.component d = c}).ncard := by
  refine ncard_eq_mul_ncard_image _ _ _ fun a ha => ?_
  have hv (x : D) : M.face (M.dual.rot x) = M.face x := M.dual.vert_rot_apply x
  have h : {x ∈ {d | M.component d = c} | M.face x = M.face a} =
      {a, M.dual.rot a, M.dual.rot (M.dual.rot a)} := by
    ext x
    constructor
    · rintro ⟨_, hx⟩
      exact hM.eq_or_eq_or_eq_of_vert_eq hx
    · intro hx
      have hx' : M.face x = M.face a := by
        rcases hx with rfl | rfl | rfl
        exacts [rfl, hv _, (hv _).trans (hv _)]
      exact ⟨(CombinatorialMapB.component_eq_of_face_eq hx').trans ha, hx'⟩
  rw [h, Set.ncard_eq_three.2 ⟨_, _, _, (hM.rot_ne a).symm, (hM.rot_rot_ne a).symm,
    (hM.rot_ne (M.dual.rot a)).symm, rfl⟩]

/-- Twice the Euler characteristic of a component of a triangulated surface. -/
theorem two_mul_componentEulerChar (hM : M.dual.IsTrivalent) (c : M.Component) :
    2 * M.componentEulerChar c = 2 * ((M.vert '' {d | M.component d = c}).ncard : ℤ) -
      (M.face '' {d | M.component d = c}).ncard := by
  have h2 := ncard_component_eq_two_mul M c
  have h3 := ncard_component_eq_three_mul M hM c
  rw [CombinatorialMapB.componentEulerChar]
  omega

/-- A triangulated surface is a union of tori when each component has half as many vertices as
triangles. -/
theorem isUnionOfTori_iff_of_triangles (hM : M.dual.IsTrivalent) :
    IsUnionOfTori M ↔ ∀ c : M.Component, 2 * (M.vert '' {d | M.component d = c}).ncard =
      (M.face '' {d | M.component d = c}).ncard := by
  refine forall_congr' fun c => ?_
  have h := two_mul_componentEulerChar M hM c
  omega

/-- A connected surface is a union of tori when it is a torus. -/
theorem isUnionOfTori_iff_of_hasGenus {M : CombinatorialMapB D V E F} {g : ℕ} (h : M.HasGenus g) :
    IsUnionOfTori M ↔ g = 1 := by
  obtain ⟨⟨d⟩, hconn, hχ⟩ := h
  have hc (x : D) : M.component x = M.component d := by
    obtain ⟨s, hs, rfl⟩ := hconn d x
    exact M.component_apply hs d
  have hS : {x | M.component x = M.component d} = Set.univ := Set.eq_univ_of_forall hc
  have hd : M.componentEulerChar (M.component d) = 2 - 2 * g := by
    simp only [CombinatorialMapB.componentEulerChar, hS, Set.image_univ,
      M.vert_surjective.range_eq, M.edge_surjective.range_eq, M.face_surjective.range_eq,
      Set.ncard_univ, hχ]
  constructor
  · intro h
    have := h (M.component d)
    omega
  · rintro rfl c
    obtain ⟨x, rfl⟩ := Quotient.exists_rep c
    exact (congrArg _ (hc x)).trans (hd.trans (by norm_num))

end Published3.CombinatorialMap
