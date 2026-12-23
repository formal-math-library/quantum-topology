/-
Isomorphisms of fundamental groups acting on peripheral structures.
-/
import Canon.Lemmas.FundamentalGroup.Peripheral
import Canon.Lemmas.FundamentalGroup.Torus

/-!
# Isomorphisms acting on peripheral structures

An isomorphism of groups `φ : G ≃* G'` acts on subgroups by `H ↦ φ(H)`, on sets of subgroups by
taking images, and on sets of sets of subgroups by taking images again.  This file collects what
is needed to compare the peripheral structures of two spaces through an isomorphism of their
fundamental groups.

## Main results

* `FundamentalGroup.bijOn_image_map_iff`: `C ↦ φ(C)` is a bijection from a set `P` of sets of
  subgroups onto a set `Q` exactly when `Q` is the image of `P`.
* `FundamentalGroup.image_image_map_eq_iff_forall_mem_sUnion`: for sets `P` and `Q` of conjugacy
  classes of subgroups, `Q` is the image of `P` exactly when a subgroup `H` belongs to a class
  of `P` if and only if `φ(H)` belongs to a class of `Q`.
* `FundamentalGroup.image_peripheralStructure_of_homeomorph_of_path`: a homeomorphism followed by
  a change of base point carries the peripheral structure onto the peripheral structure.
* `FundamentalGroup.image_peripheralStructure_conj`: an inner automorphism carries the
  peripheral structure onto itself.
* `FundamentalGroup.mem_sUnion_peripheralStructure_iff`: the members of the classes of the
  peripheral structure are the subgroups carried by the boundary along a path.
* `FundamentalGroup.peripheralStructureB_closedBall`,
  `FundamentalGroup.peripheralStructureB_euclideanSpace`,
  `FundamentalGroup.peripheralStructureB_thickenedTorus`: the peripheral structures of the
  3-ball, of `ℝ³` and of the thickened torus.
-/

namespace FundamentalGroup

section Group

variable {G G' G'' : Type*} [Group G] [Group G'] [Group G'']

/-- Taking images under an isomorphism is injective on sets of subgroups. -/
theorem image_map_injective (φ : G ≃* G') :
    Function.Injective (Set.image (Subgroup.map φ.toMonoidHom)) :=
  Set.image_injective.2 (Subgroup.map_injective φ.injective)

/-- For an isomorphism `φ`, the map `C ↦ φ(C)` on sets of subgroups is a bijection from `P` onto
`Q` exactly when `Q` is the image of `P`. -/
theorem bijOn_image_map_iff (φ : G ≃* G') (P : Set (Set (Subgroup G)))
    (Q : Set (Set (Subgroup G'))) :
    Set.BijOn (Set.image (Subgroup.map φ.toMonoidHom)) P Q ↔
      Set.image (Set.image (Subgroup.map φ.toMonoidHom)) P = Q :=
  ⟨Set.BijOn.image_eq, fun h => h ▸ ((image_map_injective φ).injOn).bijOn_image⟩

/-- The image of a subgroup under the identity isomorphism is the subgroup. -/
theorem image_image_map_refl (P : Set (Set (Subgroup G))) :
    Set.image (Set.image (Subgroup.map (MulEquiv.refl G).toMonoidHom)) P = P := by
  have h : Subgroup.map (MulEquiv.refl G).toMonoidHom = id := funext fun H => Subgroup.map_id H
  rw [h, Set.image_id_eq, Set.image_id]

/-- Images under a composite isomorphism are images of images. -/
theorem image_image_map_trans (φ : G ≃* G') (ψ : G' ≃* G'') (P : Set (Set (Subgroup G))) :
    Set.image (Set.image (Subgroup.map (φ.trans ψ).toMonoidHom)) P =
      Set.image (Set.image (Subgroup.map ψ.toMonoidHom))
        (Set.image (Set.image (Subgroup.map φ.toMonoidHom)) P) := by
  have h : Subgroup.map (φ.trans ψ).toMonoidHom =
      Subgroup.map ψ.toMonoidHom ∘ Subgroup.map φ.toMonoidHom :=
    funext fun H => (Subgroup.map_map H ψ.toMonoidHom φ.toMonoidHom).symm
  rw [h, Set.image_comp_eq, Set.image_comp_eq]
  rfl

/-- Images under the inverse isomorphism undo images under the isomorphism. -/
theorem image_image_map_symm (φ : G ≃* G') (P : Set (Set (Subgroup G))) :
    Set.image (Set.image (Subgroup.map φ.symm.toMonoidHom))
      (Set.image (Set.image (Subgroup.map φ.toMonoidHom)) P) = P := by
  rw [← image_image_map_trans]
  have h : φ.trans φ.symm = MulEquiv.refl G := MulEquiv.self_trans_symm φ
  rw [h, image_image_map_refl]

/-- Let `P` and `Q` be sets of conjugacy classes of subgroups of `G` and of `G'`.  An isomorphism
`φ : G ≃* G'` carries `P` onto `Q` exactly when it matches the members of the classes: a subgroup
`H` of `G` lies in a class of `P` if and only if `φ(H)` lies in a class of `Q`. -/
theorem image_image_map_eq_iff_forall_mem_sUnion (φ : G ≃* G') {P : Set (Set (Subgroup G))}
    {Q : Set (Set (Subgroup G'))}
    (hP : ∀ S ∈ P, ∃ K₀ : Subgroup G,
      S = {K | ∃ g : G, K = K₀.map (MulAut.conj g).toMonoidHom})
    (hQ : ∀ T ∈ Q, ∃ K₀ : Subgroup G',
      T = {K | ∃ g : G', K = K₀.map (MulAut.conj g).toMonoidHom}) :
    Set.image (Set.image (Subgroup.map φ.toMonoidHom)) P = Q ↔
      ∀ H : Subgroup G, H ∈ ⋃₀ P ↔ H.map φ.toMonoidHom ∈ ⋃₀ Q := by
  have hself : ∀ K₀ : Subgroup G,
      K₀ ∈ {K | ∃ g : G, K = K₀.map (MulAut.conj g).toMonoidHom} := fun K₀ =>
    ⟨1, by rw [map_one]; exact (Subgroup.map_id K₀).symm⟩
  have hself' : ∀ K₀ : Subgroup G',
      K₀ ∈ {K | ∃ g : G', K = K₀.map (MulAut.conj g).toMonoidHom} := fun K₀ =>
    ⟨1, by rw [map_one]; exact (Subgroup.map_id K₀).symm⟩
  -- the image of the class of `H` is the class of `φ(H)`, the only class of `Q` that contains it
  have key : ∀ S ∈ P, ∀ H ∈ S, ∀ T ∈ Q, H.map φ.toMonoidHom ∈ T →
      Set.image (Subgroup.map φ.toMonoidHom) S = T := by
    intro S hS H hH T hT hHT
    obtain ⟨K₀, rfl⟩ := hP S hS
    obtain ⟨K₁, rfl⟩ := hQ T hT
    obtain ⟨g, rfl⟩ := hH
    obtain ⟨g', hg'⟩ := hHT
    have h1 := image_map_setOf_conj φ.toMonoidHom φ.surjective K₀
    refine h1.trans ?_
    have h2 : K₀.map φ.toMonoidHom = K₁.map (MulAut.conj ((φ g)⁻¹ * g')).toMonoidHom := by
      have h3 : (K₀.map (MulAut.conj g).toMonoidHom).map φ.toMonoidHom =
          (K₀.map φ.toMonoidHom).map (MulAut.conj (φ g)).toMonoidHom := by
        rw [Subgroup.map_map, Subgroup.map_map]
        congr 1
        ext k
        simp
      rw [h3] at hg'
      have h4 := congrArg (Subgroup.map (MulAut.conj (φ g)⁻¹).toMonoidHom) hg'
      rw [map_conj_map_conjB, inv_mul_cancel, map_one, map_conj_map_conjB] at h4
      exact (Subgroup.map_id _).symm.trans h4
    rw [h2]
    ext K
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨k * ((φ g)⁻¹ * g'), map_conj_map_conjB _ _ _⟩
    · rintro ⟨k, rfl⟩
      refine ⟨k * ((φ g)⁻¹ * g')⁻¹, ?_⟩
      rw [map_conj_map_conjB, inv_mul_cancel_right]
  constructor
  · rintro rfl H
    constructor
    · rintro ⟨S, hS, hH⟩
      exact ⟨_, ⟨S, hS, rfl⟩, ⟨H, hH, rfl⟩⟩
    · rintro ⟨_, ⟨S, hS, rfl⟩, ⟨H', hH', hHH'⟩⟩
      have : H' = H := Subgroup.map_injective φ.injective hHH'
      exact ⟨S, hS, this ▸ hH'⟩
  · intro h
    ext T
    constructor
    · rintro ⟨S, hS, rfl⟩
      obtain ⟨K₀, hK₀⟩ := hP S hS
      have hK₀S : K₀ ∈ S := hK₀ ▸ hself K₀
      obtain ⟨T, hT, hKT⟩ := (h K₀).1 ⟨S, hS, hK₀S⟩
      rw [key S hS K₀ hK₀S T hT hKT]
      exact hT
    · intro hT
      obtain ⟨K₁, hK₁⟩ := hQ T hT
      have hK₁T : K₁ ∈ T := hK₁ ▸ hself' K₁
      have hK₁' : (K₁.map φ.symm.toMonoidHom).map φ.toMonoidHom = K₁ := by
        rw [Subgroup.map_map]
        have : φ.toMonoidHom.comp φ.symm.toMonoidHom = MonoidHom.id G' := by
          ext k
          simp
        rw [this, Subgroup.map_id]
      obtain ⟨S, hS, hKS⟩ := (h (K₁.map φ.symm.toMonoidHom)).2 ⟨T, hT, by rw [hK₁']; exact hK₁T⟩
      exact ⟨S, hS, key S hS _ hKS T hT (by rw [hK₁']; exact hK₁T)⟩

/-- An isomorphism carries the class of the whole group onto the class of the whole group. -/
theorem image_image_map_singleton_top (φ : G ≃* G') :
    Set.image (Set.image (Subgroup.map φ.toMonoidHom)) {{⊤}} = {{⊤}} := by
  rw [Set.image_singleton, Set.image_singleton, Subgroup.map_top_of_surjective _ φ.surjective]

end Group

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Every member of the peripheral structure is the set of all conjugates of one subgroup. -/
theorem exists_eq_setOf_conj_of_mem_peripheralStructure (n : ℕ) [NeZero n] {x : X}
    {S : Set (Subgroup (FundamentalGroup X x))} (hS : S ∈ peripheralStructureB n X x) :
    ∃ K₀ : Subgroup (FundamentalGroup X x),
      S = {K | ∃ g : FundamentalGroup X x, K = K₀.map (MulAut.conj g).toMonoidHom} := by
  obtain ⟨a, γ, rfl⟩ := hS
  exact ⟨_, rfl⟩

/-- An inner automorphism carries every class of subgroups of the peripheral structure onto
itself, and so the peripheral structure onto itself. -/
theorem image_peripheralStructure_conj (n : ℕ) [NeZero n] {x : X} (g : FundamentalGroup X x) :
    Set.image (Set.image (Subgroup.map (MulAut.conj g).toMonoidHom))
      (peripheralStructureB n X x) = peripheralStructureB n X x := by
  have key : ∀ S ∈ peripheralStructureB n X x,
      Set.image (Subgroup.map (MulAut.conj g).toMonoidHom) S = S := by
    intro S hS
    obtain ⟨K₀, rfl⟩ := exists_eq_setOf_conj_of_mem_peripheralStructure n hS
    ext K
    constructor
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
      exact ⟨g * k, map_conj_map_conjB _ _ _⟩
    · rintro ⟨k, rfl⟩
      refine ⟨_, ⟨g⁻¹ * k, rfl⟩, ?_⟩
      show Subgroup.map (MulAut.conj g).toMonoidHom
        (Subgroup.map (MulAut.conj (g⁻¹ * k)).toMonoidHom K₀) = _
      rw [map_conj_map_conjB, mul_inv_cancel_left]
  ext S
  constructor
  · rintro ⟨S, hS, rfl⟩
    rw [key S hS]
    exact hS
  · intro hS
    exact ⟨S, hS, key S hS⟩

/-- Let `h : X ≃ₜ Y` be a homeomorphism, `γ` a path from `h x` to `y`, and `φ` the isomorphism
`π₁(X, x) ≃* π₁(Y, y)` that sends `g` to the transport of `h_* g` along `γ`.  Then `φ` carries
the peripheral structure of `X` at `x` onto the peripheral structure of `Y` at `y`. -/
theorem image_peripheralStructure_of_homeomorph_of_path (n : ℕ) [NeZero n] (h : X ≃ₜ Y) {x : X}
    {y : Y} (γ : Path (h x) y) (φ : FundamentalGroup X x ≃* FundamentalGroup Y y)
    (hφ : ∀ g, φ g = fundamentalGroupMulEquivOfPath γ (map (h : C(X, Y)) x g)) :
    Set.image (Set.image (Subgroup.map φ.toMonoidHom)) (peripheralStructureB n X x) =
      peripheralStructureB n Y y := by
  have hmap : Subgroup.map φ.toMonoidHom =
      Subgroup.map (fundamentalGroupMulEquivOfPath γ).toMonoidHom ∘
        Subgroup.map (map (h : C(X, Y)) x) := by
    funext H
    show _ = Subgroup.map _ (Subgroup.map _ H)
    rw [Subgroup.map_map]
    congr 1
    ext g
    exact hφ g
  rw [hmap, Set.image_comp_eq, Set.image_comp_eq]
  show Set.image (Set.image (Subgroup.map (fundamentalGroupMulEquivOfPath γ).toMonoidHom))
    (Set.image (Set.image (Subgroup.map (map (h : C(X, Y)) x))) (peripheralStructureB n X x)) = _
  have h1 := image_peripheralStructure_homeomorph n h x
  have h2 := image_peripheralStructure_path n γ
  exact (congrArg _ h1).trans h2

/-- A subgroup belongs to a class of the peripheral structure exactly when it is carried by the
boundary: it is the image of the fundamental group of the boundary at a boundary point `a`, read
along a path `γ` from `a` to the base point. -/
theorem mem_sUnion_peripheralStructure_iff (n : ℕ) [NeZero n] {x : X}
    (H : Subgroup (FundamentalGroup X x)) :
    H ∈ ⋃₀ peripheralStructureB n X x ↔ ∃ (a : TopManifold.boundary n X) (γ : Path (a : X) x),
      H = peripheralSubgroupB (TopManifold.boundary n X) a γ := by
  constructor
  · rintro ⟨S, hS, hH⟩
    obtain ⟨a, -, rfl⟩ := mem_peripheralClasses_iff.1 hS
    obtain ⟨γ, rfl⟩ := hH
    exact ⟨a, γ, rfl⟩
  · rintro ⟨a, γ, rfl⟩
    refine ⟨_, ⟨a, γ, rfl⟩, 1, ?_⟩
    rw [map_one]
    exact (Subgroup.map_id _).symm

section Values

open unitInterval

/-- The 3-ball has trivial fundamental group, and its boundary sphere gives the class of the
trivial subgroup. -/
theorem peripheralStructureB_closedBall
    (x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    peripheralStructureB 3 (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) x = {{⊥}} := by
  have := Metric.simplyConnectedSpace_closedBall (0 : EuclideanSpace ℝ (Fin 3)) zero_le_one
  refine peripheralStructure_of_subsingleton_group 3 ?_ x
  rw [TopManifold.boundary_closedBall]
  exact ⟨⟨EuclideanSpace.single 0 1, by simp⟩, by simp⟩

/-- Euclidean space `ℝ³` has no boundary, so its peripheral structure is empty. -/
theorem peripheralStructureB_euclideanSpace (x : EuclideanSpace ℝ (Fin 3)) :
    peripheralStructureB 3 (EuclideanSpace ℝ (Fin 3)) x = ∅ :=
  peripheralStructure_eq_empty 3 TopManifold.boundary_euclideanSpace x

/-- The two boundary tori of the thickened torus `T² × [0, 1]` both carry the whole fundamental
group, so the peripheral structure is the single class of the whole group. -/
theorem peripheralStructureB_thickenedTorus (x : (Circle × Circle) × I) :
    peripheralStructureB 3 ((Circle × Circle) × I) x = {{⊤}} :=
  peripheralStructure_prod_unitInterval 3 TopManifold.boundary_torus_prod_unitInterval x

end Values

end FundamentalGroup
