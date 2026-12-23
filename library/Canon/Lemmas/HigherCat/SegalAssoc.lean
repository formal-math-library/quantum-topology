import Canon.Lemmas.HigherCat.SegalComposition
import Canon.Lemmas.HigherCat.HomotopyPullback

/-!
# Tetrahedra in a Segal space

Raw material for the associativity of composition in a Segal space with Kan levels, stated
below the definition of Segal spaces, for a simplicial object `S` in simplicial sets and
explicit homotopy fibres.

The homotopy fibre of the space of tetrahedra `S_3` over four points `x`, `y`, `z`, `t` of `S_0`
maps, through the four faces, to the homotopy fibres of the space of triangles `S_2` over the
four triples of these points. The Segal condition identifies it, up to weak homotopy
equivalence, with the product of the homotopy fibre of the space of arrows over `(x, y)` and the
homotopy fibre of the space of triangles over `(y, z, t)`. Hence every arrow from `x` to `y` and
every triangle over `(y, z, t)` are, up to homotopy, the edge `01` and the face `123` of a
tetrahedron, whose other three faces relate the two ways of composing three arrows.

## Main results

* `HigherCat.isWeakEquivalence_lift_hoPullback_map_of_hoPullback_lift`: homotopy fibres of a
  homotopy fibre product over a middle object.
* `HigherCat.tetraSpace.isWeakEquivalence_lift_edge_face₀`: tetrahedra are determined by their
  first edge and their last face.
* `HigherCat.exists_faces_of_edge_of_triangle`: every arrow and every triangle that follows it
  bound a tetrahedron.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits
  HomotopicalAlgebra SSet.modelCategoryQuillen Opposite

namespace HigherCat

section spine

variable {W X₁ X₂ A M C : SSet.{u}} [SSet.KanComplex W] [SSet.KanComplex X₁] [SSet.KanComplex X₂]
  [SSet.KanComplex A] [SSet.KanComplex M] [SSet.KanComplex C]

/-- Homotopy fibres of a homotopy fibre product over a middle object. Let `e₁ : X₁ ⟶ A ⊗ M`,
`e₂ : X₂ ⟶ M ⊗ C` and `v : W ⟶ A ⊗ (M ⊗ C)` be maps of Kan complexes, and let `d₁ : W ⟶ X₁` and
`d₂ : W ⟶ X₂` be maps covering the projections of `A ⊗ (M ⊗ C)` to `A ⊗ M` and to `M ⊗ C`,
such that the comparison map from `W` to the homotopy fibre product of `X₁` and `X₂` over `M`
is a weak homotopy equivalence. Then, for every point `(a, m, c)`, the map from the homotopy
fibre of `v` over it to the product of the homotopy fibres of `e₁` over `(a, m)` and of `e₂`
over `(m, c)` is a weak homotopy equivalence. -/
theorem isWeakEquivalence_lift_hoPullback_map_of_hoPullback_lift {e₁ : X₁ ⟶ A ⊗ M}
    {e₂ : X₂ ⟶ M ⊗ C} {d₁ : W ⟶ X₁} {d₂ : W ⟶ X₂} {v : W ⟶ A ⊗ (M ⊗ C)}
    {w : d₁ ≫ e₁ ≫ snd A M = d₂ ≫ e₂ ≫ fst M C} (hw : IsWeakEquivalence (hoPullback.lift w))
    (h₁ : v ≫ lift (fst A (M ⊗ C)) (snd A (M ⊗ C) ≫ fst M C) = d₁ ≫ e₁)
    (h₂ : v ≫ snd A (M ⊗ C) = d₂ ≫ e₂)
    {b : Δ[0] ⟶ A ⊗ (M ⊗ C)} {b₁ : Δ[0] ⟶ A ⊗ M} {b₂ : Δ[0] ⟶ M ⊗ C}
    (hb₁ : b ≫ lift (fst A (M ⊗ C)) (snd A (M ⊗ C) ≫ fst M C) = 𝟙 Δ[0] ≫ b₁)
    (hb₂ : b ≫ snd A (M ⊗ C) = 𝟙 Δ[0] ≫ b₂) :
    IsWeakEquivalence (lift (hoPullback.map d₁ (𝟙 Δ[0]) _ h₁ hb₁)
      (hoPullback.map d₂ (𝟙 Δ[0]) _ h₂ hb₂)) := by
  have := kanComplex_tensor A M
  have := kanComplex_tensor M C
  have := kanComplex_tensor A (M ⊗ C)
  have hσ := isWeakEquivalence_of_isWeakEquivalence_hoPullback_lift hw
    (pullback.lift
      (lift (d₁ ≫ hoPullback.lift (a := 𝟙 X₁) (b := e₁) (f := e₁) (g := 𝟙 _) (by simp))
        (d₂ ≫ hoPullback.lift (a := 𝟙 X₂) (b := e₂) (f := e₂) (g := 𝟙 _) (by simp)))
      v
      (by
        ext : 1
        · rw [Category.assoc, tensorHom_fst, lift_fst_assoc, Category.assoc,
            hoPullback.lift_snd, Category.assoc, lift_fst, h₁]
        · rw [Category.assoc, tensorHom_snd, lift_snd_assoc, Category.assoc,
            hoPullback.lift_snd, Category.assoc, lift_snd, h₂]))
    (pullback.lift_fst _ _ _)
  exact isWeakEquivalence_lift_hoPullback_map_of_isWeakEquivalence h₁ h₂ _
    (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) hσ hb₁ hb₂

end spine

section tetra

variable (S : SimplicialObject SSet.{u})

/-- Two composites of two face maps of a simplicial object agree when the corresponding
composites of coface maps agree. -/
theorem δ_comp_δ_of_eq {n : ℕ} {i j : Fin (n + 3)} {k l : Fin (n + 2)}
    (h : SimplexCategory.δ k ≫ SimplexCategory.δ i = SimplexCategory.δ l ≫ SimplexCategory.δ j) :
    S.δ i ≫ S.δ k = S.δ j ≫ S.δ l := by
  simp only [SimplicialObject.δ, ← Functor.map_comp, ← op_comp, h]

/-- The map sending an arrow of a simplicial space, a point of level `1`, to its source and its
target. -/
noncomputable abbrev vertexPair : S _⦋1⦌ ⟶ S _⦋0⦌ ⊗ S _⦋0⦌ :=
  lift (S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) (S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)

/-- The map sending a triangle of a simplicial space, a point of level `2`, to its three
vertices. -/
noncomputable abbrev vertexTriple : S _⦋2⦌ ⟶ S _⦋0⦌ ⊗ (S _⦋0⦌ ⊗ S _⦋0⦌) :=
  lift (S.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op)
    (lift (S.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op)
      (S.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op))

/-- The map sending a tetrahedron of a simplicial space, a point of level `3`, to its four
vertices. -/
noncomputable abbrev vertexQuadruple : S _⦋3⦌ ⟶ S _⦋0⦌ ⊗ (S _⦋0⦌ ⊗ (S _⦋0⦌ ⊗ S _⦋0⦌)) :=
  lift (S.map (SimplexCategory.const ⦋0⦌ ⦋3⦌ 0).op)
    (lift (S.map (SimplexCategory.const ⦋0⦌ ⦋3⦌ 1).op)
      (lift (S.map (SimplexCategory.const ⦋0⦌ ⦋3⦌ 2).op)
        (S.map (SimplexCategory.const ⦋0⦌ ⦋3⦌ 3).op)))

/-- The vertices of the first edge of a triangle are its first two vertices. -/
theorem vertexTriple_comp_first :
    vertexTriple S ≫ lift (fst _ _) (snd _ _ ≫ fst _ _) = S.δ 2 ≫ vertexPair S := by
  ext : 1 <;> simp [SimplicialObject.δ, ← Functor.map_comp, ← op_comp,
    SimplexCategory.const_comp] <;> rfl

/-- The vertices of the second edge of a triangle are its last two vertices. -/
theorem vertexTriple_comp_second : vertexTriple S ≫ snd _ _ = S.δ 0 ≫ vertexPair S := by
  ext : 1 <;> simp [SimplicialObject.δ, ← Functor.map_comp, ← op_comp,
    SimplexCategory.const_comp] <;> rfl

/-- The vertices of the long edge of a triangle are its first and last vertices. -/
theorem vertexTriple_comp_composite :
    vertexTriple S ≫ lift (fst _ _) (snd _ _ ≫ snd _ _) = S.δ 1 ≫ vertexPair S := by
  ext : 1 <;> simp [SimplicialObject.δ, ← Functor.map_comp, ← op_comp,
    SimplexCategory.const_comp] <;> rfl

/-- The vertices of the face of a tetrahedron opposite to its last vertex. -/
theorem vertexQuadruple_comp_face₃ :
    vertexQuadruple S ≫ lift (fst _ _) (lift (snd _ _ ≫ fst _ _) (snd _ _ ≫ snd _ _ ≫ fst _ _)) =
      S.δ 3 ≫ vertexTriple S := by
  ext : 1
  · simp [SimplicialObject.δ, ← Functor.map_comp, ← op_comp, SimplexCategory.const_comp]
    rfl
  · ext : 1 <;> simp [SimplicialObject.δ, ← Functor.map_comp, ← op_comp,
      SimplexCategory.const_comp] <;> rfl

/-- The vertices of the face of a tetrahedron opposite to its first vertex. -/
theorem vertexQuadruple_comp_face₀ :
    vertexQuadruple S ≫ snd _ _ =
      S.δ 0 ≫ vertexTriple S := by
  ext : 1
  · simp [SimplicialObject.δ, ← Functor.map_comp, ← op_comp, SimplexCategory.const_comp]
    rfl
  · ext : 1 <;> simp [SimplicialObject.δ, ← Functor.map_comp, ← op_comp,
      SimplexCategory.const_comp] <;> rfl

/-- The vertices of the face of a tetrahedron opposite to its second vertex. -/
theorem vertexQuadruple_comp_face₁ :
    vertexQuadruple S ≫ lift (fst _ _) (snd _ _ ≫ snd _ _) =
      S.δ 1 ≫ vertexTriple S := by
  ext : 1
  · simp [SimplicialObject.δ, ← Functor.map_comp, ← op_comp, SimplexCategory.const_comp]
    rfl
  · ext : 1 <;> simp [SimplicialObject.δ, ← Functor.map_comp, ← op_comp,
      SimplexCategory.const_comp] <;> rfl

/-- The vertices of the face of a tetrahedron opposite to its third vertex. -/
theorem vertexQuadruple_comp_face₂ :
    vertexQuadruple S ≫ lift (fst _ _) (lift (snd _ _ ≫ fst _ _) (snd _ _ ≫ snd _ _ ≫ snd _ _)) =
      S.δ 2 ≫ vertexTriple S := by
  ext : 1
  · simp [SimplicialObject.δ, ← Functor.map_comp, ← op_comp, SimplexCategory.const_comp]
    rfl
  · ext : 1 <;> simp [SimplicialObject.δ, ← Functor.map_comp, ← op_comp,
      SimplexCategory.const_comp] <;> rfl

/-- The space of tetrahedra over four points `x`, `y`, `z`, `t` of `S_0`: the homotopy fibre
over `(x, y, z, t)` of the map `S_3 ⟶ S_0 × S_0 × S_0 × S_0` sending a tetrahedron to its four
vertices. -/
noncomputable def tetraSpace (x y z t : (S _⦋0⦌) _⦋0⦌) : SSet.{u} :=
  hoPullback (vertexQuadruple S)
    (lift (SSet.const x) (lift (SSet.const y) (lift (SSet.const z) (SSet.const t))) :
      Δ[0] ⟶ S _⦋0⦌ ⊗ (S _⦋0⦌ ⊗ (S _⦋0⦌ ⊗ S _⦋0⦌)))

variable (x y z t : (S _⦋0⦌) _⦋0⦌)

/-- The face of a tetrahedron opposite to its last vertex, on homotopy fibres: from the
space of tetrahedra over `(x, y, z, t)` to the homotopy fibre of the space of triangles over
`(x, y, z)`. -/
noncomputable def tetraSpace.face₃ :
    tetraSpace S x y z t ⟶ hoPullback (vertexTriple S)
      (lift (SSet.const x) (lift (SSet.const y) (SSet.const z)) : Δ[0] ⟶ _) :=
  hoPullback.map (S.δ 3) (𝟙 _)
    (lift (fst _ _) (lift (snd _ _ ≫ fst _ _) (snd _ _ ≫ snd _ _ ≫ fst _ _)))
    (vertexQuadruple_comp_face₃ S) (by simp)

/-- The face of a tetrahedron opposite to its first vertex, on homotopy fibres: from the
space of tetrahedra over `(x, y, z, t)` to the homotopy fibre of the space of triangles over
`(y, z, t)`. -/
noncomputable def tetraSpace.face₀ :
    tetraSpace S x y z t ⟶ hoPullback (vertexTriple S)
      (lift (SSet.const y) (lift (SSet.const z) (SSet.const t)) : Δ[0] ⟶ _) :=
  hoPullback.map (S.δ 0) (𝟙 _)
    (snd _ _)
    (vertexQuadruple_comp_face₀ S) (by simp)

/-- The face of a tetrahedron opposite to its second vertex, on homotopy fibres: from the
space of tetrahedra over `(x, y, z, t)` to the homotopy fibre of the space of triangles over
`(x, z, t)`. -/
noncomputable def tetraSpace.face₁ :
    tetraSpace S x y z t ⟶ hoPullback (vertexTriple S)
      (lift (SSet.const x) (lift (SSet.const z) (SSet.const t)) : Δ[0] ⟶ _) :=
  hoPullback.map (S.δ 1) (𝟙 _)
    (lift (fst _ _) (snd _ _ ≫ snd _ _))
    (vertexQuadruple_comp_face₁ S) (by simp)

/-- The face of a tetrahedron opposite to its third vertex, on homotopy fibres: from the
space of tetrahedra over `(x, y, z, t)` to the homotopy fibre of the space of triangles over
`(x, y, t)`. -/
noncomputable def tetraSpace.face₂ :
    tetraSpace S x y z t ⟶ hoPullback (vertexTriple S)
      (lift (SSet.const x) (lift (SSet.const y) (SSet.const t)) : Δ[0] ⟶ _) :=
  hoPullback.map (S.δ 2) (𝟙 _)
    (lift (fst _ _) (lift (snd _ _ ≫ fst _ _) (snd _ _ ≫ snd _ _ ≫ snd _ _)))
    (vertexQuadruple_comp_face₂ S) (by simp)

/-- The edge `12` of a tetrahedron is the second edge of its face `012` and the first edge of
its face `123`. -/
theorem tetraSpace.face₃_second :
    tetraSpace.face₃ S x y z t ≫
        (hoPullback.map (f := vertexTriple S)
          (g := (lift (SSet.const x) (lift (SSet.const y) (SSet.const z)) : Δ[0] ⟶ _))
          (f' := vertexPair S) (g' := (lift (SSet.const y) (SSet.const z) : Δ[0] ⟶ _))
          (S.δ 0) (𝟙 Δ[0]) (snd _ _)
          (vertexTriple_comp_second S) (by simp)) =
      tetraSpace.face₀ S x y z t ≫
        (hoPullback.map (f := vertexTriple S)
          (g := (lift (SSet.const y) (lift (SSet.const z) (SSet.const t)) : Δ[0] ⟶ _))
          (f' := vertexPair S) (g' := (lift (SSet.const y) (SSet.const z) : Δ[0] ⟶ _))
          (S.δ 2) (𝟙 Δ[0]) (lift (fst _ _) (snd _ _ ≫ fst _ _))
          (vertexTriple_comp_first S) (by simp)) := by
  unfold tetraSpace.face₃ tetraSpace.face₀ tetraSpace
  rw [hoPullback.map_comp, hoPullback.map_comp]
  refine hoPullback.hom_ext ?_ (by simp) ?_
  · rw [hoPullback.map_fst, hoPullback.map_fst,
      δ_comp_δ_of_eq S (i := 3) (k := 0) (j := 0) (l := 2)
        (by ext a; fin_cases a <;> rfl)]
  · rw [hoPullback.map_path, hoPullback.map_path]
    refine congrArg (fun γ => _ ≫ (ihom Δ[1]).map γ) ?_
    ext : 1 <;> simp

/-- The edge `01` of a tetrahedron is the first edge of its faces `012` and `013`. -/
theorem tetraSpace.face₃_first :
    tetraSpace.face₃ S x y z t ≫
        (hoPullback.map (f := vertexTriple S)
          (g := (lift (SSet.const x) (lift (SSet.const y) (SSet.const z)) : Δ[0] ⟶ _))
          (f' := vertexPair S) (g' := (lift (SSet.const x) (SSet.const y) : Δ[0] ⟶ _))
          (S.δ 2) (𝟙 Δ[0]) (lift (fst _ _) (snd _ _ ≫ fst _ _))
          (vertexTriple_comp_first S) (by simp)) =
      tetraSpace.face₂ S x y z t ≫
        (hoPullback.map (f := vertexTriple S)
          (g := (lift (SSet.const x) (lift (SSet.const y) (SSet.const t)) : Δ[0] ⟶ _))
          (f' := vertexPair S) (g' := (lift (SSet.const x) (SSet.const y) : Δ[0] ⟶ _))
          (S.δ 2) (𝟙 Δ[0]) (lift (fst _ _) (snd _ _ ≫ fst _ _))
          (vertexTriple_comp_first S) (by simp)) := by
  unfold tetraSpace.face₃ tetraSpace.face₂ tetraSpace
  rw [hoPullback.map_comp, hoPullback.map_comp]
  refine hoPullback.hom_ext ?_ (by simp) ?_
  · rw [hoPullback.map_fst, hoPullback.map_fst,
      δ_comp_δ_of_eq S (i := 3) (k := 2) (j := 2) (l := 2)
        (by ext a; fin_cases a <;> rfl)]
  · rw [hoPullback.map_path, hoPullback.map_path]
    refine congrArg (fun γ => _ ≫ (ihom Δ[1]).map γ) ?_
    ext : 1 <;> simp

/-- The edge `02` of a tetrahedron is the long edge of its face `012` and the first edge of its
face `023`. -/
theorem tetraSpace.face₃_composite :
    tetraSpace.face₃ S x y z t ≫
        (hoPullback.map (f := vertexTriple S)
          (g := (lift (SSet.const x) (lift (SSet.const y) (SSet.const z)) : Δ[0] ⟶ _))
          (f' := vertexPair S) (g' := (lift (SSet.const x) (SSet.const z) : Δ[0] ⟶ _))
          (S.δ 1) (𝟙 Δ[0]) (lift (fst _ _) (snd _ _ ≫ snd _ _))
          (vertexTriple_comp_composite S) (by simp)) =
      tetraSpace.face₁ S x y z t ≫
        (hoPullback.map (f := vertexTriple S)
          (g := (lift (SSet.const x) (lift (SSet.const z) (SSet.const t)) : Δ[0] ⟶ _))
          (f' := vertexPair S) (g' := (lift (SSet.const x) (SSet.const z) : Δ[0] ⟶ _))
          (S.δ 2) (𝟙 Δ[0]) (lift (fst _ _) (snd _ _ ≫ fst _ _))
          (vertexTriple_comp_first S) (by simp)) := by
  unfold tetraSpace.face₃ tetraSpace.face₁ tetraSpace
  rw [hoPullback.map_comp, hoPullback.map_comp]
  refine hoPullback.hom_ext ?_ (by simp) ?_
  · rw [hoPullback.map_fst, hoPullback.map_fst,
      δ_comp_δ_of_eq S (i := 3) (k := 1) (j := 1) (l := 2)
        (by ext a; fin_cases a <;> rfl)]
  · rw [hoPullback.map_path, hoPullback.map_path]
    refine congrArg (fun γ => _ ≫ (ihom Δ[1]).map γ) ?_
    ext : 1 <;> simp

/-- The edge `23` of a tetrahedron is the second edge of its faces `123` and `023`. -/
theorem tetraSpace.face₀_second :
    tetraSpace.face₀ S x y z t ≫
        (hoPullback.map (f := vertexTriple S)
          (g := (lift (SSet.const y) (lift (SSet.const z) (SSet.const t)) : Δ[0] ⟶ _))
          (f' := vertexPair S) (g' := (lift (SSet.const z) (SSet.const t) : Δ[0] ⟶ _))
          (S.δ 0) (𝟙 Δ[0]) (snd _ _)
          (vertexTriple_comp_second S) (by simp)) =
      tetraSpace.face₁ S x y z t ≫
        (hoPullback.map (f := vertexTriple S)
          (g := (lift (SSet.const x) (lift (SSet.const z) (SSet.const t)) : Δ[0] ⟶ _))
          (f' := vertexPair S) (g' := (lift (SSet.const z) (SSet.const t) : Δ[0] ⟶ _))
          (S.δ 0) (𝟙 Δ[0]) (snd _ _)
          (vertexTriple_comp_second S) (by simp)) := by
  unfold tetraSpace.face₀ tetraSpace.face₁ tetraSpace
  rw [hoPullback.map_comp, hoPullback.map_comp]
  refine hoPullback.hom_ext ?_ (by simp) ?_
  · rw [hoPullback.map_fst, hoPullback.map_fst,
      δ_comp_δ_of_eq S (i := 0) (k := 0) (j := 1) (l := 0)
        (by ext a; fin_cases a <;> rfl)]
  · rw [hoPullback.map_path, hoPullback.map_path]
    refine congrArg (fun γ => _ ≫ (ihom Δ[1]).map γ) ?_
    ext : 1 <;> simp

/-- The edge `13` of a tetrahedron is the long edge of its face `123` and the second edge of
its face `013`. -/
theorem tetraSpace.face₀_composite :
    tetraSpace.face₀ S x y z t ≫
        (hoPullback.map (f := vertexTriple S)
          (g := (lift (SSet.const y) (lift (SSet.const z) (SSet.const t)) : Δ[0] ⟶ _))
          (f' := vertexPair S) (g' := (lift (SSet.const y) (SSet.const t) : Δ[0] ⟶ _))
          (S.δ 1) (𝟙 Δ[0]) (lift (fst _ _) (snd _ _ ≫ snd _ _))
          (vertexTriple_comp_composite S) (by simp)) =
      tetraSpace.face₂ S x y z t ≫
        (hoPullback.map (f := vertexTriple S)
          (g := (lift (SSet.const x) (lift (SSet.const y) (SSet.const t)) : Δ[0] ⟶ _))
          (f' := vertexPair S) (g' := (lift (SSet.const y) (SSet.const t) : Δ[0] ⟶ _))
          (S.δ 0) (𝟙 Δ[0]) (snd _ _)
          (vertexTriple_comp_second S) (by simp)) := by
  unfold tetraSpace.face₀ tetraSpace.face₂ tetraSpace
  rw [hoPullback.map_comp, hoPullback.map_comp]
  refine hoPullback.hom_ext ?_ (by simp) ?_
  · rw [hoPullback.map_fst, hoPullback.map_fst,
      δ_comp_δ_of_eq S (i := 0) (k := 1) (j := 2) (l := 0)
        (by ext a; fin_cases a <;> rfl)]
  · rw [hoPullback.map_path, hoPullback.map_path]
    refine congrArg (fun γ => _ ≫ (ihom Δ[1]).map γ) ?_
    ext : 1 <;> simp

/-- The edge `03` of a tetrahedron is the long edge of its faces `023` and `013`. -/
theorem tetraSpace.face₁_composite :
    tetraSpace.face₁ S x y z t ≫
        (hoPullback.map (f := vertexTriple S)
          (g := (lift (SSet.const x) (lift (SSet.const z) (SSet.const t)) : Δ[0] ⟶ _))
          (f' := vertexPair S) (g' := (lift (SSet.const x) (SSet.const t) : Δ[0] ⟶ _))
          (S.δ 1) (𝟙 Δ[0]) (lift (fst _ _) (snd _ _ ≫ snd _ _))
          (vertexTriple_comp_composite S) (by simp)) =
      tetraSpace.face₂ S x y z t ≫
        (hoPullback.map (f := vertexTriple S)
          (g := (lift (SSet.const x) (lift (SSet.const y) (SSet.const t)) : Δ[0] ⟶ _))
          (f' := vertexPair S) (g' := (lift (SSet.const x) (SSet.const t) : Δ[0] ⟶ _))
          (S.δ 1) (𝟙 Δ[0]) (lift (fst _ _) (snd _ _ ≫ snd _ _))
          (vertexTriple_comp_composite S) (by simp)) := by
  unfold tetraSpace.face₁ tetraSpace.face₂ tetraSpace
  rw [hoPullback.map_comp, hoPullback.map_comp]
  refine hoPullback.hom_ext ?_ (by simp) ?_
  · rw [hoPullback.map_fst, hoPullback.map_fst,
      δ_comp_δ_of_eq S (i := 1) (k := 1) (j := 2) (l := 1)
        (by ext a; fin_cases a <;> rfl)]
  · rw [hoPullback.map_path, hoPullback.map_path]
    refine congrArg (fun γ => _ ≫ (ihom Δ[1]).map γ) ?_
    ext : 1 <;> simp

variable [SSet.KanComplex (S _⦋0⦌)] [SSet.KanComplex (S _⦋1⦌)] [SSet.KanComplex (S _⦋2⦌)]
  [SSet.KanComplex (S _⦋3⦌)]

/-- Tetrahedra of a Segal space are determined, up to homotopy, by their first edge and their
last face. Let `S` be a simplicial space whose levels `0` to `3` are Kan complexes and whose
level `3` is the homotopy fibre product of levels `1` and `2` over level `0`. Then, over every
quadruple of points of `S_0`, the map from the space of tetrahedra to the product of the
homotopy fibre of the space of arrows over the first two points and the homotopy fibre of the
space of triangles over the last three points, sending a tetrahedron to its edge `01` and its
face `123`, is a weak homotopy equivalence. -/
theorem tetraSpace.isWeakEquivalence_lift_edge_face₀
    (h : IsHomotopyPullback
      (S.map (SimplexCategory.subinterval (n := 1 + 2) 0 1 (by omega)).op)
      (S.map (SimplexCategory.subinterval (n := 1 + 2) 1 2 le_rfl).op)
      (S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (Fin.last 1)).op)
      (S.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op)) :
    IsWeakEquivalence (lift
      (tetraSpace.face₃ S x y z t ≫
        (hoPullback.map (f := vertexTriple S)
          (g := (lift (SSet.const x) (lift (SSet.const y) (SSet.const z)) : Δ[0] ⟶ _))
          (f' := vertexPair S) (g' := (lift (SSet.const x) (SSet.const y) : Δ[0] ⟶ _))
          (S.δ 2) (𝟙 Δ[0]) (lift (fst _ _) (snd _ _ ≫ fst _ _))
          (vertexTriple_comp_first S) (by simp)))
      (tetraSpace.face₀ S x y z t)) := by
  have := kanComplex_tensor (S _⦋0⦌) (S _⦋0⦌)
  have w := h.w
  have hw := h.isWeakEquivalence_lift
  have e₁ : S.map (SimplexCategory.subinterval (n := 1 + 2) 0 1 (by omega)).op =
      S.δ 3 ≫ S.δ 2 := by
    have e : SimplexCategory.subinterval (n := 1 + 2) 0 1 (by omega) =
        SimplexCategory.δ 2 ≫ SimplexCategory.δ 3 := by
      ext a; fin_cases a <;> rfl
    rw [e, SimplicialObject.δ, SimplicialObject.δ, ← Functor.map_comp, ← op_comp]
  have e₂ : S.map (SimplexCategory.subinterval (n := 1 + 2) 1 2 le_rfl).op = S.δ 0 := by
    have e : SimplexCategory.subinterval (n := 1 + 2) 1 2 le_rfl = SimplexCategory.δ 0 := by
      ext a; fin_cases a <;> rfl
    rw [e, SimplicialObject.δ]
  have key : ∀ (a : S _⦋3⦌ ⟶ S _⦋1⦌) (b : S _⦋3⦌ ⟶ S _⦋2⦌) (f : S _⦋1⦌ ⟶ S _⦋0⦌)
      (g : S _⦋2⦌ ⟶ S _⦋0⦌) (_ : S.map (SimplexCategory.subinterval (n := 1 + 2) 0 1
        (by omega)).op = a) (_ : S.map (SimplexCategory.subinterval (n := 1 + 2) 1 2
        le_rfl).op = b) (_ : S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (Fin.last 1)).op = f)
      (_ : S.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op = g) (w' : a ≫ f = b ≫ g),
      IsWeakEquivalence (hoPullback.lift w') := by
    intro a b f g ha hb hf hg w'
    subst ha hb hf hg
    exact hw
  have h₁ : vertexQuadruple S ≫ lift (fst _ _) (snd _ _ ≫ fst _ _) =
      (S.δ 3 ≫ S.δ 2) ≫ vertexPair S := by
    ext : 1 <;> simp [SimplicialObject.δ, ← Functor.map_comp, ← op_comp,
      SimplexCategory.const_comp] <;> rfl
  have hw' := key (S.δ 3 ≫ S.δ 2) (S.δ 0) (vertexPair S ≫ snd _ _) (vertexTriple S ≫ fst _ _)
    e₁ e₂ (by rw [lift_snd]; rfl) (by rw [lift_fst])
    (by rw [lift_snd, lift_fst, ← e₁, ← e₂]; exact w)
  have hW := isWeakEquivalence_lift_hoPullback_map_of_hoPullback_lift hw' h₁
    (vertexQuadruple_comp_face₀ S)
    (b := lift (SSet.const x) (lift (SSet.const y) (lift (SSet.const z) (SSet.const t))))
    (b₁ := lift (SSet.const x) (SSet.const y))
    (b₂ := lift (SSet.const y) (lift (SSet.const z) (SSet.const t))) (by simp) (by simp)
  have e : tetraSpace.face₃ S x y z t ≫
        (hoPullback.map (f := vertexTriple S)
          (g := (lift (SSet.const x) (lift (SSet.const y) (SSet.const z)) : Δ[0] ⟶ _))
          (f' := vertexPair S) (g' := (lift (SSet.const x) (SSet.const y) : Δ[0] ⟶ _))
          (S.δ 2) (𝟙 Δ[0]) (lift (fst _ _) (snd _ _ ≫ fst _ _))
          (vertexTriple_comp_first S) (by simp)) =
      hoPullback.map (S.δ 3 ≫ S.δ 2) (𝟙 Δ[0]) _ h₁
        (g := lift (SSet.const x) (lift (SSet.const y) (lift (SSet.const z) (SSet.const t))))
        (g' := lift (SSet.const x) (SSet.const y)) (by simp) := by
    unfold tetraSpace.face₃ tetraSpace
    rw [hoPullback.map_comp]
    refine hoPullback.hom_ext (by simp) (by simp) ?_
    rw [hoPullback.map_path, hoPullback.map_path]
    refine congrArg (fun γ => _ ≫ (ihom Δ[1]).map γ) ?_
    ext : 1 <;> simp
  rw [e]
  exact hW

/-- Every arrow and every triangle that follows it bound a tetrahedron. Let `S` be a simplicial
space whose levels `0` to `3` are Kan complexes and whose level `3` is the homotopy fibre
product of levels `1` and `2` over level `0`. For points `x`, `y`, `z`, `t` of `S_0`, a vertex
`p` of the homotopy fibre of the space of arrows over `(x, y)` and a vertex `s` of the homotopy
fibre of the space of triangles over `(y, z, t)`, there are vertices `c₃`, `c₁`, `c₂` of the
homotopy fibres of the space of triangles over `(x, y, z)`, `(x, z, t)` and `(x, y, t)`, the
faces of one tetrahedron whose edge `01` is homotopic to `p` and whose face `123` is homotopic
to `s`. Up to homotopy: `c₃` has first edge `p` and second edge the first edge of `s`; `c₁` has
first edge the long edge of `c₃` and second edge the second edge of `s`; and `c₂` has first
edge `p`, second edge the long edge of `s`, and the same long edge as `c₁`. -/
theorem exists_faces_of_edge_of_triangle
    (h : IsHomotopyPullback
      (S.map (SimplexCategory.subinterval (n := 1 + 2) 0 1 (by omega)).op)
      (S.map (SimplexCategory.subinterval (n := 1 + 2) 1 2 le_rfl).op)
      (S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (Fin.last 1)).op)
      (S.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op))
    (p : (hoPullback (vertexPair S) (lift (SSet.const x) (SSet.const y) : Δ[0] ⟶ _)) _⦋0⦌)
    (s : (hoPullback (vertexTriple S)
      (lift (SSet.const y) (lift (SSet.const z) (SSet.const t)) : Δ[0] ⟶ _)) _⦋0⦌) :
    ∃ (c₃ : (hoPullback (vertexTriple S)
        (lift (SSet.const x) (lift (SSet.const y) (SSet.const z)) : Δ[0] ⟶ _)) _⦋0⦌)
      (c₁ : (hoPullback (vertexTriple S)
        (lift (SSet.const x) (lift (SSet.const z) (SSet.const t)) : Δ[0] ⟶ _)) _⦋0⦌)
      (c₂ : (hoPullback (vertexTriple S)
        (lift (SSet.const x) (lift (SSet.const y) (SSet.const t)) : Δ[0] ⟶ _)) _⦋0⦌),
      SSet.π₀.mk ((hoPullback.map (f := vertexTriple S)
          (g := (lift (SSet.const x) (lift (SSet.const y) (SSet.const z)) : Δ[0] ⟶ _))
          (f' := vertexPair S) (g' := (lift (SSet.const x) (SSet.const y) : Δ[0] ⟶ _))
          (S.δ 2) (𝟙 Δ[0]) (lift (fst _ _) (snd _ _ ≫ fst _ _))
          (vertexTriple_comp_first S) (by simp)).app
          (op ⦋0⦌) c₃) = SSet.π₀.mk p ∧
      SSet.π₀.mk ((hoPullback.map (f := vertexTriple S)
          (g := (lift (SSet.const x) (lift (SSet.const y) (SSet.const z)) : Δ[0] ⟶ _))
          (f' := vertexPair S) (g' := (lift (SSet.const y) (SSet.const z) : Δ[0] ⟶ _))
          (S.δ 0) (𝟙 Δ[0]) (snd _ _)
          (vertexTriple_comp_second S) (by simp)).app
          (op ⦋0⦌) c₃) =
        SSet.π₀.mk ((hoPullback.map (f := vertexTriple S)
          (g := (lift (SSet.const y) (lift (SSet.const z) (SSet.const t)) : Δ[0] ⟶ _))
          (f' := vertexPair S) (g' := (lift (SSet.const y) (SSet.const z) : Δ[0] ⟶ _))
          (S.δ 2) (𝟙 Δ[0]) (lift (fst _ _) (snd _ _ ≫ fst _ _))
          (vertexTriple_comp_first S) (by simp)).app
          (op ⦋0⦌) s) ∧
      SSet.π₀.mk ((hoPullback.map (f := vertexTriple S)
          (g := (lift (SSet.const x) (lift (SSet.const z) (SSet.const t)) : Δ[0] ⟶ _))
          (f' := vertexPair S) (g' := (lift (SSet.const x) (SSet.const z) : Δ[0] ⟶ _))
          (S.δ 2) (𝟙 Δ[0]) (lift (fst _ _) (snd _ _ ≫ fst _ _))
          (vertexTriple_comp_first S) (by simp)).app
          (op ⦋0⦌) c₁) =
        SSet.π₀.mk ((hoPullback.map (f := vertexTriple S)
          (g := (lift (SSet.const x) (lift (SSet.const y) (SSet.const z)) : Δ[0] ⟶ _))
          (f' := vertexPair S) (g' := (lift (SSet.const x) (SSet.const z) : Δ[0] ⟶ _))
          (S.δ 1) (𝟙 Δ[0]) (lift (fst _ _) (snd _ _ ≫ snd _ _))
          (vertexTriple_comp_composite S) (by simp)).app
          (op ⦋0⦌) c₃) ∧
      SSet.π₀.mk ((hoPullback.map (f := vertexTriple S)
          (g := (lift (SSet.const x) (lift (SSet.const z) (SSet.const t)) : Δ[0] ⟶ _))
          (f' := vertexPair S) (g' := (lift (SSet.const z) (SSet.const t) : Δ[0] ⟶ _))
          (S.δ 0) (𝟙 Δ[0]) (snd _ _)
          (vertexTriple_comp_second S) (by simp)).app
          (op ⦋0⦌) c₁) =
        SSet.π₀.mk ((hoPullback.map (f := vertexTriple S)
          (g := (lift (SSet.const y) (lift (SSet.const z) (SSet.const t)) : Δ[0] ⟶ _))
          (f' := vertexPair S) (g' := (lift (SSet.const z) (SSet.const t) : Δ[0] ⟶ _))
          (S.δ 0) (𝟙 Δ[0]) (snd _ _)
          (vertexTriple_comp_second S) (by simp)).app
          (op ⦋0⦌) s) ∧
      SSet.π₀.mk ((hoPullback.map (f := vertexTriple S)
          (g := (lift (SSet.const x) (lift (SSet.const y) (SSet.const t)) : Δ[0] ⟶ _))
          (f' := vertexPair S) (g' := (lift (SSet.const x) (SSet.const y) : Δ[0] ⟶ _))
          (S.δ 2) (𝟙 Δ[0]) (lift (fst _ _) (snd _ _ ≫ fst _ _))
          (vertexTriple_comp_first S) (by simp)).app
          (op ⦋0⦌) c₂) = SSet.π₀.mk p ∧
      SSet.π₀.mk ((hoPullback.map (f := vertexTriple S)
          (g := (lift (SSet.const x) (lift (SSet.const y) (SSet.const t)) : Δ[0] ⟶ _))
          (f' := vertexPair S) (g' := (lift (SSet.const y) (SSet.const t) : Δ[0] ⟶ _))
          (S.δ 0) (𝟙 Δ[0]) (snd _ _)
          (vertexTriple_comp_second S) (by simp)).app
          (op ⦋0⦌) c₂) =
        SSet.π₀.mk ((hoPullback.map (f := vertexTriple S)
          (g := (lift (SSet.const y) (lift (SSet.const z) (SSet.const t)) : Δ[0] ⟶ _))
          (f' := vertexPair S) (g' := (lift (SSet.const y) (SSet.const t) : Δ[0] ⟶ _))
          (S.δ 1) (𝟙 Δ[0]) (lift (fst _ _) (snd _ _ ≫ snd _ _))
          (vertexTriple_comp_composite S) (by simp)).app
          (op ⦋0⦌) s) ∧
      SSet.π₀.mk ((hoPullback.map (f := vertexTriple S)
          (g := (lift (SSet.const x) (lift (SSet.const y) (SSet.const t)) : Δ[0] ⟶ _))
          (f' := vertexPair S) (g' := (lift (SSet.const x) (SSet.const t) : Δ[0] ⟶ _))
          (S.δ 1) (𝟙 Δ[0]) (lift (fst _ _) (snd _ _ ≫ snd _ _))
          (vertexTriple_comp_composite S) (by simp)).app
          (op ⦋0⦌) c₂) =
        SSet.π₀.mk ((hoPullback.map (f := vertexTriple S)
          (g := (lift (SSet.const x) (lift (SSet.const z) (SSet.const t)) : Δ[0] ⟶ _))
          (f' := vertexPair S) (g' := (lift (SSet.const x) (SSet.const t) : Δ[0] ⟶ _))
          (S.δ 1) (𝟙 Δ[0]) (lift (fst _ _) (snd _ _ ≫ snd _ _))
          (vertexTriple_comp_composite S) (by simp)).app
          (op ⦋0⦌) c₁) := by
  obtain ⟨τ, hτ⟩ := (tetraSpace.isWeakEquivalence_lift_edge_face₀ S x y z t h).bijective_mapπ₀.2
    (SSet.π₀.mk (X := (hoPullback (vertexPair S) (lift (SSet.const x) (SSet.const y) : Δ[0] ⟶ _)) ⊗
      (hoPullback (vertexTriple S)
        (lift (SSet.const y) (lift (SSet.const z) (SSet.const t)) : Δ[0] ⟶ _))) (p, s))
  obtain ⟨T, rfl⟩ := SSet.π₀.mk_surjective τ
  have e₁ := congrArg (SSet.mapπ₀ (fst
    (hoPullback (vertexPair S) (lift (SSet.const x) (SSet.const y) : Δ[0] ⟶ _))
    (hoPullback (vertexTriple S)
      (lift (SSet.const y) (lift (SSet.const z) (SSet.const t)) : Δ[0] ⟶ _)))) hτ
  rw [← SSet.mapπ₀_comp_apply, lift_fst, SSet.mapπ₀_mk] at e₁
  have e₂ := congrArg (SSet.mapπ₀ (snd
    (hoPullback (vertexPair S) (lift (SSet.const x) (SSet.const y) : Δ[0] ⟶ _))
    (hoPullback (vertexTriple S)
      (lift (SSet.const y) (lift (SSet.const z) (SSet.const t)) : Δ[0] ⟶ _)))) hτ
  rw [← SSet.mapπ₀_comp_apply, lift_snd, SSet.mapπ₀_mk] at e₂
  have app : ∀ {K L M M' : SSet.{u}} {F : K ⟶ L} {G : L ⟶ M} {F' : K ⟶ M'}
      {G' : M' ⟶ M} (_ : F ≫ G = F' ≫ G') (k : K _⦋0⦌),
      G.app (op ⦋0⦌) (F.app (op ⦋0⦌) k) = G'.app (op ⦋0⦌) (F'.app (op ⦋0⦌) k) :=
    fun e k => congrArg (fun φ => φ.app (op ⦋0⦌) k) e
  have mk : ∀ {K L : SSet.{u}} (F : K ⟶ L) {k k' : K _⦋0⦌}
      (_ : SSet.π₀.mk k = SSet.π₀.mk k'),
      SSet.π₀.mk (F.app (op ⦋0⦌) k) = SSet.π₀.mk (F.app (op ⦋0⦌) k') := by
    intro K L F k k' e
    have := congrArg (SSet.mapπ₀ F) e
    rwa [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at this
  exact ⟨(tetraSpace.face₃ S x y z t).app (op ⦋0⦌) T,
    (tetraSpace.face₁ S x y z t).app (op ⦋0⦌) T, (tetraSpace.face₂ S x y z t).app (op ⦋0⦌) T, e₁,
    (congrArg SSet.π₀.mk (app (tetraSpace.face₃_second S x y z t) T)).trans (mk _ e₂),
    (congrArg SSet.π₀.mk (app (tetraSpace.face₃_composite S x y z t) T)).symm,
    (congrArg SSet.π₀.mk (app (tetraSpace.face₀_second S x y z t) T)).symm.trans (mk _ e₂),
    (congrArg SSet.π₀.mk (app (tetraSpace.face₃_first S x y z t) T)).symm.trans e₁,
    (congrArg SSet.π₀.mk (app (tetraSpace.face₀_composite S x y z t) T)).symm.trans (mk _ e₂),
    (congrArg SSet.π₀.mk (app (tetraSpace.face₁_composite S x y z t) T)).symm⟩

end tetra

end HigherCat
