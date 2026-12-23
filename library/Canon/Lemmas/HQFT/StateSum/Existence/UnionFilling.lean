/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.StateSum.Cylinder.Orientation
import Canon.Lemmas.HQFT.StateSum.Existence.Gluing
import Canon.Lemmas.HQFT.StateSum.Existence.UnionValue

/-!
# The filling of a disjoint union of X-cobordisms

Fillings of the pieces give a filling of a disjoint union of X-cobordisms between the unions of
the marks: the disjoint union of the triangulations, with their signs and paths.

## Main definitions

* `HQFT.StateSum.Filling.union`: the filling of a disjoint union.

## Main results

* `HQFT.StateSum.Filling.value_union_eq_kronecker`: its value is the Kronecker product of the
  values of the pieces.
-/

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex
open scoped Manifold ContDiff Kronecker

universe u w w' v₁ u₁ v'

noncomputable section

namespace HQFT.StateSum

variable {X : Type v'} [TopologicalSpace X] {x : X} {W₁ W₂ W : XCobordism.{u} X x 2}

/-- The disjoint union of the pieces is homeomorphic to their union. -/
def unionCobordismHomeomorph (D : W₁.DisjointUnion W₂ W) : W₁.W ⊕ W₂.W ≃ₜ W.W :=
  Homeomorph.ofIsComplRange D.isLocalDiffeomorph_i.isLocalHomeomorph.continuous
    D.isLocalDiffeomorph_j.isLocalHomeomorph.continuous D.injective_i D.injective_j
    D.isCompl_range

variable {a a' b b' : ℕ}

/-- Two maps of vertices, side by side. -/
def blockMap (f : Fin a → Fin a') (g : Fin b → Fin b') : Fin (a + b) → Fin (a' + b') :=
  Fin.addCases (fun v => Fin.castAdd b' (f v)) fun v => Fin.natAdd a' (g v)

variable (f : Fin a → Fin a') (g : Fin b → Fin b')

/-- On the first block the map of vertices is the first map. -/
@[simp]
theorem blockMap_castAdd (v : Fin a) : blockMap f g (Fin.castAdd b v) = Fin.castAdd b' (f v) :=
  Fin.addCases_left v

/-- On the second block the map of vertices is the second map. -/
@[simp]
theorem blockMap_natAdd (v : Fin b) : blockMap f g (Fin.natAdd a v) = Fin.natAdd a' (g v) :=
  Fin.addCases_right v

/-- The image of a set of the first block. -/
theorem image_blockMap_castAdd (s : Finset (Fin a)) :
    (s.image (Fin.castAdd b)).image (blockMap f g) = (s.image f).image (Fin.castAdd b') := by
  rw [Finset.image_image, Finset.image_image]
  exact Finset.image_congr fun v _ => blockMap_castAdd f g v

/-- The image of a set of the second block. -/
theorem image_blockMap_natAdd (s : Finset (Fin b)) :
    (s.image (Fin.natAdd a)).image (blockMap f g) = (s.image g).image (Fin.natAdd a') := by
  rw [Finset.image_image, Finset.image_image]
  exact Finset.image_congr fun v _ => blockMap_natAdd f g v

variable {f g} in
/-- Injective maps side by side are injective. -/
theorem blockMap_injective (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (blockMap f g) := by
  intro u v h
  induction u using Fin.addCases with
  | left u =>
    induction v using Fin.addCases with
    | left v =>
      rw [blockMap_castAdd, blockMap_castAdd] at h
      rw [hf (Fin.castAdd_injective _ _ h)]
    | right v =>
      rw [blockMap_castAdd, blockMap_natAdd] at h
      exact absurd h (TriangulationB.castAdd_ne_natAdd _ _)
  | right u =>
    induction v using Fin.addCases with
    | left v =>
      rw [blockMap_castAdd, blockMap_natAdd] at h
      exact absurd h.symm (TriangulationB.castAdd_ne_natAdd _ _)
    | right v =>
      rw [blockMap_natAdd, blockMap_natAdd] at h
      rw [hg (Fin.natAdd_injective _ _ h)]

/-- A point which has on the image of the vertices of a complex the coordinates of a point of
that complex has no other coordinates. -/
theorem eq_zero_of_comp_eq {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {T : TriangulationB A} {T' : TriangulationB B} {ι : Fin T.numVertices → Fin T'.numVertices}
    (hι : Function.Injective ι) (y : T.complex.stdRealization) (y' : T'.complex.stdRealization)
    (h : ∀ v, (y' : Fin T'.numVertices → ℝ) (ι v) = (y : Fin T.numVertices → ℝ) v)
    {w : Fin T'.numVertices} (hw : ∀ v, ι v ≠ w) : (y' : Fin T'.numVertices → ℝ) w = 0 := by
  classical
  obtain ⟨s, -, hys⟩ := Set.mem_iUnion₂.1 y'.2
  obtain ⟨t, -, hyt⟩ := Set.mem_iUnion₂.1 y.2
  have hsum := Finset.sum_add_sum_compl (Finset.univ.image ι) (y' : Fin T'.numVertices → ℝ)
  rw [Finset.sum_image fun a _ b _ h => hι h, Finset.sum_congr rfl fun v _ => h v, hyt.1.2,
    hys.1.2, add_eq_left] at hsum
  exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hys.1.1 j).1 hsum w
    (by simpa using hw)

namespace Filling

variable {m₀ : Mark x W₁.xBase₀} {m₁ : Mark x W₁.xBase₁} {m₀' : Mark x W₂.xBase₀}
  {m₁' : Mark x W₂.xBase₁} (D : W₁.DisjointUnion W₂ W) (F : Filling W₁ m₀ m₁)
  (F' : Filling W₂ m₀' m₁')

/-- The triangulation of a disjoint union given by fillings of the pieces. -/
def unionT : TriangulationB W.W :=
  (F.T.sum F'.T).mapHomeomorph (unionCobordismHomeomorph D)

/-- A point with the coordinates of a point of the first piece is its image. -/
theorem unionT_apply_inl (y : F.T.complex.stdRealization)
    (y' : (F.unionT D F').complex.stdRealization)
    (h : ∀ v, y'.1 (Fin.castAdd F'.T.numVertices v) = y.1 v) :
    (F.unionT D F').toHomeomorph y' = D.i (F.T.toHomeomorph y) :=
  congrArg (unionCobordismHomeomorph D) (F.T.sum_toHomeomorph_of_castAdd F'.T y y' h)

/-- A point with the coordinates of a point of the second piece is its image. -/
theorem unionT_apply_inr (y : F'.T.complex.stdRealization)
    (y' : (F.unionT D F').complex.stdRealization)
    (h : ∀ v, y'.1 (Fin.natAdd F.T.numVertices v) = y.1 v) :
    (F.unionT D F').toHomeomorph y' = D.j (F'.T.toHomeomorph y) :=
  congrArg (unionCobordismHomeomorph D) (F.T.sum_toHomeomorph_of_natAdd F'.T y y' h)

/-- The vertices of the first piece. -/
theorem unionT_vertex_castAdd (v : Fin F.T.numVertices) :
    (F.unionT D F').vertex (Fin.castAdd F'.T.numVertices v) = D.i (F.T.vertex v) :=
  vertex_eq_apply (f := ⟨D.i, D.isLocalDiffeomorph_i.isLocalHomeomorph.continuous⟩)
    (F.unionT_apply_inl D F') (Fin.castAdd_injective _ _) v

/-- The vertices of the second piece. -/
theorem unionT_vertex_natAdd (v : Fin F'.T.numVertices) :
    (F.unionT D F').vertex (Fin.natAdd F.T.numVertices v) = D.j (F'.T.vertex v) :=
  vertex_eq_apply (f := ⟨D.j, D.isLocalDiffeomorph_j.isLocalHomeomorph.continuous⟩)
    (F.unionT_apply_inr D F') (Fin.natAdd_injective _ _) v

/-- The signs of the tetrahedra of the pieces. -/
def unionSign (s : (F.unionT D F').Simplex 3) : ℤˣ :=
  Sum.elim F.sign F'.sign ((TriangulationB.Simplex.sumEquiv (T₁ := F.T) (T₂ := F'.T)).symm s)

/-- The paths at the vertices of the pieces. -/
def unionPath (v : Fin (F.unionT D F').numVertices) :
    Path (W.charMap ((F.unionT D F').vertex v)) x :=
  Fin.addCases (motive := fun v => Path (W.charMap ((F.unionT D F').vertex v)) x)
    (fun a => (F.path a).cast
      ((congrArg W.charMap (F.unionT_vertex_castAdd D F' a)).trans (D.charMap_i _)) rfl)
    (fun b => (F'.path b).cast
      ((congrArg W.charMap (F.unionT_vertex_natAdd D F' b)).trans (D.charMap_j _)) rfl) v

/-- The triangulation of a union of fillings is of class `C¹`. -/
theorem isOfClass_unionT : (F.unionT D F').IsOfClass (𝓡∂ 3) 1 := by
  refine ⟨le_rfl, fun s hs => ?_⟩
  rcases (F.T.mem_sum_faces F'.T).1 hs with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
  · exact F.isOfClass.exists_extension_image D.isLocalDiffeomorph_i (by simp)
      (Fin.castAdd_injective _ _) (F.unionT_apply_inl D F') ht
  · exact F'.isOfClass.exists_extension_image D.isLocalDiffeomorph_j (by simp)
      (Fin.natAdd_injective _ _) (F.unionT_apply_inr D F') ht

/-- The signs of the pieces give a fundamental cycle of the union. -/
theorem isFundamentalCycle_union :
    Manifold.IsFundamentalCycle W.orientation.toOrientation
      ((F.unionT D F').signedChain (F.unionSign D F')) := by
  have hT : (F.unionT D F').IsOfClass (𝓡∂ 3) 1 := F.isOfClass_unionT D F'
  obtain ⟨ε, hε⟩ := hT.exists_signedChain_isFundamentalCycle W.orientation.toOrientation
    finrank_euclideanSpace_fin
  suffices h : F.unionSign D F' = ε from h ▸ hε
  funext s
  obtain ⟨s | s, rfl⟩ :=
    (TriangulationB.Simplex.sumEquiv (T₁ := F.T) (T₂ := F'.T) (d := 3)).surjective s
  · refine (congrArg (Sum.elim F.sign F'.sign) (Equiv.symm_apply_apply _ _)).trans ?_
    exact (F.isOfClass.sign_eq_of_injective hT F.isFundamentalCycle hε
      (D.isLocalDiffeomorph_i.contMDiff.of_le (by simp)) D.injective_i
      (fun m _ => (W₁.orientation.isPreserving_iff_preservesAt W.orientation).1 D.isPreserving_i m)
      fun y => congrArg (unionCobordismHomeomorph D)
        (TriangulationB.Simplex.sumInl_toSingular (T₂ := F'.T) s y)).symm
  · refine (congrArg (Sum.elim F.sign F'.sign) (Equiv.symm_apply_apply _ _)).trans ?_
    exact (F'.isOfClass.sign_eq_of_injective hT F'.isFundamentalCycle hε
      (D.isLocalDiffeomorph_j.contMDiff.of_le (by simp)) D.injective_j
      (fun m _ => (W₂.orientation.isPreserving_iff_preservesAt W.orientation).1 D.isPreserving_j m)
      fun y => congrArg (unionCobordismHomeomorph D)
        (TriangulationB.Simplex.sumInr_toSingular (T₁ := F.T) s y)).symm

section End

variable {A A' L : XManifold.{u} X x 2} (E : A.DisjointUnion A' L) {n : Mark x A}
  {n' : Mark x A'} (ι : Fin n.T.numVertices → Fin F.T.numVertices)
  (ι' : Fin n'.T.numVertices → Fin F'.T.numVertices)

/-- Maps of the vertices of marks keep the order on the edges of their union. -/
theorem union_lt (hlt : ∀ u v, u < v → {u, v} ∈ n.T.faces → ι u < ι v)
    (hlt' : ∀ u v, u < v → {u, v} ∈ n'.T.faces → ι' u < ι' v)
    {u v : Fin (n.union E n').T.numVertices} (huv : u < v)
    (h : {u, v} ∈ (n.union E n').T.faces) : blockMap ι ι' u < blockMap ι ι' v := by
  have hu : u ∈ ({u, v} : Finset _) := by simp
  have hv : v ∈ ({u, v} : Finset _) := by simp
  rcases (n.mem_union_faces E n').1 h with ⟨t, ht, hts⟩ | ⟨t, ht, hts⟩
  · rw [← hts] at hu hv
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hv
    have hab : {a, b} ∈ n.T.faces :=
      n.T.down_closed t ht _ (by simp [Finset.insert_subset_iff, ha, hb])
        (Finset.insert_nonempty _ _)
    erw [blockMap_castAdd, blockMap_castAdd]
    exact Fin.strictMono_castAdd _ (hlt a b ((n.strictMono_unionInl E n').lt_iff_lt.1 huv) hab)
  · rw [← hts] at hu hv
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hv
    have hab : {a, b} ∈ n'.T.faces :=
      n'.T.down_closed t ht _ (by simp [Finset.insert_subset_iff, ha, hb])
        (Finset.insert_nonempty _ _)
    erw [blockMap_natAdd, blockMap_natAdd]
    exact Fin.strictMono_natAdd _ (hlt' a b ((n.strictMono_unionInr E n').lt_iff_lt.1 huv) hab)

/-- Maps of the vertices of marks carry faces of their union to faces. -/
theorem union_mem (hmem : ∀ s ∈ n.T.faces, s.image ι ∈ F.T.faces)
    (hmem' : ∀ s ∈ n'.T.faces, s.image ι' ∈ F'.T.faces)
    {s : Finset (Fin (n.union E n').T.numVertices)} (hs : s ∈ (n.union E n').T.faces) :
    s.image (blockMap ι ι') ∈ (F.unionT D F').faces := by
  rcases (n.mem_union_faces E n').1 hs with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
  · exact (F.T.mem_sum_faces F'.T).2
      (Or.inl ⟨_, hmem t ht, (image_blockMap_castAdd ι ι' t).symm⟩)
  · exact (F.T.mem_sum_faces F'.T).2
      (Or.inr ⟨_, hmem' t ht, (image_blockMap_natAdd ι ι' t).symm⟩)

/-- The union of the marks sits in the union of the fillings as the marks in the fillings. -/
theorem union_apply {incl : A.M → W₁.W} {incl' : A'.M → W₂.W} {inclL : L.M → W.W}
    (hi : ∀ p, D.i (incl p) = inclL (E.i p)) (hj : ∀ p, D.j (incl' p) = inclL (E.j p))
    (hinj : Function.Injective ι) (hinj' : Function.Injective ι')
    (hmem : ∀ s ∈ n.T.faces, s.image ι ∈ F.T.faces)
    (hmem' : ∀ s ∈ n'.T.faces, s.image ι' ∈ F'.T.faces)
    (happly : ∀ (y : n.T.complex.stdRealization) (y' : F.T.complex.stdRealization),
      (∀ v, (y' : Fin F.T.numVertices → ℝ) (ι v) = (y : Fin n.T.numVertices → ℝ) v) →
        F.T.toHomeomorph y' = incl (n.T.toHomeomorph y))
    (happly' : ∀ (y : n'.T.complex.stdRealization) (y' : F'.T.complex.stdRealization),
      (∀ v, (y' : Fin F'.T.numVertices → ℝ) (ι' v) = (y : Fin n'.T.numVertices → ℝ) v) →
        F'.T.toHomeomorph y' = incl' (n'.T.toHomeomorph y))
    (y : (n.union E n').T.complex.stdRealization)
    (y' : (F.unionT D F').complex.stdRealization)
    (h : ∀ v, y'.1 (blockMap ι ι' v) = y.1 v) :
    (F.unionT D F').toHomeomorph y' = inclL ((n.union E n').T.toHomeomorph y) := by
  have h0 : ∀ w, (∀ v, blockMap ι ι' v ≠ w) → y'.1 w = 0 := fun w hw =>
    eq_zero_of_comp_eq (T := (n.union E n').T) (T' := F.unionT D F')
      (blockMap_injective hinj hinj') y y' h hw
  obtain ⟨z | z, hz⟩ := (n.T.bijective_sumRealizationMap n'.T).2 y
  · obtain ⟨z', hz'⟩ := exists_extend_mem_stdRealization (T := n.T) (T' := F.T) hinj hmem z
    have hy : y.1 = Fin.append z.1 0 := (congrArg Subtype.val hz).symm
    rw [F.unionT_apply_inl D F' z' y' fun w => ?_, happly z z' fun v => ?_]
    · refine (hi _).trans (congrArg inclL
        (unionTriangulation_apply_inl E n n' z y fun v => ?_).symm)
      rw [hy]
      exact Fin.append_left z.1 0 v
    · rw [hz']
      exact hinj.extend_apply _ _ v
    · by_cases hw : ∃ v, ι v = w
      · obtain ⟨v, rfl⟩ := hw
        rw [hz', hinj.extend_apply, ← blockMap_castAdd ι ι' v]
        refine (h _).trans ?_
        rw [hy]
        exact Fin.append_left z.1 0 v
      · rw [hz', Function.extend_apply' _ _ _ hw]
        refine h0 _ fun v hv => ?_
        induction v using Fin.addCases with
        | left v =>
          exact hw ⟨v, Fin.castAdd_injective _ _ ((blockMap_castAdd ι ι' v).symm.trans hv)⟩
        | right v =>
          exact TriangulationB.castAdd_ne_natAdd _ _
            ((blockMap_natAdd ι ι' v).symm.trans hv).symm
  · obtain ⟨z', hz'⟩ := exists_extend_mem_stdRealization (T := n'.T) (T' := F'.T) hinj' hmem' z
    have hy : y.1 = Fin.append 0 z.1 := (congrArg Subtype.val hz).symm
    rw [F.unionT_apply_inr D F' z' y' fun w => ?_, happly' z z' fun v => ?_]
    · refine (hj _).trans (congrArg inclL
        (unionTriangulation_apply_inr E n n' z y fun v => ?_).symm)
      rw [hy]
      exact Fin.append_right 0 z.1 v
    · rw [hz']
      exact hinj'.extend_apply _ _ v
    · by_cases hw : ∃ v, ι' v = w
      · obtain ⟨v, rfl⟩ := hw
        rw [hz', hinj'.extend_apply, ← blockMap_natAdd ι ι' v]
        refine (h _).trans ?_
        rw [hy]
        exact Fin.append_right 0 z.1 v
      · rw [hz', Function.extend_apply' _ _ _ hw]
        refine h0 _ fun v hv => ?_
        induction v using Fin.addCases with
        | left v =>
          exact TriangulationB.castAdd_ne_natAdd _ _ ((blockMap_castAdd ι ι' v).symm.trans hv)
        | right v =>
          exact hw ⟨v, Fin.natAdd_injective _ _ ((blockMap_natAdd ι ι' v).symm.trans hv)⟩

/-- The paths of the union of the fillings extend those of the union of the marks. -/
theorem union_path
    (hp : ∀ v, ∃ h : A.charMap (n.T.vertex v) = W₁.charMap (F.T.vertex (ι v)),
      ((F.path (ι v)).cast h rfl).Homotopic (n.path v))
    (hp' : ∀ v, ∃ h : A'.charMap (n'.T.vertex v) = W₂.charMap (F'.T.vertex (ι' v)),
      ((F'.path (ι' v)).cast h rfl).Homotopic (n'.path v))
    (v : Fin (n.union E n').T.numVertices) :
    ∃ h : L.charMap ((n.union E n').T.vertex v) =
        W.charMap ((F.unionT D F').vertex (blockMap ι ι' v)),
      ((F.unionPath D F' (blockMap ι ι' v)).cast h rfl).Homotopic ((n.union E n').path v) := by
  induction v using Fin.addCases with
  | left a =>
    rw [blockMap_castAdd]
    obtain ⟨h, hh⟩ := hp a
    refine ⟨((congrArg L.charMap (unionTriangulation_vertex_castAdd E n n' a)).trans
      (E.charMap_i _)).trans (h.trans ((congrArg W.charMap
        (F.unionT_vertex_castAdd D F' (ι a))).trans (D.charMap_i _)).symm), ?_⟩
    simp only [Mark.union, unionPath, Fin.addCases_left]
    exact hh.pathCast ((congrArg L.charMap (unionTriangulation_vertex_castAdd E n n' a)).trans
      (E.charMap_i _)) rfl
  | right a =>
    rw [blockMap_natAdd]
    obtain ⟨h, hh⟩ := hp' a
    refine ⟨((congrArg L.charMap (unionTriangulation_vertex_natAdd E n n' a)).trans
      (E.charMap_j _)).trans (h.trans ((congrArg W.charMap
        (F.unionT_vertex_natAdd D F' (ι' a))).trans (D.charMap_j _)).symm), ?_⟩
    simp only [Mark.union, unionPath, Fin.addCases_right]
    exact hh.pathCast ((congrArg L.charMap (unionTriangulation_vertex_natAdd E n n' a)).trans
      (E.charMap_j _)) rfl

end End

/-- The filling of a disjoint union given by fillings of the pieces. -/
def union : Filling W (m₀.union D.base₀ m₀') (m₁.union D.base₁ m₁') where
  T := F.unionT D F'
  isOfClass := F.isOfClass_unionT D F'
  sign := F.unionSign D F'
  isFundamentalCycle := F.isFundamentalCycle_union D F'
  ι₀ := blockMap F.ι₀ F'.ι₀
  ι₁ := blockMap F.ι₁ F'.ι₁
  injective₀ := blockMap_injective F.injective₀ F'.injective₀
  injective₁ := blockMap_injective F.injective₁ F'.injective₁
  lt₀ _ _ := F.union_lt F' D.base₀ F.ι₀ F'.ι₀ F.lt₀ F'.lt₀
  lt₁ _ _ := F.union_lt F' D.base₁ F.ι₁ F'.ι₁ F.lt₁ F'.lt₁
  mem₀ _ := F.union_mem D F' D.base₀ F.ι₀ F'.ι₀ F.mem₀ F'.mem₀
  mem₁ _ := F.union_mem D F' D.base₁ F.ι₁ F'.ι₁ F.mem₁ F'.mem₁
  apply₀ := F.union_apply D F' D.base₀ F.ι₀ F'.ι₀ D.incl₀_i D.incl₀_j F.injective₀
    F'.injective₀ F.mem₀ F'.mem₀ F.apply₀ F'.apply₀
  apply₁ := F.union_apply D F' D.base₁ F.ι₁ F'.ι₁ D.incl₁_i D.incl₁_j F.injective₁
    F'.injective₁ F.mem₁ F'.mem₁ F.apply₁ F'.apply₁
  path := F.unionPath D F'
  path₀ := F.union_path D F' D.base₀ F.ι₀ F'.ι₀ F.path₀ F'.path₀
  path₁ := F.union_path D F' D.base₁ F.ι₁ F'.ι₁ F.path₁ F'.path₁

variable {G : Type w'} [Group G] (φ : FundamentalGroup.Concat X x ≃* G)

/-- On the first piece the degrees of a union are those of the piece. -/
theorem deg_union_castAdd {u v : Fin F.T.numVertices} (h : {u, v} ∈ F.T.complex.faces) :
    (F.union D F').deg φ (Fin.castAdd F'.T.numVertices u) (Fin.castAdd F'.T.numVertices v) =
      F.deg φ u v :=
  edgeDegree_map φ (T' := F.unionT D F')
    (f := ⟨D.i, D.isLocalDiffeomorph_i.isLocalHomeomorph.continuous⟩)
    (Fin.castAdd_injective _ _)
    (fun t ht => (F.T.mem_sum_faces F'.T).2 (Or.inl ⟨t, ht, rfl⟩))
    (F.unionT_apply_inl D F') W.charMap W₁.charMap (fun a => (D.charMap_i a).symm)
    F.path (F.unionPath D F')
    (fun a => ⟨((congrArg W.charMap (F.unionT_vertex_castAdd D F' a)).trans
      (D.charMap_i _)).symm, by
      simp only [unionPath, Fin.addCases_left]
      exact Path.Homotopic.refl _⟩) h

/-- On the second piece the degrees of a union are those of the piece. -/
theorem deg_union_natAdd {u v : Fin F'.T.numVertices} (h : {u, v} ∈ F'.T.complex.faces) :
    (F.union D F').deg φ (Fin.natAdd F.T.numVertices u) (Fin.natAdd F.T.numVertices v) =
      F'.deg φ u v :=
  edgeDegree_map φ (T' := F.unionT D F')
    (f := ⟨D.j, D.isLocalDiffeomorph_j.isLocalHomeomorph.continuous⟩)
    (Fin.natAdd_injective _ _)
    (fun t ht => (F.T.mem_sum_faces F'.T).2 (Or.inr ⟨t, ht, rfl⟩))
    (F.unionT_apply_inr D F') W.charMap W₂.charMap (fun a => (D.charMap_j a).symm)
    F'.path (F.unionPath D F')
    (fun a => ⟨((congrArg W.charMap (F.unionT_vertex_natAdd D F' a)).trans
      (D.charMap_j _)).symm, by
      simp only [unionPath, Fin.addCases_right]
      exact Path.Homotopic.refl _⟩) h

/-- The signs of a union on the first piece. -/
theorem union_sign_sumInl (s : F.T.Simplex 3) :
    (F.union D F').sign (s.sumInl (T₂ := F'.T)) = F.sign s :=
  congrArg (Sum.elim F.sign F'.sign)
    (TriangulationB.Simplex.sumEquiv.symm_apply_apply (Sum.inl s))

/-- The signs of a union on the second piece. -/
theorem union_sign_sumInr (s : F'.T.Simplex 3) :
    (F.union D F').sign (s.sumInr (T₁ := F.T)) = F'.sign s :=
  congrArg (Sum.elim F.sign F'.sign)
    (TriangulationB.Simplex.sumEquiv.symm_apply_apply (Sum.inr s))

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  (R : Reps k γ)

/-- **The value of a union of fillings is the Kronecker product** of the values of the pieces. -/
theorem value_union_eq_kronecker :
    ((F.union D F').value φ R).submatrix (m₁.unionColEquiv D.base₁ m₁' φ R).symm
        (m₀.unionColEquiv D.base₀ m₀' φ R).symm = F.value φ R ⊗ₖ F'.value φ R := by
  have hdisj : ∀ a b, Fin.castAdd F'.T.numVertices a ≠ Fin.natAdd F.T.numVertices b :=
    TriangulationB.castAdd_ne_natAdd
  refine value_union (F := F.union D F') φ R D.base₀ D.base₁
    (isPart_inl (F₁ := F) (F₂ := F') φ D.base₀ D.base₁ (F := F.union D F')
      (f₂ := Fin.natAdd F.T.numVertices)
      ⟨Fin.castAdd_injective _ _, fun _ _ h _ => Fin.strictMono_castAdd _ h,
        fun t ht => (F.T.mem_sum_faces F'.T).2 (Or.inl ⟨t, ht, rfl⟩)⟩
      hdisj (fun v => blockMap_castAdd _ _ v) (fun v => blockMap_castAdd _ _ v)
      (fun v => blockMap_natAdd _ _ v) (fun v => blockMap_natAdd _ _ v)
      (fun _ _ h => F.deg_union_castAdd D F' φ h) fun s s' h => ?_)
    (isPart_inr (F₁ := F) (F₂ := F') φ D.base₀ D.base₁ (F := F.union D F')
      (f₁ := Fin.castAdd F'.T.numVertices)
      ⟨Fin.natAdd_injective _ _, fun _ _ h _ => Fin.strictMono_natAdd _ h,
        fun t ht => (F.T.mem_sum_faces F'.T).2 (Or.inr ⟨t, ht, rfl⟩)⟩
      hdisj (fun v => blockMap_castAdd _ _ v) (fun v => blockMap_castAdd _ _ v)
      (fun v => blockMap_natAdd _ _ v) (fun v => blockMap_natAdd _ _ v)
      (fun _ _ h => F.deg_union_natAdd D F' φ h) fun s s' h => ?_)
    hdisj (fun s hs => (F.T.mem_sum_faces F'.T).1 hs)
    (F.isOfClass.exists_ordTetrahedron finrank_euclideanSpace_fin)
    (F'.isOfClass.exists_ordTetrahedron finrank_euclideanSpace_fin)
  · obtain rfl : s' = s.sumInl (T₂ := F'.T) :=
      Subtype.ext (h.trans (Finset.map_eq_image (Fin.castAddEmb F'.T.numVertices) s.1).symm)
    exact F.union_sign_sumInl D F' s
  · obtain rfl : s' = s.sumInr (T₁ := F.T) :=
      Subtype.ext (h.trans (Finset.map_eq_image (Fin.natAddEmb F.T.numVertices) s.1).symm)
    exact F.union_sign_sumInr D F' s

end Filling

end HQFT.StateSum

end
