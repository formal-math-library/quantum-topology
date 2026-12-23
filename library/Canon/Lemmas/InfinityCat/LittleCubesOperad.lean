import Canon.InfinityCat.LittleCubesOperad
import Canon.InfinityCat.FinPointed
import Canon.Lemmas.FactorizationHomology.Invariant

/-!
# Lemmas on the infinity-operad of little cubes

Rectilinear embeddings by their coefficients, and vertices, edges and 2-simplices of the
infinity-operad `E_k` of little `k`-cubes.

## Main definitions and results

* `InfinityCat.RectEmb.forall_mem_openCube_iff`: the coefficients `(a, b)` with positive `a_i`
  send the cube into itself exactly when `-1 ≤ b_i - a_i` and `b_i + a_i ≤ 1`.
* `InfinityCat.RectEmb.image_eq`: the image of a rectilinear embedding is an open box.
* `InfinityCat.CubeFam.indexFunctor`, `InfinityCat.LittleCubesOperad.proj`: the functor to
  pointed finite sets and the structure map of `E_k` to their nerve.
* `InfinityCat.LittleCubesOperad.bijective_vertex`, `LittleCubesOperad.exists_eq_edge`: the
  vertices of `E_k` are the objects `⟨n⟩` and its edges are the morphisms.
* `InfinityCat.LittleCubesOperad.exists_two_simplex_iff_joined`: two morphisms are the faces
  of a 2-simplex whose third face is an identity exactly when a path joins them in the space
  of morphisms.
-/

open CategoryTheory Simplicial Opposite

noncomputable section

namespace InfinityCat

/-- A point lies in the open cube exactly when each of its coordinates lies strictly between `-1`
and `1`. -/
theorem mem_openCube_iff {k : ℕ} {x : Fin k → ℝ} : x ∈ openCube k ↔ ∀ i, -1 < x i ∧ x i < 1 := by
  simp [openCube, Set.mem_pi]

/-- The origin lies in the open cube. -/
theorem zero_mem_openCube (k : ℕ) : (0 : Fin k → ℝ) ∈ openCube k :=
  mem_openCube_iff.2 fun _ => ⟨by norm_num, by norm_num⟩

namespace RectEmb

variable {k : ℕ}

/-- The coefficients `(a, b)` with positive `a_i` send the open cube into itself exactly when
`-1 ≤ b_i - a_i` and `b_i + a_i ≤ 1` for every `i`. -/
theorem forall_mem_openCube_iff {a b : Fin k → ℝ} (ha : ∀ i, 0 < a i) :
    (∀ x ∈ openCube k, (fun i => a i * x i + b i) ∈ openCube k) ↔
      ∀ i, -1 ≤ b i - a i ∧ b i + a i ≤ 1 := by
  constructor
  · intro h i
    have h0 := mem_openCube_iff.1 (h 0 (zero_mem_openCube k)) i
    simp only [Pi.zero_apply, mul_zero, zero_add] at h0
    constructor
    · by_contra hlt
      rw [not_le] at hlt
      have ht : Function.update (0 : Fin k → ℝ) i ((-1 - b i) / a i) ∈ openCube k := by
        refine mem_openCube_iff.2 fun j => ?_
        by_cases hj : j = i
        · subst hj
          rw [Function.update_self, lt_div_iff₀ (ha j), div_lt_iff₀ (ha j)]
          constructor <;> linarith
        · rw [Function.update_of_ne hj]
          exact ⟨by norm_num, by norm_num⟩
      have := (mem_openCube_iff.1 (h _ ht) i).1
      rw [Function.update_self, mul_div_cancel₀ _ (ha i).ne'] at this
      linarith
    · by_contra hlt
      rw [not_le] at hlt
      have ht : Function.update (0 : Fin k → ℝ) i ((1 - b i) / a i) ∈ openCube k := by
        refine mem_openCube_iff.2 fun j => ?_
        by_cases hj : j = i
        · subst hj
          rw [Function.update_self, lt_div_iff₀ (ha j), div_lt_iff₀ (ha j)]
          constructor <;> linarith
        · rw [Function.update_of_ne hj]
          exact ⟨by norm_num, by norm_num⟩
      have := (mem_openCube_iff.1 (h _ ht) i).2
      rw [Function.update_self, mul_div_cancel₀ _ (ha i).ne'] at this
      linarith
  · intro h x hx
    refine mem_openCube_iff.2 fun i => ?_
    have hxi := mem_openCube_iff.1 hx i
    have h1 := mul_lt_mul_of_pos_left hxi.1 (ha i)
    have h2 := mul_lt_mul_of_pos_left hxi.2 (ha i)
    constructor <;> linarith [h i]

/-- The little cube of a rectilinear embedding lies in the cube: `-1 ≤ b_i - a_i` and
`b_i + a_i ≤ 1`. -/
theorem shift_bounds (c : RectEmb k) (i : Fin k) :
    -1 ≤ c.shift i - c.scale i ∧ c.shift i + c.scale i ≤ 1 :=
  (forall_mem_openCube_iff c.2.1).1 c.2.2 i

/-- The rectilinear embedding with coefficients `(a, b)`, for positive `a_i` with
`-1 ≤ b_i - a_i` and `b_i + a_i ≤ 1`. -/
def ofCoeff (a b : Fin k → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ i, -1 ≤ b i - a i ∧ b i + a i ≤ 1) :
    RectEmb k :=
  ⟨(a, b), ha, (forall_mem_openCube_iff ha).2 hb⟩

/-- The image of the cube under a rectilinear embedding is the open box with the sides
`(b_i - a_i, b_i + a_i)`. -/
theorem image_eq (c : RectEmb k) :
    c.image = Set.univ.pi fun i => Set.Ioo (c.shift i - c.scale i) (c.shift i + c.scale i) := by
  ext y
  simp only [image, Set.mem_image, Set.mem_pi, Set.mem_univ, Set.mem_Ioo, forall_const]
  constructor
  · rintro ⟨x, hx, rfl⟩ i
    have hxi := mem_openCube_iff.1 hx i
    have h1 := mul_lt_mul_of_pos_left hxi.1 (c.scale_pos i)
    have h2 := mul_lt_mul_of_pos_left hxi.2 (c.scale_pos i)
    simp only [toFun]
    constructor <;> linarith
  · intro h
    refine ⟨fun i => (y i - c.shift i) / c.scale i, mem_openCube_iff.2 fun i => ?_,
      funext fun i => ?_⟩
    · rw [lt_div_iff₀ (c.scale_pos i), div_lt_iff₀ (c.scale_pos i)]
      constructor <;> linarith [h i]
    · simp only [toFun]
      rw [mul_div_cancel₀ _ (c.scale_pos i).ne']
      ring

/-- The image of a rectilinear embedding lies in the open cube. -/
theorem image_subset_openCube (c : RectEmb k) : c.image ⊆ openCube k := by
  rintro _ ⟨x, hx, rfl⟩
  exact c.toFun_mem hx

/-- The translation vector of a rectilinear embedding lies in its image. -/
theorem shift_mem_image (c : RectEmb k) : c.shift ∈ c.image :=
  ⟨0, zero_mem_openCube k, funext fun i => by simp [toFun]⟩

/-- The map of a rectilinear embedding is an open embedding. -/
theorem isOpenEmbedding_toFun (c : RectEmb k) : Topology.IsOpenEmbedding c.toFun := by
  let e : (Fin k → ℝ) ≃ₜ (Fin k → ℝ) :=
    { toFun := c.toFun
      invFun := fun y i => (y i - c.shift i) / c.scale i
      left_inv := fun x => funext fun i => by
        simp only [toFun]
        rw [add_sub_cancel_right, mul_div_cancel_left₀ _ (c.scale_pos i).ne']
      right_inv := fun y => funext fun i => by
        simp only [toFun]
        rw [mul_div_cancel₀ _ (c.scale_pos i).ne']
        ring
      continuous_toFun := continuous_pi fun i =>
        (continuous_const.mul (continuous_apply i)).add continuous_const
      continuous_invFun := continuous_pi fun i =>
        ((continuous_apply i).sub continuous_const).div_const _ }
  exact e.isOpenEmbedding

/-- The scaling coefficients of a rectilinear embedding depend continuously on it. -/
theorem continuous_scale : Continuous (scale : RectEmb k → Fin k → ℝ) :=
  continuous_fst.comp continuous_subtype_val

/-- The translation vector of a rectilinear embedding depends continuously on it. -/
theorem continuous_shift : Continuous (shift : RectEmb k → Fin k → ℝ) :=
  continuous_snd.comp continuous_subtype_val

/-- Two rectilinear embeddings with disjoint images differ in their translations. -/
theorem shift_ne_of_disjoint {c c' : RectEmb k} (h : Disjoint c.image c'.image) :
    c.shift ≠ c'.shift := fun he =>
  Set.disjoint_left.1 h c.shift_mem_image (he ▸ c'.shift_mem_image)

end RectEmb

namespace CubeFam

variable {k : ℕ}

/-- The identification `SimplicialCategory.homEquiv'` of the morphisms from `m` to `n` with the
vertices of their simplicial set sends a morphism `f` to the vertex at the point `f` of the space of
morphisms. -/
theorem homEquiv'_eq {m n : CubeFam k} (f : m ⟶ n) :
    SimplicialCategory.homEquiv' m n f = TopCat.toSSetObj₀Equiv.symm f := by
  have hs : (Functor.LaxMonoidal.ε TopCat.toSSet).app _ PUnit.unit =
      TopCat.toSSetObj₀Equiv.symm PUnit.unit :=
    TopCat.toSSetObj₀Equiv.injective (Subsingleton.elim (α := PUnit) _ _)
  change (TopCat.toSSet.map (eHomEquiv TopCat f)).app _
    ((Functor.LaxMonoidal.ε TopCat.toSSet).app _ PUnit.unit) = _
  rw [hs]
  rfl

/-- The inverse of `SimplicialCategory.homEquiv'` sends a vertex of the simplicial set of morphisms
from `m` to `n` to its point in the space of morphisms. -/
theorem homEquiv'_symm_eq {m n : CubeFam k} (s : (SimplicialCategory.sHom m n) _⦋0⦌) :
    (SimplicialCategory.homEquiv' m n).symm s = TopCat.toSSetObj₀Equiv s :=
  (SimplicialCategory.homEquiv' m n).symm_apply_eq.2
    (by rw [homEquiv'_eq, Equiv.symm_apply_apply])

/-- The map of pointed sets of a morphism is locally constant on the space of morphisms. -/
theorem isLocallyConstant_hom_index (m n : ℕ) :
    IsLocallyConstant fun f : Hom k m n => Hom.index f := by
  let _ : TopologicalSpace (Option (Fin n)) := ⊥
  have : DiscreteTopology (Option (Fin n)) := ⟨rfl⟩
  refine (IsLocallyConstant.iff_continuous _).2 (continuous_pi fun i => ?_)
  have h : Continuous (Slot.index : Slot k n → Option (Fin n)) :=
    continuous_sum_dom.2 ⟨continuous_const, continuous_sigma fun j => by
      change Continuous fun _ => some j
      exact continuous_const⟩
  exact h.comp ((continuous_apply i).comp continuous_subtype_val)

/-- The functor from the category of operators of the little `k`-cubes operad to pointed
finite sets that sends `⟨n⟩` to `⟨n⟩` and a morphism to its map of pointed sets. -/
def indexFunctor (k : ℕ) : CubeFam k ⥤ FinPtd.{0} where
  obj n := FinPtd.of n
  map f := Hom.index f
  map_id _ := rfl
  map_comp f g := funext fun i => Slot.index_comp g.1 (f.1 i)

/-- The two ends of an edge of the singular simplicial set of the space of morphisms have the same
map of pointed sets. -/
theorem index_eq_of_edge {m n : ℕ} (e : (TopCat.toSSet.obj (TopCat.of (Hom k m n))) _⦋1⦌) :
    Hom.index (TopCat.toSSetObj₀Equiv ((TopCat.toSSet.obj (TopCat.of (Hom k m n))).δ 1 e)) =
      Hom.index (TopCat.toSSetObj₀Equiv ((TopCat.toSSet.obj (TopCat.of (Hom k m n))).δ 0 e)) := by
  have : PreconnectedSpace (stdSimplex ℝ (Fin 2)) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_stdSimplex ℝ (Fin 2)).isPreconnected
  exact ((isLocallyConstant_hom_index (k := k) m n).comp_continuous
    (TopCat.toSSetObjEquiv (TopCat.of (Hom k m n))
      (Opposite.op ⦋1⦌) e).continuous).apply_eq_of_preconnectedSpace _ _

/-- The functor `indexFunctor k` is constant on the edges of the simplicial sets of morphisms. -/
theorem isConstantOnEdges_indexFunctor (k : ℕ) :
    CoherentNerve.IsConstantOnEdges (indexFunctor k) := by
  intro m n e
  rw [homEquiv'_symm_eq, homEquiv'_symm_eq]
  exact index_eq_of_edge (k := k) (m := m) (n := n) e

end CubeFam

namespace LittleCubesOperad

variable {k : ℕ}

/-- The structure map of the infinity-operad of little `k`-cubes: the map to the nerve of the
category of pointed finite sets that sends a vertex `⟨n⟩` to `⟨n⟩` and the edge of a morphism
to its map of pointed sets. -/
def proj (k : ℕ) : LittleCubesOperad k ⟶ NFin.{0} where
  app d := ↾fun S =>
    CoherentNerve.toNerveApp (CubeFam.isConstantOnEdges_indexFunctor k) d.unop.len S
  naturality d d' g := by
    ext S
    exact CoherentNerve.toNerveApp_naturality (CubeFam.isConstantOnEdges_indexFunctor k)
      g.unop S

/-- The number `n` of the object `⟨n⟩` that a vertex stands for. -/
def card (v : (LittleCubesOperad k) _⦋0⦌) : ℕ :=
  v.obj ⟨⟨0⟩⟩

/-- The vertex of the object `⟨n⟩` stands for the number `n`. -/
theorem card_vertex (n : ℕ) : card (vertex k n) = n :=
  rfl

/-- Every vertex `v` of the operad of little cubes is the vertex of the object `⟨card v⟩`. -/
theorem vertex_card (v : (LittleCubesOperad k) _⦋0⦌) : vertex k (card v) = v :=
  CoherentNerve.vertex_ext rfl

/-- The vertices of the infinity-operad of little `k`-cubes are the objects `⟨n⟩`. -/
theorem bijective_vertex : Function.Bijective (vertex k) :=
  ⟨fun m n h => by rw [← card_vertex (k := k) m, h, card_vertex],
    fun v => ⟨card v, vertex_card v⟩⟩

/-- The source of the edge of a morphism from `⟨m⟩` to `⟨n⟩` is the vertex of `⟨m⟩`. -/
theorem δ_one_edge {m n : ℕ} (f : CubeFam.Hom k m n) :
    (LittleCubesOperad k).δ 1 (edge f) = vertex k m := by
  have h := SSet.δ_naturality_apply (CoherentNerve.ofNerve (CubeFam k)) (1 : Fin 2)
    (ComposableArrows.mk₁ (X₀ := (m : CubeFam k)) (X₁ := (n : CubeFam k)) f)
  exact h.symm.trans (congrArg _ (ComposableArrows.ext₀ rfl))

/-- The target of the edge of a morphism from `⟨m⟩` to `⟨n⟩` is the vertex of `⟨n⟩`. -/
theorem δ_zero_edge {m n : ℕ} (f : CubeFam.Hom k m n) :
    (LittleCubesOperad k).δ 0 (edge f) = vertex k n := by
  have h := SSet.δ_naturality_apply (CoherentNerve.ofNerve (CubeFam k)) (0 : Fin 2)
    (ComposableArrows.mk₁ (X₀ := (m : CubeFam k)) (X₁ := (n : CubeFam k)) f)
  exact h.symm.trans (congrArg _ (ComposableArrows.ext₀ rfl))

/-- Every edge is the edge of a morphism. -/
theorem exists_eq_edge (e : (LittleCubesOperad k) _⦋1⦌) :
    ∃ (m n : ℕ) (f : CubeFam.Hom k m n), e = edge f :=
  ⟨_, _, _, CoherentNerve.eq_ofOrderFunctor_mk₁ e⟩

/-- Two morphisms from `⟨m⟩` to `⟨n⟩` with the same edge are equal. -/
theorem edge_injective {m n : ℕ} : Function.Injective (edge : CubeFam.Hom k m n → _) :=
  fun _ _ h => (Arrow.mk_inj (T := CubeFam k) _ _).1 (congrArg ComposableArrows.arrowEquiv
    (CoherentNerve.ofNerve_app_injective (CubeFam k) _ h))

/-- The degenerate edge at the vertex of `⟨n⟩` is the edge of the identity morphism of `⟨n⟩`. -/
theorem σ_zero_vertex (n : ℕ) :
    (LittleCubesOperad k).σ 0 (vertex k n) = edge (CubeFam.Hom.id k n) := by
  have h := SSet.σ_naturality_apply (CoherentNerve.ofNerve (CubeFam k)) (0 : Fin 1)
    (ComposableArrows.mk₀ (n : CubeFam k))
  exact h.symm.trans (congrArg _ (nerve.σ₀_mk₀_eq (C := CubeFam k) n))

/-- Two morphisms are the faces of a 2-simplex whose third face is an identity exactly when
they are joined by a path in the space of morphisms. -/
theorem exists_two_simplex_iff_joined {m n : ℕ} (f g : CubeFam.Hom k m n) :
    (∃ S : (LittleCubesOperad k) _⦋2⦌,
        (LittleCubesOperad k).δ 0 S = edge (CubeFam.Hom.id k n) ∧
        (LittleCubesOperad k).δ 1 S = edge f ∧ (LittleCubesOperad k).δ 2 S = edge g) ↔
      Joined f g := by
  refine (CoherentNerve.exists_two_simplex_iff (C := CubeFam k) (X := m) (Y := n) f g).trans ?_
  have hf := CubeFam.homEquiv'_eq (k := k) (m := m) (n := n) f
  have hg := CubeFam.homEquiv'_eq (k := k) (m := m) (n := n) g
  rw [hf, hg]
  exact FactorizationHomology.exists_edge_toSSet_iff_joined (TopCat.of (CubeFam.Hom k m n)) f g

end LittleCubesOperad

end InfinityCat
