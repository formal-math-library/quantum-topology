/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.ThomClass.KOrientedBundle.Product

/-!
# Sums and pull-backs of equivariant vector bundles

## Main definitions

* `KTheory.FibreCoordinates`: linear coordinates of vector spaces over the points of an open set.
* `KTheory.EquivariantVectorBundle.sum`: the Whitney sum.
* `KTheory.EquivariantVectorBundle.pullback`: the pull-back along an equivariant map.
-/

noncomputable section

open Bundle Module Set Topology

namespace KTheory

section coordinates

variable {X : Type*} [TopologicalSpace X] (E : X → Type) [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace ℝ E)] (F : Type*) [AddCommGroup F]
  [Module ℝ F] [TopologicalSpace F]

/-- **Linear coordinates** of vector spaces `E x` over the points of an open set, with values in a
vector space `F`, which depend continuously on the point. -/
structure FibreCoordinates where
  /-- The open set. -/
  baseSet : Set X
  /-- It is open. -/
  isOpen_baseSet : IsOpen baseSet
  /-- The coordinates of the vectors over a point. -/
  coord : ∀ x, E x →ₗ[ℝ] F
  /-- The vector with given coordinates. -/
  vec : ∀ x, F →ₗ[ℝ] E x
  /-- The coordinates are continuous. -/
  continuousOn_coord : ContinuousOn (fun v : TotalSpace ℝ E => coord v.1 v.2) (π ℝ E ⁻¹' baseSet)
  /-- The vectors depend continuously on the coordinates. -/
  continuousOn_vec : ContinuousOn (fun q : X × F => (⟨q.1, vec q.1 q.2⟩ : TotalSpace ℝ E))
    (baseSet ×ˢ univ)
  /-- The coordinates determine the vector. -/
  vec_coord : ∀ x ∈ baseSet, ∀ v, vec x (coord x v) = v
  /-- The coordinates are arbitrary. -/
  coord_vec : ∀ x ∈ baseSet, ∀ w, coord x (vec x w) = w

variable {E F}

/-- They are a local trivialisation. -/
def FibreCoordinates.trivialization (c : FibreCoordinates E F) (hE : Continuous (π ℝ E)) :
    Trivialization F (π ℝ E) where
  toFun v := (v.1, c.coord v.1 v.2)
  invFun q := ⟨q.1, c.vec q.1 q.2⟩
  source := π ℝ E ⁻¹' c.baseSet
  target := c.baseSet ×ˢ univ
  map_source' _ hv := ⟨hv, trivial⟩
  map_target' _ hq := hq.1
  left_inv' v hv := congrArg (TotalSpace.mk v.1) (c.vec_coord v.1 hv v.2)
  right_inv' q hq := Prod.ext rfl (c.coord_vec q.1 hq.1 q.2)
  open_source := c.isOpen_baseSet.preimage hE
  open_target := c.isOpen_baseSet.prod isOpen_univ
  continuousOn_toFun := hE.continuousOn.prodMk c.continuousOn_coord
  continuousOn_invFun := c.continuousOn_vec
  baseSet := c.baseSet
  open_baseSet := c.isOpen_baseSet
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

/-- Coordinates in any finite-dimensional space give coordinates in some `ℝⁿ`. -/
theorem FibreCoordinates.exists_trivialization [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
    [T2Space F] [FiniteDimensional ℝ F] (c : FibreCoordinates E F) (hE : Continuous (π ℝ E)) {x : X}
    (hx : x ∈ c.baseSet) : ∃ (n : ℕ) (e : Trivialization (Fin n → ℝ) (π ℝ E)),
      x ∈ e.baseSet ∧ ∀ y ∈ e.baseSet, IsLinearMap ℝ fun v : E y => (e ⟨y, v⟩).2 :=
  let i : F ≃L[ℝ] (Fin (finrank ℝ F) → ℝ) := .ofFinrankEq (finrank_fin_fun ℝ).symm
  ⟨_, (c.trivialization hE).transFiberHomeomorph i.toHomeomorph, hx,
    fun y _ => (i.toLinearMap ∘ₗ c.coord y).isLinear⟩

end coordinates

namespace EquivariantVectorBundle

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] (E E' : EquivariantVectorBundle G X)

/-- Near each point a vector bundle has coordinates. -/
theorem exists_coordinates (x : X) :
    ∃ (n : ℕ) (c : FibreCoordinates E.Fibre (Fin n → ℝ)), x ∈ c.baseSet := by
  classical
  obtain ⟨n, e, hx, he⟩ := E.exists_trivialization x
  have h1 (y) (hy : y ∈ e.baseSet) (w : Fin n → ℝ) :
      (e.toOpenPartialHomeomorph.symm (y, w)).1 = y := e.proj_symm_apply' hy
  have h2 (y) (hy : y ∈ e.baseSet) (w : Fin n → ℝ) :
      (⟨y, E.vector _ (h1 y hy w)⟩ : E.Total) = e.toOpenPartialHomeomorph.symm (y, w) :=
    E.mk_vector _ _
  have h3 (y) (hy : y ∈ e.baseSet) (w : Fin n → ℝ) : (e ⟨y, E.vector _ (h1 y hy w)⟩).2 = w := by
    rw [h2 y hy, e.apply_symm_apply' hy]
  have h4 (y) (hy : y ∈ e.baseSet) (v : E.Fibre y) : E.vector _ (h1 y hy (e ⟨y, v⟩).2) = v := by
    refine TotalSpace.mk_injective (F := ℝ) y ((h2 y hy _).trans ?_)
    have h : (y, (e ⟨y, v⟩).2) = e ⟨y, v⟩ := Prod.ext (e.coe_fst' (x := ⟨y, v⟩) hy).symm rfl
    rw [h]
    exact e.left_inv (e.mem_source.2 hy)
  let L (y) (hy : y ∈ e.baseSet) : E.Fibre y ≃ₗ[ℝ] (Fin n → ℝ) :=
    { (he y hy).mk' _ with
      invFun := fun w => E.vector _ (h1 y hy w)
      left_inv := h4 y hy
      right_inv := h3 y hy }
  refine ⟨n, { baseSet := e.baseSet
               isOpen_baseSet := e.open_baseSet
               coord := fun y => if hy : y ∈ e.baseSet then (L y hy).toLinearMap else 0
               vec := fun y => if hy : y ∈ e.baseSet then (L y hy).symm.toLinearMap else 0
               continuousOn_coord := ?_
               continuousOn_vec := ?_
               vec_coord := fun y hy v => ?_
               coord_vec := fun y hy w => ?_ }, hx⟩
  · refine (continuous_snd.comp_continuousOn e.continuousOn_toFun).congr_mono (fun v hv => ?_)
      (e.source_eq ▸ subset_rfl)
    rw [dif_pos (mem_preimage.1 hv)]
    rfl
  · refine e.continuousOn_invFun.congr_mono (fun q hq => ?_) (e.target_eq ▸ subset_rfl)
    rw [dif_pos hq.1]
    exact h2 q.1 hq.1 q.2
  · rw [dif_pos hy, dif_pos hy]
    exact (L y hy).symm_apply_apply v
  · rw [dif_pos hy, dif_pos hy]
    exact (L y hy).apply_symm_apply w

/-- The fibres are finite-dimensional. -/
theorem finiteDimensional_fibre (x : X) : FiniteDimensional ℝ (E.Fibre x) :=
  let ⟨_, c, hx⟩ := E.exists_coordinates x
  Module.Finite.of_surjective (c.vec x) fun v => ⟨_, c.vec_coord x hx v⟩

/-- The vector bundle with given fibres whose total space is a subspace of a space with an
action. -/
def ofEmbedding {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace ℝ E)] {B : Type*} [TopologicalSpace B] [MulAction G B]
    [ContinuousSMul G B] {i : TotalSpace ℝ E → B} (hi : IsEmbedding i)
    (ht : ∀ x, ∃ (n : ℕ) (e : Trivialization (Fin n → ℝ) (π ℝ E)),
      x ∈ e.baseSet ∧ ∀ y ∈ e.baseSet, IsLinearMap ℝ fun v : E y => (e ⟨y, v⟩).2)
    (hL : ∀ (g : G) (x : X), ∃ L : E x →ₗ[ℝ] E (g • x), ∀ v, i ⟨g • x, L v⟩ = g • i ⟨x, v⟩) :
    EquivariantVectorBundle G X :=
  letI : SMul G (TotalSpace ℝ E) := ⟨fun g v => ⟨g • v.1, (hL g v.1).choose v.2⟩⟩
  have h (g : G) (v : TotalSpace ℝ E) : i (g • v) = g • i v := (hL g v.1).choose_spec v.2
  { Fibre := E
    exists_trivialization := ht
    mulAction :=
      { one_smul := fun v => hi.injective ((h 1 v).trans (one_smul G _))
        mul_smul := fun g g' v => hi.injective ((h _ v).trans ((mul_smul g g' _).trans
          ((congrArg (g • ·) (h g' v).symm).trans (h g _).symm))) }
    continuousSMul := ⟨hi.continuous_iff.2
      ((continuous_fst.smul (hi.continuous.comp continuous_snd)).congr fun q => (h q.1 q.2).symm)⟩
    exists_linearMap_smul := fun g x => ⟨(hL g x).choose, fun _ => rfl⟩ }

/-- The inclusion of its total space is equivariant. -/
theorem ofEmbedding_map_smul {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace ℝ E)] {B : Type*} [TopologicalSpace B] [MulAction G B]
    [ContinuousSMul G B] {i : TotalSpace ℝ E → B} (hi : IsEmbedding i)
    (ht : ∀ x, ∃ (n : ℕ) (e : Trivialization (Fin n → ℝ) (π ℝ E)),
      x ∈ e.baseSet ∧ ∀ y ∈ e.baseSet, IsLinearMap ℝ fun v : E y => (e ⟨y, v⟩).2)
    (hL : ∀ (g : G) (x : X), ∃ L : E x →ₗ[ℝ] E (g • x), ∀ v, i ⟨g • x, L v⟩ = g • i ⟨x, v⟩)
    (g : G) (v : (ofEmbedding hi ht hL).Total) : i (g • v) = g • i v :=
  (hL g v.1).choose_spec v.2

section sum

/-- The components of a vector of the Whitney sum. -/
def components (v : TotalSpace ℝ fun x => E.Fibre x × E'.Fibre x) : E.Total × E'.Total :=
  (⟨v.1, v.2.1⟩, ⟨v.1, v.2.2⟩)

/-- The topology of the total space of the Whitney sum. -/
@[instance_reducible] private def sumTopology :
    TopologicalSpace (TotalSpace ℝ fun x => E.Fibre x × E'.Fibre x) :=
  .induced (E.components E') instTopologicalSpaceProd

attribute [local instance] sumTopology

/-- It is the topology of a subspace of the product of the total spaces. -/
private theorem isEmbedding_components : IsEmbedding (E.components E') where
  eq_induced := rfl
  injective v w h := by
    obtain ⟨x, v, v'⟩ := v
    obtain ⟨y, w, w'⟩ := w
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    obtain rfl : x = y := congrArg TotalSpace.proj h1
    exact congrArg (TotalSpace.mk x) (Prod.ext (TotalSpace.mk_injective (F := ℝ) x h1)
      (TotalSpace.mk_injective (F := ℝ) x h2))

/-- The Whitney sum is locally trivial. -/
private theorem exists_trivialization_sum (x : X) :
    ∃ (n : ℕ) (e : Trivialization (Fin n → ℝ) (π ℝ fun x => E.Fibre x × E'.Fibre x)),
      x ∈ e.baseSet ∧ ∀ y ∈ e.baseSet, IsLinearMap ℝ fun v : E.Fibre y × E'.Fibre y =>
        (e ⟨y, v⟩).2 := by
  have hi := E.isEmbedding_components E'
  obtain ⟨n, c, hx⟩ := E.exists_coordinates x
  obtain ⟨n', c', hx'⟩ := E'.exists_coordinates x
  refine FibreCoordinates.exists_trivialization (F := (Fin n → ℝ) × (Fin n' → ℝ))
    { baseSet := c.baseSet ∩ c'.baseSet
      isOpen_baseSet := c.isOpen_baseSet.inter c'.isOpen_baseSet
      coord := fun y => (c.coord y).prodMap (c'.coord y)
      vec := fun y => (c.vec y).prodMap (c'.vec y)
      continuousOn_coord := (c.continuousOn_coord.comp
        (continuous_fst.comp hi.continuous).continuousOn fun _ hv => hv.1).prodMk
          (c'.continuousOn_coord.comp (continuous_snd.comp hi.continuous).continuousOn
            fun _ hv => hv.2)
      continuousOn_vec := ?_
      vec_coord := fun y hy v => Prod.ext (c.vec_coord y hy.1 v.1) (c'.vec_coord y hy.2 v.2)
      coord_vec := fun y hy v => Prod.ext (c.coord_vec y hy.1 v.1) (c'.coord_vec y hy.2 v.2) }
    (E.continuous_proj.comp (continuous_fst.comp hi.continuous)) ⟨hx, hx'⟩
  let f (q : X × (Fin n → ℝ) × (Fin n' → ℝ)) : X × (Fin n → ℝ) := (q.1, q.2.1)
  let f' (q : X × (Fin n → ℝ) × (Fin n' → ℝ)) : X × (Fin n' → ℝ) := (q.1, q.2.2)
  exact hi.continuousOn_iff.2 ((c.continuousOn_vec.comp (f := f) (by fun_prop)
    fun _ hq => ⟨hq.1.1, trivial⟩).prodMk (c'.continuousOn_vec.comp (f := f') (by fun_prop)
      fun _ hq => ⟨hq.1.2, trivial⟩))

/-- The group acts on the Whitney sum by linear maps. -/
private theorem exists_linearMap_sum (g : G) (x : X) :
    ∃ L : E.Fibre x × E'.Fibre x →ₗ[ℝ] E.Fibre (g • x) × E'.Fibre (g • x),
      ∀ v, E.components E' ⟨g • x, L v⟩ = g • E.components E' ⟨x, v⟩ := by
  obtain ⟨L, hL⟩ := E.exists_linearMap_smul g x
  obtain ⟨L', hL'⟩ := E'.exists_linearMap_smul g x
  exact ⟨L.prodMap L', fun v => Prod.ext (hL v.1).symm (hL' v.2).symm⟩

/-- The **Whitney sum** of two equivariant vector bundles. -/
def sum : EquivariantVectorBundle G X :=
  ofEmbedding (E.isEmbedding_components E') (E.exists_trivialization_sum E')
    (E.exists_linearMap_sum E')

/-- The components of a vector of the Whitney sum, as an equivariant map. -/
def sumComponents : EquivariantMap G (E.sum E').Total (E.Total × E'.Total) :=
  ⟨⟨E.components E', (E.isEmbedding_components E').continuous⟩,
    ofEmbedding_map_smul (E.isEmbedding_components E') (E.exists_trivialization_sum E')
      (E.exists_linearMap_sum E')⟩

/-- The total space of the Whitney sum is a subspace of the product of the total spaces. -/
theorem isEmbedding_sumComponents : IsEmbedding (E.sumComponents E').1 :=
  E.isEmbedding_components E'

/-- The dimension of a fibre of the Whitney sum is the sum of the dimensions. -/
theorem finrank_sum (x : X) :
    finrank ℝ ((E.sum E').Fibre x) = finrank ℝ (E.Fibre x) + finrank ℝ (E'.Fibre x) :=
  have := E.finiteDimensional_fibre x
  have := E'.finiteDimensional_fibre x
  finrank_prod

/-- It consists of the pairs of vectors over the same point. -/
theorem range_components : range (E.components E') = {v | v.1.1 = v.2.1} := by
  ext v
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨v, rfl⟩
    rfl
  · obtain ⟨⟨x, v⟩, ⟨y, w⟩⟩ := v
    obtain rfl : x = y := h
    exact ⟨⟨x, v, w⟩, rfl⟩

/-- If the base is a Hausdorff space, the total space is closed in the product. -/
theorem isClosedEmbedding_sumComponents [T2Space X] : IsClosedEmbedding (E.sumComponents E').1 :=
  ⟨E.isEmbedding_components E', E.range_components E' ▸ isClosed_eq
    (E.continuous_proj.comp continuous_fst) (E'.continuous_proj.comp continuous_snd)⟩

end sum

section pullback

variable {Y : Type*} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  (f : EquivariantMap G Y X)

/-- The point of the base and the vector of the given bundle that are a vector of the pull-back. -/
def pullbackPair (v : TotalSpace ℝ fun y => E.Fibre (f.1 y)) : Y × E.Total :=
  (v.1, ⟨f.1 v.1, v.2⟩)

/-- The topology of the total space of the pull-back. -/
@[instance_reducible] private def pullbackTopology :
    TopologicalSpace (TotalSpace ℝ fun y => E.Fibre (f.1 y)) :=
  .induced (E.pullbackPair f) instTopologicalSpaceProd

attribute [local instance] pullbackTopology

omit [ContinuousSMul G Y] in
/-- It is the topology of a subspace of the product. -/
private theorem isEmbedding_pullbackPair : IsEmbedding (E.pullbackPair f) where
  eq_induced := rfl
  injective v w h := by
    obtain ⟨x, v⟩ := v
    obtain ⟨y, w⟩ := w
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    obtain rfl : x = y := h1
    exact congrArg (TotalSpace.mk x) (TotalSpace.mk_injective (F := ℝ) (f.1 x) h2)

omit [ContinuousSMul G Y] in
/-- The pull-back is locally trivial. -/
private theorem exists_trivialization_pullback (x : Y) :
    ∃ (n : ℕ) (e : Trivialization (Fin n → ℝ) (π ℝ fun y => E.Fibre (f.1 y))),
      x ∈ e.baseSet ∧ ∀ y ∈ e.baseSet, IsLinearMap ℝ fun v : E.Fibre (f.1 y) => (e ⟨y, v⟩).2 := by
  have hi := E.isEmbedding_pullbackPair f
  obtain ⟨n, c, hx⟩ := E.exists_coordinates (f.1 x)
  refine FibreCoordinates.exists_trivialization (F := Fin n → ℝ)
    { baseSet := f.1 ⁻¹' c.baseSet
      isOpen_baseSet := c.isOpen_baseSet.preimage f.1.continuous
      coord := fun y => c.coord (f.1 y)
      vec := fun y => c.vec (f.1 y)
      continuousOn_coord := c.continuousOn_coord.comp
        (continuous_snd.comp hi.continuous).continuousOn fun _ hv => hv
      continuousOn_vec := ?_
      vec_coord := fun y hy => c.vec_coord (f.1 y) hy
      coord_vec := fun y hy => c.coord_vec (f.1 y) hy }
    (continuous_fst.comp hi.continuous) hx
  let g (q : Y × (Fin n → ℝ)) : X × (Fin n → ℝ) := (f.1 q.1, q.2)
  exact hi.continuousOn_iff.2 (continuous_fst.continuousOn.prodMk (c.continuousOn_vec.comp
    (f := g) (by fun_prop) fun _ hq => ⟨hq.1, trivial⟩))

omit [ContinuousSMul G Y] in
/-- The group acts on the pull-back by linear maps. -/
private theorem exists_linearMap_pullback (g : G) (x : Y) :
    ∃ L : E.Fibre (f.1 x) →ₗ[ℝ] E.Fibre (f.1 (g • x)),
      ∀ v, E.pullbackPair f ⟨g • x, L v⟩ = g • E.pullbackPair f ⟨x, v⟩ := by
  obtain ⟨L, hL⟩ := E.exists_linearMap_smul g (f.1 x)
  have h : ∃ L : E.Fibre (f.1 x) →ₗ[ℝ] E.Fibre (f.1 (g • x)),
      ∀ v, (⟨f.1 (g • x), L v⟩ : E.Total) = g • ⟨f.1 x, v⟩ := by
    rw [f.2 g x]
    exact ⟨L, fun v => (hL v).symm⟩
  exact h.imp fun L hL v => Prod.ext rfl (hL v)

/-- The **pull-back** of an equivariant vector bundle along an equivariant map. -/
def pullback : EquivariantVectorBundle G Y :=
  ofEmbedding (E.isEmbedding_pullbackPair f) (E.exists_trivialization_pullback f)
    (E.exists_linearMap_pullback f)

/-- The point of the base and the vector of the given bundle, as an equivariant map. -/
def pullbackComponents : EquivariantMap G (E.pullback f).Total (Y × E.Total) :=
  ⟨⟨E.pullbackPair f, (E.isEmbedding_pullbackPair f).continuous⟩,
    ofEmbedding_map_smul (E.isEmbedding_pullbackPair f) (E.exists_trivialization_pullback f)
      (E.exists_linearMap_pullback f)⟩

/-- The total space of the pull-back is a subspace of the product. -/
theorem isEmbedding_pullbackComponents : IsEmbedding (E.pullbackComponents f).1 :=
  E.isEmbedding_pullbackPair f

/-- A map of the total space gives a map of the total space of the pull-back. -/
def pullbackMap {W : Type*} [TopologicalSpace W] [MulAction G W] (d : EquivariantMap G E.Total W) :
    EquivariantMap G (E.pullback f).Total W :=
  ⟨⟨fun v => d.1 ⟨f.1 v.1, v.2⟩,
    d.1.continuous.comp (continuous_snd.comp (E.pullbackComponents f).1.continuous)⟩,
    fun g v => (congrArg (fun v => d.1 v.2) ((E.pullbackComponents f).2 g v)).trans (d.2 g _)⟩

end pullback

end EquivariantVectorBundle

end KTheory
