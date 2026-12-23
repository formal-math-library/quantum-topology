/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Bordism.SumLagrangian
import Canon.Lemmas.HQFT.WeightedGCobordism.Proofs.Category

/-!
# The symmetric monoidal category of weighted `G`-cobordisms

The category of extended `G`-surfaces and weighted `G`-cobordisms is symmetric monoidal.  The
product is the disjoint union, with the direct sum of the Lagrangian subspaces and the sum of the
weights, and the unit is the empty surface.

An isomorphism of `G`-surfaces that respects the Lagrangian subspaces gives an isomorphism of the
category, its mapping cylinder with the weight zero.  Composition with such a morphism does not
change weights, and all constraints are of this kind, so that the laws follow from those of `Cob^G`.

## Main definitions and results

* `HQFT.WeightedGCob.isoMk e h`: the isomorphism of an isomorphism of extended `G`-surfaces.
* `HQFT.WeightedGCob.surfaceSum`: the disjoint union is that of the extended surfaces.
* the instances `MonoidalCategory (HQFT.WeightedGCob E)` and
  `SymmetricCategory (HQFT.WeightedGCob E)`.
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory Published2 AlgebraicTopology

universe v w

noncomputable section

namespace HQFT.WeightedGCob

variable {X : Type v} [TopologicalSpace X] {x : X} {G : Type w} [Group G]
  {E : PointedEilenbergMacLaneOne G X x} {M N L M' N' L' M'' N'' : WeightedGCob E}

/-- A morphism is *strict* when the morphism of extended surfaces under it is the mapping cylinder
of an isomorphism. -/
def IsStrict (f : M ⟶ N) : Prop :=
  ExtendedSurface.IsStrict (Hom.toSurface f)

/-- Strict morphisms have weight zero. -/
theorem IsStrict.weight_eq_zero {f : M ⟶ N} (h : IsStrict f) : Hom.weight f = 0 := by
  obtain ⟨φ, hφ, h⟩ := h
  exact congrArg ExtendedSurface.Hom.weight h

/-- Strict morphisms with the same `G`-cobordism are equal. -/
theorem IsStrict.ext {f g : M ⟶ N} (hf : IsStrict f) (hg : IsStrict g)
    (h : Hom.cobordism f = Hom.cobordism g) : f = g :=
  Hom.ext h (hf.weight_eq_zero.trans hg.weight_eq_zero.symm)

/-- A composite of strict morphisms is strict. -/
theorem IsStrict.comp {f : M ⟶ N} {g : N ⟶ L} (hf : IsStrict f) (hg : IsStrict g) :
    IsStrict (f ≫ g) := by
  change ExtendedSurface.IsStrict (Hom.toSurface (Hom.comp f g))
  rw [Hom.toSurface_comp]
  exact ExtendedSurface.IsStrict.comp hf hg

/-- Strict morphisms do not change the weight. -/
theorem IsStrict.weight_comp {f : M ⟶ N} (hf : IsStrict f) (g : N ⟶ L) :
    Hom.weight (f ≫ g) = Hom.weight g :=
  congrArg ExtendedSurface.Hom.weight (ExtendedSurface.IsStrict.comp_left hf (Hom.toSurface g))

/-- Strict morphisms do not change the weight. -/
theorem IsStrict.weight_comp' {g : N ⟶ L} (hg : IsStrict g) (f : M ⟶ N) :
    Hom.weight (f ≫ g) = Hom.weight f :=
  congrArg ExtendedSurface.Hom.weight (ExtendedSurface.IsStrict.comp_right hg (Hom.toSurface f))

/-- A square with strict sides commutes when that of the `G`-cobordisms does and the other two
morphisms have the same weight. -/
theorem IsStrict.comp_eq_comp {a : M ⟶ M'} {b : N ⟶ N'} {f : M ⟶ N} {g : M' ⟶ N'}
    (hb : IsStrict b) (ha : IsStrict a)
    (h : Hom.cobordism f ≫ Hom.cobordism b = Hom.cobordism a ≫ Hom.cobordism g)
    (hw : Hom.weight f = Hom.weight g) : f ≫ b = a ≫ g :=
  Hom.ext h ((hb.weight_comp' f).trans (hw.trans (ha.weight_comp g).symm))

/-- The isomorphism `e` of the `G`-surfaces respects the Lagrangian subspaces. -/
def Respects (M N : WeightedGCob E) (e : M.toHomotopy.XHomeomorph N.toHomotopy) : Prop :=
  M.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1
    (⟨e.toDiffeomorph, e.toDiffeomorph.continuous⟩ : C(M.toHomotopy.M, N.toHomotopy.M))) =
      N.lagrangian

/-- The mapping cylinder of an isomorphism of `G`-surfaces, with the weight zero. -/
def cyl (e : M.toHomotopy.XHomeomorph N.toHomotopy) : M ⟶ N :=
  ⟨GCob.cyl e, 0⟩

section

variable {e : M.toHomotopy.XHomeomorph N.toHomotopy} (h : Respects M N e)

include h

/-- An isomorphism that respects the Lagrangian subspaces is one of the extended surfaces. -/
theorem Respects.isIsomorphism :
    ExtendedSurface.IsIsomorphism M.surface N.surface e.toDiffeomorph.toHomeomorph :=
  ExtendedSurface.isIsomorphism_toHomeomorph (S := M.surface) (T := N.surface) e.preserves h

/-- The inverse of an isomorphism that respects the Lagrangian subspaces. -/
theorem Respects.symm : Respects N M e.symm :=
  h.isIsomorphism.symm.comap_lagrangian

/-- The mapping cylinder of an isomorphism that respects the Lagrangian subspaces is strict. -/
theorem Respects.isStrict : IsStrict (cyl e) := by
  refine ⟨e.toDiffeomorph, h.isIsomorphism, Eq.trans ?_ (ExtendedSurface.of_mappingCylinder
    (S := M.surface) (T := N.surface) e.toDiffeomorph e.preserves).symm⟩
  exact ExtendedSurface.Hom.ext (GCob.forget_cyl (E := E) e) rfl

end

/-- An isomorphism of `G`-surfaces that respects the Lagrangian subspaces gives one in the
category. -/
@[simps]
def isoMk (e : M.toHomotopy.XHomeomorph N.toHomotopy) (h : Respects M N e) : M ≅ N where
  hom := cyl e
  inv := cyl e.symm
  hom_inv_id := Hom.ext (GCob.isoMk e).hom_inv_id (h.isStrict.weight_comp _)
  inv_hom_id := Hom.ext (GCob.isoMk e).inv_hom_id (h.isStrict.weight_comp' _)

variable (M N) in
/-- The disjoint union of two extended `G`-surfaces, with the direct sum of the Lagrangian
subspaces. -/
def sum : WeightedGCob E where
  toHomotopy := M.toHomotopy.sum N.toHomotopy
  lagrangian := BordismB.sumLagrangian (M := M.toHomotopy.surface) (M' := N.toHomotopy.surface)
    M.lagrangian N.lagrangian
  isLagrangian := (congrArg (fun o => BordismB.ClosedOrientedManifold.IsLagrangianB
    { M.toHomotopy.surface.sum N.toHomotopy.surface with orientation := o } _)
      (GCob.orientation_sum M.toHomotopy N.toHomotopy)).mp (M.isLagrangian.sum N.isLagrangian)

/-- The identity of a disjoint union is an isomorphism of the extended surfaces. -/
theorem isIsomorphism_sum (M N : WeightedGCob E) :
    ExtendedSurface.IsIsomorphism (M.surface.sum N.surface) (M.sum N).surface
      (Diffeomorph.refl (𝓡 2) (M.toHomotopy.M ⊕ N.toHomotopy.M) ∞).toHomeomorph :=
  ExtendedSurface.isIsomorphism_toHomeomorph (S := M.surface.sum N.surface)
    (T := (M.sum N).surface) (GCob.preserves_sum M.toHomotopy N.toHomotopy)
    ((congrArg (Submodule.comap · _) (singularCohomologyB.map_id ℝ ℝ 1)).trans
      (Submodule.comap_id _))

attribute [local instance] ExtendedSurface.category ExtendedSurface.monoidalCategory

/-- The extended surface under a disjoint union is the disjoint union of the extended surfaces. -/
def surfaceSum (M N : WeightedGCob E) :
    (toSurface E).obj M ⊗ (toSurface E).obj N ≅ (toSurface E).obj (M.sum N) :=
  ExtendedSurface.isoOfDiffeo _ (isIsomorphism_sum M N)

/-- The identification of the surfaces is strict. -/
theorem isStrict_surfaceSum (M N : WeightedGCob E) :
    ExtendedSurface.IsStrict (surfaceSum M N).hom :=
  ⟨_, isIsomorphism_sum M N, rfl⟩

/-- The bordism under the identification of the surfaces. -/
theorem bordism_surfaceSum (M N : WeightedGCob E) :
    (surfaceSum M N).hom.bordism = (GCob.surfaceSum M.toHomotopy N.toHomotopy).hom :=
  congrArg ExtendedSurface.Hom.bordism (ExtendedSurface.of_mappingCylinder
    (S := M.surface.sum N.surface) (T := (M.sum N).surface) _ _)

/-- The disjoint union of two weighted `G`-cobordisms. -/
def union (f : M ⟶ M') (g : N ⟶ N') : M.sum N ⟶ M'.sum N' :=
  ⟨GCob.union (Hom.cobordism f) (Hom.cobordism g), Hom.weight f + Hom.weight g⟩

/-- The morphism of extended surfaces under a disjoint union. -/
theorem tensor_toSurface (f : M ⟶ M') (g : N ⟶ N') :
    ((toSurface E).map f ⊗ₘ (toSurface E).map g) ≫ (surfaceSum M' N').hom =
      (surfaceSum M N).hom ≫ (toSurface E).map (union f g) := by
  refine ((isStrict_surfaceSum M' N').comp_right _).trans (Eq.trans ?_
    ((isStrict_surfaceSum M N).comp_left (Hom.toSurface (union f g))).symm)
  rw [bordism_surfaceSum, bordism_surfaceSum]
  exact ExtendedSurface.Hom.ext (GCob.tensor_forget (E := E) (Hom.cobordism f) (Hom.cobordism g))
    rfl

/-- A disjoint union of strict morphisms is strict. -/
theorem IsStrict.union {f : M ⟶ M'} {g : N ⟶ N'} (hf : IsStrict f) (hg : IsStrict g) :
    IsStrict (union f g) := by
  refine (congrArg ExtendedSurface.IsStrict
    ((Iso.eq_inv_comp _).2 (tensor_toSurface f g).symm)).mpr ?_
  exact ExtendedSurface.IsStrict.comp ⟨_, (isIsomorphism_sum M N).symm, rfl⟩
    ((ExtendedSurface.IsStrict.tensor hf hg).comp (isStrict_surfaceSum M' N'))

/-- The disjoint union of two composites. -/
theorem union_comp (f : M ⟶ M') (g : M' ⟶ M'') (f' : N ⟶ N') (g' : N' ⟶ N'') :
    union f f' ≫ union g g' = union (f ≫ g) (f' ≫ g') := by
  refine Hom.ext_toSurface (GCob.union_comp _ _ _ _) ((cancel_epi (surfaceSum M N).hom).1 ?_)
  change _ ≫ (toSurface E).map _ = _ ≫ (toSurface E).map _
  rw [(toSurface E).map_comp, ← reassoc_of% tensor_toSurface f f', ← tensor_toSurface,
    ← tensor_toSurface, (toSurface E).map_comp, (toSurface E).map_comp,
    ← tensorHom_comp_tensorHom, Category.assoc]

variable (E) in
/-- The empty extended `G`-surface. -/
def empty : WeightedGCob E where
  toHomotopy := .empty X x 2
  lagrangian := ⊥
  isLagrangian :=
    have : IsEmpty (HomotopyXManifold.empty X x 2).surface.carrier :=
      inferInstanceAs (IsEmpty (HomotopyXManifold.empty X x 2).M)
    BordismB.ClosedOrientedManifold.isLagrangian_of_isEmpty _ _

/-- Preimages of the Lagrangian subspace of the empty surface. -/
theorem comap_empty {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : V →ₗ[ℝ] singularCohomologyB ℝ (empty E).toHomotopy.M ℝ 1) :
    (empty E).lagrangian.comap f = ⊤ := by
  have : IsEmpty (empty E).toHomotopy.M :=
    inferInstanceAs (IsEmpty (HomotopyXManifold.empty X x 2).M)
  have := subsingleton_singularCohomology_of_subsingleton ℝ (empty E).toHomotopy.M ℝ one_ne_zero
  rw [Subsingleton.elim (empty E).lagrangian ⊤, Submodule.comap_top]

/-- The preimage of a subspace in two steps, along a composite that moves no point. -/
theorem comap_comap_eq {A B : Type} [TopologicalSpace A] [TopologicalSpace B] {f : C(B, A)}
    {i : C(A, B)} (h : ∀ a, f (i a) = a) (V : Submodule ℝ (singularCohomologyB ℝ A ℝ 1)) :
    (V.comap (singularCohomologyB.map ℝ ℝ 1 i)).comap (singularCohomologyB.map ℝ ℝ 1 f) = V := by
  rw [← Submodule.comap_comp, ← singularCohomologyB.map_comp, show f.comp i = .id A from
    ContinuousMap.ext h, singularCohomologyB.map_id, Submodule.comap_id]

variable (M N L)

/-- The regrouping respects the Lagrangian subspaces. -/
theorem respects_sumAssoc : Respects ((M.sum N).sum L) (M.sum (N.sum L))
    (.sumAssoc M.toHomotopy N.toHomotopy L.toHomotopy) :=
  BordismB.sumLagrangian_comap_sumAssoc (M := M.toHomotopy.surface) (M' := N.toHomotopy.surface)
    (M'' := L.toHomotopy.surface) M.lagrangian N.lagrangian L.lagrangian

/-- The exchange respects the Lagrangian subspaces. -/
theorem respects_sumComm :
    Respects (M.sum N) (N.sum M) (.sumComm M.toHomotopy N.toHomotopy) :=
  BordismB.sumLagrangian_comap_sumComm (M := M.toHomotopy.surface) (M' := N.toHomotopy.surface)
    M.lagrangian N.lagrangian

/-- Forgetting an empty second piece respects the Lagrangian subspaces. -/
theorem respects_sumEmpty : Respects (M.sum (empty E)) M (.sumEmpty M.toHomotopy) :=
  (congrArg (Submodule.comap _) (congrArg (_ ⊓ ·) (comap_empty _))).trans
    ((congrArg (Submodule.comap _) (inf_top_eq _)).trans
      (comap_comap_eq (fun _ => rfl) M.lagrangian))

/-- Forgetting an empty first piece respects the Lagrangian subspaces. -/
theorem respects_emptySum : Respects ((empty E).sum M) M (.emptySum M.toHomotopy) :=
  (congrArg (Submodule.comap _) (congrArg (· ⊓ _) (comap_empty _))).trans
    ((congrArg (Submodule.comap _) (top_inf_eq _)).trans
      (comap_comap_eq (fun _ => rfl) M.lagrangian))

/-- Identities are strict. -/
theorem isStrict_id : IsStrict (𝟙 M) :=
  (congrArg ExtendedSurface.IsStrict ((toSurface E).map_id M)).mpr (ExtendedSurface.isStrict_id _)

/-- The product is the disjoint union and the unit is the empty surface. -/
instance : MonoidalCategoryStruct (WeightedGCob E) where
  tensorObj := sum
  whiskerLeft M _ _ g := union (𝟙 M) g
  whiskerRight f N := union f (𝟙 N)
  tensorHom f g := union f g
  tensorUnit := empty E
  associator M N L := isoMk _ (respects_sumAssoc M N L)
  leftUnitor M := isoMk _ (respects_emptySum M)
  rightUnitor M := isoMk _ (respects_sumEmpty M)

/-- The disjoint union makes the category monoidal. -/
instance : MonoidalCategory (WeightedGCob E) :=
  .ofTensorHom
    (id_tensorHom_id := fun _ _ => Hom.ext (GCob.union_id _ _) (add_zero 0))
    (id_tensorHom := fun _ _ _ _ => rfl)
    (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := fun f f' g g' => union_comp f g f' g')
    (associator_naturality := fun f g h =>
      (respects_sumAssoc _ _ _).isStrict.comp_eq_comp (respects_sumAssoc _ _ _).isStrict
        (GCob.union_assoc f.cobordism g.cobordism h.cobordism) (add_assoc _ _ _))
    (leftUnitor_naturality := fun f =>
      (respects_emptySum _).isStrict.comp_eq_comp (respects_emptySum _).isStrict
        (GCob.empty_union f.cobordism) (zero_add _))
    (rightUnitor_naturality := fun f =>
      (respects_sumEmpty _).isStrict.comp_eq_comp (respects_sumEmpty _).isStrict
        (GCob.union_empty f.cobordism) (add_zero _))
    (pentagon := fun M N L P =>
      IsStrict.ext (((respects_sumAssoc M N L).isStrict.union (isStrict_id P)).comp
          ((respects_sumAssoc M (N.sum L) P).isStrict.comp
            ((isStrict_id M).union (respects_sumAssoc N L P).isStrict)))
        ((respects_sumAssoc (M.sum N) L P).isStrict.comp
          (respects_sumAssoc M N (L.sum P)).isStrict)
        (GCob.pentagon M.toHomotopy N.toHomotopy L.toHomotopy P.toHomotopy))
    (triangle := fun M N =>
      IsStrict.ext ((respects_sumAssoc M _ N).isStrict.comp
          ((isStrict_id M).union (respects_emptySum N).isStrict))
        ((respects_sumEmpty M).isStrict.union (isStrict_id N))
        (GCob.triangle M.toHomotopy N.toHomotopy))

/-- The exchange of the pieces of a disjoint union makes the category symmetric. -/
instance : SymmetricCategory (WeightedGCob E) where
  braiding M N := isoMk _ (respects_sumComm M N)
  braiding_naturality_right M _ _ g :=
    (respects_sumComm _ _).isStrict.comp_eq_comp (respects_sumComm _ _).isStrict
      (GCob.union_comm (𝟙 M.bare) g.cobordism) (add_comm _ _)
  braiding_naturality_left f N :=
    (respects_sumComm _ _).isStrict.comp_eq_comp (respects_sumComm _ _).isStrict
      (GCob.union_comm f.cobordism (𝟙 N.bare)) (add_comm _ _)
  hexagon_forward M N L :=
    IsStrict.ext ((respects_sumAssoc M N L).isStrict.comp
        ((respects_sumComm M (N.sum L)).isStrict.comp (respects_sumAssoc N L M).isStrict))
      (((respects_sumComm M N).isStrict.union (isStrict_id L)).comp
        ((respects_sumAssoc N M L).isStrict.comp
          ((isStrict_id N).union (respects_sumComm M L).isStrict)))
      (GCob.hexagon_forward M.toHomotopy N.toHomotopy L.toHomotopy)
  hexagon_reverse M N L :=
    IsStrict.ext ((respects_sumAssoc M N L).symm.isStrict.comp
        ((respects_sumComm (M.sum N) L).isStrict.comp (respects_sumAssoc L M N).symm.isStrict))
      (((isStrict_id M).union (respects_sumComm N L).isStrict).comp
        ((respects_sumAssoc M L N).symm.isStrict.comp
          ((respects_sumComm M L).isStrict.union (isStrict_id N))))
      (GCob.hexagon_reverse M.toHomotopy N.toHomotopy L.toHomotopy)
  symmetry M N :=
    ((respects_sumComm M N).isStrict.comp (respects_sumComm N M).isStrict).ext (isStrict_id _)
      (GCob.symmetry M.toHomotopy N.toHomotopy)

end HQFT.WeightedGCob

end
