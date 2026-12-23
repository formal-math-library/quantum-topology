/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.EmptyUnion
import Canon.Lemmas.HQFT.WeightedGCobordism.Proofs.Value
import Canon.Lemmas.HQFT.WeightedGCobordism.Proofs.XSurfaces

/-!
# The symmetric monoidal functor of a theory with gluing anomaly

The spaces of a theory with gluing anomaly and its values on weighted `G`-cobordisms form a braided
monoidal functor on extended X-surfaces.

## Main definitions

* `DefectTQFT.ExtendedHQFT.functor E H`: the functor, with an instance `(H.functor E).Braided`.
-/

open CategoryTheory MonoidalCategory AlgebraicTopology ShortProofs.SurgeryHQFT HQFT
  HQFT.WeightedGCob HQFT.WeightedXCob

universe v w w'

noncomputable section

namespace DefectTQFT.ExtendedHQFT

variable {X : Type v} [TopologicalSpace X] {x : X} {G : Type w} [Group G]
  {E : PointedEilenbergMacLaneOne G X x} {k : Type w'} [CommRing k] (H : ExtendedHQFT X x k)
  {M N L L' : ExtendedXSurface X x}

/-- A surface is its disjoint union with the empty surface. -/
def emptyUnion (M : ExtendedXSurface X x) : (emptySurface X x).DisjointUnion M M where
  toDisjointUnion := .ofIsEmpty _ _
  lagrangian_eq := by
    have := subsingleton_singularCohomology_of_subsingleton ℝ (emptySurface X x).toXManifold.M ℝ
      one_ne_zero
    refine (Eq.trans (congrArg₂ (· ⊓ ·) ?_ ?_) (top_inf_eq M.lagrangian)).symm
    · exact (congrArg (Submodule.comap _) (Subsingleton.elim _ ⊤)).trans (Submodule.comap_top _)
    · exact (congrArg (Submodule.comap · _) (singularCohomologyB.map_id ℝ ℝ 1)).trans
        (Submodule.comap_id _)

/-- A morphism that respects the identifications of disjoint unions is mapped to one that does. -/
theorem joinIso_comp_map {D : M.DisjointUnion N L} {D' : M.DisjointUnion N L'}
    {p : (of L : WeightedGCob E) ⟶ of L'} (hp : (join D).hom ≫ p = (join D').hom) :
    (H.joinIso D).hom ≫ H.map p = (H.joinIso D').hom := by
  have h := H.tensor_map (E := E) D D' (𝟙 _) (𝟙 _)
  rwa [map_id, map_id, id_tensorHom_id, id_tensorHom_id, Category.id_comp, Category.id_comp, ← hp,
    Iso.inv_hom_id_assoc, eq_comm] at h

/-- The identification of a disjoint union is associative. -/
theorem joinIso_assoc {P MN NP : ExtendedXSurface X x} (D₁ : M.DisjointUnion N MN)
    (D₂ : MN.DisjointUnion P L) (E₁ : N.DisjointUnion P NP) (E₂ : M.DisjointUnion NP L)
    (h₁ : ∀ m, D₂.toDisjointUnion.i (D₁.toDisjointUnion.i m) = E₂.toDisjointUnion.i m)
    (h₂ : ∀ m, D₂.toDisjointUnion.i (D₁.toDisjointUnion.j m) =
      E₂.toDisjointUnion.j (E₁.toDisjointUnion.i m))
    (h₃ : ∀ m, D₂.toDisjointUnion.j m = E₂.toDisjointUnion.j (E₁.toDisjointUnion.j m)) :
    (H.joinIso D₁).hom ▷ H.space P ≫ (H.joinIso D₂).hom =
      (α_ _ _ _).hom ≫ H.space M ◁ (H.joinIso E₁).hom ≫ (H.joinIso E₂).hom := by
  have h := congrArg Iso.inv (Iso.ext (α := (H.joinIso D₂).symm ≪≫
    whiskerRightIso (H.joinIso D₁).symm _ ≪≫ α_ _ _ _)
      (β := (H.joinIso E₂).symm ≪≫ whiskerLeftIso _ (H.joinIso E₁).symm)
        (congrArg ModuleCat.ofHom (H.tensorIso_assoc D₁ D₂ E₁ E₂ h₁ h₂ h₃)))
  rw [← Iso.inv_comp_eq]
  simpa using h

/-- The identification of a disjoint union is symmetric. -/
theorem joinIso_swap (D : M.DisjointUnion N L) (D' : N.DisjointUnion M L)
    (hi : ∀ m, D'.toDisjointUnion.i m = D.toDisjointUnion.j m)
    (hj : ∀ m, D'.toDisjointUnion.j m = D.toDisjointUnion.i m) :
    (β_ _ _).hom ≫ (H.joinIso D').hom = (H.joinIso D).hom := by
  have h : (H.joinIso D').inv = (H.joinIso D).inv ≫ (β_ _ _).hom :=
    congrArg ModuleCat.ofHom (H.tensorIso_swap D D' hi hj)
  rw [← Iso.eq_comp_inv, h, Iso.hom_inv_id_assoc]

/-- The identification of the space of an empty surface with the unit. -/
def unitHom (M : ExtendedXSurface X x) (hM : IsEmpty M.toXManifold.M) :
    𝟙_ (ModuleCat k) ≅ H.space M :=
  (H.unitIso M hM).symm.toModuleIso

/-- The identifications of two empty surfaces with the unit agree. -/
theorem unitHom_comp_map (hM : IsEmpty M.toXManifold.M) :
    (H.unitHom (emptySurface X x) (isEmpty_emptySurface X x)).hom ≫
      H.map (emptyIso.inv ≫ (WeightedGCob.unitIso (E := E) M hM).hom) = (H.unitHom M hM).hom := by
  have := subsingleton_singularCohomology_of_subsingleton ℝ (emptySurface X x).toXManifold.M ℝ
    one_ne_zero
  obtain ⟨f, -⟩ := FieldTheoryResults.HQFTUnique.exists_xHomeomorph_of_union_isEmpty
    (emptyUnion M).toDisjointUnion hM
  let e : (emptySurface X x).Iso M := ⟨f, Subsingleton.elim _ _⟩
  have h : emptyIso.hom ≫ (ofIso e).hom = (WeightedGCob.unitIso (E := E) M hM).hom := by
    refine ((isStrict_unitIso _).comp (isStrict_ofIso e)).ext (isStrict_unitIso hM) ?_
    exact (GCob.cyl_comp_cyl _ _).trans (congrArg GCob.cyl
      (HomotopyXManifold.XHomeomorph.ext_apply fun m =>
        isEmptyElim (α := (HomotopyXManifold.empty X x 2).M) m))
  rw [← h, Iso.inv_hom_id_assoc, map_ofIso]
  refine ModuleCat.hom_ext (LinearMap.ext fun c => (H.unitIso M hM).eq_symm_apply.2 ?_)
  exact (unitIso_act H e (isEmpty_emptySurface X x) hM _).trans ((H.unitIso _ _).apply_symm_apply c)

/-- The identification of a disjoint union with an empty first piece. -/
theorem unitHom_joinIso (D : M.DisjointUnion N L) (hM : IsEmpty M.toXManifold.M) (e : N.Iso L)
    (he : ∀ m, e.toXHomeomorph.toDiffeomorph m = D.toDisjointUnion.j m) :
    (H.unitHom M hM).hom ▷ H.space N ≫ (H.joinIso D).hom = (λ_ _).hom ≫ (H.actIso e).hom := by
  have h := congrArg Iso.inv (Iso.ext (α := (H.joinIso D).symm ≪≫
    whiskerRightIso (H.unitHom M hM).symm _ ≪≫ λ_ _) (β := (H.actIso e).symm)
      (congrArg ModuleCat.ofHom (H.tensorIso_unit_left D hM e he)))
  rw [← Iso.inv_comp_eq]
  simpa using h

/-- The identification of a disjoint union with an empty second piece. -/
theorem unitHom_joinIso' (D : M.DisjointUnion N L) (hN : IsEmpty N.toXManifold.M) (e : M.Iso L)
    (he : ∀ m, e.toXHomeomorph.toDiffeomorph m = D.toDisjointUnion.i m) :
    H.space M ◁ (H.unitHom N hN).hom ≫ (H.joinIso D).hom = (ρ_ _).hom ≫ (H.actIso e).hom := by
  have h := congrArg Iso.inv (Iso.ext (α := (H.joinIso D).symm ≪≫
    whiskerLeftIso _ (H.unitHom N hN).symm ≪≫ ρ_ _) (β := (H.actIso e).symm)
      (congrArg ModuleCat.ofHom (H.tensorIso_unit_right D hN e he)))
  rw [← Iso.inv_comp_eq]
  simpa using h

variable (E) in
/-- The functor of a theory. -/
def functor : WeightedXCob E ⥤ ModuleCat k where
  obj M := H.space M
  map f := H.map f.hom
  map_id _ := H.map_id
  map_comp _ _ := H.map_comp _ _

variable (E) in
/-- The functor of a theory is monoidal. -/
def coreMonoidal : (H.functor E).CoreMonoidal where
  εIso := H.unitHom (emptySurface X x) (isEmpty_emptySurface X x)
  μIso M N := H.joinIso (isSum M N)
  μIso_hom_natural_left f N := by
    have h := H.tensor_map (isSum _ N) (isSum _ N) f.hom (𝟙 _)
    rw [map_id, tensorHom_id, tensorHom_id] at h
    exact h
  μIso_hom_natural_right M f := by
    have h := H.tensor_map (isSum M _) (isSum M _) (𝟙 _) f.hom
    rw [map_id, id_tensorHom, id_tensorHom] at h
    exact h
  associativity M N L := by
    obtain ⟨D, h₁, h₂, h₃⟩ := exists_union_assoc (isSum M N) (isSum N L) (isSum M _)
    have e : (join (isSum _ L)).hom ≫ (α_ M N L).hom.hom = (join (E := E) D).hom := by
      change _ ≫ ((_ ≫ ((join (isSum M N)).inv ⊗ₘ 𝟙 (of L))) ≫ (α_ _ _ _).hom ≫
        (𝟙 (of M) ⊗ₘ (join (isSum N L)).hom) ≫ (join (isSum M _)).hom) = _
      rw [tensorHom_id, id_tensorHom, ← join_join (isSum M N) D (isSum N L) _ h₁ h₂ h₃,
        Category.assoc, inv_hom_whiskerRight_assoc]
      exact Iso.hom_inv_id_assoc _ _
    exact (congrArg _ (H.joinIso_comp_map e)).trans (H.joinIso_assoc _ D _ _ h₁ h₂ h₃)
  left_unitality M := by
    let D := emptyUnion M
    have j := join_unit_left (E := E) D (isEmpty_emptySurface X x) (isoRefl M) fun _ => rfl
    have l := H.unitHom_joinIso D (isEmpty_emptySurface X x) (isoRefl M) fun _ => rfl
    rw [ofIso_refl, Category.comp_id] at j
    rw [actIso_refl, Iso.refl_hom, Category.comp_id] at l
    have e : (join (isSum _ M)).hom ≫ (λ_ M).hom.hom = (join (E := E) D).hom := by
      change _ ≫ (_ ≫ (emptyIso.inv ⊗ₘ 𝟙 (of M))) ≫ (λ_ _).hom = _
      rw [tensorHom_id, ← j, Category.assoc]
      exact (Iso.hom_inv_id_assoc _ _).trans (inv_hom_whiskerRight_assoc emptyIso (of M) _)
    exact l.symm.trans (congrArg _ (H.joinIso_comp_map e).symm)
  right_unitality M := by
    let D := swapUnion (emptyUnion M)
    have j := join_unit_right (E := E) D (isEmpty_emptySurface X x) (isoRefl M) fun _ => rfl
    have l := H.unitHom_joinIso' D (isEmpty_emptySurface X x) (isoRefl M) fun _ => rfl
    rw [ofIso_refl, Category.comp_id] at j
    rw [actIso_refl, Iso.refl_hom, Category.comp_id] at l
    have e : (join (isSum M _)).hom ≫ (ρ_ M).hom.hom = (join (E := E) D).hom := by
      change _ ≫ (_ ≫ (𝟙 (of M) ⊗ₘ emptyIso.inv)) ≫ (ρ_ _).hom = _
      rw [id_tensorHom, ← j, Category.assoc]
      exact (Iso.hom_inv_id_assoc _ _).trans (whiskerLeft_inv_hom_assoc (of M) emptyIso _)
    exact l.symm.trans (congrArg _ (H.joinIso_comp_map e).symm)

/-- The functor of a theory is monoidal. -/
instance : (H.functor E).Monoidal := (H.coreMonoidal E).toMonoidal

/-- The functor of a theory is braided. -/
instance : (H.functor E).Braided where
  braided M N := by
    let D := swapUnion (isSum N M)
    have e : (join (isSum M N)).hom ≫ (β_ M N).hom.hom = (join (E := E) D).hom :=
      (congrArg _ ((inducedFunctor of).map_braiding M N)).trans ((Iso.hom_inv_id_assoc _ _).trans
        (join_swap D (isSum N M) (fun _ => rfl) fun _ => rfl))
    exact (H.joinIso_comp_map e).trans
      (H.joinIso_swap D (isSum N M) (fun _ => rfl) fun _ => rfl).symm

end DefectTQFT.ExtendedHQFT

end
