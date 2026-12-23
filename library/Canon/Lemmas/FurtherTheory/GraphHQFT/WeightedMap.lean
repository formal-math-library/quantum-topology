/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheory.GraphHQFT.Gluing
import Canon.FurtherTheory.GraphHQFT.Gluing.Cylinder
import Canon.FurtherTheory.GraphHQFT.Gluing.IsoOnto
import Canon.FurtherTheory.GraphHQFT.Gluing.SameMorphism
import Canon.Lemmas.FurtherTheory.GraphHQFT.MarkedSurface.Bare
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Unique.Uniqueness

/-!
# The maps of a TQFT for coloured `G`-cobordisms

A coloured `G`-cobordism without its graph, colours and map to the target is a cobordism, to which a
TQFT gives a linear map.

## Main definitions

* `FurtherTheory.GraphHQFT.ColouredCobordism.tqftMap`: the linear map of a coloured cobordism.
-/

open Set CategoryTheory MonoidalCategory TensorCat HQFT
open FieldTheoryResults.HQFTUnique (act_eq_refl)
open scoped Manifold ContDiff TensorProduct

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k]

/-- The action of a composite. -/
theorem act_act (H : HQFT.{0} X x 2 k) {M N L : XManifold.{0} X x 2} (f : M.XHomeomorph N)
    (g : N.XHomeomorph L) (h : M.XHomeomorph L)
    (e : ∀ m, h.toDiffeomorph m = g.toDiffeomorph (f.toDiffeomorph m)) (y : H.space M) :
    H.act g (H.act f y) = H.act h y :=
  (LinearEquiv.congr_fun (H.act_comp f g h e) y).symm

/-- X-homeomorphisms that are equal as maps act alike. -/
theorem act_congr (H : HQFT.{0} X x 2 k) {M N : XManifold.{0} X x 2} (f g : M.XHomeomorph N)
    (e : ∀ m, f.toDiffeomorph m = g.toDiffeomorph m) (y : H.space M) : H.act f y = H.act g y := by
  rw [← act_act H f (.refl N) g fun m => (e m).symm, act_eq_refl H _ fun _ => rfl]

variable {G : Type w'} [Group G] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- A disjoint union of coloured surfaces is one of surfaces over a point. -/
def ColouredSurface.DisjointUnion.bare {S : BraidedGCrossed k G C}
    {φ : FundamentalGroup.Concat X x ≃* G} {M N L : ColouredSurface S φ}
    (D : M.DisjointUnion N L) : M.bare.DisjointUnion N.bare L.bare where
  i := D.i.toFun
  j := D.j.toFun
  isLocalDiffeomorph_i := D.i.isLocalDiffeomorph
  isLocalDiffeomorph_j := D.j.isLocalDiffeomorph
  injective_i := D.i.injective
  injective_j := D.j.injective
  isPreserving_i := D.i.isPreserving
  isPreserving_j := D.j.isPreserving
  isCompl_range := D.isCompl_range
  basepoints := by
    ext m
    obtain ⟨m, rfl⟩ | ⟨m, rfl⟩ : m ∈ range D.i.toFun ∪ range D.j.toFun :=
      D.isCompl_range.codisjoint.top_le (mem_univ m)
    · exact (D.i.mem_basepoints m).trans ⟨fun h => .inl ⟨m, h, rfl⟩, fun h => h.elim
        (fun ⟨n, hn, e⟩ => D.i.injective e ▸ hn) fun ⟨n, _, e⟩ =>
          (disjoint_left.1 D.isCompl_range.disjoint ⟨m, rfl⟩ ⟨n, e⟩).elim⟩
    · exact (D.j.mem_basepoints m).trans ⟨fun h => .inr ⟨m, h, rfl⟩, fun h => h.elim
        (fun ⟨n, _, e⟩ => (disjoint_left.1 D.isCompl_range.disjoint ⟨n, e⟩ ⟨m, rfl⟩).elim)
          fun ⟨n, hn, e⟩ => D.j.injective e ▸ hn⟩
  charMap_i _ := rfl
  charMap_j _ := rfl

variable [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- A surface that is the incoming end of a coloured graph is the incoming end of its manifold. -/
def ColouredSurface.EndIso.toBase₀ {M : ColouredSurface S φ} {P : ColouredXGraph S φ}
    (f : M.EndIso P false) : M.bare.XHomeomorph P.bare.xBase₀ :=
  ⟨f.toDiffeomorph, f.isPreserving, f.image_basepoints, fun _ => rfl⟩

/-- A surface that is the outgoing end of a coloured graph is the outgoing end of its manifold. -/
def ColouredSurface.EndIso.toBase₁ {M : ColouredSurface S φ} {P : ColouredXGraph S φ}
    (f : M.EndIso P true) : M.bare.XHomeomorph P.bare.xBase₁ :=
  ⟨f.toDiffeomorph, f.isPreserving, f.image_basepoints, fun _ => rfl⟩

namespace ColouredCobordism

variable (H : TQFT.{0} 2 k) {L M N L' M' L'' M'' : ColouredSurface S φ}

/-- The linear map that a TQFT gives for the manifold of a coloured cobordism. -/
def tqftMap (W : ColouredCobordism M N) : H.space M.bare →ₗ[k] H.space N.bare :=
  (H.act W.target.toBase₁).symm.toLinearMap ∘ₗ H.τ W.bare ∘ₗ (H.act W.source.toBase₀).toLinearMap

/-- A diffeomorphism that keeps the identifications of the ends keeps the map. -/
theorem tqftMap_eq_of_diffeomorph {P Q : ColouredCobordism M N}
    (F : P.space.W ≃ₘ⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ Q.space.W)
    (hF : P.space.orientation.IsPreserving Q.space.orientation F)
    (h₀ : ∀ m, Q.source.toFun m = F (P.source.toFun m))
    (h₁ : ∀ m, Q.target.toFun m = F (P.target.toFun m)) : P.tqftMap H = Q.tqftMap H := by
  let E : P.bare.XHomeomorph Q.bare :=
    { toDiffeomorph := F
      isPreserving := hF
      base₀ := P.source.toBase₀.symm.trans Q.source.toBase₀
      base₁ := P.target.toBase₁.symm.trans Q.target.toBase₁
      incl₀_comp := fun m => by
        obtain ⟨m, rfl⟩ := P.source.toDiffeomorph.surjective m
        exact (h₀ m).symm.trans (congrArg (fun m => Q.source.toFun m)
          (P.source.toDiffeomorph.symm_apply_apply m).symm)
      incl₁_comp := fun m => by
        obtain ⟨m, rfl⟩ := P.target.toDiffeomorph.surjective m
        exact (h₁ m).symm.trans (congrArg (fun m => Q.target.toFun m)
          (P.target.toDiffeomorph.symm_apply_apply m).symm)
      charMap_comp := fun _ => rfl }
  have e₀ : ∀ m, Q.source.toBase₀.toDiffeomorph m =
      E.base₀.toDiffeomorph (P.source.toBase₀.toDiffeomorph m) := fun m =>
    congrArg Q.source.toDiffeomorph (P.source.toDiffeomorph.symm_apply_apply m).symm
  have e₁ : ∀ m, Q.target.toBase₁.toDiffeomorph m =
      E.base₁.toDiffeomorph (P.target.toBase₁.toDiffeomorph m) := fun m =>
    congrArg Q.target.toDiffeomorph (P.target.toDiffeomorph.symm_apply_apply m).symm
  ext y
  refine (LinearEquiv.symm_apply_eq _).2 ((H.act E.base₁).injective ?_)
  refine (LinearMap.congr_fun (H.τ_natural E) _).symm.trans ?_
  refine (congrArg (H.τ Q.bare) (act_act H _ _ Q.source.toBase₀ e₀ y)).trans ?_
  exact ((act_act H _ _ Q.target.toBase₁ e₁ _).trans (LinearEquiv.apply_symm_apply _ _)).symm

/-- Cobordisms that represent the same morphism have the same map. -/
theorem tqftMap_eq_of_sameMorphism {P Q : ColouredCobordism M N} (h : P.SameMorphism Q) :
    P.tqftMap H = Q.tqftMap H := by
  induction h with
  | rel P Q h =>
    obtain ⟨f, h⟩ | ⟨_, J, _, s, t, rfl, h⟩ | ⟨_, D, s, t, _, _, rfl, h⟩ := h
    · exact tqftMap_eq_of_diffeomorph H f.toDiffeomorph f.isPreserving h.1.1 h.2.1
    all_goals
      exact tqftMap_eq_of_diffeomorph H (.refl _ _ _) (ManifoldOrientation.isPreserving_id _) h.1.1
        h.2.1
  | refl => rfl
  | symm _ _ _ h => exact h.symm
  | trans _ _ _ _ _ h h' => exact h.trans h'

/-- The map of a cylinder is the identity. -/
theorem tqftMap_cylinder {W : ColouredCobordism M M} (h : W.Cylinder) : W.tqftMap H = .id := by
  let F : M.bare.Cylinder W.bare :=
    { toDiffeomorph := h.toDiffeomorph
      base₀ := W.source.toBase₀
      base₁ := W.target.toBase₁
      zero := fun m => (h.source_eq m).symm
      one := fun m => (h.target_eq m).symm
      charMap_basepoint := fun _ _ _ => rfl }
  ext y
  exact (LinearEquiv.symm_apply_eq _).2 (LinearMap.congr_fun (H.τ_cylinder F) y)

/-- The identification of the ends along which two cobordisms are glued. -/
def seam (P : ColouredCobordism L M) (R : ColouredCobordism M N) :
    P.bare.xBase₁.XHomeomorph R.bare.xBase₀ :=
  P.target.toBase₁.symm.trans R.source.toBase₀

/-- The map of a composite is the composite of the maps. -/
theorem tqftMap_composite {P : ColouredCobordism L M} {R : ColouredCobordism M N}
    {Q : ColouredCobordism L N} (h : P.Composite R Q) :
    Q.tqftMap H = R.tqftMap H ∘ₗ P.tqftMap H := by
  have e₀ : ∀ m, Q.source.toDiffeomorph m = h.base₀.toDiffeomorph (P.source.toDiffeomorph m) :=
    fun m => Q.space.isClosedEmbedding₀.injective ((h.source_eq.1 m).trans (h.incl₀_comp _))
  have e₁ : ∀ m, Q.target.toDiffeomorph m = h.base₁.toDiffeomorph (R.target.toDiffeomorph m) :=
    fun m => Q.space.isClosedEmbedding₁.injective ((h.target_eq.1 m).trans (h.incl₁_comp _))
  have e : ∀ m, R.source.toDiffeomorph m =
      (P.seam R).toDiffeomorph (P.target.toDiffeomorph m) := fun m =>
    congrArg R.source.toDiffeomorph (P.target.toDiffeomorph.symm_apply_apply m).symm
  ext y
  refine (LinearEquiv.symm_apply_eq _).2 ?_
  refine (congrArg _ (act_act H P.source.toBase₀ h.base₀ Q.source.toBase₀ e₀ y)).symm.trans ?_
  refine (LinearMap.congr_fun (H.τ_gluing (P.seam R) h.toManifoldGluing) _).trans ?_
  refine Eq.trans ?_ (act_act H R.target.toBase₁ h.base₁ Q.target.toBase₁ e₁ _)
  refine congrArg (H.act h.base₁) (Eq.trans ?_ (LinearEquiv.apply_symm_apply _ _).symm)
  refine congrArg (H.τ R.bare) ?_
  refine Eq.trans ?_ (act_act H P.target.toBase₁ (P.seam R) R.source.toBase₀ e _)
  exact congrArg (H.act (P.seam R)) (LinearEquiv.apply_symm_apply _ _).symm

/-- The map of a disjoint union is the tensor product of the maps. -/
theorem tqftMap_union {D₀ : L.DisjointUnion L' L''} {D₁ : M.DisjointUnion M' M''}
    {P : ColouredCobordism L M} {P' : ColouredCobordism L' M'} {Q : ColouredCobordism L'' M''}
    (h : DisjointUnion D₀ D₁ P P' Q) :
    (H.tensorIso D₁.bare).toLinearMap ∘ₗ Q.tqftMap H =
      TensorProduct.map (P.tqftMap H) (P'.tqftMap H) ∘ₗ (H.tensorIso D₀.bare).toLinearMap := by
  have n₀ := fun y => LinearMap.congr_fun (H.tensorIso_natural D₀.bare h.base₀ P.source.toBase₀
    P'.source.toBase₀ Q.source.toBase₀
      (fun m => Q.space.isClosedEmbedding₀.injective ((h.source_i.1 m).trans (h.incl₀_i _)))
        fun m => Q.space.isClosedEmbedding₀.injective ((h.source_j.1 m).trans (h.incl₀_j _))) y
  have n₁ := fun y => LinearMap.congr_fun (H.tensorIso_natural D₁.bare h.base₁ P.target.toBase₁
    P'.target.toBase₁ Q.target.toBase₁
      (fun m => Q.space.isClosedEmbedding₁.injective ((h.target_i.1 m).trans (h.incl₁_i _)))
        fun m => Q.space.isClosedEmbedding₁.injective ((h.target_j.1 m).trans (h.incl₁_j _))) y
  have n := fun y => LinearMap.congr_fun (H.τ_disjointUnion h.toManifoldUnion) y
  ext y
  apply (TensorProduct.congr (H.act P.target.toBase₁) (H.act P'.target.toBase₁)).injective
  refine (n₁ _).symm.trans ?_
  have h' : ∀ z, TensorProduct.congr (H.act P.target.toBase₁) (H.act P'.target.toBase₁)
        (TensorProduct.map (P.tqftMap H) (P'.tqftMap H) z) =
      TensorProduct.map (H.τ P.bare) (H.τ P'.bare) (TensorProduct.map
        (H.act P.source.toBase₀).toLinearMap (H.act P'.source.toBase₀).toLinearMap z) := fun z => by
    induction z with
    | zero => simp
    | tmul y z => simp [tqftMap]
    | add y z hy hz => simp only [map_add, hy, hz]
  refine Eq.trans ?_ (h' _).symm
  refine Eq.trans ?_ (congrArg _ (n₀ y))
  exact Eq.trans (congrArg (H.tensorIso h.base₁) (LinearEquiv.apply_symm_apply _ _)) (n _)

end ColouredCobordism

end FurtherTheory.GraphHQFT

end
