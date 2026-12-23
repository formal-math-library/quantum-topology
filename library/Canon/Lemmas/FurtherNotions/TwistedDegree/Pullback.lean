/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.GroupRestriction
import Canon.Lemmas.KTheory.FHT.DegreeRestrict
import Canon.Lemmas.KTheory.TwistingTorsion

/-!
# The laws of pull-back of twisted `K`-groups

A morphism of quotient stacks is given by a continuous homomorphism of compact groups and a map of
the spaces that is equivariant along it.  When this map is proper it pulls twisted classes of every
degree back, from a twisting to each one that maps to it.  Pull-back is functorial and commutes with
Bott periodicity, and without a twisting it is the composition of functions with the map.

## Main results

* `FurtherNotions.TwistedDegree.classMap_classMap`, `FurtherNotions.TwistedDegree.classMap_id`:
  functoriality.
* `FurtherNotions.TwistedDegree.classMap_periodicity`: it commutes with Bott periodicity.
* `FurtherNotions.TwistedDegree.map_scalarValues_k0Map`: the untwisted case.
-/

open Filter Topology KTheory KTheory.CompactOperatorBundle

noncomputable section

namespace FurtherNotions.TwistedDegree

attribute [local instance high] pullbackFramesAction

variable {G G' G'' X Y Z H P Q R : Type*} [Group G] [TopologicalSpace G] [Group G']
  [TopologicalSpace G'] [Group G''] [TopologicalSpace G'']
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Y] [MulAction G' Y] [ContinuousSMul G' Y]
  [TopologicalSpace Z] [MulAction G'' Z] [ContinuousSMul G'' Z]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace Q] [MulAction G' Q]
  [TopologicalSpace R] [MulAction G'' R]
  {τ : CompactOperatorBundle G X H P} {σ : CompactOperatorBundle G' Y H Q}
  {ρ : CompactOperatorBundle G'' Z H R} {φ : G' →ₜ* G} {ψ : G'' →ₜ* G'}
  {f : Y → Along φ X} {F : Q → Along φ P} {f' : Z → Along ψ Y} {F' : R → Along ψ Q}

section Classes

/-- Maps of twistings along homomorphisms compose. -/
theorem isBundleMap_comp (hF : IsBundleMap σ (τ.along φ) f F)
    (hF' : IsBundleMap ρ (σ.along ψ) f' F') :
    IsBundleMap ρ (τ.along (φ.comp ψ)) (fun z => Along.mk _ (f (f' z).out).out)
      (fun r => Along.mk _ (F (F' r).out).out) where
  continuous_map := hF.continuous_map.comp hF'.continuous_map
  proj_map r := (hF.proj_map _).trans (congrArg f (hF'.proj_map r))
  map_act r u := (congrArg F (hF'.map_act r u)).trans (hF.map_act _ u)
  map_smul g r := (congrArg F (hF'.map_smul g r)).trans (hF.map_smul _ _)

/-- Pull-back of classes is functorial. -/
theorem k0Map_k0Map (hF : IsBundleMap σ (τ.along φ) f F) (hf : IsProperMap f)
    (hF' : IsBundleMap ρ (σ.along ψ) f' F') (hf' : IsProperMap f') (x : equivariantK0 τ.action) :
    hF'.k0Map hf' (hF.k0Map hf x) = (isBundleMap_comp hF hF').k0Map (hf.comp hf') x := by
  have hunit (r : Unitization ℂ τ.sectionAlgebra) : hF'.unitMap hf' (hF.unitMap hf r) =
      (isBundleMap_comp hF hF').unitMap (hf.comp hf') r := by
    induction r using Unitization.ind with
    | inl_add_inr z s => ?_
    simp [IsBundleMap.unitMap, Unitization.algebraMap_eq_inl]
    rfl
  refine DFunLike.congr_fun (equivariantK0.hom_ext (φ := (hF'.k0Map hf').comp (hF.k0Map hf))
    (ψ := (isBundleMap_comp hF hF').k0Map (hf.comp hf')) fun e => ?_) x
  simp only [IsBundleMap.k0Map, AddMonoidHom.comp_apply, equivariantK0.restrict_of,
    equivariantK0.map_of]
  exact congrArg equivariantK0.of (EquivariantIdempotent.mk_congr
    (Matrix.ext fun i j => hunit (e.matrix i j)))

/-- Pull-back of classes along the identity is the identity. -/
theorem k0Map_id (hF : IsBundleMap τ (τ.along (ContinuousMonoidHom.id G)) (Along.mk _) (Along.mk _))
    (x : equivariantK0 τ.action) : hF.k0Map isProperMap_id x = x := by
  have hunit (r : Unitization ℂ τ.sectionAlgebra) : hF.unitMap isProperMap_id r = r := by
    induction r using Unitization.ind with
    | inl_add_inr z s => ?_
    simp [IsBundleMap.unitMap, Unitization.algebraMap_eq_inl]
    rfl
  refine DFunLike.congr_fun (equivariantK0.hom_ext (φ := hF.k0Map isProperMap_id)
    (ψ := AddMonoidHom.id _) fun e => ?_) x
  simp only [IsBundleMap.k0Map, AddMonoidHom.comp_apply, equivariantK0.restrict_of,
    equivariantK0.map_of]
  exact congrArg equivariantK0.of (EquivariantIdempotent.mk_congr
    (Matrix.ext fun i j => hunit (e.matrix i j)))

/-- The map as one along the homomorphism of groups. -/
theorem isBundleMapAlong_out (hF : IsBundleMap σ (τ.along φ) f F) :
    IsBundleMapAlong φ.toMonoidHom σ τ (fun y => (f y).out) (fun q => (F q).out) :=
  ⟨hF.continuous_map, hF.proj_map, hF.map_act, hF.map_smul⟩

/-- Pull-back of classes is the change of the group followed by the map of sections. -/
theorem k0Map_eq_pullClass (hF : IsBundleMap σ (τ.along φ) f F) (hf : IsProperMap f)
    (x : equivariantK0 τ.action) :
    hF.k0Map hf x = (isBundleMapAlong_out hF).pullClass hf φ.continuous x := by
  refine DFunLike.congr_fun (equivariantK0.hom_ext (φ := hF.k0Map hf)
    (ψ := (isBundleMapAlong_out hF).pullClass hf φ.continuous) fun e => ?_) x
  refine Eq.trans ?_ (restrictMap_of _ _ e).symm
  simp only [IsBundleMap.k0Map, AddMonoidHom.comp_apply, equivariantK0.restrict_of,
    equivariantK0.map_of]
  rfl

end Classes

section Degree

variable [IsTopologicalGroup G] [CompactSpace G] [IsTopologicalGroup G'] [CompactSpace G']
  [IsTopologicalGroup G''] [CompactSpace G'']

/-- **Pull-back is functorial**, in every degree. -/
theorem classMap_classMap (hF : IsBundleMap σ (τ.along φ) f F) (hf : IsProperMap f)
    (hF' : IsBundleMap ρ (σ.along ψ) f' F') (hf' : IsProperMap f') (d : ℕ)
    (x : τ.TwistedKDegree d) :
    hF'.classMap hf' d (hF.classMap hf d x) =
      (isBundleMap_comp hF hF').classMap (hf.comp hf') d x :=
  Subtype.ext (k0Map_k0Map (hF.suspension hf.continuous d) (hf.prodMap isProperMap_id)
    (hF'.suspension hf'.continuous d) (hf'.prodMap isProperMap_id) x.val)

/-- Pull-back along the identity is the identity, in every degree. -/
theorem classMap_id
    (hF : IsBundleMap τ (τ.along (ContinuousMonoidHom.id G)) (Along.mk _) (Along.mk _)) (d : ℕ)
    (x : τ.TwistedKDegree d) : hF.classMap isProperMap_id d x = x :=
  Subtype.ext (k0Map_id (τ := τ.suspension d) (hF.suspension continuous_id d) x.val)

omit [IsTopologicalGroup G] [CompactSpace G] [IsTopologicalGroup G'] [CompactSpace G'] in
/-- The map of the spaces of a map of twistings is equivariant. -/
theorem map_smul_of_isBundleMap (hF : IsBundleMap σ (τ.along φ) f F) (g : G') (y : Y) :
    (f (g • y)).out = φ g • (f y).out := by
  obtain ⟨q, rfl⟩ := σ.surjective_proj y
  have h := hF.proj_map (g • q)
  rw [σ.proj_smul, hF.map_smul, (τ.along φ).proj_smul, hF.proj_map] at h
  exact h.symm

/-- The comparison with the suspended groups of sections commutes with pull-back. -/
theorem twistedKDegreeEquiv_classMap [T2Space X] [T2Space Y] (hF : IsBundleMap σ (τ.along φ) f F)
    (hf : IsProperMap f) (d : ℕ) (x : τ.TwistedKDegree d) :
    σ.twistedKDegreeEquiv d (hF.classMap hf d x) = AlgAction.suspendedRestrict
      ((isBundleMapAlong_out hF).isEquivariant_pullback φ.continuous hf)
      ((isBundleMapAlong_out hF).continuous_pullback hf) (EuclideanSpace ℝ (Fin d))
      (τ.twistedKDegreeEquiv d x) :=
  (isBundleMapAlong_out hF).twistedKDegreeEquiv_pullClass hf (map_smul_of_isBundleMap hF)
    φ.continuous d x _ (k0Map_eq_pullClass (hF.suspension hf.continuous d)
      (hf.prodMap isProperMap_id) x.val)

/-- **Pull-back commutes with Bott periodicity.** -/
theorem classMap_periodicity [T2Space X] [T2Space Y] (hF : IsBundleMap σ (τ.along φ) f F)
    (hf : IsProperMap f) (d : ℕ) (x : τ.TwistedKDegree d) :
    hF.classMap hf (d + 2) (τ.twistedKDegreePeriodicity d x) =
      σ.twistedKDegreePeriodicity d (hF.classMap hf d x) := by
  refine (σ.twistedKDegreeEquiv (d + 2)).injective ?_
  refine (twistedKDegreeEquiv_classMap hF hf (d + 2) _).trans ?_
  refine Eq.trans ?_ (AddEquiv.apply_symm_apply (σ.twistedKDegreeEquiv (d + 2)) _).symm
  refine (congrArg _ (AddEquiv.apply_symm_apply (τ.twistedKDegreeEquiv (d + 2)) _)).trans ?_
  refine (AlgAction.suspendedRestrict_euclideanPeriodicity φ.continuous _ _ d _).symm.trans ?_
  exact congrArg _ (twistedKDegreeEquiv_classMap hF hf d x).symm

/-- Restriction along a composite is the composite of the restrictions, in every degree. -/
theorem alongClass_alongClass (φ : G' →ₜ* G) (ψ : G'' →ₜ* G') (d : ℕ) (x : τ.TwistedKDegree d) :
    (τ.along φ).alongClass ψ d (τ.alongClass φ d x) = τ.alongClass (φ.comp ψ) d x :=
  classMap_classMap _ isProperMap_id _ isProperMap_id d x

/-- Restriction along the identity is the identity, in every degree. -/
theorem alongClass_id (d : ℕ) (x : τ.TwistedKDegree d) :
    τ.alongClass (ContinuousMonoidHom.id G) d x = x :=
  classMap_id _ d x

end Degree

section Untwisted

variable [T2Space X] [T2Space Y] {v : Y → Along φ X}
  {V : (trivialProjectiveRep G' ℂ).Frames Y → Along φ ((trivialProjectiveRep G ℂ).Frames X)}

/-- The map of the one-point compactifications given by a proper map. -/
def compactified (hv : IsProperMap v) : C(OnePoint Y, OnePoint X) :=
  ⟨OnePoint.map fun y => (v y).out, OnePoint.continuous_map hv.continuous <| by
    rw [coclosedCompact_eq_cocompact, coclosedCompact_eq_cocompact]
    exact hasBasis_cocompact.tendsto_right_iff.2 fun C hC =>
      (hv.isCompact_preimage hC).compl_mem_cocompact⟩

/-- Functions composed with the map: this commutes with the actions. -/
theorem compactified_action
    (hV : IsBundleMap (trivialTwisting G' Y ℂ) ((trivialTwisting G X ℂ).along φ) v V)
    (hv : IsProperMap v) (g : G') (a : C(OnePoint X, ℂ)) :
    ContinuousMap.compRightAlgHom ℂ ℂ (compactified hv) (((onePointAction X
        (1 : G →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id).comp φ.toMonoidHom) g a) =
      onePointAction Y (1 : G' →* (ℂ →ₐ[ℂ] ℂ)) (fun _ => continuous_id) g
        (ContinuousMap.compRightAlgHom ℂ ℂ (compactified hv) a) := by
  refine ContinuousMap.ext fun z => ?_
  induction z using OnePoint.rec with
  | infty => rfl
  | coe w =>
    show a (((φ g)⁻¹ • (v w).out : X) : OnePoint X) = a (((v (g⁻¹ • w)).out : X) : OnePoint X)
    rw [map_smul_of_isBundleMap hV, map_inv]

/-- **The untwisted case**: on classes of matrices of functions on the compactifications, pull-back
is composition with the map of the spaces. -/
theorem map_scalarValues_k0Map
    (hV : IsBundleMap (trivialTwisting G' Y ℂ) ((trivialTwisting G X ℂ).along φ) v V)
    (hv : IsProperMap v) (x : equivariantK0 (trivialTwisting G X ℂ).action) :
    equivariantK0.map (scalarValues G' Y) scalarValues_action (hV.k0Map hv x) =
      equivariantK0.map (ContinuousMap.compRightAlgHom ℂ ℂ (compactified hv))
        (compactified_action hV hv) (equivariantK0.restrict φ
          (equivariantK0.map (scalarValues G X) scalarValues_action x)) := by
  have hframe (w : Y) : (V (unitFrame G' w)).out = unitFrame G (v w).out :=
    ((trivialTwisting G X ℂ).bijective_proj_of_finrank_eq_one (Module.finrank_self ℂ)).1
      (hV.proj_map (unitFrame G' w))
  have hunit (r : Unitization ℂ (trivialTwisting G X ℂ).sectionAlgebra) :
      scalarValues G' Y (hV.unitMap hv r) =
        ContinuousMap.compRightAlgHom ℂ ℂ (compactified hv) (scalarValues G X r) := by
    refine ContinuousMap.ext fun z => ?_
    induction z using OnePoint.rec with
    | infty =>
      show (hV.unitMap hv r).fst = r.fst
      simp [IsBundleMap.unitMap, Unitization.algebraMap_eq_inl]
    | coe w =>
      refine (scalarValues_coe _ w).trans (Eq.trans ?_ (scalarValues_coe r (v w).out).symm)
      rw [← hframe w]
      simp [IsBundleMap.unitMap, SpinorModule.evalAt, Unitization.lift_apply,
        Unitization.algebraMap_eq_inl]
      rfl
  refine DFunLike.congr_fun (equivariantK0.hom_ext
    (φ := (equivariantK0.map (scalarValues G' Y) scalarValues_action).comp (hV.k0Map hv))
    (ψ := ((equivariantK0.map (ContinuousMap.compRightAlgHom ℂ ℂ (compactified hv))
      (compactified_action hV hv)).comp (equivariantK0.restrict φ)).comp
        (equivariantK0.map (scalarValues G X) scalarValues_action)) fun e => ?_) x
  simp only [IsBundleMap.k0Map, AddMonoidHom.comp_apply, equivariantK0.restrict_of,
    equivariantK0.map_of]
  exact congrArg equivariantK0.of (EquivariantIdempotent.mk_congr
    (Matrix.ext fun i j => hunit (e.matrix i j)))

end Untwisted

end FurtherNotions.TwistedDegree

end
