/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Sections.Disjoint
import Canon.Lemmas.KTheory.Sections.Skeleta

/-!
# The groups over a layer

A layer of a filtration is locally compact, and when finitely many invariant parts that are open
in it partition it, its suspended groups are the products of those of the parts.

## Main results

* `KTheory.CompactOperatorBundle.locallyCompactSpace_stratum`: strata are locally compact.
* `KTheory.CompactOperatorBundle.layerEquiv`: the decomposition of the groups of a layer.
* `KTheory.CompactOperatorBundle.layerEquiv_apply`: it is given by restriction.
-/

open Topology
open scoped ZeroAtInfty
open ZeroAtInftyContinuousMap

noncomputable section

namespace KTheory.CompactOperatorBundle

variable {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X]

/-- A stratum of a filtration by closed parts is locally compact. -/
theorem locallyCompactSpace_stratum [T2Space X] [LocallyCompactSpace X]
    {F : ℕ → SubMulAction G X} (hclosed : ∀ p, IsClosed (F p : Set X)) (p : ℕ) :
    LocallyCompactSpace (stratum F p) :=
  have : LocallyCompactSpace (F p) := (hclosed p).locallyCompactSpace
  (isOpenEmbedding_stratum hclosed p).locallyCompactSpace

variable {T : SubMulAction G X} {ι : Type*} (S : ι → SubMulAction G X)

/-- An invariant part as a part of a layer. -/
def layerPart (T : SubMulAction G X) (i : ι) : SubMulAction G T where
  carrier := Subtype.val ⁻¹' (S i : Set X)
  smul_mem' g _ hx := (S i).smul_mem g hx

variable {S} (hsub : ∀ i, (S i : Set X) ⊆ T) (hcover : (T : Set X) ⊆ ⋃ i, (S i : Set X))
  (hdisj : Pairwise fun i j => Disjoint (S i : Set X) (S j))

/-- A part of a layer as a space is the part. -/
def layerPartHomeomorph (i : ι) : S i ≃ₜ layerPart S T i where
  toFun x := ⟨⟨x.1, hsub i x.2⟩, x.2⟩
  invFun x := ⟨x.1.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

omit [TopologicalSpace X] in
include hcover in
/-- The parts cover the layer. -/
theorem iUnion_layerPart : ⋃ i, (layerPart S T i : Set T) = Set.univ :=
  Set.eq_univ_of_forall fun x => by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hcover x.2)
    exact Set.mem_iUnion.2 ⟨i, hi⟩

omit [TopologicalSpace X] in
include hdisj in
/-- The parts of the layer are disjoint. -/
theorem pairwise_disjoint_layerPart :
    Pairwise fun i j => Disjoint (layerPart S T i : Set T) (layerPart S T j) :=
  fun _ _ hij => (hdisj hij).preimage Subtype.val

variable [TopologicalSpace G] [ContinuousSMul G X] [T2Space X] [IsTopologicalGroup G]
  [CompactSpace G] {H P : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction G P] (τ : CompactOperatorBundle G X H P)

omit [T2Space X] [IsTopologicalGroup G] [CompactSpace G] in
/-- The twisting over a part is the twisting over the part of the layer. -/
theorem isBundleMap_layerPart (i : ι) :
    IsBundleMap (τ.restrict (S i)) ((τ.restrict T).restrict (layerPart S T i))
      (layerPartHomeomorph hsub i) (fun p => ⟨⟨p.1, hsub i p.2⟩, p.2⟩) :=
  ⟨(continuous_subtype_val.subtype_mk _).subtype_mk _, fun _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl⟩

variable [Finite ι] [LocallyCompactSpace T]
  (hopen : ∀ i, IsOpen (layerPart S T i : Set T)) (Y : Type*) [TopologicalSpace Y]
  [LocallyCompactSpace Y] [T2Space Y] [ParacompactSpace Y]

/-- **The suspended groups of a layer are the products of those of its parts.** -/
def layerEquiv : ((τ.restrict T).sectionsAction.zeroAtInfty Y).k0 ≃+
    ∀ i, ((τ.restrict (S i)).sectionsAction.zeroAtInfty Y).k0 :=
  (AddEquiv.ofBijective _ ((τ.restrict T).bijective_suspendedRestrictPi hopen
    (iUnion_layerPart hcover) (pairwise_disjoint_layerPart hdisj) Y
    (isClosed_of_disjoint_cover hopen (iUnion_layerPart hcover)
      (pairwise_disjoint_layerPart hdisj)))).trans
    (AddEquiv.piCongrRight fun i =>
      IsBundleMap.suspendedK0EquivOfHomeomorph (isBundleMap_layerPart hsub τ i) Y)

omit [T2Space X] [IsTopologicalGroup G] [CompactSpace G] [Finite ι] [LocallyCompactSpace T]
  [TopologicalSpace G] [ContinuousSMul G X] in
include hopen hcover hdisj in
/-- The inclusion of a part in the layer is proper. -/
theorem isProperMap_layerInclusion (i : ι) :
    IsProperMap fun x : S i => (⟨x.1, hsub i x.2⟩ : T) :=
  ((isClosed_of_disjoint_cover hopen (iUnion_layerPart hcover)
    (pairwise_disjoint_layerPart hdisj) i).isClosedEmbedding_subtypeVal.isProperMap).comp
      (layerPartHomeomorph hsub i).isProperMap

/-- The decomposition of a layer is given by restriction. -/
theorem layerEquiv_apply (x : ((τ.restrict T).sectionsAction.zeroAtInfty Y).k0) (i : ι) :
    layerEquiv hsub hcover hdisj τ hopen Y x i =
      AlgAction.k0Map
        (mapValues Y ((τ.isBundleMap_restrict_inclusion (S i) (hsub i)).pullback
          (isProperMap_layerInclusion hsub hcover hdisj hopen i))
          ((τ.isBundleMap_restrict_inclusion (S i) (hsub i)).continuous_pullback _))
        (AlgAction.IsEquivariant.mapValues
          ((τ.isBundleMap_restrict_inclusion (S i) (hsub i)).isEquivariant_pullback _)
          ((τ.isBundleMap_restrict_inclusion (S i) (hsub i)).continuous_pullback _)) x :=
  (AlgAction.k0Map_k0Map _ _ x).trans (AlgAction.k0Map_congr _ _
    (fun _ => ZeroAtInftyContinuousMap.ext fun _ => Sections.ext fun _ => rfl) x)

end KTheory.CompactOperatorBundle
