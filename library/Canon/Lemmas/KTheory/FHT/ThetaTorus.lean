/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.AlcoveLayers
import Canon.Lemmas.KTheory.FHT.PointRestrict
import Canon.Lemmas.KTheory.FHT.StarSum
import Canon.Lemmas.KTheory.Sections.CellDecomposition

/-!
# The classes of the open stratum on the torus from the cell of the open alcove

The alcove maps to the torus by the coordinates, and the cell of the open alcove homeomorphically
onto the part of the torus of these coordinates.  So a class of the open stratum whose pull-back
to that cell has coordinates `f` restricts to the torus as the extension by zero of the class of
the antisymmetrisation of `f`.

## Main definitions

* `LieStrata.IsFactorFrame.torusFrame`: the frames over the alcove as frames over the torus.
* `LieStrata.IsFactorFrame.alcoveClass`: the classes of the open alcove in the torus.

## Main results

* `LieStrata.IsFactorFrame.restrictTop_pushK_eq_antisymmetrization`: the restriction to the torus.
* `KTheory.CompactOperatorBundle.cellProj_preimagePullK`: components of restricted classes.
-/

open Function Set Topology LieAlgebra QuantumGroup Verlinde.AlcoveComplex KTheory
  KTheory.CompactOperatorBundle
open scoped Matrix.Norms.L2Operator

set_option synthInstance.maxHeartbeats 80000

noncomputable section

namespace KTheory.CompactOperatorBundle

variable {G K X X' H P P' : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace X'] [MulAction K X'] [ContinuousSMul K X'] [T2Space X']
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace P'] [MulAction K P']
  {τ : CompactOperatorBundle G X H P} {τ' : CompactOperatorBundle K X' H P'} {φ : K →* G}
  {f : X' → X} {Fm : P' → P} {ι : Type*} (C : Finset ι → SubMulAction K X')

omit [T2Space X'] in
/-- **The component of a restricted class** is the pull-back to the cell. -/
theorem cellProj_preimagePullK [DecidableEq ι] (hb : IsBundleMapAlong φ τ' τ f Fm)
    (hφ : Continuous φ) (hf : IsProperMap f) {F : ℕ → SubMulAction K X'} {p : ℕ}
    {S : SubMulAction G X} (h : (stratum F p : Set X') = f ⁻¹' (S : Set X)) (c : Finset ι)
    (hsub : (C c : Set X') ⊆ stratum F p) (hp : IsProperMap (Set.inclusion hsub))
    (hm : MapsTo f (C c) S) (hmp : IsProperMap (hm.restrict f (C c : Set X') (S : Set X))) (j : ℕ)
    (x : τ.PartK S j) :
    τ'.cellProj F C p j c (hb.preimagePullK hφ hf h j x) = hb.pullK hφ hm hmp j x := by
  delta cellProj IsBundleMapAlong.preimagePullK
  rw [dif_pos ⟨hsub, hp⟩]
  refine ((τ'.isBundleMap_id.pullK_isBundleMapAlong_id hsub hp j _).symm.trans ?_)
  exact hb.pullK_pullK τ'.isBundleMap_id.isBundleMapAlong_id hφ continuous_id _ _ _ hp hmp j x

end KTheory.CompactOperatorBundle

namespace LieStrata.IsFactorFrame

variable {J : Type*} [Fintype J] [DecidableEq J] {I : J → Type*} [∀ j, Fintype (I j)]
  [∀ j, DecidableEq (I j)] {C : ∀ j, CartanDatum (I j)} {L : Type*} [LieRing L]
  [LieAlgebra ℂ L] [IsKilling ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L}
  {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {B : LieAlgebra.Basis (Σ j, I j) H}
  {θ : L →ₛₗ[starRingEnd ℂ] L} (h : IsFactorFrame (matrixSubmonoid G) φ C B θ) [CompactSpace G]
  {K P P' : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [CompleteSpace K] [Nontrivial K] [TopologicalSpace P] [MulAction G P] [TopologicalSpace P']
  [MulAction h.toIsCompactFrame.torusGroup P']
  {τ : CompactOperatorBundle G (Conjugation G) K P}
  {τ' : CompactOperatorBundle h.toIsCompactFrame.torusGroup
    (WithTrivialAction h.toIsCompactFrame.torusGroup h.toIsCompactFrame.alcoveSystem.alcove) K P'}
  {Fm : P' → P}
  (hb : IsBundleMapAlong h.toIsCompactFrame.torusGroup.subtype τ' τ h.toIsCompactFrame.alcoveSlice
    Fm)

include h hb

/-- The frames over the alcove as frames over the torus. -/
def torusFrame (q : P') : (τ.onSubgroup h.toIsCompactFrame.torusGroup).frames
    h.toIsCompactFrame.torusPart :=
  ⟨Fm q, show τ.proj (Fm q) ∈ h.toIsCompactFrame.torusPart by
    rw [hb.proj_map]
    exact h.toIsCompactFrame.torusElement_mem _⟩

omit [CompactSpace G] in
/-- The alcove maps to the torus as a map of twistings. -/
theorem isBundleMap_torusFrame :
    IsBundleMap τ' (h.toIsCompactFrame.torusTwisting τ)
      (fun y => h.toIsCompactFrame.torusMap (y.out : (Σ j, I j) → ℝ)) (h.torusFrame hb) :=
  ⟨hb.continuous_map.subtype_mk _, fun q => Subtype.ext (hb.proj_map q),
    fun q u => Subtype.ext (hb.map_act q u), fun k q => Subtype.ext (hb.map_smul k q)⟩

omit hb [CompactSpace G] in
/-- The cell of the open alcove maps to the open alcove in the torus. -/
theorem mapsTo_alcoveTorus :
    MapsTo (fun y : WithTrivialAction h.toIsCompactFrame.torusGroup
        h.toIsCompactFrame.alcoveSystem.alcove =>
        h.toIsCompactFrame.torusMap (y.out : (Σ j, I j) → ℝ))
      (h.toIsCompactFrame.alcovePart (h.cellSet ∅))
      (h.toIsCompactFrame.torusImage (h.cellSet ∅) : Set h.toIsCompactFrame.torusPart) :=
  fun y hy => ⟨(y.out : (Σ j, I j) → ℝ), hy, rfl⟩

omit hb [CompactSpace G] in
/-- The cell of the open alcove maps homeomorphically onto its part of the torus. -/
theorem isOpenEmbedding_alcoveTorus :
    IsOpenEmbedding ((h.mapsTo_alcoveTorus).restrict _ _ _) ∧
      Surjective ((h.mapsTo_alcoveTorus).restrict _ _ _) := by
  have hs : Surjective ((h.mapsTo_alcoveTorus).restrict _ _ _) := by
    rintro ⟨_, y, hy, rfl⟩
    exact ⟨⟨WithTrivialAction.mk ⟨y, hy.1⟩, hy⟩, rfl⟩
  have hi : Injective ((h.mapsTo_alcoveTorus).restrict _ _ _) := fun y z e =>
    Subtype.ext (h.toIsCompactFrame.isClosedEmbedding_alcoveSlice.injective
      (congrArg (fun t => (Subtype.val (Subtype.val t) : Conjugation G)) e))
  refine ⟨IsOpenEmbedding.of_continuous_injective_isOpenMap
    ((h.toIsCompactFrame.continuous_torusMap.comp (continuous_subtype_val.comp
      continuous_subtype_val)).subtype_mk _) hi fun U hU => ?_, hs⟩
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hU
  obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.1 hV
  refine isOpen_induced_iff.2 ⟨h.toIsCompactFrame.torusMap '' (W ∩ h.cellSet ∅),
    h.toIsCompactFrame.isOpenQuotientMap_torusMap.isOpenMap _
      (hW.inter h.isOpen_cellSet_empty), Set.ext fun z => ⟨?_, ?_⟩⟩
  · rintro ⟨y, ⟨hyW, hy⟩, hyz⟩
    exact ⟨⟨WithTrivialAction.mk ⟨y, hy.1⟩, hy⟩, hyW, Subtype.ext hyz⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, ⟨hy, y.2⟩, rfl⟩

/-- **The classes of the open alcove in the torus.** -/
def alcoveClass (d : ℕ) : τ'.PartK (h.toIsCompactFrame.alcovePart (h.cellSet ∅)) d →+
    (h.toIsCompactFrame.torusTwisting τ).PartK
      (h.toIsCompactFrame.torusImage (h.cellSet ∅)) d :=
  (h.isBundleMap_torusFrame hb).pushK h.mapsTo_alcoveTorus h.isOpenEmbedding_alcoveTorus.1 d

/-- A class of the open stratum restricts to the open alcove in the torus as its pull-back to the
cell does. -/
theorem restrictAlcove_eq_alcoveClass (d : ℕ) (x : τ.PartK h.openStratum d)
    (hm : MapsTo h.toIsCompactFrame.alcoveSlice (h.toIsCompactFrame.alcovePart (h.cellSet ∅))
      (h.openStratum : Set (Conjugation G)))
    (hp : IsProperMap (hm.restrict _ _ _)) :
    h.restrictAlcove τ d x =
      h.alcoveClass hb d (hb.pullK (continuous_subgroupSubtype _) hm hp d x) := by
  have ho := h.isOpenEmbedding_alcoveTorus
  have hb₁ := h.isBundleMap_torusFrame hb
  have hp₁ : IsProperMap ((h.mapsTo_alcoveTorus).restrict _ _ _) :=
    (ho.1.isEmbedding.toHomeomorphOfSurjective ho.2).isProperMap
  have e : hb₁.pullK h.mapsTo_alcoveTorus hp₁ d (h.restrictAlcove τ d x) =
      hb.pullK (continuous_subgroupSubtype _) hm hp d x := by
    refine (hb₁.pullK_isBundleMapAlong_id h.mapsTo_alcoveTorus hp₁ d _).symm.trans ?_
    exact (h.toIsCompactFrame.isBundleMapAlong_torus τ).pullK_pullK hb₁.isBundleMapAlong_id
      continuous_subtype_val continuous_id _ _ _ hp₁ hp d x
  exact ((hb₁.pushK_pullK h.mapsTo_alcoveTorus ho.1 ho.2 hp₁ d _).symm.trans
    (congrArg (hb₁.pushK h.mapsTo_alcoveTorus ho.1 d) e))

-- the parts of the group and of the torus are compared by unfolding
set_option maxHeartbeats 800000 in
/-- **The restriction to the torus of a class of the open stratum**, from its coordinates on the
cell of the open alcove. -/
theorem restrictTop_pushK_eq_antisymmetrization {d : ℕ}
    (e : ((∀ j, I j → ℤ) →₀ ℤ) →+ τ'.PartK (h.toIsCompactFrame.alcovePart (h.cellSet ∅)) d)
    (hsign : h.ActsWithSigns τ ((h.alcoveClass hb d).comp e))
    {S : SubMulAction G (Conjugation G)} (hS : (S : Set (Conjugation G)) = h.openStratum)
    (hST : (S : Set (Conjugation G)) ⊆ (⊤ : SubMulAction G (Conjugation G)))
    (ho : IsOpenEmbedding (Set.inclusion hST))
    (hm : MapsTo h.toIsCompactFrame.alcoveSlice (h.toIsCompactFrame.alcovePart (h.cellSet ∅))
      (S : Set (Conjugation G)))
    (hp : IsProperMap (hm.restrict _ _ _)) (x : τ.PartK S d) (f : (∀ j, I j → ℤ) →₀ ℤ)
    (hx : hb.pullK (continuous_subgroupSubtype _) hm hp d x = e f) :
    h.toIsCompactFrame.restrictTop τ d (τ.isBundleMap_id.pushK hST ho d x) =
      (h.toIsCompactFrame.torusTwisting τ).pushTop
        (h.toIsCompactFrame.isOpen_torusImage h.isOpen_cellSet_empty) d
        (h.alcoveClass hb d (e (antisymmetrization C f))) := by
  obtain rfl : S = h.openStratum := SetLike.coe_injective hS
  exact h.restrictTop_pushTop_eq_antisymmetrization τ ((h.alcoveClass hb d).comp e) hsign x f
    ((h.restrictAlcove_eq_alcoveClass hb d x hm hp).trans (congrArg _ hx))

end LieStrata.IsFactorFrame
