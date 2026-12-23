/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.AlcoveNormalForm
import Canon.Lemmas.KTheory.FHT.AlcoveWeights
import Canon.Lemmas.KTheory.FHT.OriginLaw
import Canon.Lemmas.KTheory.Sections.CellTransport

/-!
# The Weyl groups act with signs on the classes of the open alcove

The alcove maps onto a closed part of the torus, cell onto cell.  So a normal form of its cells
gives classes of their parts of the torus with signs as boundaries and with the weights at the
origin, and the simple reflections move the latter as they move the weights.  Hence the Weyl
groups act with their signs on the classes of the open alcove in the torus.

## Main definitions

* `LieStrata.IsFactorFrame.cellClass`: the classes of a cell of the alcove in the torus.

## Main results

* `LieStrata.IsFactorFrame.actsWithSigns_alcoveClass`: the signs.
-/

open Function Set Topology LieAlgebra QuantumGroup Verlinde.AlcoveComplex KTheory
  KTheory.CompactOperatorBundle
open scoped Matrix.Norms.L2Operator

set_option synthInstance.maxHeartbeats 80000

noncomputable section

namespace LieStrata

/-- Extension to a part with one point keeps weights. -/
theorem isWeightMap_pushK {ι G X K P Γ X₀ X₁ P₀ P₁ J : Type*} {I : J → Type*} [Fintype ι]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TopologicalSpace X]
    [MulAction G X] [ContinuousSMul G X] [T2Space X]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K]
    [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G X K P}
    [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ]
    [TopologicalSpace X₀] [MulAction Γ X₀] [ContinuousSMul Γ X₀] [T2Space X₀] [TopologicalSpace P₀]
    [MulAction Γ P₀] {τ₀ : CompactOperatorBundle Γ X₀ K P₀}
    [TopologicalSpace X₁] [MulAction Γ X₁] [ContinuousSMul Γ X₁] [TopologicalSpace P₁]
    [MulAction Γ P₁] {τ₁ : CompactOperatorBundle Γ X₁ K P₁} {a : (ι → ℝ) → G}
    {c : τ.SplittingClass a} {inc : Γ →* G} {f : X₁ → X₀} {F' : P₁ → P₀} {F : P₀ → P}
    {Fm : P₁ → P} (hb : IsBundleMap τ₁ τ₀ f F') (hF : ∀ p, F (F' p) = Fm p)
    {S : SubMulAction Γ X₀} {S' : SubMulAction Γ X₁} [Subsingleton S] [Subsingleton S']
    (h : Set.MapsTo f S' S)
    (ho : IsOpenEmbedding (h.restrict f (S' : Set X₁) (S : Set X₀))) (q : τ₁.frames S')
    (q₀ : τ₀.frames S) (hq₀ : q₀.1 = F' q.1) {k m : ℕ} (hk : k = 2 * m)
    {σ : ((j : J) → I j → ℤ) → ι → ℤ} {E : ((∀ j, I j → ℤ) →₀ ℤ) → τ₁.PartK S' k}
    (hw : HasPartWeights τ c inc Fm S' hk E fun w => w.mapDomain σ) :
    IsWeightMap c inc F σ q₀ hk fun w => hb.pushK h ho k (E w) := fun w => by
  have hFm : (fun p : τ₁.frames S' => F (F' p.1)) = fun p => Fm p.1 := funext fun p => hF p.1
  refine hb.hasPointWeights_pushK h ho (q := q) hq₀ hk (E w) (F := F) (C := c) ?_
  exact Eq.mpr (congrArg (fun z => HasPointWeights a c inc z q _ _) hFm) (hw ‹_› q w)

namespace IsFactorFrame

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

include h

omit [CompactSpace G] in
/-- The alcove lies in the torus. -/
theorem isEmbedding_alcoveTorus : IsEmbedding fun y : WithTrivialAction
      h.toIsCompactFrame.torusGroup h.toIsCompactFrame.alcoveSystem.alcove =>
    h.toIsCompactFrame.torusMap (y.out : (Σ j, I j) → ℝ) :=
  h.toIsCompactFrame.isClosedEmbedding_alcoveSlice.isEmbedding.codRestrict _
    fun _ => h.toIsCompactFrame.torusElement_mem _

omit [CompactSpace G] in
/-- A cell of the alcove covers its part of the torus. -/
theorem image_torusCell (Q : Finset (Σ j, Option (I j))) :
    (fun y : WithTrivialAction h.toIsCompactFrame.torusGroup
        h.toIsCompactFrame.alcoveSystem.alcove =>
      h.toIsCompactFrame.torusMap (y.out : (Σ j, I j) → ℝ)) ''
        (h.torusCell Q : Set (WithTrivialAction h.toIsCompactFrame.torusGroup
          h.toIsCompactFrame.alcoveSystem.alcove)) =
      (h.toIsCompactFrame.torusImage (h.cellSet Q) : Set h.toIsCompactFrame.torusPart) :=
  Subset.antisymm (fun _ ⟨_, hy, e⟩ => ⟨_, hy, e⟩)
    fun _ ⟨y, hy, e⟩ => ⟨WithTrivialAction.mk ⟨y, hy.1⟩, hy, e⟩

omit [CompactSpace G] in
/-- A cell of the alcove maps to its part of the torus. -/
theorem mapsTo_torusCell (Q : Finset (Σ j, Option (I j))) :
    MapsTo (fun y : WithTrivialAction h.toIsCompactFrame.torusGroup
        h.toIsCompactFrame.alcoveSystem.alcove =>
        h.toIsCompactFrame.torusMap (y.out : (Σ j, I j) → ℝ))
      (h.torusCell Q)
      (h.toIsCompactFrame.torusImage (h.cellSet Q) : Set h.toIsCompactFrame.torusPart) :=
  (isOpenEmbedding_restrict_image h.isEmbedding_alcoveTorus (h.image_torusCell Q)).fst

omit [CompactSpace G] in
/-- A cell of the alcove is open in its part of the torus. -/
theorem isOpenEmbedding_torusCell (Q : Finset (Σ j, Option (I j))) :
    IsOpenEmbedding ((h.mapsTo_torusCell Q).restrict _ _ _) :=
  (isOpenEmbedding_restrict_image h.isEmbedding_alcoveTorus (h.image_torusCell Q)).snd.1

variable (hb : IsBundleMapAlong h.toIsCompactFrame.torusGroup.subtype τ' τ
  h.toIsCompactFrame.alcoveSlice Fm)

include hb

/-- **The classes of a cell of the alcove in the torus.** -/
def cellClass (Q : Finset (Σ j, Option (I j))) (a : ℕ) :
    τ'.PartK (h.torusCell Q) a →+
      (h.toIsCompactFrame.torusTwisting τ).PartK (h.toIsCompactFrame.torusImage (h.cellSet Q)) a :=
  (h.isBundleMap_torusFrame hb).pushK (h.mapsTo_torusCell Q) (h.isOpenEmbedding_torusCell Q) a

set_option maxHeartbeats 800000 in
-- the parts of the torus are compared by unfolding long instance paths
omit [CompactSpace G] in
/-- The boundaries between cells in the torus. -/
private theorem cellBoundary_cellClass {Q : Finset (Σ j, Option (I j))} {i : Σ j, Option (I j)}
    (hi : i ∉ Q) (hr : IsCell (insert i Q)) (a : ℕ) (x : τ'.PartK (h.torusCell (insert i Q)) (a + 1)) :
    (h.toIsCompactFrame.torusTwisting τ).cellBoundary
        (fun Q => h.toIsCompactFrame.torusImage (h.cellSet Q)) a (insert i Q) Q
        (h.cellClass hb (insert i Q) (a + 1) x) =
      h.cellClass hb Q a (τ'.cellBoundary h.torusCell a (insert i Q) Q x) := by
  have := h.compactSpace_alcove
  have hf : IsEmbedding fun y : WithTrivialAction h.toIsCompactFrame.torusGroup
      h.toIsCompactFrame.alcoveSystem.alcove => (y.out : (Σ j, I j) → ℝ) :=
    h.isEmbedding_alcoveCoord
  have hcut := h.isCut_cell_facet (f := fun y : WithTrivialAction h.toIsCompactFrame.torusGroup
      h.toIsCompactFrame.alcoveSystem.alcove => (y.out : (Σ j, I j) → ℝ))
      h.toIsCompactFrame.alcoveCoord_smul hf hi hr
  have := h.locallyCompactSpace_cell_facet
    (f := fun y : WithTrivialAction h.toIsCompactFrame.torusGroup
      h.toIsCompactFrame.alcoveSystem.alcove => (y.out : (Σ j, I j) → ℝ))
    h.toIsCompactFrame.alcoveCoord_smul hf h.alcove_subset_range_out hi hr
  exact (h.isBundleMap_torusFrame hb).cellBoundary_pushK (C' := h.torusCell)
    (C := fun Q => h.toIsCompactFrame.torusImage (h.cellSet Q)) h.isEmbedding_alcoveTorus
    (h.image_torusCell _) (h.image_torusCell _) hcut _ _ _ _ a x

variable {Λ : ((Σ j, I j) → ℝ) → τ.SplittingClass h.toIsCompactFrame.torusElement}
  (hΛ : IsSplittingField (fun y => Conjugation.mk (h.toIsCompactFrame.torusElement y))
    Set.univ Λ)
  (hΛ₀ : ∀ (g : G) (A : ((Σ j, I j) → ℝ) ≃ₗ[ℝ] ((Σ j, I j) → ℝ))
    (hg : ∀ y, h.toIsCompactFrame.torusElement (A y) =
      g * h.toIsCompactFrame.torusElement y * g⁻¹)
    (hA : ∀ m : (Σ j, I j) → ℤ, ∃ m' : (Σ j, I j) → ℤ,
      A.symm (fun i => (m i : ℝ)) = fun i => (m' i : ℝ)),
    (∀ y, toMatrix G g * torusDir B φ y * (toMatrix G g).adjugate = torusDir B φ (A y)) →
      (Λ 0).map g A hg hA = Λ 0)
  {sg : Finset (Σ j, Option (I j)) → (Σ j, Option (I j)) → ℤ}
  {e : ∀ Q a, ((∀ j, I j → ℤ) →₀ ℤ) →+ τ'.PartK (h.torusCell Q) a}
  (hnf : h.IsAlcoveNormalForm Fm (Λ 0) sg e)

include hΛ hΛ₀ hnf

set_option maxHeartbeats 3200000 in
-- the parts of the torus are compared by unfolding long instance paths
/-- The simple reflections on the classes of the origin in the torus. -/
private theorem exists_translatePull_cellClass {a m : ℕ} (ha : a = 2 * m)
    (hN : ∑ j, Fintype.card (I j) ≤ a) (j : J) (i : I j) :
    ∃ (g : G) (hg : ∀ y, h.toIsCompactFrame.torusElement (h.simpleReflection j i y) =
        g * h.toIsCompactFrame.torusElement y * g⁻¹)
      (hw : (⟨j, some i⟩ : Σ j, Option (I j)) ∈ Finset.univ.map originWalls),
      ∀ f, h.toIsCompactFrame.translatePull τ hg (h.preimage_cell hw) a
          (h.cellClass hb (Finset.univ.map originWalls) a (e _ a f)) =
        h.cellClass hb (Finset.univ.map originWalls) a
          (e _ a (f.mapDomain fun y => Function.update y j ((C j).simpleReflection i (y j)))) := by
  have hz := h.facePoint_mem (isCell_map_simpleWall (Finset.univ : Finset (Σ j, I j)))
  obtain ⟨q, hq⟩ := τ'.surjective_proj (WithTrivialAction.mk
    (⟨_, hz.1⟩ : h.toIsCompactFrame.alcoveSystem.alcove))
  have hmem₀ : τ'.proj q ∈ h.torusCell (Finset.univ.map simpleWall) := by
    show (τ'.proj q).out.1 ∈ h.cellSet _
    rw [hq]
    exact hz
  obtain ⟨ε₀, hε₀, hw⟩ := hnf.origin
  suffices key : ∀ Q (_ : Q = Finset.univ.map originWalls) (_ : Q = Finset.univ.map simpleWall)
      [Subsingleton (h.torusCell Q)] [Subsingleton (h.toIsCompactFrame.torusImage (h.cellSet Q))],
      ∃ q₀, IsWeightMap (Λ 0) h.toIsCompactFrame.torusGroup.subtype Subtype.val Sigma.uncurry
        q₀ ha fun f => h.cellClass hb Q a (e Q a (ε₀ • f)) by
    have hsub : Subsingleton (h.torusCell (Finset.univ.map originWalls)) :=
      h.subsingleton_torusCell_origin
    obtain ⟨q₀, hE⟩ := key _ rfl (congrArg (fun u => Finset.univ.map u) (Embedding.ext fun _ => rfl))
    obtain ⟨g, hg, hmem, hlaw⟩ := h.exists_translatePull_originClass τ hΛ hΛ₀ q₀ ha hE j i
    refine ⟨g, hg, hmem, fun f => ?_⟩
    have key := congrArg (ε₀ • ·) (hlaw f)
    simpa only [map_zsmul, smul_smul, hε₀, one_zsmul] using key
  intro Q _ hQ _ _
  subst hQ
  let q' : τ'.frames (h.torusCell (Finset.univ.map simpleWall)) := ⟨q, hmem₀⟩
  refine ⟨⟨h.torusFrame hb q, ?_⟩, isWeightMap_pushK (h.isBundleMap_torusFrame hb) (fun _ => rfl)
    (h.mapsTo_torusCell _) (h.isOpenEmbedding_torusCell _) q' _ rfl ha (hw ha hN)⟩
  show (h.toIsCompactFrame.torusTwisting τ).proj (h.torusFrame hb q) ∈
    h.toIsCompactFrame.torusImage _
  rw [(h.isBundleMap_torusFrame hb).proj_map]
  exact h.mapsTo_torusCell _ hmem₀

set_option maxHeartbeats 800000 in
-- the parts of the torus are compared by unfolding long instance paths
/-- **The Weyl groups act with their signs on the classes of the open alcove in the torus**, for
a normal form of the cells whose classes of splittings at the origin are invariant. -/
theorem actsWithSigns_alcoveClass {d : ℕ}
    (hde : Even (d + ∑ j, Fintype.card (I j))) :
    h.ActsWithSigns τ ((h.alcoveClass hb d).comp (e ∅ d)) := by
  have hN : (Finset.univ.map (originWalls (I := I))).card = ∑ j, Fintype.card (I j) := by
    rw [Finset.card_map, Finset.card_univ, Fintype.card_sigma]
  have key := h.actsWithSigns_of_origin τ hnf.sign
    (E := fun Q a => (h.cellClass hb Q a).comp (e Q a))
    (fun Q i a hi hc h1 h2 m => (h.cellBoundary_cellClass hb hi hc a _).trans
      ((congrArg (h.cellClass hb Q a) (hnf.cellBoundary_eq Q i a hi hc h1 h2 m)).trans
        (map_zsmul _ _ _))) hde
    fun j i => by
      obtain ⟨m, hm⟩ := (show Even (d + (Finset.univ.map (originWalls (I := I))).card) by
        rwa [hN]).two_dvd
      exact h.exists_translatePull_cellClass hb hΛ hΛ₀ hnf hm (by omega) j i
  exact key

end IsFactorFrame

end LieStrata
