/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.AlcoveVertexPart
import Canon.Lemmas.KTheory.FHT.PointConjugation
import Canon.Lemmas.KTheory.FHT.PointFrames
import Canon.Lemmas.KTheory.FHT.WallLaw

/-!
# The simple reflections on the classes of the origin

An element that induces a simple reflection fixes the origin of the torus, and the class of
splittings over it.  So, when classes of the origin are identified with the functions on the
weights by their weights, the translation by such an element moves them as the reflection moves
the weights.

## Main definitions

* `LieStrata.IsWeightMap`: classes over a point given by their weights.

## Main results

* `LieStrata.IsFactorFrame.eq_zero_of_mem_originCell`: the cell of the walls through the origin.
* `LieStrata.IsFactorFrame.exists_translatePull_originClass`: the law at the origin.
-/

open Topology Module LieAlgebra QuantumGroup Verlinde.AlcoveComplex KTheory
  KTheory.CompactOperatorBundle
open scoped Matrix.Norms.L2Operator ZeroAtInfty

noncomputable section

namespace LieStrata

/-- The classes `E` of a part over a point have, for the class of splittings `c` at the frame `q`,
the weights of their combinations. -/
def IsWeightMap {ι G X K P Δ X' P' J : Type*} {I : J → Type*} [Fintype ι] [Group G]
    [TopologicalSpace G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K]
    [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G X K P}
    [Group Δ] [TopologicalSpace Δ] [IsTopologicalGroup Δ] [CompactSpace Δ] [T2Space Δ]
    [TopologicalSpace X'] [MulAction Δ X'] [ContinuousSMul Δ X'] [TopologicalSpace P']
    [MulAction Δ P'] {τ' : CompactOperatorBundle Δ X' K P'} {a : (ι → ℝ) → G}
    (c : τ.SplittingClass a) (inc : Δ →* G) (F : P' → P) (σ : ((j : J) → I j → ℤ) → ι → ℤ)
    {S : SubMulAction Δ X'} [Subsingleton S] (q : τ'.frames S) {k m : ℕ} (hk : k = 2 * m)
    (E : ((∀ j, I j → ℤ) →₀ ℤ) → τ'.PartK S k) : Prop :=
  ∀ f, HasPointWeights a c inc (fun p => F p.1) q
    ((τ'.restrict S).pointEquiv q hk (E f)).1 (f.mapDomain σ)

namespace IsFactorFrame


-- the search for the actions on invariant parts passes through the instances of matrices
set_option synthInstance.maxHeartbeats 80000

variable {J : Type*} [Fintype J] [DecidableEq J] {I : J → Type*} [∀ j, Fintype (I j)]
  [∀ j, DecidableEq (I j)] {C : ∀ j, CartanDatum (I j)} {L : Type*} [LieRing L]
  [LieAlgebra ℂ L] [IsKilling ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L}
  {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {B : LieAlgebra.Basis (Σ j, I j) H}
  {θ : L →ₛₗ[starRingEnd ℂ] L} (h : IsFactorFrame (matrixSubmonoid G) φ C B θ)
  {K P : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K]
  [TopologicalSpace P] [MulAction G P]

include h

/-- All walls through the origin meet in the origin alone. -/
theorem eq_zero_of_mem_originCell {y : (Σ j, I j) → ℝ}
    (hy : y ∈ h.cellSet (Finset.univ.map originWalls)) : y = 0 := by
  refine h.toIsCompactFrame.alcoveSystem.eq_zero_of_simple fun q => ?_
  obtain ⟨j, i⟩ := q
  have hmem : (⟨j, some i⟩ : Σ j, Option (I j)) ∈ wallSet C y :=
    hy.2.symm ▸ Finset.mem_map.2 ⟨⟨j, i⟩, Finset.mem_univ _, rfl⟩
  rw [h.simple_eq]
  exact mem_wallSet.1 hmem

/-- The part of the origin cell is one point. -/
instance subsingleton_originCell : Subsingleton
    (h.toIsCompactFrame.torusImage (h.cellSet (Finset.univ.map (originWalls (I := I))))) :=
  ⟨fun ⟨_, a, ha, rfl⟩ ⟨_, b, hb, rfl⟩ => Subtype.ext (congrArg h.toIsCompactFrame.torusMap
    ((h.eq_zero_of_mem_originCell ha).trans (h.eq_zero_of_mem_originCell hb).symm))⟩

omit h [Fintype J] [∀ j, Fintype (I j)] [DecidableEq J] [∀ j, DecidableEq (I j)] [LieRing L] [LieAlgebra ℂ L] [IsKilling ℂ L]
  [FiniteDimensional ℂ L] in
/-- A map of the curried weights, on the weights. -/
theorem mapDomain_uncurry_mapDomain (u : (∀ j, I j → ℤ) → ∀ j, I j → ℤ)
    (f : (∀ j, I j → ℤ) →₀ ℤ) :
    (f.mapDomain u).mapDomain Sigma.uncurry =
      (f.mapDomain Sigma.uncurry).mapDomain fun ν => Sigma.uncurry (u (Sigma.curry ν)) := by
  rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  rfl

section

variable {τ : CompactOperatorBundle G (Conjugation G) K P}
  {Λ : ((Σ j, I j) → ℝ) → τ.SplittingClass h.toIsCompactFrame.torusElement}
  (hΛ : IsSplittingField (fun y => Conjugation.mk (h.toIsCompactFrame.torusElement y))
    Set.univ Λ)
  (hΛ₀ : ∀ (g : G) (A : ((Σ j, I j) → ℝ) ≃ₗ[ℝ] ((Σ j, I j) → ℝ))
    (hg : ∀ y, h.toIsCompactFrame.torusElement (A y) =
      g * h.toIsCompactFrame.torusElement y * g⁻¹)
    (hA : ∀ m : (Σ j, I j) → ℤ, ∃ m' : (Σ j, I j) → ℤ,
      A.symm (fun i => (m i : ℝ)) = fun i => (m' i : ℝ)),
    (∀ y, toMatrix G g * torusDir B φ y * (toMatrix G g).adjugate = torusDir B φ (A y)) →
      (Λ 0).map g A hg hA = Λ 0)
  {Δ X' P' : Type*} [Group Δ] [TopologicalSpace Δ] [IsTopologicalGroup Δ] [CompactSpace Δ]
  [T2Space Δ] [TopologicalSpace X'] [MulAction Δ X'] [ContinuousSMul Δ X'] [TopologicalSpace P']
  [MulAction Δ P'] {τ' : CompactOperatorBundle Δ X' K P'} {incT : Δ →* G}
  {g' : X' → Conjugation G} {F' : P' → P} (hbT : IsBundleMapAlong incT τ' τ g' F')
  (hincT : Continuous incT) (hinjT : Function.Injective incT)
  (hrangeT : Set.range incT = Set.range h.toIsCompactFrame.torusElement)
  {S' : SubMulAction Δ X'} [Subsingleton S']
  (hS' : ∀ u ∈ S', g' u = Conjugation.mk (h.toIsCompactFrame.torusElement 0))
  {ψ : Δ →* Δ} {f' : X' → X'} {F'' : P' → P'} (hb : IsBundleMapAlong ψ τ' τ' f' F'')
  (hψ : Continuous ψ) (hmaps : Set.MapsTo f' S' S')
  (hp : IsProperMap (hmaps.restrict f' (S' : Set X') (S' : Set X')))
  {j : J} {i : I j} {g : G}
  (hgA : ∀ y, toMatrix G g * torusDir B φ y * (toMatrix G g).adjugate =
    torusDir B φ (h.simpleReflection j i y))
  (hinc : ∀ d, incT (ψ d) = g * incT d * g⁻¹) (hF'' : ∀ p, F' (F'' p) = g • F' p)
  (q₀ : τ'.frames S') {k m : ℕ} (hk : k = 2 * m)
  {E : ((∀ j, I j → ℤ) →₀ ℤ) → τ'.PartK S' k}
  (hE : IsWeightMap (Λ 0) incT F' Sigma.uncurry q₀ hk E)

include hΛ hΛ₀ hbT hincT hinjT hrangeT hS' hgA hinc hF'' hE

set_option maxHeartbeats 800000 in
-- the groups of restricted twistings are large terms
/-- **A map over a simple reflection moves the classes of a point over the origin as the
reflection moves the weights.** -/
theorem pullK_eq_mapDomain_of_pointWeights (w : (∀ j, I j → ℤ) →₀ ℤ) :
    hb.pullK hψ hmaps hp k (E w) =
      E (w.mapDomain fun y => Function.update y j ((C j).simpleReflection i (y j))) := by
  have hg := h.toIsCompactFrame.torusElement_apply_eq hgA
  have hA := h.toIsCompactFrame.exists_symm_intCast (h.toIsCompactFrame.alcoveSystem.reflection_mem
    _ (h.toIsCompactFrame.alcoveSystem.simple_mem ⟨j, i⟩))
  have hF := hbT.isPointMap_restrict hincT hinjT hS'
  have hall : ∀ y, ∃ d, incT d = h.toIsCompactFrame.torusElement y := fun y =>
    Set.ext_iff.1 hrangeT _ |>.2 (Set.mem_range_self y)
  choose a₀ ha₀ using hall
  have hsurj : Function.Surjective a₀ := fun d =>
    ((Set.ext_iff.1 hrangeT _).1 (Set.mem_range_self d)).elim
      fun y hy => ⟨y, hinjT ((ha₀ y).trans hy)⟩
  refine ((τ'.restrict S').pointEquiv q₀ hk).injective (Subtype.ext ?_)
  obtain ⟨x₀, -, -, hx₀⟩ := h.exists_faceGroup_eq_range
  refine h.eq_of_hasPointWeights hF (hrangeT.trans hx₀.symm) q₀ hΛ (Subtype.prop _)
    (Subtype.prop _) ?_ (hE _)
  rw [mapDomain_uncurry_mapDomain]
  refine (hb.restrictParts hmaps).hasPointWeights_conj hψ hp hinc (hF'' q₀.1)
    (C₀ := Λ 0) (hg := hg) (hA := hA) (hΛ₀ g _ hg hA hgA) (fun ν y => ?_) hk
    (hF.hasPointWeights_frame hsurj ha₀ hk (hE w) _)
  have hupd : ∀ z : ∀ j, I j → ℤ, Function.update z j ((C j).simpleReflection i (z j)) =
      weylApply C (Pi.mulSingle j ⟨_, (C j).simpleReflectionEquiv_mem i⟩) z := fun z => by
    funext j'
    rcases eq_or_ne j' j with rfl | hne
    · simp [weylApply, CartanDatum.simpleReflectionEquiv_apply]
    · simp [weylApply, hne]
  rw [hupd, isWeylTranspose_reflection h j i, Sigma.uncurry_curry]

end

variable (τ : CompactOperatorBundle G (Conjugation G) K P)
  {Λ : ((Σ j, I j) → ℝ) → τ.SplittingClass h.toIsCompactFrame.torusElement}
  (hΛ : IsSplittingField (fun y => Conjugation.mk (h.toIsCompactFrame.torusElement y))
    Set.univ Λ)
  (hΛ₀ : ∀ (g : G) (A : ((Σ j, I j) → ℝ) ≃ₗ[ℝ] ((Σ j, I j) → ℝ))
    (hg : ∀ y, h.toIsCompactFrame.torusElement (A y) =
      g * h.toIsCompactFrame.torusElement y * g⁻¹)
    (hA : ∀ m : (Σ j, I j) → ℤ, ∃ m' : (Σ j, I j) → ℤ,
      A.symm (fun i => (m i : ℝ)) = fun i => (m' i : ℝ)),
    (∀ y, toMatrix G g * torusDir B φ y * (toMatrix G g).adjugate = torusDir B φ (A y)) →
      (Λ 0).map g A hg hA = Λ 0)

include hΛ hΛ₀

set_option maxHeartbeats 800000 in
-- the groups of restricted twistings are large terms
/-- **The law at the origin**: for a simple reflection there is a translation that moves the
classes of the origin as the reflection moves the weights. -/
theorem exists_translatePull_originClass
    (q₀ : (h.toIsCompactFrame.torusTwisting τ).frames
      (h.toIsCompactFrame.torusImage (h.cellSet (Finset.univ.map originWalls))))
    {k m : ℕ} (hk : k = 2 * m)
    {E : ((∀ j, I j → ℤ) →₀ ℤ) → (h.toIsCompactFrame.torusTwisting τ).PartK
      (h.toIsCompactFrame.torusImage (h.cellSet (Finset.univ.map originWalls))) k}
    (hE : IsWeightMap (Λ 0) h.toIsCompactFrame.torusGroup.subtype Subtype.val Sigma.uncurry q₀ hk E)
    (j : J) (i : I j) :
    ∃ (g : G) (hg : ∀ y, h.toIsCompactFrame.torusElement (h.simpleReflection j i y) =
        g * h.toIsCompactFrame.torusElement y * g⁻¹)
      (hw : (⟨j, some i⟩ : Σ j, Option (I j)) ∈ Finset.univ.map originWalls),
      ∀ f, h.toIsCompactFrame.translatePull τ hg (h.preimage_cell hw) k (E f) =
        E (f.mapDomain fun y => Function.update y j ((C j).simpleReflection i (y j))) := by
  obtain ⟨_, ⟨u, hu, rfl⟩, hgA⟩ := h.toIsCompactFrame.mem_torusNormalizer.1
    (h.toIsCompactFrame.alcoveSystem.reflection_mem _
      (h.toIsCompactFrame.alcoveSystem.simple_mem ⟨j, i⟩))
  have hg := h.toIsCompactFrame.torusElement_apply_eq (g := (⟨u, hu⟩ : G)) hgA
  have hw : (⟨j, some i⟩ : Σ j, Option (I j)) ∈ Finset.univ.map originWalls :=
    Finset.mem_map.2 ⟨⟨j, i⟩, Finset.mem_univ _, rfl⟩
  have e : h.toIsCompactFrame.translatePull τ hg (h.preimage_cell hw) k =
      (h.toIsCompactFrame.isBundleMapAlong_translateHomeomorph τ hg).pullK
        (h.toIsCompactFrame.continuous_conjHom _)
        (h.toIsCompactFrame.mapsTo_translateHomeomorph hg (h.preimage_cell hw))
        (isProperMap_restrict_homeomorph _ _
          (h.toIsCompactFrame.mem_of_translateHomeomorph_mem hg (h.preimage_cell hw))) k := rfl
  refine ⟨⟨u, hu⟩, hg, hw, fun f => (DFunLike.congr_fun e _).trans ?_⟩
  exact h.pullK_eq_mapDomain_of_pointWeights hΛ hΛ₀
    (τ' := h.toIsCompactFrame.torusTwisting τ) (incT := h.toIsCompactFrame.torusGroup.subtype)
    (g' := Subtype.val) (F' := Subtype.val)
    (S' := h.toIsCompactFrame.torusImage (h.cellSet (Finset.univ.map originWalls)))
    (h.toIsCompactFrame.isBundleMapAlong_torus τ)
    continuous_subtype_val Subtype.val_injective Subtype.range_coe
    (fun x hx => by
      obtain ⟨y, hy, rfl⟩ := hx
      rw [h.eq_zero_of_mem_originCell hy]
      rfl)
    (h.toIsCompactFrame.isBundleMapAlong_translateHomeomorph τ hg)
    (h.toIsCompactFrame.continuous_conjHom (h.toIsCompactFrame.conj_mem_torusGroup hg))
    (h.toIsCompactFrame.mapsTo_translateHomeomorph hg (h.preimage_cell hw))
    (isProperMap_restrict_homeomorph _ _
      (h.toIsCompactFrame.mem_of_translateHomeomorph_mem hg (h.preimage_cell hw)))
    (j := j) (i := i) (g := (⟨u, hu⟩ : G)) hgA (fun _ => rfl) (fun _ => rfl) q₀ hk (E := E) hE f

end IsFactorFrame

end LieStrata
