/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.AlcoveNormalForm
import Canon.Lemmas.KTheory.FHT.TorusAlcove

/-!
# The classes of the open alcove in normal form that die on the torus

In the normal form of the cells over the alcove of the torus the classes of the open alcove are the
functions on the weights, translated by the characters of the torus.  The alcove maps its open
cell homeomorphically to the torus, so the same holds of their images there, and those that vanish
on the whole torus are the relations of the translations by the monodromies.

## Main results

* `LieStrata.IsFactorFrame.IsAlcoveNormalForm.mem_translationRelations_of_pushTop`: the kernel.
-/

open Function Set Topology LieAlgebra QuantumGroup Verlinde.AlcoveComplex KTheory
  KTheory.CompactOperatorBundle
open scoped Matrix.Norms.L2Operator

set_option synthInstance.maxHeartbeats 80000

noncomputable section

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

-- the parts of the alcove and of the torus are compared by unfolding long instance paths, and the
-- linter of section variables does not terminate on the terms of these groups
set_option linter.unusedSectionVars false in
set_option maxHeartbeats 800000 in
/-- **The classes of the open alcove of a normal form that die on the torus** are relations of the
translations by the monodromies. -/
theorem IsAlcoveNormalForm.mem_translationRelations_of_pushTop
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
    {ℓ : (Σ j, I j) → (Σ j, I j) → ℤ}
    (hℓ : ∀ y, τ.HasLoopMonodromy h.toIsCompactFrame.torusElement
      (fun s => Conjugation.mk (h.toIsCompactFrame.torusElement (Pi.single y s)))
      fun y' => (ℓ y y' : ℝ))
    {k : J → ℤ} (hk : ∀ j, ∑ y, wallCoroot C ⟨j, none⟩ y • ℓ y =
      Function.extend (Sigma.mk j) (k j • (C j).toWeight (C j).highestRoot) 0)
    (hind : LinearIndependent ℤ ℓ)
    {sg : Finset (Σ j, Option (I j)) → (Σ j, Option (I j)) → ℤ}
    {e : ∀ Q a, ((∀ j, I j → ℤ) →₀ ℤ) →+ τ'.PartK (h.torusCell Q) a}
    (hnf : h.IsAlcoveNormalForm Fm (Λ 0) sg e) {d m' : ℕ}
    (hd : Fintype.card (Σ j, I j) ≤ d) (hm : d + Fintype.card (Σ j, I j) = 2 * m')
    (g : (∀ j, I j → ℤ) →₀ ℤ)
    (hg : (h.toIsCompactFrame.torusTwisting τ).pushTop
      (h.toIsCompactFrame.isOpen_torusImage h.isOpen_cellSet_empty) d
      (h.alcoveClass hb d (e ∅ d g)) = 0) :
    g ∈ translationRelations (Set.range fun x j i => ℓ x ⟨j, i⟩) := by
  have ho := h.isOpenEmbedding_alcoveTorus
  have hb₁ := h.isBundleMap_torusFrame hb
  have hA : Bijective (h.alcoveClass hb d) :=
    hb₁.bijective_pushK h.mapsTo_alcoveTorus ho.1 ho.2 d
  have hcard : ∑ j, Fintype.card (I j) = Fintype.card (Σ j, I j) := Fintype.card_sigma.symm
  have hN : ∑ j, Fintype.card (I j) - (∅ : Finset (Σ j, Option (I j))).card =
      Fintype.card (Σ j, I j) := by rw [Finset.card_empty, Nat.sub_zero, hcard]
  have he : Bijective (e ∅ d) :=
    hnf.bijective ∅ d (isCell_iff.2 fun _ => ⟨none, Finset.notMem_empty _⟩)
      (by rw [hN, hcard]; omega) (by rw [hN]; exact ⟨m', by omega⟩)
  have hpoint : (Λ 0).point = Conjugation.mk (h.toIsCompactFrame.torusElement 0) :=
    hΛ.point_eq 0 trivial
  refine (h.pushTop_openAlcove_eq_zero_iff hΛ hΛ₀ hℓ hk hind hd hm
    ((h.alcoveClass hb d).comp (e ∅ d)) (hA.comp he) (fun μ ν hν hνμ f => ?_) g).1 hg
  refine (hb₁.pushK_twistPart hν h.mapsTo_alcoveTorus ho.1 d (e ∅ d f)).symm.trans
    (congrArg (h.alcoveClass hb d) ?_)
  have key := IsAlcoveNormalForm.twistPart_apply h hb hpoint hnf hν hνμ (∅ : Finset (Σ j, I j)) (a := d)
    (by rw [Finset.card_empty, Nat.sub_zero, hcard]; omega)
    (by rw [Finset.card_empty, Nat.sub_zero, hcard]; exact ⟨m', by omega⟩) f
  exact key

end LieStrata.IsFactorFrame

end
