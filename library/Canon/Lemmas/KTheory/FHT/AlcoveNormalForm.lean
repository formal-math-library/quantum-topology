/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.AlcoveOrigin
import Canon.Lemmas.KTheory.FHT.ThetaTorus
import Canon.Lemmas.KTheory.FHT.TorusMonodromy

/-!
# The normal form of the cells over the alcove of the torus

The cells of the alcove, in a twisting that maps to that of the group, are identified with the
functions on the weights so that boundaries of facets are signs and the classes of the origin have,
up to one sign, these functions as weights along a field of splittings.  Then characters of the
torus translate the classes of every face through the origin, in particular of the open alcove.

## Main definitions

* `LieStrata.IsFactorFrame.IsAlcoveNormalForm`: the normal form.
* `KTheory.CompactOperatorBundle.HasPartWeights`: classes of a part with given weights.

## Main results

* `LieStrata.IsFactorFrame.IsAlcoveNormalForm.twistPart_apply`: the translations.
* `LieStrata.IsFactorFrame.subsingleton_torusCell_origin`: the vertex at the origin is a point.
-/

open Function Set Topology LieAlgebra QuantumGroup Verlinde.AlcoveComplex KTheory
  KTheory.CompactOperatorBundle
open scoped Matrix.Norms.L2Operator

set_option synthInstance.maxHeartbeats 80000

noncomputable section

namespace KTheory.CompactOperatorBundle

variable {G X H P : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [T2Space X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] (τ : CompactOperatorBundle G X H P)
  {ι : Type*} [DecidableEq ι] (C : Finset ι → SubMulAction G X)

omit [DecidableEq ι] in
/-- The boundary between cells commutes with multiplication by a character. -/
theorem cellBoundary_twistPart {ν : G →* ℂ} (hν : Continuous ν) (j : ℕ) (r c : Finset ι)
    (x : τ.PartK (C r) (j + 1)) :
    τ.cellBoundary C j r c (twistPart hν τ _ (j + 1) x) =
      twistPart hν τ _ j (τ.cellBoundary C j r c x) := by
  delta cellBoundary
  split
  next h =>
    have := h.2
    exact IsCut.boundary_twistPart hν _ j x
  next => exact (map_zero (twistPart hν τ _ j)).symm

section Weights

variable {K₁ X₁ Q : Type*} [Group K₁] [TopologicalSpace K₁] [IsTopologicalGroup K₁]
  [CompactSpace K₁] [T2Space K₁] [TopologicalSpace X₁] [MulAction K₁ X₁] [ContinuousSMul K₁ X₁]
  [TopologicalSpace Q] [MulAction K₁ Q] {τ₁ : CompactOperatorBundle K₁ X₁ H Q}

/-- The classes `t` of a part over one point have the weights `w f` for the class `Λ₀`. -/
def HasPartWeights {κ Φ : Type*} [Fintype κ] {a : (κ → ℝ) → G} (Λ₀ : τ.SplittingClass a)
    (inc : K₁ →* G) (Fm : Q → P) (S : SubMulAction K₁ X₁) {j m : ℕ} (hj : j = 2 * m)
    (t : Φ → τ₁.PartK S j) (w : Φ → (κ → ℤ) →₀ ℤ) : Prop :=
  ∀ (_ : Subsingleton S) (q₀ : τ₁.frames S) (f : Φ),
    HasPointWeights a Λ₀ inc (fun p => Fm p.1) q₀ ((τ₁.restrict S).pointEquiv q₀ hj (t f)).1 (w f)

variable {τ} [T2Space G] in
omit [T2Space X] [IsTopologicalGroup G] [CompactSpace G] in
/-- A character translates classes with given weights. -/
theorem HasPartWeights.twistPart_eq {κ Φ : Type*} [Fintype κ] [DecidableEq κ] {a : (κ → ℝ) → G}
    {Λ₀ : τ.SplittingClass a} {inc : K₁ →* G} {Fm : Q → P} {g : X₁ → X}
    {S : SubMulAction K₁ X₁} [Subsingleton S] {j m : ℕ} {hj : j = 2 * m} {t : Φ → τ₁.PartK S j}
    {w : Φ → (κ → ℤ) →₀ ℤ} (hw : HasPartWeights τ Λ₀ inc Fm S hj t w)
    (hb : IsBundleMapAlong inc τ₁ τ g Fm) (hinc : Continuous inc) (hinj : Function.Injective inc)
    (hne : (S : Set X₁).Nonempty) {c : X}
    (hS : ∀ u ∈ S, g u = c) (hc : Λ₀.point = c) (ha : Continuous a)
    (ha_add : ∀ z z', a (z + z') = a z * a z')
    (ha_int : ∀ m : κ → ℤ, a (fun i => (m i : ℝ)) = 1) (hrange : Set.range inc = Set.range a)
    {ℓ : κ → ℤ} {ν : K₁ →* ℂ} (hν : Continuous ν)
    (hνℓ : ∀ k z, inc k = a z → ν k = weightExp ℓ z) {f f' : Φ}
    (hff : w f' = (w f).mapDomain (· + ℓ)) : twistPart hν τ₁ S j (t f) = t f' := by
  obtain ⟨u, hu⟩ := hne
  obtain ⟨q, hq⟩ := τ₁.surjective_proj u
  let q₀ : τ₁.frames S := ⟨q, show τ₁.proj q ∈ S by rwa [hq]⟩
  exact (eq_twistPart_of_hasPointWeights (hb.isPointMap_restrict hinc hinj hS) ha ha_add ha_int
    hrange hc hν hνℓ hj q₀ _ _ (hw ‹_› q₀ f) (hff ▸ hw ‹_› q₀ f')).symm

end Weights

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

include h

/-- The cells of the alcove of the torus. -/
abbrev torusCell (Q : Finset (Σ j, Option (I j))) :
    SubMulAction h.toIsCompactFrame.torusGroup
      (WithTrivialAction h.toIsCompactFrame.torusGroup h.toIsCompactFrame.alcoveSystem.alcove) :=
  h.alcoveCell (f := fun y => (y.out : (Σ j, I j) → ℝ)) (fun _ _ => rfl) Q

omit [CompactSpace G] in
/-- Only the origin lies on all simple walls. -/
theorem eq_zero_of_mem_origin {y : (Σ j, I j) → ℝ}
    (hy : y ∈ h.cellSet (Finset.univ.map simpleWall)) : y = 0 :=
  h.wallCoord.injective ((funext fun k => (h.mem_cellSet_map_iff.1 hy).1 k (Finset.mem_univ k)).trans
    (map_zero h.wallCoord).symm)

omit [CompactSpace G] in
/-- The part of the vertex at the origin is a point. -/
theorem subsingleton_torusCell_origin :
    Subsingleton (h.torusCell (Finset.univ.map simpleWall)) :=
  ⟨fun x y => Subtype.ext (congrArg WithTrivialAction.mk (Subtype.ext
    ((h.eq_zero_of_mem_origin x.2).trans (h.eq_zero_of_mem_origin y.2).symm)))⟩

-- the parts of the torus are compared by unfolding long instance paths
set_option maxHeartbeats 800000 in
/-- **The normal form of the cells over the alcove of the torus**: `e` identifies each cell, in
the parity of its dimension and in high degrees, with the functions on the weights, the boundary
from a facet is the sign `sg`, and the classes of the origin have, up to one sign, these functions
as weights for the class `Λ₀` of splittings. -/
structure IsAlcoveNormalForm
    {τ' : CompactOperatorBundle h.toIsCompactFrame.torusGroup
      (WithTrivialAction h.toIsCompactFrame.torusGroup h.toIsCompactFrame.alcoveSystem.alcove) K P'}
    (Fm : P' → P) (Λ₀ : τ.SplittingClass h.toIsCompactFrame.torusElement)
    (sg : Finset (Σ j, Option (I j)) → (Σ j, Option (I j)) → ℤ)
    (e : ∀ Q a, ((∀ j, I j → ℤ) →₀ ℤ) →+ τ'.PartK (h.torusCell Q) a) : Prop where
  /-- The signs of the boundaries. -/
  sign : IsSign sg
  /-- The identifications are bijective. -/
  bijective : ∀ Q a, IsCell Q → ∑ j, Fintype.card (I j) ≤ a + (∑ j, Fintype.card (I j) - Q.card) →
    Even (a + (∑ j, Fintype.card (I j) - Q.card)) → Function.Bijective (e Q a)
  /-- The boundaries of facets are the signs. -/
  cellBoundary_eq : ∀ Q i a, i ∉ Q → IsCell (insert i Q) →
    ∑ j, Fintype.card (I j) ≤ a + (∑ j, Fintype.card (I j) - Q.card) →
    Even (a + (∑ j, Fintype.card (I j) - Q.card)) → ∀ m,
      τ'.cellBoundary h.torusCell a (insert i Q) Q (e (insert i Q) (a + 1) m) = sg Q i • e Q a m
  /-- The weights of the classes of the origin. -/
  origin : ∃ ε₀ : ℤ, ε₀ * ε₀ = 1 ∧ ∀ {a m' : ℕ} (hj : a = 2 * m'),
    ∑ j, Fintype.card (I j) ≤ a →
      HasPartWeights τ Λ₀ h.toIsCompactFrame.torusGroup.subtype Fm
        (h.torusCell (Finset.univ.map simpleWall)) hj
        (fun f => e (Finset.univ.map simpleWall) a (ε₀ • f)) fun f => f.mapDomain Sigma.uncurry

namespace IsAlcoveNormalForm

variable {τ' : CompactOperatorBundle h.toIsCompactFrame.torusGroup
    (WithTrivialAction h.toIsCompactFrame.torusGroup h.toIsCompactFrame.alcoveSystem.alcove) K P'}
  {Fm : P' → P}
  (hb : IsBundleMapAlong h.toIsCompactFrame.torusGroup.subtype τ' τ h.toIsCompactFrame.alcoveSlice
    Fm)
  {Λ₀ : τ.SplittingClass h.toIsCompactFrame.torusElement}
  (hΛ₀ : Λ₀.point = Conjugation.mk (h.toIsCompactFrame.torusElement 0))
  {sg : Finset (Σ j, Option (I j)) → (Σ j, Option (I j)) → ℤ}
  {e : ∀ Q a, ((∀ j, I j → ℤ) →₀ ℤ) →+ τ'.PartK (h.torusCell Q) a}
  (hnf : h.IsAlcoveNormalForm Fm Λ₀ sg e)
  {μ : (Σ j, I j) → ℤ} {ν : h.toIsCompactFrame.torusGroup →* ℂ} (hν : Continuous ν)
  (hνμ : ∀ (g : h.toIsCompactFrame.torusGroup) z,
    (g : G) = h.toIsCompactFrame.torusElement z → ν g = weightExp μ z)

include hb hΛ₀ hnf hνμ

-- the parts of the torus are compared by unfolding long instance paths
set_option maxHeartbeats 800000 in
omit [CompactSpace G] in
/-- Characters translate the classes of the origin. -/
private theorem twistPart_origin {a m' : ℕ} (hj : a = 2 * m')
    (ha : ∑ j, Fintype.card (I j) ≤ a) (f : (∀ j, I j → ℤ) →₀ ℤ) :
    twistPart hν τ' (h.torusCell (Finset.univ.map simpleWall)) a
        (e (Finset.univ.map simpleWall) a f) =
      e (Finset.univ.map simpleWall) a (f.mapDomain fun y j i => y j i + μ ⟨j, i⟩) := by
  have := h.subsingleton_torusCell_origin
  obtain ⟨ε₀, hε₀, hw⟩ := hnf.origin
  obtain ⟨z, hz, hzw⟩ := h.exists_wallSet_eq
    (isCell_map_simpleWall (Finset.univ : Finset (Σ j, I j)))
  have hne : (h.torusCell (Finset.univ.map simpleWall) :
      Set (WithTrivialAction h.toIsCompactFrame.torusGroup
        h.toIsCompactFrame.alcoveSystem.alcove)).Nonempty :=
    ⟨WithTrivialAction.mk (⟨z, hz⟩ : h.toIsCompactFrame.alcoveSystem.alcove),
      show z ∈ h.cellSet _ from ⟨hz, hzw⟩⟩
  have hS : ∀ u ∈ h.torusCell (Finset.univ.map simpleWall), h.toIsCompactFrame.alcoveSlice u =
      Conjugation.mk (h.toIsCompactFrame.torusElement 0) := fun u hu =>
    congrArg (fun y => Conjugation.mk (h.toIsCompactFrame.torusElement y)) (h.eq_zero_of_mem_origin hu)
  have hF := h.toIsCompactFrame
  have hw' := hw hj ha
  have key := HasPartWeights.twistPart_eq hw' hb continuous_subtype_val Subtype.val_injective
    hne hS hΛ₀ hF.continuous_torusElement hF.torusElement_add hF.torusElement_intCast
    Subtype.range_coe_subtype hν hνμ
    (f := f) (f' := f.mapDomain fun (y : ∀ j, I j → ℤ) j i => y j i + μ ⟨j, i⟩)
  specialize key (Finsupp.mapDomain_comp.symm.trans (Eq.trans
    (congrArg (Finsupp.mapDomain · f) (show _ = (· + μ) ∘ Sigma.uncurry from
      funext fun y => funext fun ⟨j, i⟩ => rfl))
    Finsupp.mapDomain_comp))
  have key' := congrArg (ε₀ • ·) key
  simp only [map_zsmul, smul_smul, hε₀, one_zsmul] at key'
  exact key'

-- the parts of the torus are compared by unfolding long instance paths
set_option maxHeartbeats 800000 in
omit [CompactSpace G] in
/-- **Characters of the torus translate the classes of the faces through the origin.** -/
theorem twistPart_apply (Z : Finset (Σ j, I j)) {a : ℕ}
    (ha : ∑ j, Fintype.card (I j) ≤ a + (∑ j, Fintype.card (I j) - Z.card))
    (hae : Even (a + (∑ j, Fintype.card (I j) - Z.card))) (f : (∀ j, I j → ℤ) →₀ ℤ) :
    twistPart hν τ' (h.torusCell (Z.map simpleWall)) a (e (Z.map simpleWall) a f) =
      e (Z.map simpleWall) a (f.mapDomain fun y j i => y j i + μ ⟨j, i⟩) := by
  generalize hk : Zᶜ.card = k
  induction k generalizing Z a f with
  | zero =>
    obtain rfl : Z = Finset.univ := (Finset.compl_eq_empty_iff Z).1 (Finset.card_eq_zero.1 hk)
    have hN : ∑ j, Fintype.card (I j) - (Finset.univ : Finset (Σ j, I j)).card = 0 := by
      rw [Finset.card_univ, Fintype.card_sigma, Nat.sub_self]
    rw [hN, add_zero] at ha hae
    obtain ⟨m', hm'⟩ := hae.two_dvd
    exact twistPart_origin h hb hΛ₀ hnf hν hνμ hm' ha f
  | succ k ih =>
    obtain ⟨i, hi⟩ : Zᶜ.Nonempty := Finset.card_pos.1 (by omega)
    rw [Finset.mem_compl] at hi
    have hZ : Z.card < ∑ j, Fintype.card (I j) := by
      rw [← Fintype.card_sigma, ← Finset.card_univ]
      exact Finset.card_lt_card (Finset.ssubset_univ_iff.2 fun e => hi (e ▸ Finset.mem_univ i))
    have hk' : (insert i Z)ᶜ.card = k := by
      rw [Finset.compl_insert, Finset.card_erase_of_mem (Finset.mem_compl.2 hi), hk]
      omega
    have hdeg : a + 1 + (∑ j, Fintype.card (I j) - (insert i Z).card) =
        a + (∑ j, Fintype.card (I j) - Z.card) := by
      rw [Finset.card_insert_of_notMem hi]
      omega
    have hi' : simpleWall i ∉ Z.map simpleWall := fun e => hi ((Finset.mem_map' simpleWall).1 e)
    have hins : (insert i Z).map simpleWall = insert (simpleWall i) (Z.map simpleWall) :=
      Finset.map_insert _ _ _
    have hcell : IsCell (insert (simpleWall i) (Z.map simpleWall)) :=
      hins ▸ isCell_map_simpleWall (insert i Z)
    set Q := Z.map simpleWall with hQ
    have hstep : ∀ g, τ'.cellBoundary h.torusCell a ((insert i Z).map simpleWall) Q
        (e ((insert i Z).map simpleWall) (a + 1) g) = sg Q (simpleWall i) • e Q a g := by
      rw [hins]
      exact hnf.cellBoundary_eq Q (simpleWall i) a hi' hcell
        (by rwa [Finset.card_map]) (by rwa [Finset.card_map])
    have hs := hnf.sign.mul_self Q (simpleWall i)
    have hsolve : ∀ g, e Q a g = sg Q (simpleWall i) • τ'.cellBoundary h.torusCell a
        ((insert i Z).map simpleWall) Q (e ((insert i Z).map simpleWall) (a + 1) g) := fun g => by
      rw [hstep, smul_smul, hs, one_zsmul]
    rw [hsolve f, map_zsmul, ← cellBoundary_twistPart τ' h.torusCell hν a _ _,
      ih (insert i Z) (hdeg.symm ▸ ha) (hdeg.symm ▸ hae) f hk', ← hsolve]

end IsAlcoveNormalForm

end LieStrata.IsFactorFrame
