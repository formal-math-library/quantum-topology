/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.ThomRestrict
import Canon.Lemmas.KTheory.FHT.TubeProduct

/-!
# Pontryagin products are determined on a torus

Two Pontryagin products of the same classes have the same image under the two Thom homomorphisms
of the witnesses, as the push-forwards along any two witnesses agree.  So their restrictions along
a homomorphism from a compact connected commutative group and a proper map of the bases agree:
the product is unique when such a restriction is injective.

## Main results

* `KTheory.ConjugationTwisting.IsTubeProduct.exists_common_image`: the same image.
* `KTheory.ConjugationTwisting.IsTubeProduct.restrictK0_eq`: the restrictions agree.
* `KTheory.ConjugationTwisting.IsTubeProduct.eq_of_injective`: uniqueness.
-/

open Topology

noncomputable section

namespace KTheory

namespace ConjugationTwisting

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)} {d : ℕ}
  [CompactSpace G] {H P : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G (Conjugation G) H P} {μ : MultiplicationIso τ} {S : SpinOrientation G d}
  {a b y y' : τ.TwistedKDegree d}

-- The twisted groups over the product spaces agree by unfolding long instance paths.
set_option maxHeartbeats 1000000 in
/-- **Two Pontryagin products of the same classes have the same image under the two Thom
homomorphisms.** -/
theorem IsTubeProduct.exists_common_image (hy : IsTubeProduct τ μ S a b y)
    (hy' : IsTubeProduct τ μ S a b y') :
    ∃ (yB yB' : equivariantK0 (τ.pullback (baseMap (G := G) d)).action)
      (z : equivariantK0 (τ.pullback (targetMap (G := G) d)).action),
      τ.IsThomImage (EquivariantMap.fst : EquivariantMap G (Suspended G (Conjugation G) d)
        (Conjugation G)) S.matrices y.val yB ∧
      τ.IsThomImage (baseMap (G := G) d) S.lie yB z ∧
      τ.IsThomImage (EquivariantMap.fst : EquivariantMap G (Suspended G (Conjugation G) d)
        (Conjugation G)) S.matrices y'.val yB' ∧
      τ.IsThomImage (baseMap (G := G) d) S.lie yB' z := by
  obtain ⟨π, j, hj, hjX, ab, abB, yB, z, hπ₁, hπ₂, ⟨f, hf⟩, hab, habB, hyB, hz, hpush⟩ := hy
  obtain ⟨π', j', hj', hjX', ab', abB', yB', z', hπ₁', hπ₂', ⟨g, hg⟩, hab', habB', hyB', hz',
    hpush'⟩ := hy'
  obtain rfl : ab = ab' := hab.unique hab'
  obtain rfl : abB = abB' := CompactOperatorBundle.Pairing.IsProduct.unique habB habB'
  have hzz : z = z' := by
    rw [← hpush, ← hpush']
    exact pushOpen_eq_of_witness (τ := τ) hπ₁ hπ₂ hπ₁' hπ₂' hj hj' hjX hjX'
      ⟨f, hf⟩ ⟨g, hg⟩ (CompactOperatorBundle.Pairing.IsProduct.augmentation_product habB)
  subst hzz
  exact ⟨yB, yB', z, hyB, hz, hyB', hz'⟩

variable {T Y : Type*} [CommGroup T] [TopologicalSpace T] [IsTopologicalGroup T] [CompactSpace T]
  [ConnectedSpace T] [MulAction T (Conjugation G)] [ContinuousSMul T (Conjugation G)]
  [MulAction T P] [MulAction T (MatrixConj G)] [ContinuousSMul T (MatrixConj G)]
  [MulAction T (ThomSpace G d)] [ContinuousSMul T (ThomSpace G d)]
  [TopologicalSpace Y] [MulAction T Y] [ContinuousSMul T Y] {ψ : T →* G}

-- The twisted groups over the product spaces agree by unfolding long instance paths.
set_option maxHeartbeats 1000000 in
/-- **Two Pontryagin products of the same classes have equal restrictions to a torus.** -/
theorem IsTubeProduct.restrictK0_eq (hψ : Continuous ψ)
    (hX : ∀ (k : T) (x : Conjugation G), k • x = ψ k • x)
    (hP : ∀ (k : T) (p : P), k • p = ψ k • p)
    (hM : ∀ (k : T) (A : MatrixConj G), k • A = ψ k • A)
    (hW : ∀ (k : T) (v : ThomSpace G d), k • v = ψ k • v)
    {f' : EquivariantMap T Y (Conjugation G)} {s : Y → Suspended G (Conjugation G) d}
    (hs : CompactOperatorBundle.IsRestrictionAlong ψ (EquivariantMap.fst :
      EquivariantMap G (Suspended G (Conjugation G) d) (Conjugation G)) f' s)
    (hy : IsTubeProduct τ μ S a b y) (hy' : IsTubeProduct τ μ S a b y') :
    τ.restrictK0 ψ hψ hX hP hs y.val = τ.restrictK0 ψ hψ hX hP hs y'.val := by
  have : IsTopologicalAddGroup (MatrixConj G) :=
    inferInstanceAs (IsTopologicalAddGroup (Matrix n n ℂ))
  have : ContinuousSMul ℝ (MatrixConj G) := inferInstanceAs (ContinuousSMul ℝ (Matrix n n ℂ))
  have : IsTopologicalAddGroup (AdjointSpace G) :=
    inferInstanceAs (IsTopologicalAddGroup (adjointSubspace G))
  have : ContinuousSMul ℝ (AdjointSpace G) :=
    inferInstanceAs (ContinuousSMul ℝ (adjointSubspace G))
  have : IsTopologicalAddGroup (WithTrivialAction G (EuclideanSpace ℝ (Fin d))) :=
    inferInstanceAs (IsTopologicalAddGroup (EuclideanSpace ℝ (Fin d)))
  have : ContinuousSMul ℝ (WithTrivialAction G (EuclideanSpace ℝ (Fin d))) :=
    inferInstanceAs (ContinuousSMul ℝ (EuclideanSpace ℝ (Fin d)))
  obtain ⟨yB, yB', z, hyB, hz, hyB', hz'⟩ := hy.exists_common_image hy'
  exact CompactOperatorBundle.restrictK0_eq_of_isThomImage (τ := τ) (V := MatrixConj G)
    (W := ThomSpace G d) (S := S.matrices) (S' := S.lie) (y := y.val) (y' := y'.val) (yB := yB)
    (yB' := yB') (z := z) hψ hX hP hM hW hs hyB hz hyB' hz'

/-- **Pontryagin products are unique** when the restriction to a torus is injective. -/
theorem IsTubeProduct.eq_of_injective (hψ : Continuous ψ)
    (hX : ∀ (k : T) (x : Conjugation G), k • x = ψ k • x)
    (hP : ∀ (k : T) (p : P), k • p = ψ k • p)
    (hM : ∀ (k : T) (A : MatrixConj G), k • A = ψ k • A)
    (hW : ∀ (k : T) (v : ThomSpace G d), k • v = ψ k • v)
    {f' : EquivariantMap T Y (Conjugation G)} {s : Y → Suspended G (Conjugation G) d}
    (hs : CompactOperatorBundle.IsRestrictionAlong ψ (EquivariantMap.fst :
      EquivariantMap G (Suspended G (Conjugation G) d) (Conjugation G)) f' s)
    (hinj : Function.Injective fun x : τ.TwistedKDegree d =>
      τ.restrictK0 ψ hψ hX hP hs x.val)
    (hy : IsTubeProduct τ μ S a b y) (hy' : IsTubeProduct τ μ S a b y') : y = y' :=
  hinj (hy.restrictK0_eq hψ hX hP hM hW hs hy')

end ConjugationTwisting

end KTheory

end
