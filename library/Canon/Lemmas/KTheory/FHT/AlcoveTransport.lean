/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.AlcovePoint
import Canon.Lemmas.KTheory.FHT.AlcoveVertexPart
import Canon.Lemmas.KTheory.FHT.ConvexTransport

/-!
# Classes on the alcove with given weights

For a twisting of a level, the maps from the functions on the weights to the groups of parts over
points of the alcove, for the torus, are the restrictions of one class of the alcove.

## Main results

* `LieStrata.IsFactorFrame.exists_pullK_eq_partWeights`: the class on the alcove.
-/

noncomputable section

open Function Set Topology LieAlgebra QuantumGroup Verlinde.AlcoveComplex KTheory
  KTheory.CompactOperatorBundle
open scoped Matrix.Norms.L2Operator ZeroAtInfty

namespace LieStrata.IsFactorFrame

variable {J : Type*} [Fintype J] [DecidableEq J] {I : J → Type*} [∀ j, Fintype (I j)]
  [∀ j, DecidableEq (I j)] {C : ∀ j, CartanDatum (I j)} {L : Type*} [LieRing L]
  [LieAlgebra ℂ L] [IsKilling ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L}
  {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {B : LieAlgebra.Basis (Σ j, I j) H}
  {θ : L →ₛₗ[starRingEnd ℂ] L} (h : IsFactorFrame (matrixSubmonoid G) φ C B θ)
  {K P : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K]
  [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G (Conjugation G) K P}
  {Λ : ((Σ j, I j) → ℝ) → τ.SplittingClass h.toIsCompactFrame.torusElement}
  (hΛ : IsSplittingField (fun y => Conjugation.mk (h.toIsCompactFrame.torusElement y))
    Set.univ Λ)
  {Δ X' P' : Type*} [Group Δ] [TopologicalSpace Δ] [IsTopologicalGroup Δ] [CompactSpace Δ]
  [T2Space Δ] [TopologicalSpace X'] [MulAction Δ X'] [ContinuousSMul Δ X'] [T2Space X']
  [LocallyCompactSpace X'] [TopologicalSpace P'] [MulAction Δ P']
  {τ' : CompactOperatorBundle Δ X' K P'} {incT : Δ →* G}
  {g' : X' → Conjugation G} {F' : P' → P} (hbT : IsBundleMapAlong incT τ' τ g' F')
  (hincT : Continuous incT) (hinjT : Function.Injective incT)
  (hrangeT : Set.range incT = Set.range h.toIsCompactFrame.torusElement)
  {f : X' → (Σ j, I j) → ℝ} (hinv : ∀ (d : Δ) u, f (d • u) = f u) (hf : IsEmbedding f)
  (hrange : h.toIsCompactFrame.alcoveSystem.alcove ⊆ range f)
  (hgf : ∀ u, f u ∈ h.toIsCompactFrame.alcoveSystem.alcove →
    g' u = Conjugation.mk (h.toIsCompactFrame.torusElement (f u)))

include hΛ hbT hincT hinjT hrangeT hf hrange hgf

/-- **The maps to the groups of the parts over points of the alcove are the restrictions of one
class of the alcove**, when they are given by weights along the field. -/
theorem exists_pullK_eq_partWeights {V : Type*} (hne : Nonempty V) (x : V → X')
    (T : V → SubMulAction Δ X') (hT : ∀ v, (T v : Set X') = {x v}) [∀ v, Subsingleton (T v)]
    (hsub : ∀ v, MapsTo id (T v : Set X')
      (invariantPart f hinv h.toIsCompactFrame.alcoveSystem.alcove))
    (hp : ∀ v, IsProperMap ((hsub v).restrict id (T v : Set X') _)) {j m : ℕ} (hj : j = 2 * m)
    (q : ∀ v, τ'.frames (T v)) {t : ∀ v, ((∀ j, I j → ℤ) →₀ ℤ) →+ τ'.PartK (T v) j}
    (htw : ∀ v w, HasPointWeights h.toIsCompactFrame.torusElement (Λ (f (x v))) incT
      (fun p => F' p.1) (q v) ((τ'.restrict (T v)).pointEquiv (q v) hj (t v w)).1
      (w.mapDomain Sigma.uncurry))
    (w : (∀ j, I j → ℤ) →₀ ℤ) :
    ∃ u : τ'.PartK (invariantPart f hinv h.toIsCompactFrame.alcoveSystem.alcove) j,
      ∀ v, τ'.isBundleMap_id.pullK (hsub v) (hp v) j u = t v w := by
  obtain ⟨v₀⟩ := hne
  refine Exists.elim ((h.bijective_pullK_alcove_point hinv hf hrange τ' (hT v₀) (hsub v₀) (hp v₀)
    j).2 (t v₀ w)) fun u hu => ⟨u, fun v => ?_⟩
  refine Exists.elim h.exists_faceGroup_eq_range fun x₀ hx₀ => ?_
  refine ((τ'.restrict (T v)).pointEquiv (q v) hj).injective (Subtype.ext ?_)
  have hmem : ∀ v, f (x v) ∈ h.toIsCompactFrame.alcoveSystem.alcove := fun v =>
    hsub v ((hT v).symm ▸ mem_singleton (x v) : x v ∈ (T v : Set X'))
  refine h.eq_of_hasPointWeights (hbT.isPointMap_restrict hincT hinjT (fun y hy => ?_))
    (hrangeT.trans hx₀.2.2.symm) (q v) hΛ (Subtype.prop _) (Subtype.prop _) ?_ (htw v w)
  · rw [show y = x v from mem_singleton_iff.1 ((hT v) ▸ hy : y ∈ ({x v} : Set X'))]
    exact hgf _ (hmem v)
  exact hΛ.hasPointWeights_of_convex hbT h.toIsCompactFrame.continuous_torusElement
    h.toIsCompactFrame.torusElement_add h.toIsCompactFrame.torusElement_intCast hincT hinjT hrangeT
    hf hinv h.toIsCompactFrame.alcoveSystem.convex_alcove
    h.toIsCompactFrame.alcoveSystem.isCompact_alcove h.interior_alcove_nonempty hrange hgf
    (A := invariantPart f hinv h.toIsCompactFrame.alcoveSystem.alcove) rfl (hT v₀) (hT v) (hsub v₀)
    (hp v₀) (hsub v) (hp v) hj u (q v₀) (q v) hu (htw v₀ w)

end LieStrata.IsFactorFrame
