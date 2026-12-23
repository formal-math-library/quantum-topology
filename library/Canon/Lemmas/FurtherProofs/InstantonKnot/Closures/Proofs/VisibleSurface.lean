/-
Closures of a sutured manifold with a visible surface.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.OddSurface
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.SurfaceCollar
import Canon.Lemmas.FurtherProofs.InstantonKnot.Independence.Moves
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.Proofs.CurveParity
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Proofs.CrossingTheory

/-!
# A closure with a visible surface

The surface of a closure is visible if every theory that measures surfaces takes the bound on it, as
soon as it obeys the laws for manifolds that are glued crosswise.
Then the instanton homology of the closure does not vanish.

## Main definitions and results

* `InstantonKnot.IsVisible`: closures with a visible surface.
* `InstantonKnot.HasVisibleClosures`: sutured manifolds with such closures.
* `InstantonKnot.IsVisible.suturedHomology_ne_bot`: instanton homology does not vanish.
-/

open scoped Manifold ContDiff
open Set Sutured
open InstantonFloer.Admissible

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  NormedSpace.toModule DivisionSemiring.toSemiring NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
  SeminormedAddCommGroup.toIsTopologicalAddGroup
attribute [local instance 5000] NormedShortcuts.prod NormedShortcuts.pi NormedShortcuts.piLp
  NormedShortcuts.linear

noncomputable section

namespace FurtherProofs.InstantonKnot

open PropertyP (complexity)

variable {M Y : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] {oY : Manifold.Orientation (𝓡 3) Y}

/-- The surface of the closure is visible: every theory that measures surfaces, also in manifolds
that are glued crosswise, takes the bound on it, for every curve that is odd on it. -/
def IsVisible (C : γ.Closure oY) : Prop :=
  ∀ {B : ∀ (N : Type) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
      [IsManifold (𝓡 3) ∞ N], Manifold.Orientation (𝓡 3) N → Set N → ((N → ℂ) → ℂ) → Prop}
    {odd : ∀ (N : Type) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N],
      Set N → (N → ℂ) → Prop}, IsSurfaceTheory B odd → IsCrossingTheory B odd →
    ∀ w, odd Y w C.dual → ∃ K, B Y oY w K ∧ K C.dual = complexity C.dual

/-- There are closures with a visible surface for every large genus of the auxiliary surface. -/
def HasVisibleClosures (γ : SuturedManifold o) : Prop :=
  ∃ n : ℕ, ∀ t ≥ n, ∃ (Y : Type) (_ : TopologicalSpace Y)
    (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y) (_ : IsManifold (𝓡 3) ∞ Y) (_ : T2Space Y)
    (_ : CompactSpace Y) (oY : Manifold.Orientation (𝓡 3) Y) (C : γ.Closure oY),
      C.genusT = t ∧ IsVisible C

/-- The complexity of the surface of a closure. -/
theorem complexity_dual (hγ : γ.IsBalanced) (C : γ.Closure oY) :
    complexity C.dual = 2 * C.genus - 2 := by
  obtain ⟨g, hg, ht⟩ := exists_isOfType_dual hγ C
  rw [complexity, ht.eulerCharacteristic_eq_of_compact.2, ← hg]
  push_cast
  ring

/-- The instanton homology of a closure with a visible surface does not vanish. -/
theorem IsVisible.suturedHomology_ne_bot {C : γ.Closure oY} (h : IsVisible C) (L : Laws)
    (hγ : γ.IsBalanced) {w : Set Y} (hw : MeetsOddly C.fibreSurface w) {a : FloerData oY w}
    (d : OrientationData a) : d.suturedHomology C.fibreSurface ≠ ⊥ := by
  have := connectedSpace_of_isBalanced C hγ
  obtain ⟨g, hgC, ht⟩ := exists_isOfType_dual hγ C
  obtain ⟨h1, -⟩ := exists_isOddSurface_closure C hw hgC ht
  obtain ⟨K, ⟨-, _, _, a₁, d₁, x, hx0, hx2, hx⟩, hK⟩ := h L.isSurfaceTheory L.isCrossingTheory w
    (isOdd_of_isTransverseCurve h1.toIsCircleMap h1.isTransverseCurve h1.odd_ncard)
  obtain ⟨e⟩ := nonempty_suturedHomology_equiv hw hw
    (Marked.Joined.hasSameSummands L (.refl _)) d d₁
  have h2 := hx _ h1.toIsCircleMap
  rw [hK, complexity_dual hγ] at h2
  have h3 : x ∈ d₁.suturedHomology C.fibreSurface := by
    rw [d₁.suturedHomology_closure hw]
    exact ⟨by exact_mod_cast h2, hx2⟩
  refine fun h0 => hx0 ?_
  have : Subsingleton (d.suturedHomology C.fibreSurface) := (Submodule.subsingleton_iff_eq_bot).2 h0
  exact congrArg Subtype.val (e.symm.injective (Subsingleton.elim (e.symm ⟨x, h3⟩) (e.symm 0)))

end FurtherProofs.InstantonKnot
