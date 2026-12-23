/-
Sutured instanton homology of a sutured manifold with visible closures.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.ClosureIndependence
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.EmptyHomology
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.JoinedClosures
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.Proofs.CurveParity
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Proofs.CrossingTheory

/-!
# Closures with a visible surface

The surface of a closure is visible if every theory that measures surfaces takes the bound on it, as
soon as it obeys the laws for manifolds that are glued crosswise.
Then the instanton homology of the closure does not vanish.  If a sutured manifold has such closures
with auxiliary surfaces of every large genus, this holds for every closure with a curve on the
auxiliary surface that does not separate, as all of these have the same homology.

## Main definitions and results

* `InstantonKnot.IsVisible`: closures with a visible surface.
* `InstantonKnot.HasVisibleClosures`: sutured manifolds with such closures.
* `InstantonKnot.suturedHomology_ne_bot`: instanton homology does not vanish.
-/

open scoped Manifold ContDiff
open Set Module Sutured
open InstantonFloer.Admissible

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

/-- **Sutured instanton homology does not vanish** if closures with a visible surface exist. -/
theorem suturedHomology_ne_bot (L : Laws) (hγ : γ.IsBalanced) (H : HasVisibleClosures γ)
    (C : γ.Closure oY) (hg : 2 ≤ C.genus) (hC : C.HasNonseparatingCurve) {w : Set Y}
    (hw : MeetsOddly C.fibreSurface w) {a : FloerData oY w} (d : OrientationData a) :
    d.suturedHomology C.fibreSurface ≠ ⊥ := by
  have := connectedSpace_of_isBalanced C hγ
  rcases isEmpty_or_nonempty M with hM | hM
  · intro h0
    have := finrank_suturedHomology_of_isEmpty L hγ C (by omega) hw d
    rw [h0, finrank_bot] at this
    exact absurd this (by norm_num)
  obtain ⟨i⟩ := nonempty_annuli hγ
  obtain ⟨n, hn⟩ := H
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hg)
  obtain ⟨Z, _, _, _, _, _, oZ, D, hD, hDv⟩ := hn (C.genusT + (2 * n + 1) * (k + 1))
    (by nlinarith)
  have := connectedSpace_of_isBalanced D hγ
  have h1 : (D.genusT : ℤ) = C.genusT + (2 * n + 1 : ℕ) * (C.genus - 1) := by
    rw [hD, show C.genus - 1 = k + 1 by linarith]
    push_cast
    ring
  obtain ⟨g, θ, κ, hκ, -, hgD, hθ, -, -, -, hj⟩ := exists_joined_closure hγ i C hC hg
    (odd_two_mul_add_one n) D h1 hw isCompact_empty (empty_subset _)
  obtain ⟨g', hgD', ht⟩ := exists_isOfType_dual hγ D
  obtain rfl : g = g' := by exact_mod_cast hgD.trans hgD'.symm
  obtain ⟨κ', hκ', hj'⟩ := hκ.exists_joined_of_sameClassOn oZ ⟨D.contMDiff_dual, D.norm_dual⟩
    (fun y hy => mfderiv_ne_zero hy (D.dual_regular y hy)) ht hθ
  have hw' : MeetsOddly D.fibreSurface κ' := ⟨hκ'.isTransverseCurve, hκ'.odd_ncard⟩
  obtain ⟨a', ⟨d'⟩⟩ := L.exists_data (.ofClosure D hw' isCircleMap_neg_one)
  obtain ⟨h2, he⟩ := exists_isOddSurface_closure D hw' hgD ht
  obtain ⟨e⟩ := nonempty_suturedHomology_equiv hw hw'
    (Marked.Joined.hasSameSummands L (hj.trans _ _ _ (he ▸ hj'))) d d'
  refine fun h0 => hDv.suturedHomology_ne_bot L hγ hw' d' ?_
  have : Subsingleton (d.suturedHomology C.fibreSurface) := (Submodule.subsingleton_iff_eq_bot).2 h0
  exact (Submodule.subsingleton_iff_eq_bot).1 e.symm.toEquiv.subsingleton

end FurtherProofs.InstantonKnot
