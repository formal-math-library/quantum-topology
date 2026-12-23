/-
Deck transformations that are central in a piece raise the heights of real classes.
-/
import Canon.Lemmas.FurtherTheorems.FibredClass.Deck
import Canon.Lemmas.FurtherTheorems.FibredClass.Proofs.PeriodicOrbit
import Mathlib.Topology.Covering.Quotient

/-!
# Central deck transformations

A deck transformation of the universal cover of a 3-manifold that commutes with two others, which
keep a fibre and do not commute, raises the heights of all real classes over the fibred face.

## Main result

* `FurtherTheorems.FibredClass.exists_forall_smul_eq_add`
-/

open Manifold3
open scoped Manifold ContDiff

namespace FurtherTheorems.FibredClass

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
  [IsManifold (𝓡∂ 3) ∞ N] [T2Space N] [CompactSpace N] [ConnectedSpace N] {x₀ : N}
  {p : Seminorm ℝ (RealFirstCohomology N x₀)} {F : Set (RealFirstCohomology N x₀)}
  {φ : FundamentalGroup N x₀ →* Multiplicative ℤ} {v : RealFirstCohomology N x₀}
  {Γ Y : Type*} [TopologicalSpace Y] [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y]
  [Group Γ] [MulAction Γ Y] {π : C(Y, N)} {L h : Y → ℝ}

/-- **Central deck transformations raise heights.**  Let `L` be a height for an integral class `φ`
over a fibred face, and let a deck transformation `g` that raises `L` commute with two deck
transformations that keep `L` and do not commute.  Then `g` raises the heights of every real class
over the face by a positive constant. -/
theorem exists_forall_smul_eq_add (hF : IsFibredFace p F)
    (hφ : realClass φ ∈ Seminorm.openConeOver F) (hv : v ∈ Seminorm.openConeOver F)
    (hπ : IsQuotientCoveringMap π Γ) (hL : IsHeight π (realClass φ) L) (hh : IsHeight π v h)
    {g k k' : Γ} (hgk : Commute g k) (hgk' : Commute g k') (hkk' : ¬Commute k k') {y₀ : Y}
    (hk : L (k • y₀) = L y₀) (hk' : L (k' • y₀) = L y₀) (hg : L y₀ < L (g • y₀)) :
    ∃ c > 0, ∀ y, h (g • y) = h y + c := by
  have : PathConnectedSpace N := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡∂ 3) N
  have := hπ.toContinuousConstSMul
  have := hπ.isCancelSMul
  obtain ⟨c, hc, hcv⟩ := exists_deck_class hπ.isCoveringMap x₀
  have hdeck : ∀ (g : Γ) y, π (Homeomorph.smul g y) = π y := fun g _ => hπ.map_smul g
  have hcomm : ∀ {a b : Γ}, Commute (c (.smul a)) (c (.smul b)) ↔ Commute a b := fun {a b} =>
    (hc _ _ (hdeck a) (hdeck b)).trans ⟨fun h => IsCancelSMul.right_cancel _ _ y₀ (by
      simpa [mul_smul] using DFunLike.congr_fun h.eq y₀),
      fun h => Homeomorph.ext fun y => by simpa [mul_smul] using congrArg (· • y) h.eq⟩
  have hφL : ∀ a : Γ, L (a • y₀) - L y₀ = (φ (c (.smul a))).toAdd := fun a =>
    hcv _ L hL _ (hdeck a) y₀
  have hφ0 : ∀ a : Γ, L (a • y₀) = L y₀ → φ (c (.smul a)) = 1 := fun a ha => by
    have h1 := hφL a
    rw [ha, sub_self] at h1
    exact Multiplicative.toAdd.injective (by exact_mod_cast h1.symm)
  refine ⟨v (.ofMul (c (.smul g))), pos_of_commute hF hφ (hφ0 k hk) (hφ0 k' hk') (mt hcomm.1 hkk')
    (hcomm.2 hgk) (hcomm.2 hgk') ?_ hv, fun y => ?_⟩
  · have h1 := hφL g
    have h2 : (0 : ℝ) < (φ (c (.smul g))).toAdd := by rw [← h1]; exact sub_pos.2 hg
    exact_mod_cast h2
  · rw [← hcv v h hh _ (hdeck g) y, add_sub_cancel]
    rfl

end FurtherTheorems.FibredClass
