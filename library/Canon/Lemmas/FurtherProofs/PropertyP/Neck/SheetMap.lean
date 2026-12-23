/-
Sheets and neck coordinates under maps which commute with the group.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.Coordinates

/-!
# Sheets under maps

A local diffeomorphism which commutes with the group and is injective carries sheets to sheets, and
coordinates of a neck to coordinates of a neck if it is onto.

## Main results

* `FurtherProofs.PropertyP.IsSheet.comp`, `FurtherProofs.PropertyP.IsGenusTwoNeck.comp`
-/

open scoped ContDiff Manifold
open Set Function

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N' : Type*} [TopologicalSpace N'] [ChartedSpace H' N']
  {G : Type*} [Group G] [MulAction G N] [MulAction G N'] {d d' : Fin 3 → G}
  {p up low : ℝ × ℂ → N} {D : N → N'}

/-- **Sheets under a map** which need not be onto. -/
theorem IsSheet.comp (hp : IsSheet I d p) (hD : IsLocalDiffeomorph I I' ∞ D) (hDi : Injective D)
    (hDG : ∀ (g : G) y, D (g • y) = g • D y) : IsSheet I' d (D ∘ p) where
  isLocalDiffeomorphAt x hx := (hp.isLocalDiffeomorphAt x hx).comp I' N' (hD (p x))
  add_time x hx := (congrArg D (hp.add_time x hx)).trans (hDG _ _)
  add_one x hx := (congrArg D (hp.add_one x hx)).trans (hDG _ _)
  add_I x hx := (congrArg D (hp.add_I x hx)).trans (hDG _ _)
  exists_eq_add g x y hx hy h := hp.exists_eq_add g x y hx hy (hDi ((hDG _ _).trans h))

/-- **Coordinates of a neck** under a map. -/
theorem IsGenusTwoNeck.comp (h : IsGenusTwoNeck I d d' up low) (hD : IsLocalDiffeomorph I I' ∞ D)
    (hDb : Bijective D) (hDG : ∀ (g : G) y, D (g • y) = g • D y) :
    IsGenusTwoNeck I' d d' (D ∘ up) (D ∘ low) where
  isSheet_up := h.isSheet_up.comp hD hDb.1 hDG
  isSheet_low := h.isSheet_low.comp hD hDb.1 hDG
  up_eq t z hz := congrArg D (h.up_eq t z hz)
  exists_mem_ring g x y hx hy hxy := h.exists_mem_ring g x y hx hy (hDb.1 ((hDG _ _).trans hxy))
  exists_eq y := by
    obtain ⟨y, rfl⟩ := hDb.2 y
    obtain ⟨g, x, hx, h1⟩ := h.exists_eq y
    exact ⟨g, x, hx, h1.imp (fun h1 => (hDG _ _).symm.trans (congrArg D h1))
      fun h1 => (hDG _ _).symm.trans (congrArg D h1)⟩

end FurtherProofs.PropertyP
