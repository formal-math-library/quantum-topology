/-
Loops of a surface that die in a retract.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Bumps.Proofs.CollarCocycles

/-!
# Loops that die in a retract

The loops of a surface that die in a retract of an open set are those that a local cocycle of the
open set does not see, if the cocycle tells the loops of the open set apart.

## Main result

* `FurtherProofs.FloerNaturality.dyingLoops_eq_ker`
-/

noncomputable section

open Set Filter Function Canon FloerAnalysis IsLocalCocycle
open scoped Manifold ContDiff Topology

namespace FurtherProofs.FloerNaturality

open BasedSurface

/-- The loops of a surface that die in a retract of an open set are those on which a cocycle of the
open set that separates loops is trivial. -/
theorem dyingLoops_eq_ker {F : BasedSurface} {M H : Type*} [TopologicalSpace M] [Group H]
    {i : C(F, M)} {B O : Set M} (hB : ∀ x, i x ∈ B) (hO : B ⊆ O) {θ : M → M → H}
    (hθ : IsCocycleOn θ O)
    (hinj : Injective (IsLocalCocycle.holonomy hθ ⟨i F.point, hO (hB F.point)⟩)) {r : M → M}
    (hr : ContinuousOn r O) (hrB : MapsTo r O B) (hri : ∀ x, r (i x) = i x)
    (h : IsLocalCocycle fun x y => θ (i x) (i y)) :
    dyingLoops i hB = (h.holonomy F.point).ker := by
  ext l
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective l
  let c : C(F, B) := ⟨fun x => ⟨i x, hB x⟩, by fun_prop⟩
  let c' : C(F, O) := ⟨fun x => ⟨i x, hO (hB x)⟩, by fun_prop⟩
  let e : C(B, O) := ⟨inclusion hO, continuous_inclusion hO⟩
  let e' : C(O, B) := ⟨hrB.restrict r O B, hr.mapsToRestrict hrB⟩
  have h1 : FundamentalGroup.fromPath (.mk p) ∈ dyingLoops i hB ↔
      (p.map c.continuous).Homotopic (Path.refl _) := by
    rw [dyingLoops, MonoidHom.mem_ker]
    exact Path.Homotopic.Quotient.eq
  have h2 : FundamentalGroup.fromPath (.mk p) ∈ (h.holonomy F.point).ker ↔
      (p.map c'.continuous).Homotopic (Path.refl _) := by
    rw [MonoidHom.mem_ker, ← Path.Homotopic.Quotient.eq]
    have h3 := holonomy_map hθ c'.continuous p
    exact ⟨fun h4 => hinj ((h3.trans h4).trans (map_one _).symm), fun h4 =>
      h3.symm.trans ((congrArg _ h4).trans (map_one _))⟩
  refine h1.trans (Iff.trans ⟨fun h => h.map e, fun h => ?_⟩ h2.symm)
  have h3 : ∀ c₀ : C(F, B), c₀ = e'.comp c' → (p.map c₀.continuous).Homotopic (Path.refl _) := by
    rintro _ rfl
    exact h.map e'
  exact h3 c (ContinuousMap.ext fun x => Subtype.ext (hri x).symm)

end FurtherProofs.FloerNaturality

end
