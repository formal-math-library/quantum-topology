/-
Manifolds with the cone angle `π` along the same submanifold.
-/
import Canon.Lemmas.Manifold.EquationSystem.Unique
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.Cone

/-!
# The cone angle `π` is unique up to isotopy

A compact submanifold which has an equation in a neighbourhood `O` may have several systems of local
equations.  They differ by an isotopy in `O`.

## Main results

* `FurtherProofs.Orbifold.ConeStructure.exists_isotopy`
-/

open scoped Manifold ContDiff
open Set Function Manifold

namespace FurtherProofs.Orbifold

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {K : Type*}
  [TopologicalSpace K] {J : ModelWithCorners ℝ F K} [J.Boundaryless] {M : Type*}
  [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M] [ChartedSpace K M] [IsManifold J ∞ M]

/-- **Two systems of local equations** of a submanifold differ by an isotopy. -/
theorem ConeStructure.exists_isotopy {C C' : ConeStructure J M} (hC : C'.zeros = C.zeros)
    (hc : IsCompact C.zeros) {O : Set M} (hO : IsOpen O) (hCO : C.zeros ⊆ O) {g : M → ℂ}
    (hg : ContMDiffOn J 𝓘(ℝ, ℂ) ∞ g O) (h0 : ∀ x ∈ O, g x = 0 ↔ x ∈ C.zeros)
    (hs : ∀ x ∈ C.zeros, Surjective (mfderiv J 𝓘(ℝ, ℂ) g x)) :
    ∃ φ : ℝ → M ≃ₘ^∞⟮J, J⟯ M, IsCompactlySupportedIsotopy J φ ∧
      (∀ t x, x ∉ O ∨ x ∈ C.zeros → φ t x = x) ∧ ∀ k l x, x ∈ C.source k → φ 1 x ∈ C'.source l →
        IsConformalAt J (C'.equation l ∘ φ 1) (C.equation k) x :=
  IsEquationSystem.exists_isotopy_of_isEquationSystem
    { isOpen := fun _ => hO
      contMDiffOn := fun _ => hg
      eq_zero_iff := fun {_ x} => h0 x
      surjective := fun {_ x} _ => hs x
      isConformalAt := fun _ _ => .refl g _ }
    hc.isClosed (by rwa [inter_eq_left.2 hCO]) C.isEquationSystem (hC ▸ C'.isEquationSystem)
    (fun x _ => mem_iUnion.2 (C.exists_mem_source x))
    (fun x _ => mem_iUnion.2 (C'.exists_mem_source x)) fun _ _ x hx => absurd (hCO hx.1) hx.2

end FurtherProofs.Orbifold
