import Canon.Lemmas.FurtherNotions.HilbertAction.Scheme.KTheory

/-!
# The K-theory of the Hilbert schemes of the plane

The vector space `HilbertKTheory q t` is the equivariant K-theory of the Hilbert schemes of all
numbers of points of the plane: the universal one with a class for each equivariant coherent sheaf
on one of them.

## Main result

* `Supplements.HilbertKTheory.existsUnique_linearMap`
-/

noncomputable section

open AlgebraicGeometry ComplementaryLemmas

namespace Supplements.HilbertKTheory

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {q t : K}

/-- **The K-theory of the Hilbert schemes of the plane**: additive functions on the equivariant
coherent sheaves on the Hilbert schemes of `d` points, one for each `d`, extend uniquely to a linear
map on `HilbertKTheory q t`. -/
theorem existsUnique_linearMap {e : ∀ d : ℕ, EquivariantQcSheaf torus (flagOver {d}) → V}
    (he : ∀ d, IsSheafAdditive q t (e d)) :
    ∃! φ : HilbertKTheory q t →ₗ[K] V, ∀ d E, Scheme.Modules.coherent E.sheaf →
      φ (.of (fun d : ℕ => KTheory q t {d}) d (sheafClass q t (siteSections E))) = e d E := by
  choose φ hφ huniq using fun d => (he d).existsUnique_linearMap
  refine ⟨DirectSum.toModule K ℕ V φ, fun d E hE => ?_, fun ψ hψ => DirectSum.linearMap_ext K
    fun d => ?_⟩
  · exact (DirectSum.toModule_lof K d _).trans (hφ d E hE)
  · exact (huniq d (ψ ∘ₗ DirectSum.lof K ℕ (fun d : ℕ => KTheory q t {d}) d)
      fun E hE => hψ d E hE).trans (LinearMap.ext fun x => (DirectSum.toModule_lof K (M := fun d =>
        KTheory q t {d}) (φ := φ) d x).symm)

end Supplements.HilbertKTheory

end
