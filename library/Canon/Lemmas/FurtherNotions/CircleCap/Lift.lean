/-
Linear maps on chains from functions of the stable cells.
-/
import Canon.ChainFactorization.CellularChains
import Canon.Lemmas.FurtherTheory.Costello.StableBasis

/-!
# Linear maps from functions of the stable cells

A function of lists of items that changes by the signs of changes of representative gives a linear
map on chains with the same values at the stable cells.

## Main results

* `FurtherNotions.CircleCap.exists_linearMap`: the linear map.
-/

universe w u

namespace FurtherNotions.CircleCap

open ChainFactorization ChainFactorization.CellItem FurtherTheory.Costello

variable {K : Type w} [CommRing K] {L : Type u} {d : ℤ} {α β : OpenClosedBoundary L} {Q : Type*}
  [AddCommGroup Q] [Module K Q]

/-- **A function with the signs of changes of representative** is a linear map on chains, read at
the stable cells. -/
theorem exists_linearMap {g : CellList α β → Q} (hg : ∀ n, IsKoszul d n g)
    (hr : ∀ (l : CellList α β) (σ : Equiv.Perm ℕ), g (l.map (mapSlots σ)) = g l) :
    ∃ G : SurfaceChains K d α β →ₗ[K] Q, ∀ l : CellList α β, l.IsNodal → l.IsStable →
      G (chainClass K d l) = g l := by
  have h : RespectsRelations K d fun l : CellList α β => stabilise d (l.degree d) g l.length l :=
    fun l c l' hl h => by
      have e := stabilise_relation hg hr hl rfl h
      refine ⟨fun _ hd => by simp only [e, hd, Int.cast_smul_eq_zsmul], fun hl' => ?_⟩
      by_cases hc : c = 0
      · simp only [e, hc, zero_smul]
      · exact absurd ⟨h.isNodal hl hc, h.degree_eq hc⟩ hl'
  refine ⟨liftChains _ h, fun l hl hs => ?_⟩
  rw [liftChains_chainClass h hl, stabilise_of_not]
  exact fun h => (isStable_iff hl).1 hs h.2

end FurtherNotions.CircleCap
