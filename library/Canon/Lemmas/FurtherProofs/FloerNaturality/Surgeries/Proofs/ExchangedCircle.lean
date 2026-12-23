/-
The cut along the circle that an exchange takes away.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.ExchangeDescent
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.LoopAction

/-!
# The cut of an exchange

If one circle of a handlebody is exchanged for one that crosses it once, then both handlebodies come
from one handlebody of the surface after surgery on the old circle.
-/

open Set Canon
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.FloerNaturality

open BasedSurface

/-- **The exchange of one circle** of a handlebody is that of the circle of a cut for a dual one. -/
theorem IsCircleExchange.exists_cut {F : BasedSurface} {X X' : Body F}
    {γ : SimpleClosedCurve (𝓡 2) F} (h : IsCircleExchange X X' γ) {g : ℕ}
    (hF : Surface.IsOfType F g 0 0) (hg : 1 < g) :
    ∃ (K : Cut F) (e : K.Dual) (X₀ : Body K.base) (n : ℕ)
      (x : Fin n → SimpleClosedCurve (𝓡 2) K.base), X₀.IsCompleteSystem x ∧
        K.addCut X₀ = X ∧ K.addDual e X₀ = X' := by
  obtain ⟨m, b, b', j, -, hE, hr, ht, hx⟩ := h
  obtain rfl := hF.genus_unique hE.left.isOfType
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hg
  have h0 := Equiv.swap_apply_left 0 j
  obtain ⟨K, e, X₀, Y₀, x, y, hE', hr', rfl, rfl⟩ :=
    (hE.comp_equiv (Equiv.swap 0 j)).exists_base (by omega) (by simpa [h0] using ht)
      (by simpa [h0] using hx)
  obtain rfl := hE'.left.isOfSystem.eq_of_range_eq hE'.right.isOfSystem fun i =>
    hr' i (hr _ fun h => Fin.succ_ne_zero i ((Equiv.swap 0 j).injective (h.trans h0.symm)))
  exact ⟨K, e, X₀, _, x, hE'.left, rfl, rfl⟩

end FurtherProofs.FloerNaturality

end
