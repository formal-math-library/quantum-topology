/-
Statements about small vectors of a family of normed spaces.
-/
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Small vectors

A statement about the small vectors of a family of normed spaces holds in the end if it holds in the
end for all vectors which tend to zero.

## Main result

* `FurtherProofs.InstantonKnot.exists_eventually_forall`: statements for small vectors.
-/

open Set Filter
open scoped Topology

namespace FurtherProofs.InstantonKnot

/-- **Small vectors.**  A statement about the small vectors with a property holds in the end if it
holds in the end for all such vectors which tend to zero. -/
theorem exists_eventually_forall {ι : Type*} {l : Filter ι} {Y : ι → Type*}
    [∀ i, SeminormedAddCommGroup (Y i)] {Z p : ∀ i, Y i → Prop}
    (h : ∀ l' : Filter (Σ i, Y i), Tendsto Sigma.fst l' l → Tendsto (fun y => ‖y.2‖) l' (𝓝 0) →
      (∀ᶠ y in l', Z y.1 y.2) → ∀ᶠ y in l', p y.1 y.2) :
    ∃ ρ > 0, ∀ᶠ i in l, ∀ y, ‖y‖ ≤ ρ → Z i y → p i y := by
  have h1 := h (comap Sigma.fst l ⊓ comap (fun y => ‖y.2‖) (𝓝 0) ⊓ 𝓟 {y | Z y.1 y.2})
    (tendsto_comap.mono_left (inf_le_left.trans inf_le_left))
    (tendsto_comap.mono_left (inf_le_left.trans inf_le_right))
    (mem_inf_of_right (mem_principal_self _))
  obtain ⟨s, hs, t, ht, hst⟩ := eventually_inf.1 (eventually_inf_principal.1 h1)
  obtain ⟨s', hs', hss⟩ := mem_comap.1 hs
  obtain ⟨t', ht', htt⟩ := mem_comap.1 ht
  obtain ⟨ρ, hρ, hρt⟩ := Metric.nhds_basis_closedBall.mem_iff.1 ht'
  refine ⟨ρ, hρ, Filter.mem_of_superset hs' fun i hi y hy hZ =>
    hst ⟨i, y⟩ ⟨hss hi, htt (hρt ?_)⟩ hZ⟩
  rwa [mem_closedBall_zero_iff, norm_norm]

end FurtherProofs.InstantonKnot
