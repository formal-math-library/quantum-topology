/-
The empty link is the only link without points, and the only one without components.
-/
import Canon.Lasagna.HomologyClass

/-!
# The empty link

A link is the empty link exactly if it has no points, and exactly if the links that parametrise it
have no components.

## Main results

* `Lasagna.OrientedFramedLink.eq_empty_iff_carrier_eq_empty`.
* `Lasagna.OrientedFramedLink.eq_empty_iff_numComponents`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Lasagna.OrientedFramedLink

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

/-- A link is empty exactly if it has no points. -/
theorem eq_empty_iff_carrier_eq_empty (L : OrientedFramedLink I M) :
    L = OrientedFramedLink.empty I M ↔ L.carrier = ∅ := by
  refine ⟨fun h => h ▸ Set.image_empty _, fun h => ?_⟩
  have ht : L.tangents = ∅ := Set.image_eq_empty.1 h
  obtain ⟨n, K, ν, -, -, -, -, hT, hF⟩ := L.exists_parametrization'
  refine OrientedFramedLink.ext ht (Set.eq_empty_iff_forall_notMem.2 fun v hv => ?_)
  rw [hF] at hv
  obtain ⟨i, t, rfl⟩ := hv
  exact (Set.eq_empty_iff_forall_notMem.1 ht
    ⟨K i t, (1 : ℝ) • mfderiv 𝓘(ℝ, ℝ) I (K i) t (1 : ℝ)⟩)
    (hT ▸ ⟨i, t, 1, one_pos, rfl⟩)

/-- A link given by a parametrised link with `n` components is empty exactly if `n = 0`. -/
theorem eq_empty_iff_numComponents (L : OrientedFramedLink I M) {n : ℕ} (K : Knot.Link I M n)
    (hK : L.carrier = K.carrier) : L = OrientedFramedLink.empty I M ↔ n = 0 := by
  rw [eq_empty_iff_carrier_eq_empty, hK]
  constructor
  · intro h
    by_contra hn
    exact Set.eq_empty_iff_forall_notMem.1 h (K ⟨0, Nat.pos_of_ne_zero hn⟩ 0)
      (Set.mem_iUnion.2 ⟨_, 0, rfl⟩)
  · rintro rfl
    exact Set.iUnion_of_empty _

end Lasagna.OrientedFramedLink

end
