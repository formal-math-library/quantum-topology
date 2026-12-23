/-
The core of a surgery as a link, next to the surgery map.
-/
import Canon.Lemmas.Manifold3.OrientedSurgeryDual
import Canon.Lemmas.Manifold3.SurgeryMap

/-!
# The core of a surgery

The cores of the new solid tori of a surgery form a link of the new manifold: the part of it that
does not come from the complement of the old link.  Surgery on the cores gives the old manifold
back.

## Main results

* `FurtherTheorems.BergeKnots.exists_dual_surgery`: the link of the cores, with a tube and the
  coefficients of the surgery that gives the old manifold back.
-/

open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.BergeKnots

open Manifold3

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {oY : Manifold.Orientation (𝓡 3) Y} {L : Knot.Link (𝓡 3) Y n} {T : Knot.Tube L}
  {p q : Fin n → ℤ} {oM : Manifold.Orientation (𝓡 3) M} {g : Y → M}

/-- **The cores of a surgery.**  If `g` is a surgery map for the coefficients `p i / q i`, then the
part of `M` that does not come from the complement of `L` is the image of a link, and the surgery on
this link with coefficients `s i / -q i`, for a suitable tube and `s i p i ≡ 1` modulo `q i`, gives
`Y` back. -/
theorem exists_dual_surgery (hg : IsSurgeryMap oY T p q oM g) :
    ∃ (C : Knot.Link (𝓡 3) M n) (T' : Knot.Tube C) (s : Fin n → ℤ),
      C.carrier = (g '' L.carrierᶜ)ᶜ ∧ (∀ i, q i ∣ s i * p i - 1) ∧
        IsOrientedDehnSurgery oM T' s (-q) oY := by
  obtain ⟨-, hT, h, r, s, he, hes, heo, hhs, hho, hcov, hdet, hglue, -, -⟩ := hg
  obtain ⟨C, T', e', hT', he', hes', heo', hcov', -, hglue'⟩ :=
    SurgeryData.exists_dual he hes heo hhs
      (fun i x => SurgeryData.bijective_mfderiv_of_preservesAt (hho i x)) hcov hdet hglue
  have hfun : ∀ i, T' i = h i := fun i => funext (hT' i)
  have hr := SurgeryData.range_eq_complement he.isInducing (fun i => (hhs i).continuous) hcov
    hglue (K := C) fun i t => by rw [← T'.core, hT']
  refine ⟨C, T', s, ?_, fun i => ⟨r i, by linear_combination hdet i⟩, inferInstance,
    fun i => by rw [hfun]; exact hho i, e', fun i => T i, -r, p, he', hes', heo',
    fun i => T.contMDiff_self i, hT, hcov', fun i => ?_, hglue'⟩
  · rw [show g '' L.carrierᶜ = Set.range fun y : L.complement => g y from Set.ext fun x =>
      ⟨fun ⟨y, hy, hx⟩ => ⟨⟨y, hy⟩, hx⟩, fun ⟨y, hy⟩ => ⟨y, y.2, hy⟩⟩, hr]
    exact (compl_compl C.carrier).symm
  · simp only [Pi.neg_apply]
    linear_combination hdet i

end FurtherTheorems.BergeKnots

end
