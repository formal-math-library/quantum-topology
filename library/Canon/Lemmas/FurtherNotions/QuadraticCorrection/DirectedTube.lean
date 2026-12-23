/-
The directed tube of the new solid tori of a surgery map.
-/
import Canon.EulerStructure.Charge
import Canon.Lemmas.Knot.TubeFlip
import Canon.Lemmas.Manifold3.OrientedSurgeryDual

/-!
# Directed tubes of surgery maps

The new solid tori of a surgery on a link framed by a tube are a tube of the result, and run
backwards they are directed by the meridians of the link.

## Main results

* `Manifold3.IsSurgeryMap.exists_isDirectedTube`
-/

open scoped Manifold ContDiff
open Metric Set Manifold3.IsChargeStructure

noncomputable section

namespace Manifold3

variable {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {T : Knot.Tube L} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}

/-- **The directed tube of a surgery map.** -/
theorem IsSurgeryMap.exists_isDirectedTube
    (hg : IsSurgeryMap (Manifold.sphereOrientation 3) T 0 1 o g) :
    ∃ (K : Knot.Link (𝓡 3) M n) (T' : Knot.Tube K), IsDirectedTube T g T' := by
  obtain ⟨hM, -, h, r, s, he, hes, heo, hhs, hho, hcov, hdet, hglue, -, -⟩ := hg
  have := hM
  obtain ⟨K, T', -, hT', -⟩ := SurgeryData.exists_dual (e := fun y : L.complement => g y) (h := h)
    he hes heo hhs (fun i x => SurgeryData.bijective_mfderiv_of_preservesAt (hho i x)) hcov hdet
    hglue
  have hr : ∀ i, r i = -1 := fun i => by
    have := hdet i
    simp only [Pi.zero_apply, Pi.one_apply, mul_zero, one_mul, zero_sub] at this
    omega
  refine ⟨K.reverse, T'.rev, s, fun j t a θ => ?_⟩
  rw [Knot.Tube.rev_apply, ← Complex.exp_conj, map_add, map_mul, Complex.conj_ofReal,
    Complex.conj_ofReal, Complex.conj_I, mul_neg, ← neg_mul, ← Complex.ofReal_neg, hT',
    SurgeryData.apply_exp hglue]
  show g (T j _) = _
  congr 2
  simp [hr, sub_eq_add_neg]

end Manifold3

end
