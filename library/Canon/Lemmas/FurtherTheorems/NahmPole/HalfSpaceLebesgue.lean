/-
The functions of a weighted space of the half-space as multiples of square-integrable functions.
-/
import Canon.Lemmas.FurtherTheorems.NahmPole.HalfSpaceModel

/-!
# The weighted spaces of the half-space

* `FurtherTheorems.NahmPole.HalfSpaceLebesgue.exists_isometry_rpow_smul`: the functions in `s^λ L²` are
  the products of `s^λ` with the functions in `L²`.
-/

open MeasureTheory

namespace FurtherTheorems.NahmPole

/-- The functions in `s^λ L²(ℝ⁴₊)` are the products of `s^λ` with the functions in `L²(ℝ⁴₊)`, and
the product has the norm of its second factor. -/
theorem HalfSpaceLebesgue.exists_isometry_rpow_smul (V : Type*) [NormedAddCommGroup V]
    [NormedSpace ℝ V] (lam : ℝ) :
    ∃ e : Lp V 2 (volume.restrict openHalfSpace) ≃ₗᵢ[ℝ] HalfSpaceLebesgue V lam,
      ∀ f, e f =ᵐ[volume.restrict openHalfSpace] fun z => z 3 ^ lam • f z :=
  ⟨(weightIsometry V lam).symm, fun f =>
    ae_restrict_of_ae_halfSpaceMeasure (memLp_of_weight (Lp.memLp f)).coeFn_toLp⟩

end FurtherTheorems.NahmPole
