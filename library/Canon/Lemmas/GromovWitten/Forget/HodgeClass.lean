/-
The Chern classes of the Hodge bundle when a marked point is forgotten.
-/
import Canon.Lemmas.FurtherTheory.DeligneMumford.IntersectionData
import Canon.Lemmas.GromovWitten.Forget.Hodge
import Canon.Lemmas.GromovWitten.Hodge.ClassLaws

/-!
# The Hodge classes when a marked point is forgotten

The Hodge bundle of the curves with `n + 1` marked points is pulled back from that of the curves
with `n`, so its Chern classes are.

## Main results

* `GromovWitten.evenPullback_forget_hodgeClass`.
-/

open Polynomial StableMappingClass.Moduli StableMappingClass.Recon

noncomputable section

namespace GromovWitten

/-- **The Chern classes of the Hodge bundle are pulled back** by the map which forgets a point. -/
theorem evenPullback_forget_hodgeClass (g n : ℕ) (hg : 2 < 2 * g + n) (j : ℕ) :
    evenPullback (FurtherTheory.DeligneMumford.data.forget hg) (hodgeClass g n j) =
      hodgeClass g (n + 1) j := by
  refine evenPullback_hodgeClass (hg := hg) (hg₁ := by omega) (add_zero g) ?_ j
  rw [pow_zero, mul_one]
  refine CurveBundle.map_eulerPolynomial _ _ _ hg ⟨forgetTotal hg, continuous_forgetTotal hg⟩
    (fun x => ?_) (forgetTotal_smul hg) (fun x => forgetTotal_mem_range_zeroSection hg) rfl rfl
  obtain ⟨C', hC'⟩ := exists_mk_eq x.proj
  obtain ⟨C, hC⟩ := exists_isStabilisation hg C'
  refine (proj_forgetTotal hg x).trans ?_
  rw [← hC', forgetClass_eq hg hC]
  exact ((FurtherTheory.DeligneMumford.existsUnique_forget hg).choose_spec.1 C' C hC).symm

end GromovWitten
