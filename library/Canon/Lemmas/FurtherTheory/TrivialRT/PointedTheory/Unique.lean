import Canon.Lemmas.FurtherTheory.TrivialRT.EulerTheory.Unique
import Canon.Lemmas.FurtherTheory.TrivialRT.PointedTheory.Existence
import Canon.Lemmas.FurtherTheory.TrivialRT.PointedTheory.WithoutPoints

/-!
# The trivial theory with points is unique

## Main results

* `DefectTQFT.IsTrivialRTTheory.exists_monoidal_iso`: two trivial theories are isomorphic as
  monoidal functors.
-/

universe u

open CategoryTheory FurtherTheory

namespace DefectTQFT

variable {k : Type u} [Field k]

/-- **There is only one trivial theory**: two of them are isomorphic as monoidal functors. -/
theorem IsTrivialRTTheory.exists_monoidal_iso
    {Z Z' : DefectObj (trivialRTData k) ⥤ ModuleCat.{u} k} [Z.Braided] [Z'.Braided]
    (hZ : IsTrivialRTTheory Z) (hZ' : IsTrivialRTTheory Z') :
    ∃ e : Z ≅ Z', NatTrans.IsMonoidal e.hom := by
  obtain ⟨ι, hι, hx⟩ := hZ.exists_isEulerRTTheory
  obtain ⟨ι', hι', hx'⟩ := hZ'.exists_isEulerRTTheory
  obtain ⟨e, _, he⟩ := EulerRT.exists_iso hι hι'
  refine (exists_iso_of_addsPoints e fun j => ?_).imp fun _ h => h.1
  obtain ⟨μ⟩ := EulerRT.nonempty_endFraming j.sphere
  have hS := class_mk_eq_sphere (class_mk_eq_of_isPointBall j.isPointBall)
  exact ModuleCat.hom_ext (LinearMap.ext_ring (hι'.1 _ μ ((he _ μ _).trans
    ((hx _ _ _ _ j.isPointBall hS μ).trans (hx' _ _ _ _ j.isPointBall hS μ).symm))))

end DefectTQFT
