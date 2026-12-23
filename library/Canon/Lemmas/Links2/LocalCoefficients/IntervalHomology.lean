import Canon.Lemmas.Links2.LocalCoefficients.Classes
import Canon.Lemmas.Links2.LocalCoefficients.ConstantCap
import Canon.Lemmas.Links2.LocalCoefficients.ConstantInterval

/-!
# The homology of the interval relative to its end points

For a system that is constant, such as the tensor product of two constant systems, the classes of
the interval with a coefficient are the homology of the interval relative to its end points in
degree one.
-/

universe v w

namespace Published2.LocalCoefficients.Constant

variable {R : Type v} [CommRing R]

open scoped Classical in
/-- The homology of the interval relative to its end points in degree one, for a system that is
constant, is the fibre of the system: an element of the fibre gives the class of the interval with
this coefficient. -/
theorem exists_bijective_interval {N : LocalSystem.{0, v, w} R unitInterval} {B : ModuleCat.{w} R}
    (hN : N = constant unitInterval B) :
    ∃ f : N.obj ⟨interval (stdSimplex.vertex 0)⟩ →ₗ[R] relativeHomology N {0, 1} 1,
      Function.Bijective f ∧ ∀ b, ∃ h : DFinsupp.single interval b ∈ relativeCycles N {0, 1} 1,
        f b = relativeCycleClass N {0, 1} 1 ⟨_, h⟩ := by
  subst hN
  refine ⟨relativeCycleClass (constant unitInterval B) {0, 1} 1 ∘ₗ
    (single B interval).codRestrict _ (boundary_interval_mem B), ⟨?_, fun y => ?_⟩,
    fun b => ⟨boundary_interval_mem B b, rfl⟩⟩
  · refine (injective_iff_map_eq_zero _).2 fun b hb => ?_
    obtain ⟨d, hd⟩ := (relativeCycleClass_eq_zero_iff _ _ _).1 hb
    exact eq_zero_of_boundary_sub_mem hd
  · obtain ⟨c, rfl⟩ := surjective_relativeCycleClass (constant unitInterval B) {0, 1} 1 y
    obtain ⟨d, hd⟩ := exists_boundary_sub_mem c.2
    refine ⟨coeffOne (M := B) (boundary _ 0 c.1), (sub_eq_zero.1 ?_).symm⟩
    exact (map_sub _ _ _).symm.trans ((relativeCycleClass_eq_zero_iff _ _ _).2 ⟨d, hd⟩)

end Published2.LocalCoefficients.Constant
