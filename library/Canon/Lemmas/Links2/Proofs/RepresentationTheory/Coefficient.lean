import Canon.Published2.RepresentationCoefficient

/-!
# The coefficients of a representation

In one version of the coefficient that belongs to an endomorphism, the group acts before the
endomorphism, in the official one after it.  The two endomorphisms are conjugate, so they have the
same trace.

## Main result

* `Published2.Links.RepresentationCoefficient.coefficient_eq`
-/

namespace Published2.Links.RepresentationCoefficient

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]

/-- Conjugate endomorphisms have the same trace on their ranges. -/
theorem finiteRankTrace_conj (e : V ≃ₗ[k] V) (T : Module.End k V) :
    (e.conj T).finiteRankTrace = T.finiteRankTrace := by
  have h : T.range.map (e : V →ₗ[k] V) = (e.conj T).range := by
    rw [LinearEquiv.conj_apply, LinearMap.range_comp_of_range_eq_top _ e.symm.range,
      LinearMap.range_comp]
  exact LinearMap.trace_conj' (T.restrict fun x _ => T.mem_range_self x)
    ((e.submoduleMap T.range).trans (LinearEquiv.ofEq _ _ h))

/-- **The coefficients of a representation.** -/
theorem coefficient_eq (ρ : Representation k G V) (u : Module.End k V) :
    ρ.coefficient u = Published2.RepresentationCoefficient.coefficient ρ u := by
  funext g
  have h : ρ g * ρ g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have h' : ρ g⁻¹ * ρ g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  refine (finiteRankTrace_conj (LinearEquiv.ofLinearMap (ρ g) (ρ g⁻¹) h h') _).symm.trans ?_
  refine congrArg LinearMap.finiteRankTrace (LinearMap.ext fun v => ?_)
  exact congrArg (ρ g <| u ·) (LinearMap.congr_fun h v)

end Published2.Links.RepresentationCoefficient
