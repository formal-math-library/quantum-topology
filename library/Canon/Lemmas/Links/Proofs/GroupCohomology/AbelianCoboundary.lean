import Canon.GroupCohomology.AbelianCohomology
import Canon.Lemmas.AbelianCocycle.Gauge

/-!
# Coboundaries in abelian group cohomology, written additively and multiplicatively

The coboundary of a function `κ` of two variables on an abelian group, in the sense of Eilenberg and
Mac Lane, has an associator part `κ (b, d) - κ (a + b, d) + κ (a, b + d) - κ (a, b)` and a braiding
part `κ (b, a) - κ (a, b)`. In additive notation these are
`groupCohomology.AddAbelianCocycle.dAssoc` and `groupCohomology.AddAbelianCocycle.dBraid`. In
multiplicative notation they are the two parts of `groupCohomology.mulAbelianCoboundary₃`, whose
values form the group `groupCohomology.mulAbelianCoboundaries₃`.

## Main definitions

* `Published.Links.AbelianCoboundary.cochainEquiv`: the functions of two variables in the two
  notations.

## Main results

* `Published.Links.AbelianCoboundary.coboundary_snd`: the braiding parts agree.
* `Published.Links.AbelianCoboundary.coboundary_fst`: the associator parts agree.
* `Published.Links.AbelianCoboundary.mem_coboundaries_iff`: the group of coboundaries consists of the
  pairs of an associator part and a braiding part.
-/

namespace Published.Links.AbelianCoboundary

open groupCohomology groupCohomology.AddAbelianCocycle Multiplicative

variable {X M : Type*} [AddCommGroup X] [AddCommGroup M]

/-- The functions of two variables on an additive group and on the same group written
multiplicatively. -/
def cochainEquiv : (X → X → M) ≃ (Multiplicative X → Multiplicative X → Multiplicative M) :=
  Equiv.arrowCongr ofAdd (Equiv.arrowCongr ofAdd ofAdd)

/-- **The braiding parts of a coboundary agree.** For every function `κ` of two variables,
`groupCohomology.AddAbelianCocycle.dBraid κ` is the second component of the coboundary
`groupCohomology.mulAbelianCoboundary₃` of `κ`. -/
theorem coboundary_snd (κ : X → X → M) (a b : X) :
    (mulAbelianCoboundary₃ (cochainEquiv κ)).1.2 (ofAdd a) (ofAdd b) = ofAdd (dBraid κ a b) :=
  rfl

/-- The associator parts of a coboundary agree. -/
theorem coboundary_fst (κ : X → X → M) (a b d : X) :
    (mulAbelianCoboundary₃ (cochainEquiv κ)).1.1 (ofAdd a) (ofAdd b) (ofAdd d) =
      ofAdd (dAssoc κ a b d) :=
  rfl

/-- The group `groupCohomology.mulAbelianCoboundaries₃` of abelian coboundaries consists of the
pairs of an associator part and a braiding part, of one and the same function of two variables. -/
theorem mem_coboundaries_iff (z : mulAbelianCocycles₃ (Multiplicative X) (Multiplicative M)) :
    z ∈ mulAbelianCoboundaries₃ (Multiplicative X) (Multiplicative M) ↔
      ∃ κ : X → X → M,
        (∀ a b d, z.1.1 (ofAdd a) (ofAdd b) (ofAdd d) = ofAdd (dAssoc κ a b d)) ∧
          ∀ a b, z.1.2 (ofAdd a) (ofAdd b) = ofAdd (dBraid κ a b) := by
  constructor
  · rintro ⟨κ, rfl⟩
    obtain ⟨κ, rfl⟩ := cochainEquiv.surjective κ
    exact ⟨κ, coboundary_fst κ, coboundary_snd κ⟩
  · rintro ⟨κ, h1, h2⟩
    refine ⟨cochainEquiv κ, Subtype.ext (Prod.ext ?_ ?_)⟩
    · exact funext fun a => funext fun b => funext fun d => (coboundary_fst κ a b d).trans
        (h1 a b d).symm
    · exact funext fun a => funext fun b => (coboundary_snd κ a b).trans (h2 a b).symm

end Published.Links.AbelianCoboundary
