/-
The equivariant Thom class on the total space of an orbibundle.
-/
import Canon.Lemmas.GromovWitten.Orbibundle.Degree
import Canon.Lemmas.GromovWitten.Orbibundle.LinearAction

/-!
# The equivariant Thom class on the total space

The total space of an orbibundle with a linear action of the multiplicative group is a part of its
homotopy quotient.  The equivariant Thom class restricts to the class of a Thom cocycle there, and
the product with this cocycle is injective on the cohomology of the base.

## Main definitions

* `GromovWitten.Orbibundle.LinearAction.ofTotal`: the total space in the homotopy quotient.

## Main results

* `GromovWitten.Orbibundle.LinearAction.exists_isThomCocycle`.
-/

open AlgebraicTopology Set StableMappingClass.Moduli StableMappingClass.Recon OpenCochains

noncomputable section

namespace GromovWitten.Orbibundle.LinearAction

attribute [local instance] nonzeroSeqAction

variable {B : Type} [TopologicalSpace B] {D v : ℕ} {chart : B → OrbifoldChart D B} {w : Fin v → ℕ}
  {E : Orbibundle chart w} (ρ : E.LinearAction)

/-- The total space as a part of its homotopy quotient. -/
def ofTotal : C(E.Total, HomotopyQuotient Unit ρ.Space) :=
  atBasic ρ.Space

/-- A vector which is not zero is not zero in the homotopy quotient. -/
theorem mapsTo_ofTotal : MapsTo ρ.ofTotal (range E.zero)ᶜ (range ρ.borelZero)ᶜ := fun _ hx h =>
  hx ((ρ.toHomotopyQuotient_mem_range _).1 h)

/-- **The equivariant Thom class restricts to a Thom cocycle**, with which the product is injective
on the cohomology of the base. -/
theorem exists_isThomCocycle [CompactSpace B] [Nonempty B] (hv : v ≠ 0) :
    ∃ τ ∈ relativeCocycles ℂ E.Total ℂ (range E.zero)ᶜ (2 * v), E.IsThomCocycle τ ∧
      singularCochainMap ℂ ℂ (2 * v) ρ.ofTotal ρ.thomCochain - τ ∈
        relativeCoboundaries ℂ E.Total ℂ (range E.zero)ᶜ (2 * v) ∧
      ∀ {k N : ℕ} (_ : v + k = N) (a : singularCocyclesB ℂ B ℂ (2 * k)),
        KillsRelCycles (range E.zero) univ (cochainCupAux (LinearMap.mul ℂ ℂ) (2 * v) (2 * k)
          (2 * N) τ (singularCochainMap ℂ ℂ (2 * k) E.proj a.1)) →
            a.1 ∈ singularCoboundariesB ℂ B ℂ (2 * k) := by
  obtain _ | m := v
  · exact absurd rfl hv
  refine ⟨E.thomCocycle.1, E.thomCocycle.2, E.isThomCocycle_thomCocycle, ?_, fun {k N} h a ha => ?_⟩
  · refine (relativeCohomology.mk_eq_mk_iff (relativeCocycleMap ℂ ℂ (2 * (m + 1)) ρ.ofTotal
      ρ.mapsTo_ofTotal ⟨_, ρ.thomCochain_mem⟩) E.thomCocycle).1 ((E.orbiAtlas.eq_thomClass
        fun i x => ?_).trans (E.orbiAtlas.eq_thomClass fun _ => E.map_fibre_thomCocycle _).symm)
    have h := ρ.map_thomCochain_sub_mem x fun _ => NonzeroSeq.basic
    refine (relativeCohomology.map_mk ..).trans (((relativeCohomology.mk_eq_mk_iff _
      (originClass ℂ m).out).2 ?_).trans (Quotient.out_eq _))
    exact h
  · obtain ⟨M, hM⟩ : ∃ M, 2 * N = M + 1 := ⟨2 * (m + k) + 1, by omega⟩
    rw [hM] at ha
    exact mem_singularCoboundaries_of_killsRelCycles (by omega) ha

end GromovWitten.Orbibundle.LinearAction
