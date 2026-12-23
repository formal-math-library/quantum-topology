/-
Coinvariants of integrable modules on compact Riemann surfaces are finite-dimensional.
-/
import Canon.Lemmas.ConformalBlock.Finiteness.Coinvariants
import Canon.Lemmas.FurtherProofs.LevelVacua.LevelData

/-!
# Finite-dimensional coinvariants

The Laurent tails of functions have finite codimension on every compact Riemann surface, connected
or not, with any number of marked points.  So the coinvariants of the integrable modules of one
level are finite-dimensional.

## Main results

* `LevelVacua.finite_quotient_conformalRelations`: finite coinvariants.
* `LevelVacua.finiteDimensional_dualAnnihilator`: the forms which kill the relations.
-/

noncomputable section

open scoped TensorProduct Manifold ContDiff
open CFT LieAlgebra LieAlgebra.AffineLaurent

attribute [local instance 1100] HahnSeries.instAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

namespace LevelVacua

variable (D : LevelData)

/-- A subspace stable under all loops is everything once it contains the highest vector. -/
theorem eq_top_of_loop_apply_mem (w : D.Label) (S : Submodule ℂ (D.module w))
    (hv : D.highestVector w ∈ S)
    (hS : ∀ f x, ∀ m ∈ S, (D.rep w).toLieHom (loop _ _ (f ⊗ₜ x)) m ∈ S) : S = ⊤ := by
  refine (D.isIntegrable w).gen S hv fun u m hm => ?_
  suffices (Submodule.compatibleMaps S S).comap (D.rep w).toLieHom.toLinearMap = ⊤ from
    (this ▸ Submodule.mem_top : u ∈ (Submodule.compatibleMaps S S).comap _) hm
  exact eq_top_of_loop_mem (fun f x => hS f x) fun m hm => by
    simpa [(D.rep w).map_center] using S.smul_mem (D.level : ℂ) hm

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Coinvariants are finite-dimensional** on every compact Riemann surface, connected or not,
for the modules of one level at any finite set of points. -/
theorem finite_quotient_conformalRelations (P : InsertionData X ι) (lab : ι → D.Label) :
    Module.Finite ℂ
      ((⨂[ℂ] i, D.module (lab i)) ⧸ conformalRelations P fun i => D.rep (lab i)) := by
  choose V hfg hvV hstab using fun i => D.exists_fg_stable (lab i)
  have := P.finite_quotient_expansions_sup_powerTuples
  obtain ⟨U, hU, hUtop⟩ := exists_fg_sup_tupleRelations_eq_top (fun i => D.rep (lab i))
    (E := P.expansions) hfg hstab
    (fun i S hVS hS => eq_top_of_loop_apply_mem D _ S (hVS (hvV i)) hS)
    D.span_nilpotents fun i x hx k u => D.exists_pow_apply_eq_zero _ hx _ u
  have htop : conformalRelations P (fun i => D.rep (lab i)) ⊔ U = ⊤ := by
    refine top_unique (hUtop.ge.trans (sup_le_sup_right (Submodule.span_le.2 ?_) _))
    rintro _ ⟨c, ⟨f, hf, hc⟩, x, u, rfl⟩
    rw [SetLike.mem_coe, tupleAction_apply, LinearMap.sum_apply]
    exact Submodule.subset_span ⟨x, f, c, u, hf, hc, rfl⟩
  have : Module.Finite ℂ U := Module.Finite.iff_fg.2 hU
  refine Module.Finite.of_surjective ((conformalRelations P _).mkQ.comp U.subtype) ?_
  rw [← LinearMap.range_eq_top, LinearMap.range_comp, Submodule.range_subtype]
  have h := congrArg (Submodule.map (conformalRelations P fun i => D.rep (lab i)).mkQ) htop
  rwa [Submodule.map_sup, Submodule.mkQ_map_self, bot_sup_eq, Submodule.map_top,
    Submodule.range_mkQ] at h

/-- The forms which kill the relations make a space of finite dimension. -/
theorem finiteDimensional_dualAnnihilator (P : InsertionData X ι) (lab : ι → D.Label) :
    FiniteDimensional ℂ (conformalRelations P fun i => D.rep (lab i)).dualAnnihilator := by
  have := finite_quotient_conformalRelations D P lab
  exact Module.Finite.equiv (Submodule.dualQuotEquivDualAnnihilator _)

end LevelVacua

end
