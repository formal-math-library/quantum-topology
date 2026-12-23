import Canon.Lemmas.Lie.SpectralYangBaxter.OfTensor
import Canon.Lemmas.Lie.SpectralYangBaxter.Periods
import Canon.Published.Lie.QuasiPeriod

/-!
# Quasi-periods for endomorphisms and for tensors

The Killing form turns a function `r` with values in `g ⊗ g`, for a simple Lie algebra `g`, into a
family `R` of endomorphisms of `g`. The quasi-periods of `r` are defined by an identity outside a
closed discrete set, those of `R` by the same identity at all points. For meromorphic functions they
agree when `R` is in normal form, that is, has the value `0` at its poles and no removable
singularities. A single wrong value of `R` can destroy all quasi-periods.

## Main results

* `Published.Links.QuasiPeriods.quasiPeriods_eq`: the quasi-periods agree for normal forms.
* `Published.Links.QuasiPeriods.quasiPeriods_toMeromorphicNFOn`: the quasi-periods of a meromorphic
  function are those of its normal form.
* `Published.Links.QuasiPeriods.exists_quasiPeriods_ne`: for other functions they may differ.
-/

noncomputable section

open TensorProduct Filter Topology Set LieAlgebra

namespace Published.Links.QuasiPeriods

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsSimple ℂ g]

attribute [local instance] basisNormedAddCommGroup basisNormedSpace

/-- A number is a quasi-period of a function exactly when the identity holds for its family of
endomorphisms outside a closed discrete set. -/
theorem mem_quasiPeriods_iff {r : ℂ → g ⊗[ℂ] g} {w : ℂ} :
    w ∈ Lie.quasiPeriods r ↔ ∃ A : g ≃ₗ⁅ℂ⁆ g, ∀ᶠ z in codiscrete ℂ,
      ∀ η, contractCLM g (r (z + w)) η = A (contractCLM g (r z) η) := by
  refine exists_congr fun A => eventually_congr (.of_forall fun z => ?_)
  rw [← (contractCLM g).injective.eq_iff, ContinuousLinearMap.ext_iff]
  refine forall_congr' fun η => ?_
  have h : contractCLM g (LinearMap.rTensor g (A : g →ₗ[ℂ] g) (r z)) η =
      A (contractCLM g (r z) η) := by
    rw [contractCLM_apply, killingContract_rTensor]
    rfl
  rw [← h]

omit [IsSimple ℂ g] in
/-- Functions that agree outside a closed discrete set have the same quasi-periods. -/
theorem quasiPeriods_congr {r r' : ℂ → g ⊗[ℂ] g} (h : r =ᶠ[codiscrete ℂ] r') :
    Lie.quasiPeriods r = Lie.quasiPeriods r' := by
  ext w
  refine exists_congr fun A => ?_
  have h1 : (fun u => r (u + w)) =ᶠ[codiscrete ℂ] fun u => r' (u + w) :=
    (Lie.tendsto_add_right_codiscrete w).eventually h
  have h2 := h.fun_comp (LinearMap.rTensor g (A : g →ₗ[ℂ] g))
  exact ⟨fun h3 => h1.symm.trans (h3.trans h2), fun h3 => h1.trans (h3.trans h2.symm)⟩

/-- **The quasi-periods agree**: if the family of endomorphisms of a function `r` with values in
`g ⊗ g` is meromorphic in normal form, its group `LieAlgebra.quasiPeriods` is the group
`Published.Lie.quasiPeriods` of `r`. As `LieAlgebra.contractCLM` is an equivalence, every family of
endomorphisms is that of exactly one `r`. -/
theorem quasiPeriods_eq {r : ℂ → g ⊗[ℂ] g}
    (h : MeromorphicNFOn (fun z => contractCLM g (r z)) univ) :
    LieAlgebra.quasiPeriods (fun z => contractCLM g (r z)) = Lie.quasiPeriods r := by
  ext w
  rw [mem_quasiPeriods_iff]
  refine exists_congr fun A => ⟨fun hA => .of_forall hA, fun hA z η => ?_⟩
  let Λ : (g →L[ℂ] g) →L[ℂ] (g →L[ℂ] g) :=
    ContinuousLinearMap.compL ℂ g g g (LinearMap.toContinuousLinearMap (A : g →ₗ[ℂ] g))
  have hΛ : Function.Injective Λ := fun P Q hPQ => ContinuousLinearMap.ext fun v =>
    A.injective (congrArg (fun T : g →L[ℂ] g => T v) hPQ)
  have h1 : MeromorphicNFAt (fun u => contractCLM g (r (u + w))) z :=
    meromorphicNFAt_comp_add_const_iff_meromorphicNFAt.2 (h (mem_univ _))
  have h2 : (fun u => contractCLM g (r (u + w))) =ᶠ[𝓝[≠] z] fun u => Λ (contractCLM g (r u)) := by
    have h3 := mem_codiscreteWithin_iff_forall_mem_nhdsNE.1 hA z (mem_univ z)
    rw [compl_univ, union_empty] at h3
    filter_upwards [h3] with u hu
    exact ContinuousLinearMap.ext hu
  exact congrArg (fun T : g →L[ℂ] g => T η) ((h1.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
    ((h (mem_univ z)).continuousLinearMap_apply Λ hΛ)).1 h2).eq_of_nhds

/-- The quasi-periods of a meromorphic function are those of the normal form of its family of
endomorphisms. -/
theorem quasiPeriods_toMeromorphicNFOn {r : ℂ → g ⊗[ℂ] g} (h : IsMeromorphicMapOn r univ) :
    LieAlgebra.quasiPeriods (toMeromorphicNFOn (fun z => contractCLM g (r z)) univ) =
      Lie.quasiPeriods r := by
  set G := toMeromorphicNFOn (fun z => contractCLM g (r z)) univ with hG
  have h1 : r =ᶠ[codiscrete ℂ] fun z => (contractCLM g).symm (G z) := by
    filter_upwards [toMeromorphicNFOn_eqOn_codiscrete (meromorphicOn_contractCLM h)] with z hz
    rw [hG, ← hz, LinearEquiv.symm_apply_apply]
  have h2 : (fun z => contractCLM g ((contractCLM g).symm (G z))) = G :=
    funext fun z => LinearEquiv.apply_symm_apply _ _
  rw [quasiPeriods_congr h1, ← quasiPeriods_eq (h2.symm ▸ meromorphicNFOn_toMeromorphicNFOn _ _),
    h2]

/-- Without the normal form the quasi-periods may differ: the function with a nonzero value at the
origin and the value zero at all other points has all numbers as quasi-periods, its family of
endomorphisms none but zero. -/
theorem exists_quasiPeriods_ne : ∃ r : ℂ → g ⊗[ℂ] g, Lie.quasiPeriods r = ⊤ ∧
    LieAlgebra.quasiPeriods (fun z => contractCLM g (r z)) = ⊥ := by
  classical
  refine ⟨fun z => if z = 0 then (contractCLM g).symm (.id ℂ g) else 0, ?_, ?_⟩
  · refine eq_top_iff.2 fun w _ => mem_quasiPeriods_iff.2 ⟨LieEquiv.refl, ?_⟩
    filter_upwards [(toFinite {0, -w}).compl_mem_codiscrete] with z hz η
    have h : z ≠ 0 ∧ z + w ≠ 0 := by simpa [eq_neg_iff_add_eq_zero] using hz
    rw [if_neg h.1, if_neg h.2]
    rfl
  · refine (AddSubgroup.eq_bot_iff_forall _).2 fun w ⟨A, hA⟩ => by_contra fun hw => ?_
    have : Nontrivial g := IsSimple.nontrivial ℂ g
    obtain ⟨η, hη⟩ := exists_ne (0 : g)
    have h := hA 0 η
    simp only [zero_add, hw, if_false, if_true, LinearEquiv.apply_symm_apply, map_zero] at h
    exact hη (A.injective (h.symm.trans (map_zero A).symm))

end Published.Links.QuasiPeriods
