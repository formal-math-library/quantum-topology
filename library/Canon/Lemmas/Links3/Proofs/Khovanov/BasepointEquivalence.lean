import Canon.Lemmas.Khovanov.Basepoint.Equiv
import Canon.Lemmas.Links3.Khovanov.ChainEquivalence
import Canon.Published3.Khovanov.BasepointEquivalence

/-!
# Equivalent Khovanov complexes with marked points

The proofs compare the Khovanov homologies of two diagrams by chain maps in the two directions that
are inverse to each other on the homology (`KhovanovB.BasepointEquiv`).  As the complexes are free
and bounded, such maps are chain homotopy equivalences, and they exist exactly when there is an
official equivalence (`Published3.Khovanov.IsBasepointEquivalence`).
-/

namespace Published3.Links.BasepointEquivalence

open Diagram Khovanov KhovanovB KhovanovB.BasepointEquiv

variable {R : Type*} [CommRing R] {D D' : PD}

/-- **Equivalence of Khovanov complexes with marked points.** Both notions relate the same
diagrams, for every relation between their arcs. -/
theorem exists_isBasepointEquivalence_iff (r : D.Edge → D'.Edge → Prop) :
    (∃ e, IsBasepointEquivalence R r e) ↔ BasepointEquiv R D D' r := by
  have hd (D : PD) (x : EnhancedState D → R) : chainsEquiv R D (differential R D x) =
      (khovanovMatrix R D).vecMulLinear (chainsEquiv R D x) := chainsEquiv_differential x
  have hd' (D : PD) (y) : (chainsEquiv R D).symm ((khovanovMatrix R D).vecMulLinear y) =
      differential R D ((chainsEquiv R D).symm y) := by
    rw [LinearEquiv.symm_apply_eq, hd, LinearEquiv.apply_symm_apply]
  have hx (D : PD) (a : D.Edge) (y) : (chainsEquiv R D).symm ((markMatrix R D a).vecMulLinear y) =
      basepointMap R D a ((chainsEquiv R D).symm y) := by
    rw [LinearEquiv.symm_apply_eq, chainsEquiv_basepointMap, LinearEquiv.apply_symm_apply]
  have hker (D : PD) {y} (h : (khovanovMatrix R D).vecMulLinear y = 0) :
      (chainsEquiv R D).symm y ∈ LinearMap.ker (differential R D) := by
    rw [LinearMap.mem_ker, ← hd', h, map_zero]
  constructor
  · rintro ⟨e, ⟨he, e', k, k', he', hk, hk'⟩, hr⟩
    refine ⟨(chainsEquiv R D').toLinearMap ∘ₗ e ∘ₗ (chainsEquiv R D).symm.toLinearMap,
      (chainsEquiv R D).toLinearMap ∘ₗ e' ∘ₗ (chainsEquiv R D').symm.toLinearMap, fun y => ?_,
      fun y => ?_, fun y hy => ?_, fun y hy => ?_, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl,
      fun j y hy => ?_⟩
    · have h := LinearMap.congr_fun he ((chainsEquiv R D).symm y)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hd'] at h ⊢
      rw [h, hd]
    · have h := LinearMap.congr_fun he' ((chainsEquiv R D').symm y)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hd'] at h ⊢
      rw [h, hd]
    · refine ⟨chainsEquiv R D (k ((chainsEquiv R D).symm y)), ?_⟩
      have h := congrArg (chainsEquiv R D) (LinearMap.congr_fun hk ((chainsEquiv R D).symm y))
      simpa [hd, LinearMap.mem_ker.1 (hker D hy)] using h.symm
    · refine ⟨chainsEquiv R D' (k' ((chainsEquiv R D').symm y)), ?_⟩
      have h := congrArg (chainsEquiv R D') (LinearMap.congr_fun hk' ((chainsEquiv R D').symm y))
      simpa [hd, LinearMap.mem_ker.1 (hker D' hy)] using h.symm
    · obtain ⟨u, hu⟩ := hr _ _ j.2 _ (hker D hy)
      refine ⟨chainsEquiv R D' u, ?_⟩
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hx]
      rw [← hd, hu, map_sub, chainsEquiv_basepointMap]
  · rintro ⟨f, g, hf, hg, hgf, hfg, -, -, hj⟩
    have hz0 {D : PD} {z} (hz : z ∈ LinearMap.ker (differential R D)) :
        (khovanovMatrix R D).vecMulLinear (chainsEquiv R D z) = 0 := by
      rw [← hd, LinearMap.mem_ker.1 hz, map_zero]
    refine ⟨(chainsEquiv R D').symm.toLinearMap ∘ₗ f ∘ₗ (chainsEquiv R D).toLinearMap,
      isChainEquivalence_of_homology _ (LinearMap.ext fun z => ?_) (fun z hz => ?_)
        fun z hz => ?_, fun a b hab z hz => ?_⟩
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hd, hf, hd']
    · rintro ⟨w, hw⟩
      obtain ⟨u, hu⟩ := hgf _ (hz0 hz)
      refine ⟨(chainsEquiv R D).symm (g (chainsEquiv R D' w) - u), ?_⟩
      have h := congrArg (fun v => g (chainsEquiv R D' v)) hw
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hd, hg,
        LinearEquiv.apply_symm_apply] at h
      rw [← hd', map_sub, hu, h, sub_sub_cancel, LinearEquiv.symm_apply_apply]
    · obtain ⟨u, hu⟩ := hfg _ (hz0 hz)
      refine ⟨(chainsEquiv R D).symm (g (chainsEquiv R D' z)), hker D ?_,
        -(chainsEquiv R D').symm u, ?_⟩
      · rw [← hg, hz0 hz, map_zero]
      · rw [map_neg, ← hd', hu]
        simp
    · obtain ⟨u, hu⟩ := hj ⟨(a, b), hab⟩ _ (hz0 hz)
      refine ⟨(chainsEquiv R D').symm u, ?_⟩
      rw [← hd', hu, map_sub, hx, ← chainsEquiv_basepointMap]
      rfl

end Published3.Links.BasepointEquivalence
