/-
The cup product form of a surface with boundary, in the proofs and officially.
-/
import Canon.Lemmas.Links2.Proofs.Bordism.FundamentalChain
import Canon.Lemmas.Links2.Proofs.Bordism.InteriorCohomology
import Canon.Other.Proofs.TQFT.CornerBordism.InteriorCohomology
import Canon.Published2.Bordism.InteriorCupForm

/-!
# The cup product form of a surface with boundary

The proofs compute the cup product of two classes that vanish on the boundary from cocycles that
vanish near the boundary, and officially cocycles relative to the boundary are taken. A surface of
the proofs has the opposite orientation as an official surface, so the two forms differ by a sign.

## Main results

* `Published2.Links.Bordism.interiorCupForm_official`
-/

open AlgebraicTopology

noncomputable section

namespace Published2.Links.Bordism

/-- The value of a cup product of one-cochains on a chain is the same in the proofs. -/
theorem linearCombination_cochainCup_symm {A : Type} [TopologicalSpace A]
    (φ ψ : singularCochain A ℝ 1) (c : Canon.singularChains A 2) :
    Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 1 1 φ ψ)
        ((otherChainEquiv A 2).symm c) =
      Canon.evalChain (Canon.realCupCochain (otherCochain φ) (otherCochain ψ)) c := by
  have h := evalChain_otherCochain (cochainCup (LinearMap.mul ℝ ℝ) 1 1 φ ψ)
    ((otherChainEquiv A 2).symm c)
  rw [otherCochain_cochainCup] at h
  exact h.symm.trans (congrArg (Canon.evalChain _) ((otherChainEquiv A 2).apply_symm_apply c))

variable {X Y : Canon.ClosedOrientedManifold 1} (W : Canon.Bordism X Y)

/-- The natural isomorphism of first real cohomology on the classes that vanish on the boundary. -/
def interiorCohomologyEquiv :
    Published2.Bordism.interiorCohomology (official W) 1 ≃ₗ[ℝ] W.interiorCohomology :=
  (otherRealCohomologyEquiv W.carrier).ofSubmodules _ _ (map_interiorCohomology W)

/-- **The cup product forms agree up to the orientation.** For every bordism between closed curves
the official form of the official surface, whose orientation is the opposite one, is the negative of
the form of the proofs. -/
theorem interiorCupForm_official (u v : Published2.Bordism.interiorCohomology (official W) 1) :
    Published2.Bordism.interiorCupForm (official W) u v =
      -W.interiorCupForm (interiorCohomologyEquiv W u) (interiorCohomologyEquiv W v) := by
  obtain ⟨φ, rfl⟩ := Published2.Bordism.interiorClass_surjective (official W) 1 u
  obtain ⟨ψ, rfl⟩ := Published2.Bordism.interiorClass_surjective (official W) 1 v
  obtain ⟨z, hz⟩ := (official W).exists_isFundamentalCycle
  refine (Exists.choose_spec (ExistsUnique.exists
    (Published2.Bordism.existsUnique_cupForm (official W))) z hz φ ψ).trans ?_
  obtain ⟨c, rfl⟩ := (officialChain W 2).surjective z
  have hc := (isFundamentalCycle_officialChain_iff W).1 hz
  rw [pow_one, neg_one_zsmul] at hc
  set u := interiorCohomologyEquiv W (Published2.Bordism.interiorClass (official W) 1 φ)
  set v := interiorCohomologyEquiv W (Published2.Bordism.interiorClass (official W) 1 ψ)
  have hu : (u : Canon.RealFirstCohomology W.carrier).IsRepresentedBy (otherCochain φ.1) :=
    isRepresentedBy_otherRealCohomologyEquiv_mk (X := W.carrier) ⟨φ.1, φ.2.2⟩
  have hv : (v : Canon.RealFirstCohomology W.carrier).IsRepresentedBy (otherCochain ψ.1) :=
    isRepresentedBy_otherRealCohomologyEquiv_mk (X := W.carrier) ⟨ψ.1, ψ.2.2⟩
  obtain ⟨a, ha, na⟩ := W.exists_isCollarNull_isRepresentedBy u.2
  obtain ⟨b, hb, nb⟩ := W.exists_isCollarNull_isRepresentedBy v.2
  rw [W.interiorCupForm_eq_evalChain (W.isClassAway_of_isFundamentalCycle hc) ha hb na, map_neg,
    neg_neg]
  have hpush : officialChain W 2 c = (otherChainEquiv W.carrier 2).symm c :=
    singularChainPush_id' (X := W.carrier) 2 _
  have hcollar : (Canon.collarModel 1).boundary W.carrier ⊆ (W.away 1)ᶜ := fun w hw h =>
    (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint w).1
      (W.isInteriorPoint_of_mem_away one_pos h) hw
  refine (congrArg (Finsupp.linearCombination ℤ _) hpush).trans
    ((linearCombination_cochainCup_symm (A := W.carrier) φ.1 ψ.1 c).trans
      (Canon.evalChain_cup_congr_of_null (S := (Canon.collarModel 1).boundary W.carrier) ?_
        hu ha hv hb (fun σ hσ => na σ (hσ.trans hcollar)) fun σ hσ => ?_))
  · have h := neg_mem hc.1
    rw [← map_neg, neg_neg] at h
    exact h
  · exact Manifold.IntersectionForm.apply_eq_zero_of_mem_relativeCochains ψ.2.1 _ fun s =>
      (isBoundaryPoint_officialPoint_iff W).2 (hσ ⟨s, rfl⟩)

end Published2.Links.Bordism
