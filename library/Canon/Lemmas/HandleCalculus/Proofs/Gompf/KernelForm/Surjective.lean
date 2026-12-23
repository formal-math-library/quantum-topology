/-
Maps of closed four-manifolds that are homotopic to a homeomorphism are onto.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.DegreeOne
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.FundamentalChain

/-!
# Maps homotopic to a homeomorphism are onto

The image of a fundamental chain under such a map generates the local homology at every point, so
the chain reaches every point.

## Main results

* `HandleCalculus.Gompf.surjective_of_homotopic_homeomorph`
-/

open Canon Function Set
open HandleCalculus.Wall (ClosedFour)

namespace HandleCalculus.Gompf

/-- **A map of closed four-manifolds that is homotopic to a homeomorphism is onto.** -/
theorem surjective_of_homotopic_homeomorph {M N : ClosedFour} (h : M.carrier ≃ₜ N.carrier)
    {f : C(M.carrier, N.carrier)} (hf : f.Homotopic (h : C(M.carrier, N.carrier))) :
    Surjective f := by
  intro y
  by_contra! hy
  obtain ⟨K⟩ := hf
  have h1 := isLocalGenerator_pushTwisted h preimage_empty K (fun _ _ hx => hx.elim)
    (by rw [boundary_fundamentalChain]; exact zero_mem _)
    (isLocalGenerator_fundamentalChain M ℤ (h.symm y))
  rw [h.apply_symm_apply] at h1
  refine one_ne_zero (h1.eq_zero 1 ?_)
  rw [one_smul]
  refine isRelNull_of_mem (pushTwisted_mem_awayChains f (mapsTo_empty f ∅) (K := ∅)
    (fun x _ => hy x) ?_)
  rw [awayChains_empty]
  trivial

end HandleCalculus.Gompf
