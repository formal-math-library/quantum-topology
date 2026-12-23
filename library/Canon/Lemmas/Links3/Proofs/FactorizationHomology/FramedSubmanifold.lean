import Canon.Bridge.Proofs.FactorizationHomology.CubesDiscs.Manifold
import Canon.Published3.FactorizationHomology.OpenFramedManifold

/-!
# Framed manifolds and their open subsets

For the proofs a framed manifold is a submanifold of a vector space with a continuous basis of its
tangent spaces (`Canon.FramedSubmanifold`); the official framed manifolds lie in some `ℝ^r × ℝ^n`
and are recorded by the coordinates of their tangent vectors.  An injective linear map of the vector
space into `ℝ^r × ℝ^n` takes the first to the second (`Canon.FramedSubmanifold.toFramedManifold`).

## Main results

* `Published3.Links.FramedSubmanifold.exists_existsUnique_toFramedManifold_eq`: framed manifolds.
* `Published3.Links.FramedSubmanifold.toFramedManifold_restrictOpen`: their open subsets.
-/

open FactorizationHomology TopologicalSpace

namespace Published3.Links.FramedSubmanifold

variable {n r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (L : E →L[ℝ] (Fin r → ℝ) × (Fin n → ℝ)) (hL : Function.Injective L)

/-- A framed submanifold is determined by its official framed manifold. -/
theorem injective_toFramedManifold :
    Function.Injective fun M : Canon.FramedSubmanifold n E => M.toFramedManifold L hL := by
  intro M M' h
  replace h : M.toFramedManifold L hL = M'.toFramedManifold L hL := h
  have hc : M.carrier = M'.carrier := by
    have h1 := congrArg FramedManifold.support h
    rw [M.support_toFramedManifold, M'.support_toFramedManifold] at h1
    exact ((toInf_injective r n).comp hL).image_injective h1
  have hv : ∀ (p : M.carrier) (p' : M'.carrier), p.1 = p'.1 → M.vec p = M'.vec p' := by
    intro p p' hp
    funext a
    have h1 := (M.mem_toFramedManifold_iff L hL p _ (Pi.single a 1)).2 rfl
    rw [h, hp, M'.mem_toFramedManifold_iff] at h1
    have h2 := hL (toInf_injective r n h1)
    simpa [M.frameMap_apply, M'.frameMap_apply, Pi.single_apply] using h2
  obtain ⟨C, _, v, _, _, _⟩ := M
  obtain ⟨C', _, v', _, _, _⟩ := M'
  obtain rfl : C = C' := hc
  obtain rfl : v = v' := funext fun p => hv p p rfl
  rfl

/-- **Framed manifolds.**  Every official framed manifold comes from exactly one framed submanifold
of `ℝ^r × ℝ^n`, for some `r`. -/
theorem exists_existsUnique_toFramedManifold_eq (G : FramedManifold n) :
    ∃ r, ∃! M : Canon.FramedSubmanifold n ((Fin r → ℝ) × (Fin n → ℝ)),
      M.toFramedManifold (ContinuousLinearMap.id ℝ _) Function.injective_id = G := by
  obtain ⟨r, M, hM⟩ := G.exists_framedSubmanifold
  exact ⟨r, M, hM, fun M' hM' => injective_toFramedManifold _ _ (hM'.trans hM.symm)⟩

/-- **Open subsets.**  An open subset of a framed submanifold, with the restricted framing, is the
official open subset of the framed manifold. -/
theorem toFramedManifold_restrictOpen (M : Canon.FramedSubmanifold n E) (U : Opens M.carrier) :
    (M.restrictOpen U).toFramedManifold L hL =
      openFramedManifold (M.toFramedManifold L hL) ((M.carrierHomeomorph L hL).opensCongr U) := by
  refine FramedManifold.ext (Set.ext fun g => ⟨?_, ?_⟩)
  · rintro ⟨⟨_, p, hp, rfl⟩, w, rfl⟩
    refine ⟨⟨p, w, rfl⟩, M.carrierHomeomorph L hL p, ?_, rfl⟩
    change (M.carrierHomeomorph L hL).symm (M.carrierHomeomorph L hL p) ∈ U
    rwa [Homeomorph.symm_apply_apply]
  · rintro ⟨⟨p, w, rfl⟩, y, hy, h⟩
    obtain rfl : M.carrierHomeomorph L hL p = y := Subtype.ext h.symm
    change (M.carrierHomeomorph L hL).symm (M.carrierHomeomorph L hL p) ∈ U at hy
    rw [Homeomorph.symm_apply_apply] at hy
    exact ⟨⟨p.1, p, hy, rfl⟩, w, rfl⟩

end Published3.Links.FramedSubmanifold
