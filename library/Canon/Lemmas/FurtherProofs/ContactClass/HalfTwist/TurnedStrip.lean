/-
A strip in a page, turned with the pages, is a chart.
-/
import Canon.Lemmas.FloerApplications.Contact.PageTurn

/-!
# Turned strips

A strip immersed in a page of an open book and turned with the pages is a local diffeomorphism from
the product of the time and the strip.

## Main results

* `HalfTwist.isLocalDiffeomorphAt_turnedStrip`: the local diffeomorphism.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass.HalfTwist

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ} {L : Knot.Link (𝓡 3) M n} {π : M → ℂ}

/-- **A turned strip is a chart.**  Let `H` turn the pages and let `F` immerse an open set in the
page of angle `π`.  Then `(t, z) ↦ H t (F z)` is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_turnedStrip
    (hsm : ∀ x ∉ ⋃ i, range (L i), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π x)
    {H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => H p.1 p.2)
    (hturn : HeegaardFloer.IsContactDiagram.IsPageTurn L π fun t => (H t).toHomeomorph)
    {F : ℝ × ℝ → M} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hF : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ F U)
    (himm : ∀ p ∈ U, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) F p))
    (hpage : ∀ p ∈ U, π (F p) = -1 ∧ F p ∉ ⋃ i, range (L i)) {p : ℝ × ℂ}
    (hp : (p.2.re, p.2.im) ∈ U) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞
      (fun q : ℝ × ℂ => H q.1 (F (q.2.re, q.2.im))) p := by
  obtain ⟨-, -, hfix, hang⟩ := hturn
  have hoff : ∀ t, ∀ q ∉ ⋃ i, range (L i), H t q ∉ ⋃ i, range (L i) := fun t q hq h => hq <| by
    rwa [(H t).injective ((hfix t _ h).trans rfl)] at h
  let e : ℝ × ℂ →L[ℝ] ℝ × ℝ := (Complex.reCLM.prod Complex.imCLM).comp
    (ContinuousLinearMap.snd ℝ ℝ ℂ)
  let G : ℝ × ℂ → M := fun q => H q.1 (F (e q))
  have hV : IsOpen (e ⁻¹' U) := hU.preimage e.continuous
  have hG : ∀ q ∈ e ⁻¹' U, ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ G q := fun q hq =>
    (hH _).comp (f := fun q : ℝ × ℂ => (q.1, F (e q))) q
      ((ContinuousLinearMap.fst ℝ ℝ ℂ).contDiff.contMDiff.contMDiffAt.prodMk
        ((hF.contMDiffAt (hU.mem_nhds hq)).comp q e.contDiff.contMDiff.contMDiffAt))
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (f := G) (by simp)
    BoundarylessManifold.isInteriorPoint (mem_of_superset (hV.mem_nhds hp) hG) ?_
  let D : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) G p
  -- the angle grows with the time
  have hker : ∀ v, D v = 0 → v.1 = 0 := fun v hv => by
    have hπG : π ∘ G =ᶠ[𝓝 p] fun q => -Complex.exp ((q.1 : ℂ) * Complex.I) := by
      filter_upwards [hV.mem_nhds hp] with q hq
      obtain ⟨h1, h2⟩ := hpage _ hq
      show π ((H q.1).toHomeomorph (F (e q))) = _
      rw [hang _ _ h2, h1, Circle.coe_exp]
      ring
    have hexp : HasFDerivAt (fun q : ℝ × ℂ => -Complex.exp ((q.1 : ℂ) * Complex.I))
        (-(Complex.exp ((p.1 : ℂ) * Complex.I) • (Complex.I • (Complex.ofRealCLM.comp
          (ContinuousLinearMap.fst ℝ ℝ ℂ))))) p :=
      ((((Complex.ofRealCLM.comp
        (ContinuousLinearMap.fst ℝ ℝ ℂ)).hasFDerivAt).mul_const Complex.I).cexp).neg
    have h1 := mfderiv_comp_apply p (g := π) (f := G)
      ((hsm (G p) (hoff _ _ (hpage _ hp).2)).mdifferentiableAt (by simp))
      ((hG p hp).mdifferentiableAt (by simp)) v
    rw [hπG.mfderiv_eq, mfderiv_eq_fderiv, hexp.fderiv] at h1
    have h2 : (-(Complex.exp ((p.1 : ℂ) * Complex.I) • (Complex.I • ((v.1 : ℝ) : ℂ)))) = 0 :=
      h1.trans ((congrArg _ hv).trans (map_zero _))
    simpa using h2
  -- at a fixed time it is the strip in a turned page
  let E : ℝ × ℝ →L[ℝ] ℂ := Complex.equivRealProdCLM.symm
  have hE : ∀ z : ℂ, E (z.re, z.im) = z := Complex.equivRealProdCLM.symm_apply_apply
  have hι : HasFDerivAt (fun z : ℝ × ℝ => (p.1, E z)) ((0 : ℝ × ℝ →L[ℝ] ℝ).prod E) (e p) :=
    (hasFDerivAt_const _ _).prodMk E.hasFDerivAt
  have hιp : ((p.1, E (e p)) : ℝ × ℂ) = p := Prod.ext rfl (hE p.2)
  have hinj : Injective D := (injective_iff_map_eq_zero D).2 fun v hv => by
    have hv1 := hker v hv
    have h1 := mfderiv_comp_apply (e p) (g := G) (f := fun z : ℝ × ℝ => (p.1, E z))
      (by rw [hιp]; exact (hG p hp).mdifferentiableAt (by simp))
      hι.differentiableAt.mdifferentiableAt (e v)
    have h2 : G ∘ (fun z : ℝ × ℝ => (p.1, E z)) = H p.1 ∘ F := funext fun z => by
      show H p.1 (F (e (p.1, E z))) = H p.1 (F z)
      rw [show e (p.1, E z) = z from Complex.equivRealProdCLM.apply_symm_apply z]
    have h3 := mfderiv_comp_apply (e p) (g := H p.1) (f := F)
      ((H p.1).contMDiff.contMDiffAt.mdifferentiableAt (by simp))
      ((hF.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)) (e v)
    rw [h2, hιp, mfderiv_eq_fderiv, hι.fderiv] at h1
    have h4 : (((0 : ℝ × ℝ →L[ℝ] ℝ).prod E) (e v) : ℝ × ℂ) = v := Prod.ext hv1.symm (hE v.2)
    have h5 : e v = 0 := (injective_iff_map_eq_zero _).1 (himm _ hp) _ <|
      (injective_iff_map_eq_zero _).1
        ((H p.1).mfderivToContinuousLinearEquiv (by simp) (F (e p))).injective _ <|
        h3.symm.trans (h1.trans ((congrArg D h4).trans hv))
    rw [← h4, h5, map_zero]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D.toLinearMap)
    (by simp [Complex.finrank_real_complex])).1 hinj⟩

end FurtherProofs.ContactClass.HalfTwist
