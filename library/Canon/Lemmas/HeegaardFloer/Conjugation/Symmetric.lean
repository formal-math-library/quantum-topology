/-
The conjugate of the conjugate of a diagram is the diagram.
-/
import Canon.HeegaardFloer.Conjugation
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# Conjugation of diagrams is symmetric

The identification of the surfaces of two conjugate diagrams is over the inclusions in the
manifold, whose differentials are injective, so it is a diffeomorphism; its inverse is
antiholomorphic again, so conjugation is a symmetric relation.

## Main results

* `HeegaardFloer.IsConjugateDiagram.bijective_mfderiv`: the differential of the identification.
* `HeegaardFloer.IsConjugateDiagram.symm`: conjugation is symmetric.
-/

open scoped Manifold ContDiff Topology

namespace HeegaardFloer.IsConjugateDiagram

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {D D' : AnalyticDiagram o} {h : D.Surface ≃ₜ D'.Surface}

/-- The differential of the identification of the surfaces of conjugate diagrams is bijective. -/
theorem bijective_mfderiv (hh : IsConjugateDiagram D D' h) (p : D.Surface) :
    Function.Bijective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h p) := by
  have hd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h p :=
    hh.2.2.2.2.1.1.mdifferentiableAt (by simp)
  have hι : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 3) D'.inclusion (h p) :=
    D'.isDiagram.complexStructure.contMDiff.mdifferentiableAt (by simp)
  have hinj : Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h p) := fun v w hvw => by
    refine D.isDiagram.complexStructure.injective_mfderiv p ?_
    rw [← hh.2.2.2.1, mfderiv_comp p hι hd]
    exact congrArg (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) D'.inclusion (h p)) hvw
  let L : ℂ →ₗ[ℝ] ℂ := (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h p).toLinearMap
  exact ⟨hinj, LinearMap.surjective_of_injective (f := L) hinj⟩

/-- The inverse of the identification of the surfaces of conjugate diagrams is antiholomorphic. -/
theorem isAntiholomorphic_symm (hh : IsConjugateDiagram D D' h) :
    IsAntiholomorphic h.symm := by
  have hloc : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ h := fun p =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      (BoundarylessManifold.isInteriorPoint' p)
      (Filter.Eventually.of_forall fun q => hh.2.2.2.2.1.1 q) (hh.bijective_mfderiv p)
  have hsm : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ h.symm := by
    have e : (hloc.diffeomorphOfBijective h.bijective).invFun = h.symm := funext fun y =>
      h.injective (((hloc.diffeomorphOfBijective h.bijective).right_inv y).trans
        (h.apply_symm_apply y).symm)
    exact e ▸ (hloc.diffeomorphOfBijective h.bijective).contMDiff_invFun
  refine ⟨hsm, fun q v => ?_⟩
  obtain ⟨p, rfl⟩ := h.surjective q
  have hd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h p :=
    hh.2.2.2.2.1.1.mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp p (hsm.mdifferentiableAt (by simp)) hd
  rw [show (⇑h.symm ∘ ⇑h) = id from funext h.symm_apply_apply, mfderiv_id] at hcomp
  obtain ⟨w, rfl⟩ : ∃ w : ℂ, (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h p w) = v :=
    (hh.bijective_mfderiv p).2 v
  have hcs : ∀ u : ℂ, (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h.symm (h p)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h p u)) = u := fun u => (DFunLike.congr_fun hcomp u).symm
  have hanti := hh.2.2.2.2.1.2 p w
  generalize mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h.symm (h p) = A at hcs ⊢
  have key : (show ℂ from A (-(show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h p (Complex.I * w)))) =
      -(Complex.I * w) := (map_neg A _).trans (congrArg Neg.neg (hcs (Complex.I * w)))
  rw [hanti, neg_neg] at key
  exact key.trans (congrArg (fun u : ℂ => -(Complex.I * u)) (hcs w).symm)

/-- Conjugation of diagrams is symmetric. -/
protected theorem symm (hh : IsConjugateDiagram D D' h) : IsConjugateDiagram D' D h.symm :=
  ⟨hh.1.symm, hh.2.2.1.symm, hh.2.1.symm,
    funext fun q => ((congrFun hh.2.2.2.1 (h.symm q)).symm).trans
      (congrArg D'.inclusion (h.apply_symm_apply q)),
    hh.isAntiholomorphic_symm, hh.2.2.2.2.2.2.1.symm, hh.2.2.2.2.2.1.symm,
    h.injective ((h.apply_symm_apply _).trans hh.2.2.2.2.2.2.2.symm)⟩

end HeegaardFloer.IsConjugateDiagram
