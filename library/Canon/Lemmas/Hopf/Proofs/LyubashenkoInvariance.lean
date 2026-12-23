import Canon.Hopf.FDRep.RibbonTwist
import Canon.Lemmas.Hopf.Proofs.LyubashenkoNumber

/-!
# Lyubashenko's number depends on the framed link alone

For the modules of a 3-modular Hopf algebra the number `φ(T_L, α)` is calculated from a tangle `T_L`
that is cut out of a framed link `L`.  It depends only on `L` and `α`: neither the diagram nor the
order, the directions and the cuts of the components matter.

## Main results

* `Hopf.isLyubashenkoValue_iff_of_isotopicB`
-/

open CategoryTheory MonoidalCategory TensorProduct
open scoped Manifold

namespace Hopf

universe u v

variable {k : Type u} {A : Type v} [Field k] [Ring A] [HopfAlgebra k A] [Module.Finite k A]
  {R : A ⊗[k] A} {κ : A}

attribute [local instance] FDRep.rigidCategory

/-- **The number `φ(T_L, α)` depends only on the framed link `L` and on `α`.**  Bottom tangles whose
closures are isotopic as framed links, whatever the order and the directions of the components,
have the same number. -/
theorem isLyubashenkoValue_iff_of_isotopicB {T T' : List (List Diagram.Elementary)} {m : ℕ}
    {L L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    (hT : Diagram.Sliced.IsClosureLink T m L) (hT' : Diagram.Sliced.IsClosureLink T' m L')
    (h : L.IsotopicB L') (α : A →ₗ[k] k) (z : k) :
    IsLyubashenkoValue k R κ α T m z ↔ IsLyubashenkoValue k R κ α T' m z := by
  suffices key : ∀ {T T' : List (List Diagram.Elementary)}
      {L L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m},
      Diagram.Sliced.IsClosureLink T m L → Diagram.Sliced.IsClosureLink T' m L' →
        L.IsotopicB L' → IsLyubashenkoValue k R κ α T m z → IsLyubashenkoValue k R κ α T' m z from
    ⟨key hT hT' h, key hT' hT h.symm⟩
  intro T T' L L' hT hT' h hz
  have H := hz.1
  have hv := H.toIsUniversalRMatrix.isRibbonElement_of_isPivotalElem H.toIsPivotalElem
    H.sq_mul_antipode
  let _ := FDRep.braidedCategory H.toIsUniversalRMatrix
  have hF := FDRep.isDualCoend_modulesCoendLeg (k := k) (A := A)
  obtain ⟨e, he⟩ := FDRep.exists_dualEquiv hF
  obtain ⟨γ, hγ⟩ := hF.exists_isDualCoendAntipode
  have key {T : List (List Diagram.Elementary)}
      {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
      (hT : Diagram.Sliced.IsClosureLink T m L) :=
    isLyubashenkoValue_iff_exists_coendMorphism H (fun _ _ => rfl) (FDRep.ribbonTwist hv).2
      (fun X => congrArg X.ρ (H.toIsUniversalRMatrix.mul'_comm_mul_tmul_one H.toIsPivotalElem).symm)
      hF hγ e (fun X x φ a => (LinearMap.congr_fun (he X (x ⊗ₜ φ)) a).trans
        (matrixCoeff_tmul_apply ..)) hT α z
  obtain ⟨β, h1, h2, K, ⟨K', f, h3, h4, h5, h6⟩, hK⟩ := (key hT).1 hz
  exact (key hT').2 ⟨β, h1, h2, K, ⟨K', f, h3, h4, h5, h6.trans h⟩, hK⟩

end Hopf
