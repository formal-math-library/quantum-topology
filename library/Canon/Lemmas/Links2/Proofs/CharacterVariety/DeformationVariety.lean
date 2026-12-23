import Canon.Bridge.Proofs.QHolonomic.KnotAPolynomial
import Canon.Lemmas.APolynomial.Knot
import Canon.Other.Proofs.CharacterVariety.DeformationVariety

/-!
# The deformation variety of a knot and its Zariski closure

The official `Knot.deformationVariety` of a knot is the set of the pairs `(l, m)` of eigenvalues of
longitude and meridian in the representations of the knot group in `SL(2, ℂ)` that are upper
triangular on the boundary torus.  `Canon.CharacterVariety.IsDeformationVariety` speaks of the
Zariski closure of this set in the plane, read off any tame tube with the preferred framing.

## Main results

* `Published2.Links.CharacterVariety.mem_eigenvalueSet_iff_mem_deformationVariety`: the eigenvalue
  pairs of a tube are the points of the official set.
* `Published2.Links.CharacterVariety.isDeformationVariety_iff`: the other notion is the Zariski
  closure of the official one.
-/

open Canon.CharacterVariety Metric
open scoped Manifold Polynomial

noncomputable section

namespace Published2.Links.CharacterVariety

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- **The eigenvalue pairs of a tube.**  The pairs of eigenvalues of longitude and meridian, read
off any tame Seifert-framed tube about a knot, are the points of the official deformation variety
of the knot. -/
theorem mem_eigenvalueSet_iff_mem_deformationVariety {τ : Canon.SolidTorus → Canon.SphereThree}
    (hτ : Canon.IsTube τ) (ho : Canon.IsOrientationPreservingTube τ)
    (hS : Canon.IsSeifertFramed τ) (hK : Canon.tubeCore τ = K.carrier) (x : ℂ × ℂ) :
    x ∈ eigenvalueSet hτ.meridianClass hτ.longitudeClass ↔
      ![x.1, x.2] ∈ Knot.deformationVariety K := by
  obtain ⟨_, μ, ℓ, hp⟩ := Knot.exists_basePoint_isPeripheralPair K
  rw [hp.eigenvalueSet_eq_of_tube hτ ho hS hK, Knot.deformationVariety_eq hp]
  exact APolynomial.mem_eigenvalueSet_iff_other ℓ μ x

/-- The Zariski closure of a set of pairs of complex numbers, read at the points `![l, m]`. -/
theorem mem_planeZariskiClosure_iff {S : Set (ℂ × ℂ)} {V : Set (Fin 2 → ℂ)}
    (h : ∀ x, x ∈ S ↔ ![x.1, x.2] ∈ V) (x : ℂ × ℂ) :
    x ∈ planeZariskiClosure S ↔
      ![x.1, x.2] ∈ MvPolynomial.zeroLocus ℂ (MvPolynomial.vanishingIdeal ℂ V) := by
  have hV : ∀ w : Fin 2 → ℂ, w ∈ V ↔ (w 0, w 1) ∈ S := fun w => by
    rw [h, show ![w 0, w 1] = w from List.ofFn_inj.1 rfl]
  constructor
  · intro hx p hp
    rw [← APolynomial.evalEval_toIterated]
    refine hx _ fun y hy => ?_
    rw [APolynomial.evalEval_toIterated]
    exact hp _ ((h y).1 hy)
  · intro hx p hp
    have := hx (APolynomial.toIterated.symm p) (MvPolynomial.mem_vanishingIdeal_iff.2 fun w hw => by
      rw [← show ![w 0, w 1] = w from List.ofFn_inj.1 rfl, ← APolynomial.evalEval_toIterated,
        RingEquiv.apply_symm_apply]
      exact hp _ ((hV w).1 hw))
    rwa [← APolynomial.evalEval_toIterated, RingEquiv.apply_symm_apply] at this

/-- **The deformation variety.**  A set of pairs is the deformation variety of a knot in the sense
of `Canon.CharacterVariety.IsDeformationVariety` exactly when it is the Zariski closure of the
official `Knot.deformationVariety` of the knot, for every knot of the 3-sphere. -/
theorem isDeformationVariety_iff (V : Set (ℂ × ℂ)) :
    IsDeformationVariety K.carrier V ↔
      ∀ x, x ∈ V ↔ ![x.1, x.2] ∈
        MvPolynomial.zeroLocus ℂ (MvPolynomial.vanishingIdeal ℂ (Knot.deformationVariety K)) := by
  constructor
  · rintro ⟨τ, hτ, ho, hS, hK, rfl⟩
    exact mem_planeZariskiClosure_iff (mem_eigenvalueSet_iff_mem_deformationVariety hτ ho hS hK)
  · intro h
    have := EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
    obtain ⟨T, hz, ho, -⟩ :=
      Knot.Tube.exists_isZeroFramed_preservesOrientation_sphere K isOpen_univ (Set.subset_univ _)
    refine ⟨T.solidTorus, T.isTube_solidTorus, T.isOrientationPreservingTube_solidTorus ho,
      T.isSeifertFramed_solidTorus hz ho, T.tubeCore_solidTorus, Set.ext fun x => ?_⟩
    rw [h, mem_planeZariskiClosure_iff (mem_eigenvalueSet_iff_mem_deformationVariety
      T.isTube_solidTorus (T.isOrientationPreservingTube_solidTorus ho)
      (T.isSeifertFramed_solidTorus hz ho) T.tubeCore_solidTorus)]

end Published2.Links.CharacterVariety
