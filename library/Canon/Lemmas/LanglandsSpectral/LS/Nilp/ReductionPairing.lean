import Canon.Lemmas.LanglandsSpectral.LS.GroupPairing
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.ReductionSections

/-!
# The residue dualities of a local system and of a reduction

The residue dualities of one residue on the curve take at a horizontal coadjoint section and a
form the value at the restriction of the section and a form of the reduction with the restriction
of the first as its image along the differential.

## Main definitions

* `LanglandsSpectral.adjointRestrict`: the differential as a map of representations.

## Main results

* `LanglandsSpectral.localSystemDuality_reductionSections`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace Opposite
  AlgebraicGeometry AlgebraicGeometry.Scheme.diagonalNeighbourhood TensorProduct HopfAlgebra
open ClassicalLanglands hiding associatedBundle
open AlgebraicGeometry.SchemeTorsor AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst
open ClassicalLanglands.Picard

namespace LanglandsSpectral

variable {k : Type u} [Field k] {H H' : Type u} [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] [Algebra.FiniteType k H] [Algebra.FiniteType k H']

/-- **The differential**, as a map of representations. -/
def adjointRestrict (π : H →ₐc[k] H') :
    adjointComodule k H' ⟶ restrictRep π (adjointComodule k H) :=
  FDComod.ofHom (M := adjointComodule k H') (N := restrictRep π (adjointComodule k H))
    (PointDerivation.map π).toLinearMap
    (LinearMap.ext fun η => (rTensor_map_adjointCoact π η).symm)

/-- The differential and its transpose are adjoint. -/
theorem dualEvalPairing_adjointRestrict (π : H →ₐc[k] H')
    (v : restrictRep π (coadjointComodule k H)) (w : adjointComodule k H') :
    (adjointComodule k H).dualEvalPairing v (FDComod.Hom.toLinearMap (adjointRestrict π) w) =
      (adjointComodule k H').dualEvalPairing
        (FDComod.Hom.toLinearMap (coadjointRestrict π) v) w :=
  rfl

variable [IsAlgClosed k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (C : TwoChartCover X.hom) {π : H →ₐc[k] H'}

/-- The dualities at sections killed by the covariant derivatives, along a map of groups. -/
theorem covariantKerEquiv_restrict {K : Type u} [CommRing K] (hK : IsField K) [Algebra k K]
    {S : Over (Spec (CommRingCat.of k))} {sA : S.left ⟶ Spec (CommRingCat.of K)}
    (hS : IsSpecBase K S sA)
    {P' : SchemeTorsor ((Spec (CommRingCat.of H')).asOver (Spec (CommRingCat.of k))) (X ⊗ S)}
    {P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) (X ⊗ S)}
    (w : TorsorMapAlong π P' P) {c' : P'.ConnectionAlongFst} {c : P.ConnectionAlongFst}
    (hc : w.IsCompatible c' c)
    (s : LinearMap.ker ((c.covariantDerivative sA (coadjointComodule k H)).hom.app (op ⊤)).hom)
    (s' : LinearMap.ker ((c'.covariantDerivative sA (coadjointComodule k H')).hom.app (op ⊤)).hom)
    (hs : (P'.bundleMap (coadjointRestrict π)).app ⊤
      ((w.bundleRestrict (coadjointComodule k H)).app ⊤
        (sectionsOf (sA := sA) (M := P.associatedBundle (coadjointComodule k H)) s.1)) =
      sectionsOf (sA := sA) (M := P'.associatedBundle (coadjointComodule k H')) s'.1)
    (m : Γ(formsModule P (adjointComodule k H), (CartesianMonoidalCategory.fst X S).left ⁻¹ᵁ
      C.U₀ ⊓ (CartesianMonoidalCategory.fst X S).left ⁻¹ᵁ C.U₁))
    (m' : Γ(formsModule P' (adjointComodule k H'), (CartesianMonoidalCategory.fst X S).left ⁻¹ᵁ
      C.U₀ ⊓ (CartesianMonoidalCategory.fst X S).left ⁻¹ᵁ C.U₁))
    (hm : (w.formsRestrict (adjointComodule k H)).app _ m =
      (formsMap P' (adjointRestrict π)).app _ m') :
    covariantKerEquiv c (residueEquiv C (adjointComodule k H).dualEvalPairing
        (adjointComodule k H).pairTensor_dual (adjointComodule k H).bijective_dualEvalPairing
        hK hS c) s (Submodule.Quotient.mk m) =
      covariantKerEquiv c' (residueEquiv C (adjointComodule k H').dualEvalPairing
        (adjointComodule k H').pairTensor_dual (adjointComodule k H').bijective_dualEvalPairing
        hK hS c') s' (Submodule.Quotient.mk m') :=
  residueEquiv_restrict (V := adjointComodule k H) (V' := coadjointComodule k H)
    (W := adjointComodule k H') (W' := coadjointComodule k H') (φ := adjointRestrict π)
    (ψ := coadjointRestrict π) C _ _ (adjointComodule k H).bijective_dualEvalPairing _ _
    (adjointComodule k H').bijective_dualEvalPairing (dualEvalPairing_adjointRestrict π) hK hS w
    hc (LinearEquiv.ofEq _ _ (c.ker_derivative sA ⊤).symm s)
    (LinearEquiv.ofEq _ _ (c'.ker_derivative sA ⊤).symm s') hs m m' hm

variable (A : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))
  {Q : SchemeTorsor ((Spec (CommRingCat.of H')).asOver (Spec (CommRingCat.of k)))
    (X ⊗ (algSpec (CommRingCat.of k)).obj (op A.toBunPoint.algebra))}
  (c' : Q.ConnectionAlongFst) (w : TorsorMapAlong π Q A.toBunPoint.torsor)
  (hc : w.IsCompatible c' A.connection) (hA : IsField A.toBunPoint.algebra)

omit [Algebra.FiniteType k H] [Algebra.FiniteType k H'] [IsAlgClosed k] [CharZero k] in
/-- An equation of values of dualities on the sections killed by the covariant derivatives is one
of the dualities of horizontal sections that they give, for two local systems over one algebra. -/
private theorem sectionsResidueEquiv_eq_of_covariantKerEquiv
    {V V' : FDComod.{u, u} k H} {W W' : FDComod.{u, u} k H'}
    (e : ResidueEquiv (V := V) (V' := V') A.connection (A := CommRingCat.of A.toBunPoint.algebra)
      (𝟙 _) (chartPreimage A C.U₀) (chartPreimage A C.U₁))
    (e' : ResidueEquiv (V := W) (V' := W') (reductionPoint A c').connection
      (A := CommRingCat.of A.toBunPoint.algebra) (𝟙 _) (chartPreimage A C.U₀)
      (chartPreimage A C.U₁))
    {L} (hL : L = sectionsResidueEquiv C e) {L'}
    (hL' : L' = sectionsResidueEquiv C (A := reductionPoint A c') e')
    (s : A.horizontalSections V') (s' : (reductionPoint A c').horizontalSections W')
    (x : overlapForms C V A) (x' : overlapForms C W (reductionPoint A c'))
    (h : covariantKerEquiv _ e s (Submodule.Quotient.mk x) =
      covariantKerEquiv _ e' s' (Submodule.Quotient.mk x')) :
    L s (Submodule.Quotient.mk x) = L' s' (Submodule.Quotient.mk x') := by
  subst hL hL'
  exact h

/-- **The dualities of a local system and of its reduction agree along restriction.** -/
theorem localSystemDuality_reductionSections
    (s : A.horizontalSections (coadjointComodule k H))
    (x : overlapForms C (adjointComodule k H) A)
    (x' : overlapForms C (adjointComodule k H') (reductionPoint A c'))
    (hx : (w.formsRestrict (adjointComodule k H)).app _
        (sectionsOf (S := (algSpec (CommRingCat.of k)).obj (op A.toBunPoint.algebra))
          (A := CommRingCat.of A.toBunPoint.algebra) (sA := 𝟙 _)
          (M := formsModule A.toBunPoint.torsor (adjointComodule k H)) x) =
      (formsMap Q (adjointRestrict π)).app _
        (sectionsOf (S := (algSpec (CommRingCat.of k)).obj (op A.toBunPoint.algebra))
          (A := CommRingCat.of A.toBunPoint.algebra) (sA := 𝟙 _)
          (M := formsModule Q (adjointComodule k H')) x')) :
    localSystemDuality C (adjointComodule k H).dualEvalPairing (adjointComodule k H).pairTensor_dual
        (adjointComodule k H).bijective_dualEvalPairing A hA s (Submodule.Quotient.mk x) =
      localSystemDuality C (adjointComodule k H').dualEvalPairing
        (adjointComodule k H').pairTensor_dual (adjointComodule k H').bijective_dualEvalPairing
        (reductionPoint A c') hA (reductionSections A c' w hc s) (Submodule.Quotient.mk x') := by
  have h := covariantKerEquiv_restrict C hA
    (S := (algSpec (CommRingCat.of k)).obj (op A.toBunPoint.algebra)) (sA := 𝟙 _) rfl w hc
  have h₁ := h s (reductionSections A c' w hc s) rfl x x' hx
  have h₅ := sectionsResidueEquiv_eq_of_covariantKerEquiv C A c'
    (residueEquiv C (adjointComodule k H).dualEvalPairing (adjointComodule k H).pairTensor_dual
      (adjointComodule k H).bijective_dualEvalPairing hA
      (S := (algSpec (CommRingCat.of k)).obj (op A.toBunPoint.algebra)) (sA := 𝟙 _) rfl
      A.connection)
    (residueEquiv C (adjointComodule k H').dualEvalPairing (adjointComodule k H').pairTensor_dual
      (adjointComodule k H').bijective_dualEvalPairing hA
      (S := (algSpec (CommRingCat.of k)).obj (op (reductionPoint A c').toBunPoint.algebra))
      (sA := 𝟙 _) rfl (reductionPoint A c').connection)
    (L := localSystemDuality C (adjointComodule k H).dualEvalPairing
      (adjointComodule k H).pairTensor_dual (adjointComodule k H).bijective_dualEvalPairing A hA)
    rfl
    (L' := localSystemDuality C (adjointComodule k H').dualEvalPairing
      (adjointComodule k H').pairTensor_dual (adjointComodule k H').bijective_dualEvalPairing
      (reductionPoint A c') hA)
    rfl s (reductionSections A c' w hc s) x x'
  -- at default transparency the comparison unfolds both dualities
  with_reducible exact h₅ h₁

end LanglandsSpectral

end

