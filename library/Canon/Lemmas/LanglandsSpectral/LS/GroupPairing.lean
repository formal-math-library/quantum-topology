import Canon.Lemmas.LanglandsSpectral.LS.CurveResidue
import Canon.Lemmas.LanglandsSpectral.LS.GroupResidueDuality

/-!
# The dualities of one residue along maps of groups and representations

Let a torsor with connection of `Spec H'` map compatibly to one of `Spec H` along `π`, and let
`φ : W ⟶ V` and `ψ : V' ⟶ W'` be adjoint maps between the restrictions along `π` of `V`, `V'` and
representations `W`, `W'` of `Spec H'`.  With one residue on the curve, a section of the bundle of
`V'` takes at a form with values in `V` the value that its image takes at any form with values in
`W` which has the restriction of that form as its image.

## Main results

* `LanglandsSpectral.IsResidueDuality.apply_formsMap`.
* `LanglandsSpectral.IsResidueDuality.apply_restrict_formsMap`.
* `LanglandsSpectral.residueEquiv_restrict`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace Opposite
  AlgebraicGeometry AlgebraicGeometry.Scheme.diagonalNeighbourhood TensorProduct KaehlerDifferential
open ClassicalLanglands hiding associatedBundle
open AlgebraicGeometry.SchemeTorsor AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst
open ClassicalLanglands.Picard

namespace LanglandsSpectral

variable {k : Type u} [Field k] {X S : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] (C : TwoChartCover X.hom)
  {V V' W W' : FDComod.{u, u} k H} (B : V' →ₗ[k] V →ₗ[k] k)
  (hB : ∀ v' v, SquareRoot.pairTensor B H (TensorProduct.comm k V' H (V'.coact v'))
    (TensorProduct.comm k V H (V.coact v)) = algebraMap k H (B v' v))
  (B' : W' →ₗ[k] W →ₗ[k] k)
  (hB' : ∀ w' w, SquareRoot.pairTensor B' H (TensorProduct.comm k W' H (W'.coact w'))
    (TensorProduct.comm k W H (W.coact w)) = algebraMap k H (B' w' w))
  {φ : W ⟶ V} {ψ : V' ⟶ W'}
  (hadj : ∀ v' w, B v' (FDComod.Hom.toLinearMap φ w) = B' (FDComod.Hom.toLinearMap ψ v') w)

include hadj in
/-- **Residue dualities over a field with one residue on the curve agree along maps of
representations.** -/
theorem IsResidueDuality.apply_formsMap {K : Type u} [Field K] [Algebra k K]
    {sA : S.left ⟶ Spec (CommRingCat.of K)} (hS : IsSpecBase K S sA)
    {P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) (X ⊗ S)}
    {c : P.ConnectionAlongFst} {f : (X ⊗ S).left ⟶ Spec (CommRingCat.of K)}
    (hf : f = (CartesianMonoidalCategory.snd X S).left ≫ sA)
    {F : Γ(X.left, C.U₀ ⊓ C.U₁) → Γ(X.left, C.U₀ ⊓ C.U₁) → k}
    (hU : IsAffineOpen (C.U₀ ⊓ C.U₁)) {e e'}
    (he : IsResidueDuality C B hB (sA := sA) c f F e)
    (he' : IsResidueDuality (V := W) (V' := W') C B' hB' (sA := sA) c f F e')
    (s : LinearMap.ker ((c.derivative sA V').hom.app (op ⊤)).hom)
    (s' : LinearMap.ker ((c.derivative sA W').hom.app (op ⊤)).hom)
    (hs : (((scalars (X := X) sA).map (P.bundleMap ψ)).hom.app (op ⊤)).hom s.1 = s'.1)
    (m : ((scalars (X := X) sA).obj (formsModule P W)).obj.obj
      (op ((CartesianMonoidalCategory.fst X S).left ⁻¹ᵁ C.U₀ ⊓
        (CartesianMonoidalCategory.fst X S).left ⁻¹ᵁ C.U₁))) :
    e s (Submodule.Quotient.mk
        ((((scalars (X := X) sA).map (formsMap P φ)).hom.app
          (op ((CartesianMonoidalCategory.fst X S).left ⁻¹ᵁ C.U₀ ⊓
            (CartesianMonoidalCategory.fst X S).left ⁻¹ᵁ C.U₁))).hom m)) =
      e' s' (Submodule.Quotient.mk m) := by
  have hS₀ : (⟨S, sA⟩ : Σ S : Over (Spec (CommRingCat.of k)), S.left ⟶ Spec (CommRingCat.of K)) =
      ⟨Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K))), 𝟙 _⟩ := hS
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 hS₀
  cases h
  rw [Category.comp_id] at hf
  subst hf
  obtain ⟨θ, ρ, hθ, hρ, he⟩ := he
  obtain ⟨θ', ρ', hθ', hρ', he'⟩ := he'
  let _ := (baseScalars (CartesianMonoidalCategory.snd X
    (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K))))).left
      ((CartesianMonoidalCategory.fst X _).left ⁻¹ᵁ C.U₀ ⊓
        (CartesianMonoidalCategory.fst X _).left ⁻¹ᵁ C.U₁)).toAlgebra
  obtain rfl := isFormsMap_unique hθ hθ'
  obtain rfl := residue_unique hU F ρ ρ' hρ hρ'
  exact IsResiduePairing.apply_formsMap B hB B' hB' hadj he he' hθ s s' hs m

end LanglandsSpectral

namespace LanglandsSpectral

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X S : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (C : TwoChartCover X.hom) {H H' : Type u} [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] {π : H →ₐc[k] H'} {V V' : FDComod.{u, u} k H} {W W' : FDComod.{u, u} k H'}
  (B : V' →ₗ[k] V →ₗ[k] k)
  (hB : ∀ v' v, SquareRoot.pairTensor B H (TensorProduct.comm k V' H (V'.coact v'))
    (TensorProduct.comm k V H (V.coact v)) = algebraMap k H (B v' v))
  (hperf : Function.Bijective B) (B' : W' →ₗ[k] W →ₗ[k] k)
  (hB' : ∀ w' w, SquareRoot.pairTensor B' H' (TensorProduct.comm k W' H' (W'.coact w'))
    (TensorProduct.comm k W H' (W.coact w)) = algebraMap k H' (B' w' w))
  (hperf' : Function.Bijective B') {φ : W ⟶ restrictRep π V} {ψ : restrictRep π V' ⟶ W'}
  (hadj : ∀ (v' : restrictRep π V') (w : W), B v' (FDComod.Hom.toLinearMap φ w) =
    B' (FDComod.Hom.toLinearMap ψ v') w)

omit [IsAlgClosed k] [CharZero k] in
include hadj in
/-- Residue dualities for the two groups and the restriction take one value at a form and its
preimage. -/
theorem IsResidueDuality.apply_restrict_formsMap {K : Type u} [CommRing K] (hK : IsField K)
    [Algebra k K] {sA : S.left ⟶ Spec (CommRingCat.of K)} (hS : IsSpecBase K S sA)
    {P' : SchemeTorsor ((Spec (CommRingCat.of H')).asOver (Spec (CommRingCat.of k))) (X ⊗ S)}
    {P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) (X ⊗ S)}
    (w : TorsorMapAlong π P' P) {c' : P'.ConnectionAlongFst} {c : P.ConnectionAlongFst}
    {F : Γ(X.left, C.U₀ ⊓ C.U₁) → Γ(X.left, C.U₀ ⊓ C.U₁) → k} {e e'' e'}
    (he : IsResidueDuality C B hB (sA := sA) c
      ((CartesianMonoidalCategory.snd X S).left ≫ sA) F e)
    (he'' : IsResidueDuality (V := restrictRep π V) (V' := restrictRep π V') C B
      (pairTensor_restrictRep π hB) (sA := sA) c'
      ((CartesianMonoidalCategory.snd X S).left ≫ sA) F e'')
    (he' : IsResidueDuality (V := W) (V' := W') C B' hB' (sA := sA) c'
      ((CartesianMonoidalCategory.snd X S).left ≫ sA) F e')
    (s : LinearMap.ker ((c.derivative sA V').hom.app (op ⊤)).hom)
    (r : LinearMap.ker ((c'.derivative sA (restrictRep π V')).hom.app (op ⊤)).hom)
    (s' : LinearMap.ker ((c'.derivative sA W').hom.app (op ⊤)).hom)
    (hr : (((scalars (X := X) sA).map (w.bundleRestrict V')).hom.app (op ⊤)).hom s.1 = r.1)
    (hs : (((scalars (X := X) sA).map (P'.bundleMap ψ)).hom.app (op ⊤)).hom r.1 = s'.1)
    (m : ((scalars (X := X) sA).obj (formsModule P V)).obj.obj
      (op ((CartesianMonoidalCategory.fst X S).left ⁻¹ᵁ C.U₀ ⊓
        (CartesianMonoidalCategory.fst X S).left ⁻¹ᵁ C.U₁)))
    (m' : ((scalars (X := X) sA).obj (formsModule P' W)).obj.obj
      (op ((CartesianMonoidalCategory.fst X S).left ⁻¹ᵁ C.U₀ ⊓
        (CartesianMonoidalCategory.fst X S).left ⁻¹ᵁ C.U₁)))
    (hm : (((scalars (X := X) sA).map (w.formsRestrict V)).hom.app _).hom m =
      (((scalars (X := X) sA).map (formsMap P' φ)).hom.app _).hom m') :
    e s (Submodule.Quotient.mk m) = e' s' (Submodule.Quotient.mk m') := by
  obtain ⟨F₀, rfl⟩ : ∃ F₀ : Field K, F₀.toCommRing = ‹CommRing K› := ⟨hK.toField, rfl⟩
  have hU : IsAffineOpen (C.U₀ ⊓ C.U₁) := C.basicOpen_t ▸ C.isAffineOpen₀.basicOpen C.t
  have h₁ := IsResidueDuality.apply_formsRestrict C B hB hS w rfl hU he he'' s r hr m
  have h₂ := IsResidueDuality.apply_formsMap (H := H') (V := restrictRep π V)
    (V' := restrictRep π V') (W := W) (W' := W') (φ := φ) (ψ := ψ) C B (pairTensor_restrictRep π hB)
    B' hB'
    hadj hS rfl hU he'' he' r s' hs m'
  exact h₁.symm.trans ((congrArg (fun z => e'' r (Submodule.Quotient.mk z)) hm).trans h₂)

include hadj in
/-- **The dualities are natural in the group**: a section takes at a form the value of its image
at a form with the restriction of that form as image. -/
theorem residueEquiv_restrict {K : Type u} [CommRing K] (hK : IsField K) [Algebra k K]
    {sA : S.left ⟶ Spec (CommRingCat.of K)} (hS : IsSpecBase K S sA)
    {P' : SchemeTorsor ((Spec (CommRingCat.of H')).asOver (Spec (CommRingCat.of k))) (X ⊗ S)}
    {P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) (X ⊗ S)}
    (w : TorsorMapAlong π P' P) {c' : P'.ConnectionAlongFst} {c : P.ConnectionAlongFst}
    (hc : w.IsCompatible c' c)
    (s : LinearMap.ker ((c.derivative sA V').hom.app (op ⊤)).hom)
    (s' : LinearMap.ker ((c'.derivative sA W').hom.app (op ⊤)).hom)
    (hs : (P'.bundleMap ψ).app ⊤ ((w.bundleRestrict V').app ⊤
      (sectionsOf (sA := sA) (M := P.associatedBundle V') s.1)) =
      sectionsOf (sA := sA) (M := P'.associatedBundle W') s'.1)
    (m : ((scalars (X := X) sA).obj (formsModule P V)).obj.obj
      (op ((CartesianMonoidalCategory.fst X S).left ⁻¹ᵁ C.U₀ ⊓
        (CartesianMonoidalCategory.fst X S).left ⁻¹ᵁ C.U₁)))
    (m' : ((scalars (X := X) sA).obj (formsModule P' W)).obj.obj
      (op ((CartesianMonoidalCategory.fst X S).left ⁻¹ᵁ C.U₀ ⊓
        (CartesianMonoidalCategory.fst X S).left ⁻¹ᵁ C.U₁)))
    (hm : (w.formsRestrict V).app _ (sectionsOf (sA := sA) (M := formsModule P V) m) =
      (formsMap P' φ).app _ (sectionsOf (sA := sA) (M := formsModule P' W) m')) :
    residueEquiv C B hB hperf hK hS c s (Submodule.Quotient.mk m) =
      residueEquiv C B' hB' hperf' hK hS c' s' (Submodule.Quotient.mk m') := by
  exact IsResidueDuality.apply_restrict_formsMap C B hB B' hB' hadj hK hS w
    (isResidueDuality_residueEquiv C B hB hperf hK hS c)
    (isResidueDuality_residueEquiv (V := restrictRep π V) (V' := restrictRep π V') C B
      (pairTensor_restrictRep π hB) hperf hK hS c')
    (isResidueDuality_residueEquiv C B' hB' hperf' hK hS c') s
    ⟨_, w.bundleRestrict_mem_ker hc sA V' s.2⟩ s' rfl hs m m' hm

end LanglandsSpectral

end
