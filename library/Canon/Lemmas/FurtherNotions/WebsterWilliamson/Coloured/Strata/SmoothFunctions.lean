import Mathlib.RingTheory.Smooth.Local
import Mathlib.RingTheory.Smooth.Locus
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.RingTheory.Kaehler.Polynomial

/-!
# Functions that are coordinates of a smooth scheme

Finitely many functions on a smooth scheme are coordinates near a point if there are derivations to
the residue field with arbitrary values at them.

## Main result

* `Algebra.IsSmoothAt.exists_etale_of_derivation`
-/

universe u

open TensorProduct KaehlerDifferential IsLocalRing MvPolynomial

namespace Algebra

/-- A local ring that is smooth over `F` is smooth over the polynomials in some of its elements, if
there are derivations to the residue field with arbitrary values at these elements. -/
theorem FormallySmooth.of_derivation {F L ι : Type*} [CommRing F] [CommRing L] [IsLocalRing L]
    [Algebra F L] [Algebra (MvPolynomial ι F) L] [IsScalarTower F (MvPolynomial ι F) L]
    [Finite ι] [Algebra.EssFiniteType F L] [Algebra.FormallySmooth F L]
    (h : ∀ v : ι → ResidueField L, ∃ D : Derivation F L (ResidueField L),
      ∀ i, D (algebraMap (MvPolynomial ι F) L (X i)) = v i) :
    Algebra.FormallySmooth (MvPolynomial ι F) L := by
  classical
  have := Fintype.ofFinite ι
  let S := MvPolynomial ι F
  let m : L ⊗[S] Ω[S⁄F] →ₗ[L] Ω[L⁄F] := mapBaseChange F S L
  have : Module.Free L Ω[L⁄F] := Module.free_of_flat_of_isLocalRing
  let b : Module.Basis ι L (L ⊗[S] Ω[S⁄F]) := (mvPolynomialBasis F ι).baseChange L
  have : Module.Finite L (L ⊗[S] Ω[S⁄F]) := .of_basis b
  have hb (i) : m (b i) = D F L (algebraMap S L (X i)) := by
    simp only [m, b, Module.Basis.baseChange_apply, mvPolynomialBasis_apply]
    rw [mapBaseChange_tmul, one_smul, map_D]
  have hm : Function.Injective (m.lTensor (ResidueField L)) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    let b' := b.baseChange (ResidueField L)
    refine b'.ext_elem fun j ↦ ?_
    obtain ⟨d, hd⟩ := h (Pi.single j 1)
    let φ : ResidueField L ⊗[L] Ω[L⁄F] →ₗ[ResidueField L] ResidueField L :=
      LinearMap.liftBaseChange (ResidueField L) d.liftKaehlerDifferential
    have hφ : φ.comp (m.baseChange (ResidueField L)) = b'.coord j := by
      refine b'.ext fun i ↦ ?_
      simp only [b', φ, LinearMap.comp_apply, Module.Basis.baseChange_apply,
        LinearMap.baseChange_tmul, LinearMap.liftBaseChange_tmul, one_smul, hb]
      rw [Derivation.liftKaehlerDifferential_comp_D, hd, ← Module.Basis.baseChange_apply,
        Module.Basis.coord_apply, Module.Basis.repr_self]
      exact (Pi.single_apply j 1 i).trans (Finsupp.single_apply.symm)
    rw [map_zero, Finsupp.zero_apply]
    exact (congr($hφ x)).symm.trans ((congrArg φ hx).trans (map_zero φ))
  obtain ⟨l, hl⟩ := (IsLocalRing.split_injective_iff_lTensor_residueField_injective m).2 hm
  have hm' : Function.Injective m := Function.LeftInverse.injective fun x ↦ congr($hl x)
  have he := exact_mapBaseChange_map F S L
  obtain ⟨-, s, hs⟩ := (he.split_tfae'.out 0 1 rfl rfl).2 ⟨map_surjective F S L, l, hl⟩
  refine ⟨.of_split s _ hs, ⟨fun x y ↦ ?_⟩⟩
  have h₀ (z) : z ∈ Set.range (Algebra.H1Cotangent.map F S L L) :=
    (H1Cotangent.exact_map_δ F S L z).1 (hm' ((H1Cotangent.exact_δ_mapBaseChange F S L _).2
      ⟨z, rfl⟩ |>.trans (map_zero m).symm))
  obtain ⟨x, rfl⟩ := h₀ x
  obtain ⟨y, rfl⟩ := h₀ y
  exact congrArg _ (Subsingleton.elim x y)

/-- Let an algebra `A` be smooth over `F` at a prime ideal `P`, and let there be derivations to the
residue field with arbitrary values at finitely many elements of `A`. Then near `P` these elements
are some of the coordinates of an étale map to an affine space. -/
theorem IsSmoothAt.exists_etale_of_derivation {F A ι : Type u} [CommRing F] [CommRing A]
    [Algebra F A] [Finite ι] [Algebra.FinitePresentation F A] (P : Ideal A) [P.IsPrime]
    [Algebra.IsSmoothAt F P] (f : ι → A)
    (h : ∀ v : ι → P.ResidueField, ∃ D : Derivation F A P.ResidueField, ∀ i, D (f i) = v i) :
    ∃ g ∉ P, ∃ (n : ℕ) (φ : MvPolynomial (Fin n ⊕ ι) F →ₐ[F] Localization.Away g),
      φ.toRingHom.Etale ∧ ∀ i, φ (X (.inr i)) = algebraMap A _ (f i) := by
  let S := MvPolynomial ι F
  let φ := aeval (R := F) f
  let : Algebra S A := φ.toRingHom.toAlgebra
  have : IsScalarTower F S A := .of_algebraMap_eq fun c ↦ (φ.commutes c).symm
  have hf (i) : algebraMap S A (X i) = f i := aeval_X _ _
  let L := Localization.AtPrime P
  have hL : Algebra.FormallySmooth S L := by
    refine .of_derivation fun v ↦ ?_
    obtain ⟨d, hd⟩ := h v
    let e := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale F A L
    let ψ : L ⊗[A] Ω[A⁄F] →ₗ[L] P.ResidueField := d.liftKaehlerDifferential.liftBaseChange L
    refine ⟨(ψ.comp e.symm.toLinearMap).compDer (D F L), fun i ↦ ?_⟩
    rw [IsScalarTower.algebraMap_apply S A L, hf]
    refine (congrArg ψ (tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap F A L (f i))).trans ?_
    refine (LinearMap.liftBaseChange_tmul _ _ _ _).trans ?_
    rw [one_smul, Derivation.liftKaehlerDifferential_comp_D, hd]
  have : Algebra.IsSmoothAt S P := hL
  have : Algebra.FinitePresentation S A := .of_restrict_scalars_finitePresentation F S A
  obtain ⟨g, hg, n, _, _, _⟩ := exists_isStandardEtale_mvPolynomial (R := S) (p := P)
  let e := sumAlgEquiv F (Fin n) ι
  have : IsScalarTower F (MvPolynomial (Fin n) S) (Localization.Away g) := .to₁₃₄ F S _ _
  refine ⟨g, hg, n, (IsScalarTower.toAlgHom F (MvPolynomial (Fin n) S) _).comp e.toAlgHom, ?_, ?_⟩
  · have h₁ : e.toAlgHom.toRingHom.Etale := .of_bijective e.bijective
    have h₂ : (algebraMap (MvPolynomial (Fin n) S) (Localization.Away g)).Etale :=
      RingHom.etale_algebraMap.2 inferInstance
    exact RingHom.Etale.stableUnderComposition _ _ h₁ h₂
  · intro i
    refine (congrArg (algebraMap (MvPolynomial (Fin n) S) (Localization.Away g))
      (sumAlgEquiv_X_inr F _ _ i)).trans ?_
    exact (IsScalarTower.algebraMap_apply S (MvPolynomial (Fin n) S) _ (X i)).symm.trans
      ((IsScalarTower.algebraMap_apply S A _ _).trans (congrArg _ (hf i)))

end Algebra
