import Canon.Lemmas.GeometricCanonicalBasis.Lattice.BasisPullback
import Canon.Lemmas.GeometricCanonicalBasis.Lattice.FramesExist

/-!
# Congruent frames on finite étale coverings

A lisse sheaf on the spectrum of a noetherian domain has congruent frames on a finite étale covering
of a nonempty open subset: this is the statement about finite and generically étale coverings, after
a localisation.

## Main results

* `CongruentFrames.ofIso`: isomorphisms preserve congruent frames.
* `AdicSheaf.IsLisse.exists_finite_etale_congruentFrames`.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {ℓ : ℕ} [Fact ℓ.Prime]

/-- The images of congruent frames under an isomorphism. -/
def CongruentFrames.ofIso {X : Scheme.{u}} {F G : AdicSheaf ℓ X} {I : Type*} [Fintype I]
    [DecidableEq I] {E : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)} (Φ : CongruentFrames E F I)
    (φ : F ≅ G) : CongruentFrames E G I where
  frames V := {n | ∃ e ∈ Φ.frames V, n = fun i ↦ φ.hom.val.app (op V) (e i)}
  restrict_mem g n := by
    rintro ⟨e, he, rfl⟩
    refine ⟨_, Φ.restrict_mem g he, funext fun i ↦ ?_⟩
    exact (PresheafOfModules.naturality_apply φ.hom.val g.op (e i)).symm
  isLocalBasis := by
    rintro V n ⟨e, he, rfl⟩
    exact (Φ.isLocalBasis he).map φ
  isCongruent := by
    rintro V _ _ ⟨e, he, rfl⟩ ⟨e', he', rfl⟩ x
    convert Φ.isCongruent he he' x using 3 with i
    exact (Φ.isLocalBasis he').value_map φ _ _ _
  exists_mem V := by
    obtain ⟨S, hS, h⟩ := Φ.exists_mem V
    exact ⟨S, hS, fun W g hg ↦ ⟨_, (h g hg).some, (h g hg).some_mem, rfl⟩⟩

variable {A : Type u} [CommRing A] [IsDomain A] [IsNoetherianRing A]

/-- A lisse sheaf on the spectrum of a noetherian domain has congruent frames on a finite étale
covering of a nonempty open subset. -/
theorem AdicSheaf.IsLisse.exists_finite_etale_congruentFrames {F : AdicSheaf ℓ (Spec (.of A))}
    (hF : F.IsLisse) : ∃ (a : A) (_ : a ≠ 0) (B : Type u) (_ : CommRing B)
      (_ : Algebra (Localization.Away a) B) (_ : Algebra.Etale (Localization.Away a) B)
      (_ : Module.Finite (Localization.Away a) B) (_ : FaithfulSMul (Localization.Away a) B)
      (r : ℕ) (E : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)) (_ : FiniteDimensional ℚ_[ℓ] E),
      Nonempty (CongruentFrames E ((AdicSheaf.pullback ℓ (Spec.map
        (CommRingCat.ofHom (algebraMap (Localization.Away a) B)))).obj ((AdicSheaf.pullback ℓ
          (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away a))))).obj F))
            (Fin r)) := by
  obtain ⟨A', _, _, _, _, _, a, r, E, _, ha, h, ⟨Φ⟩⟩ := hF.exists_congruentFrames
  let R := Localization.Away a
  let B := Localization.Away (algebraMap A A' a)
  let _ : Algebra R B := (IsLocalization.Away.map R B (algebraMap A A') a).toAlgebra
  have h₁ (x : A) : algebraMap R B (algebraMap A R x) = algebraMap A' B (algebraMap A A' x) :=
    IsLocalization.map_eq (M := .powers a) (T := .powers (algebraMap A A' a))
      (Submonoid.powers_le.2 (Submonoid.mem_powers _)) x
  have : IsScalarTower A R B := .of_algebraMap_eq fun x ↦
    (IsScalarTower.algebraMap_apply A A' B x).trans (h₁ x).symm
  have : IsLocalization (Algebra.algebraMapSubmonoid A' (.powers a)) B := by
    rw [Algebra.algebraMapSubmonoid_powers]
    infer_instance
  have : Module.Finite R B := .of_isLocalization A A' (.powers a)
  have : Algebra.FormallyEtale R B := .localization_base (.powers a)
  have : Algebra.FinitePresentation R B :=
    .of_restrict_scalars_finitePresentation A R B
  have : FaithfulSMul R B := (faithfulSMul_iff_algebraMap_injective R B).2
    (IsLocalization.map_injective_of_injective (.powers a) R B
      (FaithfulSMul.algebraMap_injective A A'))
  let u := Spec.map (CommRingCat.ofHom (algebraMap A' B))
  let v := Spec.map (CommRingCat.ofHom (algebraMap A A'))
  let u' := Spec.map (CommRingCat.ofHom (algebraMap R B))
  let v' := Spec.map (CommRingCat.ofHom (algebraMap A R))
  have h₂ : u ≫ v = u' ≫ v' := by
    simp only [u, v, u', v', ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← IsScalarTower.algebraMap_eq]
  exact ⟨a, ha, B, inferInstance, inferInstance, { }, inferInstance, inferInstance, r, E,
    inferInstance, ⟨(Φ.pullback u).ofIso ((AdicSheaf.pullbackComp ℓ u v).app F ≪≫
      eqToIso (by rw [h₂]) ≪≫ ((AdicSheaf.pullbackComp ℓ u' v').app F).symm)⟩⟩

end ComparisonTheorems.GeometricCanonicalBasis
