import Canon.Lemmas.GopakumarVafa.TautologicalCohomology.GenericFibre
import Canon.Lemmas.GopakumarVafa.TautologicalCohomology.Rank
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.RingTheory.Localization.Free
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus

/-!
# An open of the line over which the curve is free

A proper map from a curve to the projective line is finite free of the generic rank over a basic
open of the first chart.

## Main results

* `AlgebraicGeometry.exists_free_basicOpen`: generic freeness for a finite map to an affine open.
* `GromovWitten.exists_free_chart`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial nonZeroDivisors

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace AlgebraicGeometry

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- The functions on the preimage are free over those on the open. -/
def HasFreeSections (V : Y.Opens) : Prop :=
  letI := (f.app V).hom.toAlgebra
  Module.Free Γ(Y, V) Γ(X, f ⁻¹ᵁ V) ∧ Module.Finite Γ(Y, V) Γ(X, f ⁻¹ᵁ V)

/-- A finite map is free over a non-empty basic open of an integral affine open. -/
theorem exists_free_basicOpen [IsIntegral Y] [IsLocallyNoetherian Y] {V : Y.Opens}
    (hV : IsAffineOpen V) (hne : Nonempty V) (haff : IsAffineOpen (f ⁻¹ᵁ V))
    (hfin : (f.app V).hom.Finite) :
    ∃ r : Γ(Y, V), r ≠ 0 ∧ IsAffineOpen (f ⁻¹ᵁ Y.basicOpen r) ∧
      HasFreeSections f (Y.basicOpen r) := by
  let R := Γ(Y, V)
  let M := Γ(X, f ⁻¹ᵁ V)
  let := (f.app V).hom.toAlgebra
  have : IsDomain R := inferInstanceAs (IsDomain Γ(Y, V))
  have : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  have : Module.Finite R M := RingHom.finite_algebraMap.1 hfin
  have : Module.FinitePresentation R M := Module.finitePresentation_of_finite R M
  obtain ⟨r, hr, hfree, -⟩ := Module.FinitePresentation.exists_free_localizedModule_powers R⁰
    (LocalizedModule.mkLinearMap R⁰ M) (FractionRing R)
  have hr0 : r ≠ 0 := nonZeroDivisors.ne_zero hr
  refine ⟨r, hr0, f.preimage_basicOpen r ▸ haff.basicOpen _, ?_⟩
  let R' := Γ(Y, Y.basicOpen r)
  let M' := Γ(X, f ⁻¹ᵁ Y.basicOpen r)
  have hle : Y.basicOpen r ≤ V := Y.basicOpen_le r
  let := (f.app (Y.basicOpen r)).hom.toAlgebra
  let ρ : M ⟶ M' := X.presheaf.map (homOfLE (f.preimage_mono hle)).op
  let : Algebra M M' := ρ.hom.toAlgebra
  let : Algebra R M' := ((f.app V) ≫ ρ).hom.toAlgebra
  have : IsScalarTower R M M' := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower R R' M' := .of_algebraMap_eq fun s ↦
    (ConcreteCategory.congr_hom (f.naturality (homOfLE hle).op) s).symm
  have : IsLocalization.Away r R' := hV.isLocalization_basicOpen r
  have : IsLocalization (Algebra.algebraMapSubmonoid M (Submonoid.powers r)) M' := by
    rw [Algebra.algebraMapSubmonoid, Submonoid.map_powers]
    exact haff.isLocalization_of_eq_basicOpen _ _ (f.preimage_basicOpen r)
  let e₁ : Localization (Submonoid.powers r) ≃ₐ[R] R' :=
    IsLocalization.algEquiv (Submonoid.powers r) _ R'
  let : Module (Localization (Submonoid.powers r)) M' := Module.compHom M' e₁.toRingHom
  have : IsScalarTower R (Localization (Submonoid.powers r)) M' := .of_algebraMap_smul fun s m ↦ by
    show e₁ (algebraMap R _ s) • m = s • m
    rw [e₁.commutes, algebraMap_smul]
  let e₂ := (IsLocalizedModule.iso (Submonoid.powers r)
    (IsScalarTower.toAlgHom R M M').toLinearMap)
  let e₃ : LocalizedModule.Away r M ≃ₗ[Localization (Submonoid.powers r)] M' :=
    e₂.extendScalarsOfIsLocalization (Submonoid.powers r) _
  have hfree' : Module.Free (Localization (Submonoid.powers r)) M' := .of_equiv e₃
  have hfin' : Module.Finite (Localization (Submonoid.powers r)) M' :=
    have := Module.Finite.of_isLocalizedModule (Submonoid.powers r)
      (Rₚ := Localization (Submonoid.powers r)) (LocalizedModule.mkLinearMap (.powers r) M)
    Module.Finite.equiv e₃
  let := RingHomInvPair.of_ringEquiv e₁.toRingEquiv
  let := RingHomInvPair.symm (e₁.toRingEquiv : Localization (Submonoid.powers r) →+* R')
    (e₁.toRingEquiv.symm : R' →+* Localization (Submonoid.powers r))
  refine ⟨Module.Free.of_equiv
    ({ AddEquiv.refl M' with map_smul' := fun _ _ ↦ rfl } :
      M' ≃ₛₗ[(e₁.toRingEquiv : Localization (Submonoid.powers r) →+* R')] M'), ?_⟩
  refine ⟨?_⟩
  obtain ⟨s, hs⟩ := hfin'.fg_top
  refine ⟨s, eq_top_iff.2 fun m _ ↦ ?_⟩
  have hm : m ∈ Submodule.span (Localization (Submonoid.powers r)) (s : Set M') :=
    hs.ge Submodule.mem_top
  induction hm using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem (hx trivial) (hy trivial)
  | smul a x _ hx => exact Submodule.smul_mem _ (e₁ a) (hx trivial)

end AlgebraicGeometry

namespace GromovWitten

variable {k : Type} [Field k] {C : Scheme.{0}} (φ : C ⟶ (projectiveLine k).left)

/-- A proper map from a curve to the line is finite free of the generic rank over a basic open of
the first chart. -/
theorem exists_free_chart [IsProper φ] [NoetherianSpace C] (hdim : topologicalKrullDim C ≤ 1)
    {η : (projectiveLine k).left} (hη : IsGenericPoint η Set.univ) :
    ∃ h : Γ((projectiveLine k).left, standardChart k 0),
      h ≠ 0 ∧ η ∈ (projectiveLine k).left.basicOpen h ∧
        IsAffineOpen (φ ⁻¹ᵁ (projectiveLine k).left.basicOpen h) ∧
        HasFreeSections φ ((projectiveLine k).left.basicOpen h) ∧
        sectionsRank φ ((projectiveLine k).left.basicOpen h) = φ.finrank η := by
  have := isIntegral_projectiveLine k hη
  have : IsLocallyNoetherian (projectiveLine k).left :=
    LocallyOfFiniteType.isLocallyNoetherian (projectiveLine k).hom
  obtain ⟨V₀, hηV₀, hV₀⟩ := exists_isFinite_morphismRestrict_of_finite_preimage_singleton φ η
    (finite_preimage_singleton φ.isClosedMap hdim (not_isClosed_genericPoint k hη))
  obtain ⟨h₁, hle₁, hη₁⟩ := (isAffineOpen_standardChart k 0).exists_basicOpen_le
    ⟨η, hηV₀⟩ (mem_standardChart k hη 0)
  have hV₁ : IsAffineOpen ((projectiveLine k).left.basicOpen h₁) :=
    (isAffineOpen_standardChart k 0).basicOpen h₁
  obtain ⟨haff₁, hfin₁⟩ := finite_app_of_le φ hle₁ hV₁
  obtain ⟨r, hr, haff, hfree⟩ := exists_free_basicOpen φ hV₁ ⟨⟨η, hη₁⟩⟩ haff₁ hfin₁
  obtain ⟨h, hh⟩ := (isAffineOpen_standardChart k 0).basicOpen_basicOpen_is_basicOpen h₁ r
  have hne : (projectiveLine k).left.basicOpen r ≠ ⊥ := fun hb =>
    hr ((basicOpen_eq_bot_iff r).1 hb)
  have hη₂ : η ∈ (projectiveLine k).left.basicOpen r :=
    (hη.mem_open_set_iff ((projectiveLine k).left.basicOpen r).isOpen).2
      (by rw [Set.univ_inter]; exact (Opens.ne_bot_iff_nonempty _).1 hne)
  rw [← hh] at haff hfree hne hη₂
  exact ⟨h, fun h0 => hne (by rw [h0, Scheme.basicOpen_zero]), hη₂, haff, hfree,
    (finrank_eq_sectionsRank φ ((isAffineOpen_standardChart k 0).basicOpen h) hη₂).symm⟩

end GromovWitten

end
