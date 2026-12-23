import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import Mathlib.LinearAlgebra.Dimension.Localization

/-!
# The rank of a morphism to an integral scheme

For a morphism to an integral scheme the rank at a point is the rank of the functions on the
preimage of any affine open containing it as a module over the functions on the open.

## Main definitions

* `AlgebraicGeometry.sectionsRank`: the rank of `Γ(X, f ⁻¹ᵁ V)` over `Γ(Y, V)`.

## Main results

* `AlgebraicGeometry.finrank_eq_sectionsRank`.
-/

universe u

noncomputable section

open CategoryTheory Limits TopologicalSpace nonZeroDivisors

namespace AlgebraicGeometry

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- The rank of the functions on the preimage of an open over the functions on the open. -/
def sectionsRank (V : Y.Opens) : ℕ :=
  letI := (f.app V).hom.toAlgebra
  Module.finrank Γ(Y, V) Γ(X, f ⁻¹ᵁ V)

/-- An open immersion identifies the functions on its range with all those on its source. -/
theorem isIso_appLE_opensRange {Z : Scheme.{u}} (e : Z ⟶ Y) [IsOpenImmersion e] {U : Y.Opens}
    (hU : e.opensRange = U) (h : ⊤ ≤ e ⁻¹ᵁ U) : IsIso (e.appLE U ⊤ h) := by
  subst hU
  rw [Scheme.Hom.appLE]
  have := e.isIso_app e.opensRange le_rfl
  have hle : e ⁻¹ᵁ e.opensRange = ⊤ := top_le_iff.1 h
  have : IsIso (homOfLE h) := ⟨homOfLE hle.le, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  infer_instance

/-- Over an integral domain the rank of a module at every prime is its rank. -/
theorem rankAtStalk_eq_finrank_of_isDomain {R M : Type u} [CommRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] (p : PrimeSpectrum R) :
    Module.rankAtStalk M p = Module.finrank R M := by
  have hS : p.asIdeal.primeCompl ≤ R⁰ := fun x hx ↦
    mem_nonZeroDivisors_of_ne_zero fun h0 ↦ hx (show x ∈ p.asIdeal by rw [h0]; exact zero_mem _)
  rw [Module.rankAtStalk, IsLocalization.finrank_eq (R := R) _ p.asIdeal.primeCompl hS]
  exact IsLocalizedModule.finrank_eq p.asIdeal.primeCompl
    (LocalizedModule.mkLinearMap p.asIdeal.primeCompl M) hS

/-- The functions on the locus where a function on a compact quasi-separated open is invertible
are the localisation at it. -/
theorem isLocalization_restriction_of_eq_basicOpen {U W : X.Opens} (hU : IsCompact U.1)
    (hU' : IsQuasiSeparated U.1) (r : Γ(X, U)) (e : W = X.basicOpen r) (h : W ≤ U) :
    letI := (X.presheaf.map (homOfLE h).op).hom.toAlgebra
    IsLocalization.Away r Γ(X, W) := by
  subst e
  exact isLocalization_basicOpen_of_qcqs hU hU' r

variable [IsIntegral Y]

/-- The rank is unchanged by passing to a non-empty basic open of an affine open. -/
theorem sectionsRank_basicOpen [QuasiCompact f] [QuasiSeparated f] {V : Y.Opens}
    (hV : IsAffineOpen V) (g : Γ(Y, V)) (hg : g ≠ 0) :
    sectionsRank f (Y.basicOpen g) = sectionsRank f V := by
  have hle : Y.basicOpen g ≤ V := Y.basicOpen_le g
  have : Nonempty V := by
    by_contra hV'
    rw [not_nonempty_iff] at hV'
    have hbot : Y.basicOpen g = ⊥ := eq_bot_iff.2 fun x hx ↦ (hV'.false ⟨x, hle hx⟩).elim
    exact hg ((basicOpen_eq_bot_iff g).1 hbot)
  let R := Γ(Y, V)
  let R' := Γ(Y, Y.basicOpen g)
  let M := Γ(X, f ⁻¹ᵁ V)
  let M' := Γ(X, f ⁻¹ᵁ Y.basicOpen g)
  let := (f.app V).hom.toAlgebra
  let := (f.app (Y.basicOpen g)).hom.toAlgebra
  let ρ : M ⟶ M' := X.presheaf.map (homOfLE (f.preimage_mono hle)).op
  let : Algebra M M' := ρ.hom.toAlgebra
  let : Algebra R M' := ((f.app V) ≫ ρ).hom.toAlgebra
  have : IsScalarTower R M M' := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower R R' M' := .of_algebraMap_eq fun r ↦ by
    change ρ (f.app V r) = f.app (Y.basicOpen g) (Y.presheaf.map (homOfLE hle).op r)
    exact (ConcreteCategory.congr_hom (f.naturality (homOfLE hle).op) r).symm
  have : IsLocalization.Away g R' := hV.isLocalization_basicOpen g
  have hS : Submonoid.powers g ≤ R⁰ :=
    Submonoid.powers_le.2 (mem_nonZeroDivisors_of_ne_zero hg)
  have hloc : IsLocalization.Away (f.app V g) M' := by
    have hqs : IsQuasiSeparated (f ⁻¹ᵁ V).1 := f.isQuasiSeparated_preimage hV.isQuasiSeparated
    exact isLocalization_restriction_of_eq_basicOpen (f.isCompact_preimage hV.isCompact) hqs
      (f.app V g) (f.preimage_basicOpen g) _
  have : IsLocalization (Algebra.algebraMapSubmonoid M (Submonoid.powers g)) M' := by
    rw [Algebra.algebraMapSubmonoid, Submonoid.map_powers]
    exact hloc
  have e₁ := IsLocalizedModule.finrank_eq (Submonoid.powers g)
    (IsScalarTower.toAlgHom R M M').toLinearMap hS
  have e₂ : Module.finrank R' M' = Module.finrank R M' :=
    IsLocalization.finrank_eq (R := R) R' (Submonoid.powers g) hS
  exact e₂.trans e₁

/-- Non-empty affine opens give the same rank. -/
theorem sectionsRank_eq [QuasiCompact f] [QuasiSeparated f] {V W : Y.Opens} (hV : IsAffineOpen V)
    (hW : IsAffineOpen W) {x : Y} (hx : x ∈ V ⊓ W) : sectionsRank f V = sectionsRank f W := by
  obtain ⟨a, b, hab, hxa⟩ := exists_basicOpen_le_affine_inter hV hW x hx
  have ha : a ≠ 0 := by
    rintro rfl
    simp at hxa
  have hb : b ≠ 0 := by
    rintro rfl
    rw [hab] at hxa
    simp at hxa
  rw [← sectionsRank_basicOpen f hV a ha, ← sectionsRank_basicOpen f hW b hb, hab]

/-- **The rank at a point** is the rank over any affine open containing it. -/
theorem finrank_eq_sectionsRank [QuasiCompact f] [QuasiSeparated f] {η : Y}
    {V : Y.Opens} (hV : IsAffineOpen V) (hηV : η ∈ V) :
    f.finrank η = sectionsRank f V := by
  let e := Y.affineOpenCover.f (Y.affineOpenCover.idx η)
  let W : Y.Opens := e.opensRange
  obtain ⟨x, hx⟩ : ∃ x, e x = η := Y.affineOpenCover.covers η
  have hW : IsAffineOpen W := isAffineOpen_opensRange e
  have hηW : η ∈ W := ⟨x, hx⟩
  rw [sectionsRank_eq f hV hW (show η ∈ V ⊓ W from ⟨hηV, hηW⟩)]
  let x₀ := (Y.affineOpenCover.covers η).choose
  have hx₀ : e x₀ = η := (Y.affineOpenCover.covers η).choose_spec
  let S := Spec (Y.affineOpenCover.X (Y.affineOpenCover.idx η))
  let p : PrimeSpectrum Γ(S, ⊤) := S.isoSpec.hom x₀
  show RingHom.finrank (pullback.snd f e).appTop.hom p = _
  have hW' : (pullback.fst f e).opensRange = f ⁻¹ᵁ W := Scheme.Hom.opensRange_pullbackFst e f
  have hle : ⊤ ≤ (pullback.fst f e) ⁻¹ᵁ (f ⁻¹ᵁ W) := fun z _ ↦ hW' ▸ ⟨z, rfl⟩
  have hle' : ⊤ ≤ e ⁻¹ᵁ W := fun z _ ↦ ⟨z, rfl⟩
  have := isIso_appLE_opensRange (pullback.fst f e) hW' hle
  have := isIso_appLE_opensRange e (rfl : e.opensRange = W) hle'
  let i := (asIso (e.appLE W ⊤ hle')).commRingCatIsoToRingEquiv
  let j := (asIso ((pullback.fst f e).appLE (f ⁻¹ᵁ W) ⊤ hle)).commRingCatIsoToRingEquiv
  have hc : f.app W ≫ (pullback.fst f e).appLE (f ⁻¹ᵁ W) ⊤ hle =
      e.appLE W ⊤ hle' ≫ (pullback.snd f e).appTop := by
    simp only [Scheme.Hom.app_eq_appLE, Scheme.Hom.appTop, Scheme.Hom.appLE_comp_appLE,
      pullback.condition]
    exact (Scheme.Hom.appLE_comp_appLE ..).symm
  have : Nonempty W := ⟨⟨η, hηW⟩⟩
  have : IsDomain Γ(S, ⊤) := i.symm.toMulEquiv.isDomain Γ(Y, W)
  let := (pullback.snd f e).appTop.hom.toAlgebra
  let := (f.app W).hom.toAlgebra
  refine (rankAtStalk_eq_finrank_of_isDomain p).trans ?_
  exact (Algebra.finrank_eq_of_equiv_equiv i j
    (RingHom.ext fun r ↦ (ConcreteCategory.congr_hom hc r).symm)).symm

end AlgebraicGeometry
