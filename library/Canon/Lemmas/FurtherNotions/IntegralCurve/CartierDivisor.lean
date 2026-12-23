import Canon.Lemmas.ClassicalLanglands.Picard.Autoduality.DetPushforward.IdealPullback
import Canon.Lemmas.FurtherNotions.IntegralCurve.RiemannRoch

/-!
# The degree of a Cartier divisor on a singular curve

On a proper integral curve over a field, which may be singular, let `Z` be a finite subscheme whose
ideal is a line bundle. The degree of the ideal is the negative of the dimension of the functions on
`Z`.

## Main definitions

* `FurtherNotions.IntegralCurve.idealInclusion`: the sections of an ideal sheaf as functions.

## Main results

* `FurtherNotions.IntegralCurve.hasLineDegree_idealModule`.
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open AlgebraicGeometry.Scheme.Modules
open ClassicalLanglands.Picard

noncomputable section

namespace FurtherNotions.IntegralCurve

variable {K : Type u} [Field K]

/-- On an affine scheme over a field the index of the Čech difference of the structure sheaf for any
two affine open sets that cover it is the dimension of the ring. -/
theorem index_twoCechDiff_of_isAffine {Z : Scheme.{u}} [IsAffine Z] (f : Z ⟶ Spec (.of K))
    {V₀ V₁ : Z.Opens} (h₀ : IsAffineOpen V₀) (h₁ : IsAffineOpen V₁) (hcov : V₀ ⊔ V₁ = ⊤) :
    letI := sectionsModuleOver f (structureModule Z)
    (twoCechDiff f (structureModule Z) V₀ V₁).index = Module.finrank K Γ(structureModule Z, ⊤) := by
  let := sectionsModuleOver f (structureModule Z)
  let := HasDerivedCategory.standard Z.Modules
  let := HasDerivedCategory.standard (ModuleCat.{u} (CommRingCat.of K))
  have := isQuasicoherent_unit Z
  have h := isAffineOpen_top Z
  let e : (sectionsFunctor f).obj (structureModule Z) ≃ₗ[K] Γ(structureModule Z, ⊤) :=
    (sectionsFunctorEquiv f (structureModule Z)).toLinearEquiv (sectionsFunctorEquiv_smul f _)
  rw [index_twoCechDiff h₀ h₁ hcov, ← index_twoCechDiff h h (top_sup_eq _),
    LinearMap.index_of_surjective fun s ↦
      ⟨((structureModule Z).res (le_inf le_rfl le_rfl) s, 0), ?_⟩,
    ← (e.symm.trans (sectionsEquivKerTwoCech f _ (top_sup_eq _))).finrank_eq]
  rw [twoCechDiff_apply, res_res, res_self]
  exact sub_eq_self.2 (map_zero _)

variable {Y Z : Scheme.{u}} {q : Y ⟶ Spec (.of K)} {i : Z ⟶ Y}

variable (q i) in
/-- The sections of the ideal sheaf of a morphism as functions, linear over the base field. -/
def idealInclusion (W : Y.Opens) :
    letI := sectionsModuleOver q (idealModule i)
    letI := sectionsModuleOver q (structureModule Y)
    Γ(idealModule i, W) →ₗ[K] Γ(structureModule Y, W) :=
  letI := sectionsModuleOver q (idealModule i)
  letI := sectionsModuleOver q (structureModule Y)
  { toFun := (idealModuleι i).app W
    map_add' := map_add _
    map_smul' := fun a x ↦ (idealModuleι i).app_smul (baseToSections q W a) x }

/-- The functions modulo the ideal of a closed subscheme are the functions on the subscheme. -/
theorem nonempty_coker_idealInclusion_equiv [IsClosedImmersion i] {W : Y.Opens}
    (hW : IsAffineOpen W) :
    letI := sectionsModuleOver q (idealModule i)
    letI := sectionsModuleOver q (structureModule Y)
    letI := sectionsModuleOver (i ≫ q) (structureModule Z)
    Nonempty ((Γ(structureModule Y, W) ⧸ LinearMap.range (idealInclusion q i W)) ≃ₗ[K]
      Γ(structureModule Z, i ⁻¹ᵁ W)) := by
  let := sectionsModuleOver q (idealModule i)
  let := sectionsModuleOver q (structureModule Y)
  let := sectionsModuleOver (i ≫ q) (structureModule Z)
  let φ : Γ(structureModule Y, W) →ₗ[K] Γ(structureModule Z, i ⁻¹ᵁ W) :=
    { toFun := fun a ↦ i.app W a
      map_add' := map_add _
      map_smul' := fun a x ↦ by
        change i.app W (baseToSections q W a * (show Γ(Y, W) from x)) =
          baseToSections (i ≫ q) (i ⁻¹ᵁ W) a * i.app W x
        rw [map_mul, i.app_eq_appLE]
        congr 1
        exact appLE_baseToSections q (φ := 𝟙 _) (i ≫ q) i (by simp) le_rfl a }
  refine ⟨(Submodule.quotEquivOfEq _ _ (Submodule.ext fun a ↦ ?_)).trans
    (φ.quotKerEquivOfSurjective (i.app_surjective W hW))⟩
  exact mem_range_idealModuleι_app i a

variable [IsIntegral Y]

/-- A line bundle on an integral scheme has a non-zero section on each affine open set. -/
theorem exists_ne_zero {L : Y.Modules} (hL : L.IsInvertible) {U : Y.Opens} (hU : IsAffineOpen U)
    [hne : Nonempty U] : ∃ m : Γ(L, U), m ≠ 0 := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨D, hxD, e, he⟩ := hL.exists_isGenerator x
  have : Nonempty (D ⊓ U : Y.Opens) := ⟨⟨x, hxD, hx⟩⟩
  have hp : L.res (inf_le_left : D ⊓ U ≤ D) e ≠ 0 := fun h0 ↦ one_ne_zero
    (α := Γ(Y, D ⊓ U)) ((he _ inf_le_left).1 (by simp only [h0, smul_zero]))
  obtain ⟨-, m, -, hm, -⟩ := exists_multiple hL hU (inf_le_right : D ⊓ U ≤ U) hp
  exact ⟨m, hm⟩

/-- On a curve the functions modulo an invertible ideal are finite dimensional. -/
theorem finite_coker_idealInclusion [LocallyOfFiniteType q] (hdim : ∀ y : Y, Order.coheight y ≤ 1)
    (hI : (idealModule i).IsInvertible) {W : Y.Opens} (hW : IsAffineOpen W) [Nonempty W] :
    letI := sectionsModuleOver q (idealModule i)
    letI := sectionsModuleOver q (structureModule Y)
    Module.Finite K (Γ(structureModule Y, W) ⧸ LinearMap.range (idealInclusion q i W)) := by
  let := sectionsModuleOver q (idealModule i)
  let := sectionsModuleOver q (structureModule Y)
  let : Algebra K Γ(Y, W) := (baseFunctions q W).toAlgebra
  obtain ⟨m, hm⟩ := exists_ne_zero hI hW
  let a : Γ(Y, W) := (idealModuleι i).app W m
  have ha : a ≠ 0 := fun h ↦ hm (idealModuleι_app_injective i W (h.trans (map_zero _).symm))
  have := finite_quotient_span (q := q) hW hdim ha
  have : Module.Finite K (Γ(Y, W) ⧸ LinearMap.range (multiples K (R := Γ(Y, W)) a)) :=
    .equiv (cokerMultiples K Γ(Y, W) a).symm
  have hle : LinearMap.range (multiples K (R := Γ(Y, W)) a) ≤
      LinearMap.range (idealInclusion q i W) := by
    rintro _ ⟨r, rfl⟩
    exact ⟨r • m, (idealModuleι i).app_smul r m⟩
  exact .of_surjective _ (Submodule.factor_surjective hle)

/-- The degree of the ideal of an affine closed subscheme, if it is invertible. -/
theorem hasLineDegree_idealModule_of_isAffine [IsProper q] [IsClosedImmersion i] [IsAffine Z]
    {U₀ U₁ : Y.Opens} (h₀ : IsAffineOpen U₀) (h₁ : IsAffineOpen U₁) (hcov : U₀ ⊔ U₁ = ⊤)
    [Nonempty (U₀ ⊓ U₁ : Y.Opens)] (hdim : ∀ y : Y, Order.coheight y ≤ 1)
    (hI : (idealModule i).IsInvertible) :
    letI := sectionsModuleOver (i ≫ q) (structureModule Z)
    (idealModule i).HasLineDegree q (-Module.finrank K Γ(structureModule Z, ⊤)) := by
  let := sectionsModuleOver (i ≫ q) (structureModule Z)
  let := sectionsModuleOver q (idealModule i)
  let := sectionsModuleOver q (structureModule Y)
  refine (hasLineDegree_iff_index h₀ h₁ hcov hdim).2 ⟨hI, ?_⟩
  have : Y.IsSeparated := isSeparated_of_spec q
  have h₀₁ : IsAffineOpen (U₀ ⊓ U₁) := h₀.inf h₁
  obtain ⟨⟨y, hy⟩⟩ := ‹Nonempty (U₀ ⊓ U₁ : Y.Opens)›
  have : Nonempty (U₀ ⊓ U₁ : Y.Opens) := ⟨⟨y, hy⟩⟩
  have : Nonempty U₀ := ⟨⟨y, hy.1⟩⟩
  have : Nonempty U₁ := ⟨⟨y, hy.2⟩⟩
  have f₀ := finite_coker_idealInclusion (q := q) hdim hI h₀
  have f₁ := finite_coker_idealInclusion (q := q) hdim hI h₁
  have f₀₁ := finite_coker_idealInclusion (q := q) hdim hI h₀₁
  obtain ⟨e₀⟩ := nonempty_coker_idealInclusion_equiv (q := q) (i := i) h₀
  obtain ⟨e₁⟩ := nonempty_coker_idealInclusion_equiv (q := q) (i := i) h₁
  obtain ⟨e₀₁⟩ := nonempty_coker_idealInclusion_equiv (q := q) (i := i) h₀₁
  have hinj (W : Y.Opens) : Function.Injective (idealInclusion q i W) :=
    idealModuleι_app_injective i W
  obtain ⟨f, hf⟩ := index_prodMap (hinj U₀) (hinj U₁)
  obtain ⟨_, _⟩ := finite_twoCechDiff h₀ h₁ hcov (q := q) (isInvertible_unit Y).coherent
  obtain ⟨_, _⟩ := finite_twoCechDiff h₀ h₁ hcov (q := q) hI.coherent
  have : Module.Finite K ((Γ(idealModule i, U₀) × Γ(idealModule i, U₁)) ⧸ LinearMap.range
      (LinearMap.id (R := K) (M := Γ(idealModule i, U₀) × Γ(idealModule i, U₁)))) := by
    rw [LinearMap.range_id]
    infer_instance
  have h := index_sub_eq_of_comp_eq (K := K) (D := twoCechDiff q (structureModule Y) U₀ U₁)
    (D' := twoCechDiff q (idealModule i) U₀ U₁) (g := .id)
    (f := (idealInclusion q i U₀).prodMap (idealInclusion q i U₁))
    (p := idealInclusion q i (U₀ ⊓ U₁)) ((hinj U₀).prodMap (hinj U₁))
    Function.injective_id (hinj (U₀ ⊓ U₁)) (by
      refine LinearMap.ext fun ⟨a, b⟩ ↦ ?_
      change (structureModule Y).res _ ((idealModuleι i).app U₀ a) -
          (structureModule Y).res _ ((idealModuleι i).app U₁ b) =
        (idealModuleι i).app (U₀ ⊓ U₁) ((idealModule i).res _ a - (idealModule i).res _ b)
      rw [map_sub, res_app, res_app])
  have := Module.Finite.equiv e₀
  have := Module.Finite.equiv e₁
  have : Module.Finite K Γ(structureModule Z, i ⁻¹ᵁ U₀ ⊓ i ⁻¹ᵁ U₁) := .equiv e₀₁
  have hZ := index_twoCechDiff_of_isAffine (i ≫ q) (h₀.preimage i) (h₁.preimage i)
    (by rw [← Scheme.Hom.preimage_sup, hcov]; rfl)
  rw [LinearMap.index_eq_of_finiteDimensional, Module.finrank_prod] at hZ
  rw [LinearMap.index_id, hf, LinearMap.index_of_injective (hinj U₀),
    LinearMap.index_of_injective (hinj U₁), LinearMap.index_of_injective (hinj (U₀ ⊓ U₁)),
    e₀.finrank_eq, e₁.finrank_eq, e₀₁.finrank_eq] at h
  have h' : Module.finrank K Γ(structureModule Z, i ⁻¹ᵁ (U₀ ⊓ U₁)) =
    Module.finrank K Γ(structureModule Z, i ⁻¹ᵁ U₀ ⊓ i ⁻¹ᵁ U₁) := rfl
  rw [← hZ]
  push_cast
  rw [h'] at h
  linarith

/-- The functions on the spectrum of an algebra over the base field. -/
theorem nonempty_sections_spec_equiv {B : Type u} [CommRing B] [Algebra K B] :
    letI := sectionsModuleOver (Spec.map (CommRingCat.ofHom (algebraMap K B)))
      (structureModule (Spec (.of B)))
    Nonempty (Γ(structureModule (Spec (.of B)), ⊤) ≃ₗ[K] B) := by
  let := sectionsModuleOver (Spec.map (CommRingCat.ofHom (algebraMap K B)))
    (structureModule (Spec (.of B)))
  let e : Γ(Spec (.of B), ⊤) ≃+* B := (Scheme.ΓSpecIso (.of B)).commRingCatIsoToRingEquiv
  have h (a : K) : baseToSections (Spec.map (CommRingCat.ofHom (algebraMap K B))) ⊤ a =
      (Scheme.ΓSpecIso (.of B)).inv (algebraMap K B a) := by
    have := congr($(Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap K B))) a)
    refine Eq.trans ?_ this.symm
    simp [baseToSections]
  refine ⟨{ e with map_smul' := fun a x ↦ ?_ }⟩
  change e (baseToSections (Spec.map (CommRingCat.ofHom (algebraMap K B))) ⊤ a *
    (show Γ(Spec (.of B), ⊤) from x)) = a • e x
  rw [map_mul, h, Algebra.smul_def]
  exact congrArg (· * e x) (e.apply_symm_apply _)

/-- **The degree of an effective Cartier divisor.** On a proper curve over a field, which may be
singular, the ideal of a finite closed subscheme that is invertible has as degree the negative of
the dimension of the functions on the subscheme. -/
theorem hasLineDegree_idealModule [IsProper q] {B : Type u} [CommRing B] [Algebra K B]
    {i : Spec (.of B) ⟶ Y} [IsClosedImmersion i]
    (hi : i ≫ q = Spec.map (CommRingCat.ofHom (algebraMap K B))) {U₀ U₁ : Y.Opens}
    (h₀ : IsAffineOpen U₀) (h₁ : IsAffineOpen U₁) (hcov : U₀ ⊔ U₁ = ⊤)
    [Nonempty (U₀ ⊓ U₁ : Y.Opens)] (hdim : ∀ y : Y, Order.coheight y ≤ 1)
    (hI : (idealModule i).IsInvertible) :
    (idealModule i).HasLineDegree q (-Module.finrank K B) := by
  have h := hasLineDegree_idealModule_of_isAffine h₀ h₁ hcov hdim hI (q := q)
  let := sectionsModuleOver (Spec.map (CommRingCat.ofHom (algebraMap K B)))
    (structureModule (Spec (.of B)))
  obtain ⟨e⟩ := nonempty_sections_spec_equiv (K := K) (B := B)
  rwa [hi, e.finrank_eq] at h

end FurtherNotions.IntegralCurve
