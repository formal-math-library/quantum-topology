/-
Obstruction theories restrict to open subsets.
-/
import Mathlib.RingTheory.Etale.Kaehler
import Canon.Lemmas.GromovWitten.BehrendFantechi.LocalForm

/-!
# The restriction of an obstruction theory

An obstruction theory of an affine scheme `Spec S` is a complex with a map to the cotangent complex
of an embedding `P → S` of the scheme in a smooth one.  It restricts to the localisations of `S`,
and it does not depend on the embedding.

## Main results

* `GromovWitten.IsObstructionTheory.localization`: the restriction to a localisation, in any
  embedding.
-/

open Algebra Algebra.Extension KaehlerDifferential TensorProduct

namespace GromovWitten

variable {R S T : Type*} [CommRing R] [CommRing S] [Algebra R S] [CommRing T] [Algebra R T]
  [Algebra S T] [IsScalarTower R S T] {P : Extension R S} {Q : Extension R T} (g : P.Hom Q)

/-- A map of embeddings induces the natural map of the differentials. -/
theorem toKaehler_map (l : P.CotangentSpace) :
    Q.toKaehler (CotangentSpace.map g l) = KaehlerDifferential.map R R S T (P.toKaehler l) := by
  induction l using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | tmul s y =>
    obtain ⟨y, rfl⟩ := tensorProductTo_surjective _ _ y
    induction y with
    | zero => simp only [map_zero, tmul_zero]
    | add x y hx hy => simp only [map_add, tmul_add, hx, hy]
    | tmul x y =>
      simp only [Derivation.tensorProductTo_tmul, tmul_smul, smul_tmul', CotangentSpace.map_tmul,
        mapBaseChange_tmul, map_smul, map_D, Hom.toAlgHom_apply, Hom.algebraMap_toRingHom,
        algebraMap_smul]

variable [FormallySmooth R Q.Ring] (M : Submonoid S) [IsLocalization M T]

/-- The cohomology of the cotangent complex in degree `-1` restricts to a localisation. -/
theorem exists_smul_eq_map (y : Q.H1Cotangent) :
    ∃ (m : M) (z : P.H1Cotangent), m • y = H1Cotangent.map g z := by
  have : FormallySmooth R (Generators.self R T).toExtension.Ring :=
    (inferInstance : FormallySmooth R (MvPolynomial T R))
  obtain ⟨y, rfl⟩ := (H1Cotangent.equivOfFormallySmooth (Generators.self R T).toExtension
    Q).surjective y
  obtain ⟨⟨z, m⟩, h⟩ := IsLocalizedModule.surj M (Algebra.H1Cotangent.map R R S T) y
  have h : m • y = Algebra.H1Cotangent.map R R S T z := h
  refine ⟨m, H1Cotangent.map P.defaultHom z, ?_⟩
  rw [H1Cotangent.equivOfFormallySmooth_apply Q.defaultHom, Submonoid.smul_def,
    ← LinearMap.map_smul_of_tower, ← Submonoid.smul_def, h, Algebra.H1Cotangent.map,
    ← H1Cotangent.map_comp_apply, ← H1Cotangent.map_comp_apply]
  exact LinearMap.congr_fun (H1Cotangent.map_eq _ _) z

variable {E₀ E₁ F₀ F₁ : Type*} [AddCommGroup E₀] [Module S E₀] [AddCommGroup E₁] [Module S E₁]
  [AddCommGroup F₀] [Module S F₀] [Module T F₀] [IsScalarTower S T F₀]
  [AddCommGroup F₁] [Module S F₁] [Module T F₁] [IsScalarTower S T F₁]

/-- **An obstruction theory restricts to open subsets.**  The modules `F₀` and `F₁` are the
restrictions of `E₀` and `E₁` to the localisation `T` of `S`, and `Q` is an embedding of `Spec T`.
For `T = S` the obstruction theory does not depend on the embedding. -/
theorem IsObstructionTheory.localization {d : E₁ →ₗ[S] E₀} {φ₁ : E₁ →ₗ[S] P.Cotangent}
    {φ₀ : E₀ →ₗ[S] P.CotangentSpace} (E : IsObstructionTheory P d φ₁ φ₀)
    (j₀ : E₀ →ₗ[S] F₀) [IsLocalizedModule M j₀] (j₁ : E₁ →ₗ[S] F₁) [IsLocalizedModule M j₁]
    {d' : F₁ →ₗ[T] F₀} {φ₁' : F₁ →ₗ[T] Q.Cotangent} {φ₀' : F₀ →ₗ[T] Q.CotangentSpace}
    (hd : ∀ x, d' (j₁ x) = j₀ (d x)) (hφ₁ : ∀ x, φ₁' (j₁ x) = Cotangent.map g (φ₁ x))
    (hφ₀ : ∀ x, φ₀' (j₀ x) = CotangentSpace.map g (φ₀ x)) :
    IsObstructionTheory Q d' φ₁' φ₀' := by
  have := isLocalizedModule_id M Q.Cotangent T
  have := isLocalizedModule_id M Q.CotangentSpace T
  have hd (x) (m : M) :
      d' (IsLocalizedModule.mk' j₁ x m) = IsLocalizedModule.mk' j₀ (d x) m := by
    rw [eq_comm, IsLocalizedModule.mk'_eq_iff, ← hd, Submonoid.smul_def,
      ← LinearMap.map_smul_of_tower, ← Submonoid.smul_def, IsLocalizedModule.mk'_cancel']
  have hφ₁ (x) (m : M) :
      m • φ₁' (IsLocalizedModule.mk' j₁ x m) = Cotangent.map g (φ₁ x) := by
    rw [← hφ₁, Submonoid.smul_def, ← LinearMap.map_smul_of_tower, ← Submonoid.smul_def,
      IsLocalizedModule.mk'_cancel']
  have hφ₀ (x) (m : M) :
      m • φ₀' (IsLocalizedModule.mk' j₀ x m) = CotangentSpace.map g (φ₀ x) := by
    rw [← hφ₀, Submonoid.smul_def, ← LinearMap.map_smul_of_tower, ← Submonoid.smul_def,
      IsLocalizedModule.mk'_cancel']
  have hcomm (x : F₁) : Q.cotangentComplex (φ₁' x) = φ₀' (d' x) := by
    obtain ⟨⟨x, m⟩, rfl⟩ := IsLocalizedModule.mk'_surjective M j₁ x
    apply IsLocalizedModule.smul_injective (LinearMap.id : Q.CotangentSpace →ₗ[S] _) m
    have hx : φ₀ (d x) = P.cotangentComplex (φ₁ x) := congr($E.comm x).symm
    simp only [Function.uncurry, hd, hφ₀, hx, CotangentSpace.map_cotangentComplex, ← hφ₁ x m,
      Submonoid.smul_def, LinearMap.map_smul_of_tower]
  refine ⟨LinearMap.ext hcomm, fun y ↦ ⟨fun hy ↦ ?_, ?_⟩, fun ω ↦ ?_, fun y hy ↦ ?_⟩
  · obtain ⟨⟨y, m⟩, rfl⟩ := IsLocalizedModule.mk'_surjective M j₀ y
    have : KaehlerDifferential.map R R S T (P.toKaehler (φ₀ y)) = 0 := by
      rw [← toKaehler_map g, ← hφ₀ y m, Submonoid.smul_def, LinearMap.map_smul_of_tower]
      exact (congrArg _ hy).trans (smul_zero _)
    obtain ⟨n, hn⟩ := (IsLocalizedModule.eq_zero_iff M (KaehlerDifferential.map R R S T)).1 this
    obtain ⟨x, hx⟩ := (E.exact (n • y)).1 (by
      rw [Submonoid.smul_def, map_smul]
      exact hn)
    exact ⟨IsLocalizedModule.mk' j₁ x (n * m), by
      rw [hd, hx, Function.uncurry, IsLocalizedModule.mk'_cancel_left]⟩
  · rintro ⟨x, rfl⟩
    rw [LinearMap.comp_apply, ← hcomm]
    exact Q.exact_cotangentComplex_toKaehler.apply_apply_eq_zero _
  · obtain ⟨⟨ω, m⟩, rfl⟩ := IsLocalizedModule.mk'_surjective M (KaehlerDifferential.map R R S T) ω
    obtain ⟨x, rfl⟩ := E.surjective ω
    refine ⟨IsLocalizedModule.mk' j₀ x m, ?_⟩
    rw [Function.uncurry, eq_comm, IsLocalizedModule.mk'_eq_iff, LinearMap.comp_apply,
      LinearMap.comp_apply, ← toKaehler_map g, ← hφ₀ x m, Submonoid.smul_def,
      LinearMap.map_smul_of_tower]
    rfl
  · obtain ⟨m, z, hz⟩ := exists_smul_eq_map g M ⟨y, hy⟩
    obtain ⟨x, hx, hxz⟩ := E.exists_of_eq_zero z.1 z.2
    refine ⟨IsLocalizedModule.mk' j₁ x m, by rw [hd, hx, IsLocalizedModule.mk'_zero], ?_⟩
    apply IsLocalizedModule.smul_injective (LinearMap.id : Q.Cotangent →ₗ[S] _) m
    simp only [hφ₁, hxz]
    exact (congrArg Subtype.val hz).symm

end GromovWitten
