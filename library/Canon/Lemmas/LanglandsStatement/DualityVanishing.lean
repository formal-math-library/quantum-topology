import Canon.Lemmas.LanglandsStatement.DualityPairing
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Abelian.Projective.Ext
import Mathlib.CategoryTheory.Abelian.Exact

/-!
# Vanishing of Ext transferred by duality

Let `M` have a resolution of length `n` by finitely generated projective modules whose dual complex,
read backwards, resolves a right module `M'` (the dual of `M` when `M` is holonomic). If a module
`N` is the `k`-dual of a right module `W`, the groups `Ext^p(M, N)` and `Ext^q(M', W)`, `p + q = n`,
are related by duality, and the vanishing of the latter gives that of the former. With the
comparison of full and graded duals this is hyperbolic localisation in the form needed for the
weight functors: vanishing bounds on attracting and repelling sets match.

## Main results

* `Monodromic.subsingleton_ext_of_dual`: the transfer of vanishing.
-/

open CategoryTheory Abelian Limits MulOpposite

universe u v

namespace Monodromic

variable {k : Type v} [Field k] {A : Type u} [Ring A] [Algebra k A]
  {M : ModuleCat.{u} A} (R : ProjectiveResolution M)
  {M' : ModuleCat.{u} Aᵐᵒᵖ} (R' : ProjectiveResolution M') {n : ℕ}
  (θ : ∀ p q : ℕ, p + q = n → (R'.complex.X q ≃ₗ[Aᵐᵒᵖ] (R.complex.X p →ₗ[A] A)))
  (hθ : ∀ (p q : ℕ) (h : p + (q + 1) = n) (h' : p + 1 + q = n) (x : R'.complex.X (q + 1)),
    θ (p + 1) q h' ((R'.complex.d (q + 1) q).hom x) =
      dualPrecomp (R.complex.d (p + 1) p).hom (θ p (q + 1) h x))
  [∀ p, Module.Finite A (R.complex.X p)]
  (hzero' : IsZero (R'.complex.X (n + 1)))
  {N : ModuleCat.{u} A} {W : ModuleCat.{u} Aᵐᵒᵖ} [Module k W] [IsScalarTower k Aᵐᵒᵖ W]
  (e : N ≃+ (W →ₗ[k] k)) (he : ∀ (a : A) (x : N) (w : W), e (a • x) w = e x (op a • w))

/-- A map out of a term of a projective resolution that kills the boundaries is a coboundary, or
zero in degree zero, when the `Ext` group in that degree vanishes. -/
theorem exists_eq_comp_of_subsingleton_ext {C : Type*} [Category C] [Abelian C] [HasExt C]
    {X Y : C} (S : ProjectiveResolution X) {q : ℕ} [Subsingleton (Ext X Y q)]
    (φ : S.complex.X q ⟶ Y) (hφ : S.complex.d (q + 1) q ≫ φ = 0) :
    (q = 0 → φ = 0) ∧
      ∀ p, p + 1 = q → ∃ g : S.complex.X p ⟶ Y, S.complex.d q p ≫ g = φ := by
  refine ⟨fun hq => ?_, fun p hp => ?_⟩
  · subst hq
    have hsub : Subsingleton (X ⟶ Y) := Ext.addEquiv₀.symm.toEquiv.subsingleton
    obtain ⟨g, hg⟩ := CokernelCofork.IsColimit.desc' S.isColimitCokernelCofork φ hφ
    rw [← hg, @Subsingleton.elim _ hsub g 0]
    exact comp_zero
  · exact (S.extMk_eq_zero_iff φ (q + 1) rfl hφ p hp).1 (Subsingleton.elim _ _)

include θ hθ hzero' he in
/-- Vanishing of `Ext` from the dual module into a right module gives vanishing of `Ext` in the
complementary degree from the module into its dual. -/
theorem subsingleton_ext_of_dual {p q : ℕ} (hpq : p + q = n) [Subsingleton (Ext M' W q)] :
    Subsingleton (Ext M N p) := by
  have hproj : ∀ m, Module.Projective A (R.complex.X m) := fun m =>
    (IsProjective.iff_projective _).2 (R.projective m)
  refine subsingleton_of_forall_eq 0 fun α => ?_
  obtain ⟨φ, hφ, rfl⟩ := R.extMk_surjective α (p + 1) rfl
  have hd₁ : φ.hom.comp (R.complex.d (p + 1) p).hom = 0 := congrArg ModuleCat.Hom.hom hφ
  have key : ∀ ψ : (R.complex.X p →ₗ[A] A) →ₗ[Aᵐᵒᵖ] W,
      ((R'.complex.d (q + 1) q) ≫ ModuleCat.ofHom (ψ.comp (θ p q hpq).toLinearMap)) = 0 →
      ∃ χ : (R.complex.X (p + 1) →ₗ[A] A) →ₗ[Aᵐᵒᵖ] W,
        χ.comp (dualPrecomp (R.complex.d (p + 1) p).hom) = ψ := by
    intro ψ hψ
    obtain ⟨h₀, h₁⟩ := exists_eq_comp_of_subsingleton_ext R' _ hψ
    cases q with
    | zero =>
      refine ⟨0, LinearMap.ext fun f => ?_⟩
      have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (h₀ rfl))
        ((θ p 0 hpq).symm f)
      simp only [ModuleCat.hom_ofHom, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.apply_symm_apply] at h
      simpa using h.symm
    | succ q₀ =>
      obtain ⟨g, hg⟩ := h₁ q₀ rfl
      have h' : p + 1 + q₀ = n := by omega
      refine ⟨g.hom.comp (θ (p + 1) q₀ h').symm.toLinearMap, LinearMap.ext fun f => ?_⟩
      obtain ⟨x, rfl⟩ := (θ p (q₀ + 1) hpq).surjective f
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [← hθ p q₀ hpq h' x, LinearEquiv.symm_apply_apply]
      exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hg) x
  cases p with
  | zero =>
    suffices φ = 0 by simp [this]
    obtain ⟨g, hg⟩ := exists_comp_eq_of_exact e he (R.complex.d 1 0).hom
      (0 : R.complex.X 0 →ₗ[A] R.complex.X 0) φ.hom hd₁ fun ψ _ => key ψ <| by
        obtain rfl : q = n := by omega
        exact hzero'.eq_of_src _ _
    exact ModuleCat.hom_ext (by rw [← hg, LinearMap.comp_zero]; rfl)
  | succ p₀ =>
    obtain ⟨g, hg⟩ := exists_comp_eq_of_exact e he (R.complex.d (p₀ + 2) (p₀ + 1)).hom
      (R.complex.d (p₀ + 1) p₀).hom φ.hom hd₁ fun ψ hψ => key ψ <| by
        refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
        have h : p₀ + (q + 1) = n := by omega
        change ψ (θ (p₀ + 1) q hpq ((R'.complex.d (q + 1) q).hom x)) = 0
        rw [hθ p₀ q h hpq x]
        exact LinearMap.congr_fun hψ _
    rw [R.extMk_eq_zero_iff φ (p₀ + 2) rfl hφ p₀ rfl]
    exact ⟨ModuleCat.ofHom g, ModuleCat.hom_ext hg⟩

end Monodromic
