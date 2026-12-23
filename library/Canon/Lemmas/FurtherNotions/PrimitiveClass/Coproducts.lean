import Canon.Lemmas.FurtherNotions.PrimitiveClass.Functionals
import Canon.Lemmas.FurtherNotions.PrimitiveClass.TensorProducts

/-!
# Primitive classes are the primitive elements of the Hopf algebra `H*(Gr)`

Let the classes on the affine Grassmannian be a finite dual of the functions on the dual group, so
that `H*(Gr)` is a Hopf algebra.  Its coproducts are those read off on the cohomology of
convolutions, and a class is primitive when its coproduct is `x ⊗ 1 + 1 ⊗ x`.

## Main results

* `FurtherNotions.PrimitiveClass.isCoproduct_iff_eq_comul`: coproducts read off on convolutions.
* `FurtherNotions.PrimitiveClass.isPrimitiveClass_iff_comul`: primitive classes.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  DerivedGeometry ClassicalLanglands LanglandsStatement HopfAlgebra SatakeTheory WithConv
  CategoryTheory.FibreFunctor
open scoped DirectSum TensorProduct

namespace FurtherNotions.PrimitiveClass

attribute [local instance] MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {ρ : MatrixRealisation k H}
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  {γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n)} {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {O : Type u} [CommRing O] [HopfAlgebra k O] {P : BorelTorus k H X}
  [MonoidalCategory (ρ.SatakeCategory P)] [(ρ.cohomology P γ).Monoidal]
  {S : FDComod k O ⥤ ρ.SatakeCategory P} [S.Monoidal] [S.EssSurj]
  {β : S ⋙ ρ.cohomology P γ ≅ FDComod.forgetModule} [β.hom.IsMonoidal]

/-- **Coproducts are dual to products of functions.** -/
theorem isCoproduct_iff (hγ : ∀ n, IsFundamentalClass (γ n))
    (hconv : ρ.IsConvolutionProduct P (fun A B => A ⊗ B))
    {act : TotalCohomology ρ γ →ₗ[k] (ρ.cohomology P γ ⟶ ρ.cohomology P γ)}
    (hact : ∀ a x, IsActionOf ρ γ P x.1
      (act (DirectSum.lof k ℕ (fun a => SatakeTheory.grassmannianCohomology ρ γ a) a x)))
    {φ : TotalCohomology ρ γ →ₐ[k] WithConv (O →ₗ[k] k)}
    (hφ : ∀ y V, FDComod.act (φ y).ofConv V = conjEnd _ β (act y) V) (y : TotalCohomology ρ γ)
    (t : TotalCohomology ρ γ ⊗[k] TotalCohomology ρ γ) :
    IsCoproduct ρ γ P y t ↔ ∀ c c' : O, valueAt (A := TotalCohomology ρ γ) φ (c * c') y =
      LinearMap.mul' k k (TensorProduct.map (valueAt (A := TotalCohomology ρ γ) φ c)
        (valueAt (A := TotalCohomology ρ γ) φ c') t) := by
  refine Iff.trans ?_ (forall_app_μ_eq_iff hφ y t)
  constructor
  · rintro ⟨-, act', hact', h⟩
    have h1 (a : ℕ) (x : SatakeTheory.grassmannianCohomology ρ γ a) :
        act' (DirectSum.lof k ℕ _ a x) = act (DirectSum.lof k ℕ _ a x) :=
      ((isActionOf_iff P).1 (hact' a x)).unique hγ ((isActionOf_iff P).1 (hact a x))
    obtain rfl : act' = act := DirectSum.linearMap_ext k fun a => LinearMap.ext (h1 a)
    exact h
  · exact fun h => ⟨hconv, act, hact, h⟩

/-- **The coproduct of a class.** -/
theorem isCoproduct_iff_eq_comul (hγ : ∀ n, IsFundamentalClass (γ n))
    (hconv : ρ.IsConvolutionProduct P (fun A B => A ⊗ B))
    {act : TotalCohomology ρ γ →ₗ[k] (ρ.cohomology P γ ⟶ ρ.cohomology P γ)}
    (hact : ∀ a x, IsActionOf ρ γ P x.1
      (act (DirectSum.lof k ℕ (fun a => SatakeTheory.grassmannianCohomology ρ γ a) a x)))
    {φ : TotalCohomology ρ γ →ₐ[k] WithConv (O →ₗ[k] k)}
    (hφ : ∀ y V, FDComod.act (φ y).ofConv V = conjEnd _ β (act y) V)
    (h : IsFiniteDual (A := TotalCohomology ρ γ) φ) (y : TotalCohomology ρ γ)
    (t : TotalCohomology ρ γ ⊗[k] TotalCohomology ρ γ) :
    IsCoproduct ρ γ P y t ↔ (let _ : Coalgebra k (TotalCohomology ρ γ) := h.hopfAlgebra.toCoalgebra
      Coalgebra.comul (R := k) y = t) := by
  refine (isCoproduct_iff hγ hconv hact hφ y t).trans ⟨fun ht => ?_, fun ht c c' => ?_⟩
  · exact h.eq_of_map_valueAt_eq fun c c' => (h.map_valueAt_comul_apply y c c').trans (ht c c')
  · subst ht
    exact (h.map_valueAt_comul_apply y c c').symm

/-- **Primitive classes are the primitive elements of the Hopf algebra `H*(Gr)`.** -/
theorem isPrimitiveClass_iff_comul (hγ : ∀ n, IsFundamentalClass (γ n))
    (hconv : ρ.IsConvolutionProduct P (fun A B => A ⊗ B))
    {act : TotalCohomology ρ γ →ₗ[k] (ρ.cohomology P γ ⟶ ρ.cohomology P γ)}
    (hact : ∀ a x, IsActionOf ρ γ P x.1
      (act (DirectSum.lof k ℕ (fun a => SatakeTheory.grassmannianCohomology ρ γ a) a x)))
    {φ : TotalCohomology ρ γ →ₐ[k] WithConv (O →ₗ[k] k)}
    (hφ : ∀ y V, FDComod.act (φ y).ofConv V = conjEnd _ β (act y) V)
    (h : IsFiniteDual (A := TotalCohomology ρ γ) φ) {a : ℕ} (x : LevelClasses ρ a) :
    IsPrimitiveClass ρ γ P x ↔ ∃ y : SatakeTheory.grassmannianCohomology ρ γ a, y.1 = x ∧
      let _ : Coalgebra k (TotalCohomology ρ γ) := h.hopfAlgebra.toCoalgebra
      let y' := DirectSum.lof k ℕ (fun a => SatakeTheory.grassmannianCohomology ρ γ a) a y
      Coalgebra.comul (R := k) y' = y' ⊗ₜ[k] 1 + 1 ⊗ₜ[k] y' := by
  have hone {e : SatakeTheory.grassmannianCohomology ρ γ 0} (he : IsActionOf ρ γ P e.1 (𝟙 _)) :
      DirectSum.lof k ℕ (fun a => SatakeTheory.grassmannianCohomology ρ γ a) 0 e = 1 := by
    refine h.injective (ofConv_injective (FDComod.act_injective fun V => ?_))
    rw [map_one, hφ, ((isActionOf_iff P).1 (hact 0 e)).unique hγ ((isActionOf_iff P).1 he)]
    exact (LinearEquiv.conj_id _).trans (map_one V.toRightComodule.convAction).symm
  constructor
  · rintro ⟨y, e, hy, he, hco⟩
    refine ⟨y, hy, ((isCoproduct_iff_eq_comul hγ hconv hact hφ h _ _).1 hco).trans ?_⟩
    exact congrArg (fun z : TotalCohomology ρ γ => DirectSum.lof k ℕ _ a y ⊗ₜ[k] z +
      z ⊗ₜ[k] DirectSum.lof k ℕ _ a y) (hone he)
  · rintro ⟨y, hy, hco⟩
    have h1 := hone (e := unit ρ γ) (isActionOf_unitFamily γ P)
    have h2 := congrArg (fun z : TotalCohomology ρ γ => DirectSum.lof k ℕ _ a y ⊗ₜ[k] z +
      z ⊗ₜ[k] DirectSum.lof k ℕ _ a y) h1.symm
    refine ⟨y, unit ρ γ, hy, isActionOf_unitFamily γ P, ?_⟩
    have h3 := (isCoproduct_iff_eq_comul hγ hconv hact hφ h _ _).2 (hco.trans h2)
    exact h3

end FurtherNotions.PrimitiveClass

end
