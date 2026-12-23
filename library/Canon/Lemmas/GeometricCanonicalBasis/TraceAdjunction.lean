import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Adjunctions from traces

Let `F : C ⥤ D` and `G : D ⥤ C` be functors and let `T` be an equivalence of `D` with itself. A
natural transformation `G ⋙ F ⟶ T` maps the morphisms `K ⟶ G N` to the morphisms `F K ⟶ T N`. If
this is always a bijection, then `F` is left adjoint to the composition of the inverse of `T` and
`G`.
-/

namespace ComparisonTheorems.GeometricCanonicalBasis

open CategoryTheory

variable {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D} {G : D ⥤ C}

/-- The adjunction given by a trace `G ⋙ F ⟶ T`. -/
noncomputable def adjunctionOfTrace (T : D ≌ D) (τ : G ⋙ F ⟶ T.functor)
    (h : ∀ K N, Function.Bijective fun a : K ⟶ G.obj N ↦ F.map a ≫ τ.app N) :
    F ⊣ T.inverse ⋙ G :=
  Adjunction.mkOfHomEquiv
    { homEquiv K N := ((Equiv.ofBijective _ (h K (T.inverse.obj N))).trans
        (T.counitIso.app N).homToEquiv).symm
      homEquiv_naturality_left_symm f g := by simp
      homEquiv_naturality_right {K N N'} f g := by
        rw [Equiv.symm_apply_eq]
        obtain ⟨a, rfl⟩ := ((Equiv.ofBijective _ (h K (T.inverse.obj N))).trans
          (T.counitIso.app N).homToEquiv).surjective f
        rw [Equiv.symm_apply_apply]
        have := τ.naturality (T.inverse.map g)
        simp_all }

end ComparisonTheorems.GeometricCanonicalBasis
