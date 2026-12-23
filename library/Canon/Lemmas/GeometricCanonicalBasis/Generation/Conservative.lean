import Canon.Lemmas.GeometricCanonicalBasis.Generation.Basis
import Canon.Lemmas.GeometricCanonicalBasis.PullbackCover
import Canon.Lemmas.GeometricCanonicalBasis.PullbackExact

/-!
# Inverse images along surjective morphisms

A sheaf of `ℚ̄_ℓ`-modules vanishes if its inverse image along a quasi-compact surjective morphism
does.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

/-- A sheaf of `ℚ̄_ℓ`-modules vanishes if its inverse image along a quasi-compact surjective
morphism does. -/
theorem isZero_of_isZero_pullback {X Y : Scheme.{u}} {f : Y ⟶ X} [QuasiCompact f] [Surjective f]
    (ℓ : ℕ) [Fact ℓ.Prime] {M : AdicSheaf ℓ X}
    (hM : IsZero ((AdicSheaf.pullback ℓ f).obj M)) : IsZero M := by
  let E : Y.ProEtᵒᵖ ⥤ AddCommGrpCat.{u + 1} := extension (proEtBaseChange f) M.val.presheaf
  have hE : IsZero ((presheafToSheaf (Scheme.ProEt.topology Y) AddCommGrpCat.{u + 1}).obj E) :=
    (SheafOfModules.toSheaf _).map_isZero (hM.of_iso (((sheafExtensionAdjunction
      (coefficientMap ℓ f)).leftAdjointUniq (AdicSheaf.pullbackPushforwardAdjunction ℓ f)).app M))
  have (W : Y.ProEtᵒᵖ) : Subsingleton (((presheafToSheaf (Scheme.ProEt.topology Y)
      AddCommGrpCat.{u + 1}).obj E).obj.obj W) :=
    AddCommGrpCat.subsingleton_of_isZero
      ((sheafToPresheaf _ _ ⋙ (evaluation _ _).obj W).map_isZero hE)
  refine (IsZero.iff_id_eq_zero _).2 ?_
  ext V s
  let s' : E.obj (op ((proEtBaseChange f).obj V.unop)) :=
    (toExtension (𝟙 _) : M.val.presheaf.obj V ⟶ _) s
  have hs := Presheaf.equalizerSieve_mem (Scheme.ProEt.topology Y)
    (toSheafify (Scheme.ProEt.topology Y) E) s' 0 (Subsingleton.elim _ _)
  let R : Sieve V.unop :=
    { arrows := fun _ k ↦ restrictHom M k s = 0
      downward_closed := fun {W Z k} hk g ↦ by
        rw [← restrictHom_restrictHom, hk, map_zero] }
  have hR : R ∈ Scheme.ProEt.topology X V.unop := by
    refine mem_topology_of_baseChange hs fun W g hg ↦ ?_
    have h₁ : (toExtension g : M.val.presheaf.obj V ⟶ _) s = 0 := by
      refine Eq.trans ?_ (hg.trans (map_zero _))
      exact (ConcreteCategory.congr_hom ((toExtension_map (G := M.val.presheaf) g (𝟙 _)).trans
        (congrArg toExtension (Category.comp_id g))) s).symm
    obtain ⟨V', k, g', h, hk⟩ := (toExtension_eq_zero_iff (M := M.val) g s).1 h₁
    exact ⟨V', k, g', h, hk⟩
  exact eq_of_restrictHom_eq M hR fun W g hg ↦ hg.trans (map_zero _).symm

end ComparisonTheorems.GeometricCanonicalBasis
