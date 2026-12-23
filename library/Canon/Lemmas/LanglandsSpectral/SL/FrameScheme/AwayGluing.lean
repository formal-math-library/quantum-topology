import Canon.Lemmas.LanglandsStatement.LocalSystems.Crystal.CloseMaps

/-!
# Maps into an algebra glued from maps into its localisations

Maps of algebras into the localisations at elements generating the unit ideal which agree wherever
two of them are defined come from one map into the algebra.

Original citation: Hartshorne, Algebraic Geometry.
See more: Stacks Project, Tag 00EJ.

## Main results

* `LanglandsSpectral.eq_of_away`, `LanglandsSpectral.ext_away`: separation.
* `LanglandsSpectral.exists_glue_away`: gluing.
-/

noncomputable section

universe u

namespace LanglandsSpectral

variable {k A S : Type u} [CommRing k] [CommRing A] [Algebra k A] [CommRing S] [Algebra k S]
  {ι : Type u} {r : ι → S} (hr : Ideal.span (Set.range r) = ⊤)

include hr

/-- Elements equal in all the localisations of a cover are equal. -/
theorem eq_of_away {x y : S}
    (h : ∀ i, algebraMap S (Localization.Away (r i)) x = algebraMap S _ y) : x = y :=
  Module.eq_of_isLocalized_span (Set.range r) hr (fun s ↦ Localization.Away s.1)
    (fun s ↦ Algebra.linearMap S (Localization.Away s.1)) x y fun ⟨_, i, rfl⟩ ↦ h i

/-- Maps equal in all the localisations of a cover are equal. -/
theorem ext_away {f f' : A →ₐ[k] S}
    (h : ∀ i, (IsScalarTower.toAlgHom k S (Localization.Away (r i))).comp f =
      (IsScalarTower.toAlgHom k S _).comp f') : f = f' :=
  AlgHom.ext fun a ↦ LanglandsSpectral.eq_of_away hr fun i ↦ DFunLike.congr_fun (h i) a

/-- **Maps into the localisations of a cover which agree on common algebras glue.** -/
theorem exists_glue_away (q : ∀ i, A →ₐ[k] Localization.Away (r i))
    (hq : ∀ (i j : ι) (S' : Type u) [CommRing S'] [Algebra k S']
      (φ : Localization.Away (r i) →ₐ[k] S') (φ' : Localization.Away (r j) →ₐ[k] S'),
      φ.comp (IsScalarTower.toAlgHom k S _) = φ'.comp (IsScalarTower.toAlgHom k S _) →
        φ.comp (q i) = φ'.comp (q j)) :
    ∃ f : A →ₐ[k] S, ∀ i, (IsScalarTower.toAlgHom k S (Localization.Away (r i))).comp f = q i := by
  obtain ⟨p, hp, -⟩ := AlgebraicGeometry.existsUnique_glue_away r hr
    (fun i ↦ AlgebraicGeometry.algHomEquivSpec (q i)) fun i j S' _ _ φ φ' h ↦ by
      rw [← AlgebraicGeometry.algHomEquivSpec_comp, ← AlgebraicGeometry.algHomEquivSpec_comp,
        hq i j S' φ φ' h]
  refine ⟨AlgebraicGeometry.algHomEquivSpec.symm p, fun i ↦
    AlgebraicGeometry.algHomEquivSpec.injective ?_⟩
  rw [AlgebraicGeometry.algHomEquivSpec_comp, Equiv.apply_symm_apply, hp i]

end LanglandsSpectral

end
