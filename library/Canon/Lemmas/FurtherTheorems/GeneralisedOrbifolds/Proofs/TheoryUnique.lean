/-
Orbifold graph theories of one datum are isomorphic in one way.
-/
import Canon.Lemmas.DGGPR.Operations.Cylinder
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Foams.Exists
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Foams.FromSplitting

/-!
# The orbifold graph theory is determined

Every surface has a skeleton and every bordism with a ribbon graph a foam, so the special orbifold
datum and the Reshetikhin–Turaev theory determine the orbifold graph theory, up to exactly one
monoidal isomorphism under the spaces of the skeleta.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.OrbifoldGraphTheory.existsUnique_monoidalIso`
-/

open BordismB CategoryTheory DefectTQFT DefectTQFT.SpecialOrbifoldDatum DGGPR MonoidalCategory

noncomputable section

universe v u

namespace FurtherTheorems.GeneralisedOrbifolds.OrbifoldGraphTheory

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ} {r : k}
  [MonoidalCategory D.CrossingObject] [BraidedCategory D.CrossingObject]
  [RightRigidCategory D.CrossingObject] {θ' : 𝟭 D.CrossingObject ≅ 𝟭 D.CrossingObject}
  {L : (CrossingObject.forget D).LaxMonoidal} {hL : D.IsCanonicalStructure θ' L}
  {Z : RTTheory k θ r}

/-- A map out of the space of a surface is determined by its values on the spaces of the skeleta. -/
theorem hom_ext (O : OrbifoldGraphTheory hL Z) {S : DecoratedSurface D.CrossingObject}
    {V : ModuleCat.{v} k} {f g : O.obj S ⟶ V} (h : ∀ G : Skeleton S, O.proj G ≫ f = O.proj G ≫ g) :
    f = g :=
  (O.existsUnique_desc S V (fun G => O.proj G ≫ g) fun I hI G G' t Γ hΓ =>
    (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ g) (O.isCocone_proj S I hI G G' t Γ hΓ))).unique h fun _ => rfl

/-- The space of a surface is a quotient of the space of each skeleton. -/
theorem epi_proj (O : OrbifoldGraphTheory hL Z) {S : DecoratedSurface D.CrossingObject}
    (G : Skeleton S) : Epi (O.proj G) := by
  refine ⟨fun f g hfg => O.hom_ext fun G' => ?_⟩
  obtain ⟨I, -, hI⟩ := DecoratedCobordism.exists_isMappingCylinder_refl S
  obtain ⟨t, Γ, hΓ⟩ := exists_isFoamification hL I G' G
  have h : _ ≫ O.proj G = O.proj G' := O.isCocone_proj S I hI G' G t Γ hΓ
  rw [← h, Category.assoc, hfg, Category.assoc]

/-- **The orbifold graph theory is determined** by the special orbifold datum and the
Reshetikhin–Turaev theory: between two of them there is exactly one family of isomorphisms under the
spaces of the skeleta, and it is monoidal and natural in all bordisms. -/
theorem existsUnique_monoidalIso (O O' : OrbifoldGraphTheory hL Z) :
    ∃! j : ∀ S, O.obj S ≅ O'.obj S, (∀ S (G : Skeleton S), O.proj G ≫ (j S).hom = O'.proj G) ∧
      IsMonoidalIso O.map O.μ O.unit O'.map O'.μ O'.unit j := by
  choose j hj _ using fun S => O.existsUnique_desc S (O'.obj S) (fun G => O'.proj G)
    (O'.isCocone_proj S)
  choose i hi _ using fun S => O'.existsUnique_desc S (O.obj S) (fun G => O.proj G)
    (O.isCocone_proj S)
  replace hj : ∀ S (G : Skeleton S), O.proj G ≫ j S = O'.proj G := hj
  replace hi : ∀ S (G : Skeleton S), O'.proj G ≫ i S = O.proj G := hi
  refine ⟨fun S => ⟨j S, i S, O.hom_ext fun G => ?_, O'.hom_ext fun G => ?_⟩,
    ⟨hj, fun {S S'} M => O.hom_ext fun G => ?_, fun S S' => ?_, ?_⟩,
    fun l hl => funext fun S => Iso.ext (O.hom_ext fun G => (hl.1 S G).trans (hj S G).symm)⟩
  · rw [← Category.assoc, hj, hi, Category.comp_id]
  · rw [← Category.assoc, hi, hj, Category.comp_id]
  · obtain ⟨G'⟩ := nonempty_skeleton S'
    obtain ⟨t, Γ, hΓ⟩ := exists_isFoamification hL M G G'
    change O.proj G ≫ O.map M ≫ j S' = O.proj G ≫ j S ≫ O'.map M
    rw [← Category.assoc, O.proj_map M G G' t Γ hΓ, Category.assoc, hj, ← Category.assoc, hj,
      O'.proj_map M G G' t Γ hΓ]
  · obtain ⟨G⟩ := nonempty_skeleton S
    obtain ⟨G'⟩ := nonempty_skeleton S'
    obtain ⟨H, hH, h⟩ := exists_skeleton_sum G G'
    have : Epi (O.proj G ⊗ₘ O.proj G') := (ModuleCat.epi_iff_surjective _).2
      (TensorProduct.map_surjective ((ModuleCat.epi_iff_surjective _).1 (O.epi_proj G))
        ((ModuleCat.epi_iff_surjective _).1 (O.epi_proj G')))
    rw [← cancel_epi (O.proj G ⊗ₘ O.proj G')]
    change _ ≫ (O.μ S S').hom ≫ j (S.sum S') = _ ≫ (j S ⊗ₘ j S') ≫ (O'.μ S S').hom
    rw [reassoc_of% O.proj_μ G G' H hH h, hj, tensorHom_comp_tensorHom_assoc, hj, hj,
      O'.proj_μ G G' H hH h]
  · obtain ⟨H⟩ := nonempty_skeleton (DecoratedSurface.empty (C := D.CrossingObject))
    have h := empty_eq_surface H
    change O.unit.hom ≫ j DecoratedSurface.empty = _
    rw [O.proj_unit H h, O'.proj_unit H h]
    simp only [Category.assoc, hj]

end FurtherTheorems.GeneralisedOrbifolds.OrbifoldGraphTheory
