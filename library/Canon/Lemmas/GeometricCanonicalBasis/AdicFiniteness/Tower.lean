import Canon.Lemmas.GeometricCanonicalBasis.AdicFiniteness.Modules

/-!
# Lattices are complete objects

A lattice in a sheaf of `ℚ̄_ℓ`-modules is a complete object of the category of sheaves of modules
over the functions with values in the ring of integers. So its cohomology is complete.

## Main results

* `AdicLattice.isIso_towerMap`: lattices are complete objects.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry

noncomputable section

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {X : Scheme.{u}}

section Sections

variable (R : Sheaf (Scheme.ProEt.topology X) RingCat.{u + 1}) (T : X.ProEt)

/-- The sections of sheaves of modules over an object, as abelian groups. -/
def moduleSections : SheafOfModules.{u + 1} R ⥤ AddCommGrpCat.{u + 1} :=
  SheafOfModules.forget R ⋙ PresheafOfModules.toPresheaf R.obj ⋙ (evaluation _ _).obj (op T)

instance : (moduleSections R T).Additive := by
  unfold moduleSections
  infer_instance

instance (J : Type) [SmallCategory J] : PreservesLimitsOfShape J (moduleSections R T) := by
  unfold moduleSections
  infer_instance

instance : HasExactLimitsOfShape (Discrete ℕ) (SheafOfModules.{u + 1} R) :=
  .of_domain_equivalence _ (Discrete.equivalence (Equiv.ulift.{u} : _ ≃ ℕ))

variable {R} in
/-- A morphism of sheaves of modules is an isomorphism if it is bijective on all sections. -/
theorem isIso_of_bijective_moduleSections {M N : SheafOfModules.{u + 1} R} (f : M ⟶ N)
    (h : ∀ T, Function.Bijective ((moduleSections R T).map f)) : IsIso f := by
  have (T : X.ProEtᵒᵖ) : IsIso (((SheafOfModules.forget R ⋙ PresheafOfModules.toPresheaf R.obj).map
      f).app T) := (ConcreteCategory.isIso_iff_bijective _).2 (h T.unop)
  have := NatIso.isIso_of_isIso_app ((SheafOfModules.forget R ⋙
    PresheafOfModules.toPresheaf R.obj).map f)
  exact isIso_of_reflects_iso f (SheafOfModules.forget R ⋙ PresheafOfModules.toPresheaf R.obj)

end Sections

variable {ℓ : ℕ} [Fact ℓ.Prime] {O : Subring (PadicAlgCl ℓ)} {ϖ : O} {L : AdicSheaf ℓ X}
  (L₀ : AdicLattice O (ϖ : PadicAlgCl ℓ) L)

/-- Lattices are complete. -/
theorem AdicLattice.isIso_towerMap : IsIso ((towerMap (constantCenter X ϖ)).app L₀.sheaf) := by
  refine isIso_of_bijective_moduleSections _ fun T ↦
    (bijective_map_towerMap (moduleSections _ T)).2 fun y ↦ ?_
  obtain ⟨t, ht, h⟩ := L₀.existsUnique (s := fun n ↦ (y n).1) fun n ↦ (y n).2
  exact ⟨fun n ↦ ⟨t n, (ht n).1⟩, fun n ↦ Subtype.ext (ht n).2, fun t' ht' ↦ funext fun n ↦
    Subtype.ext (congrFun (h (fun n ↦ (t' n).1) fun n ↦
      ⟨(t' n).2, congrArg Subtype.val (ht' n)⟩) n)⟩

end ComparisonTheorems.GeometricCanonicalBasis
