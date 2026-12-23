import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.CategoryTheory.Sites.EpiMono
import Mathlib.CategoryTheory.Sites.LocalSite

/-!
# Sheaves of modules on a local site

A site is local if every covering sieve of its final object contains the identity. On such a site
the global sections of sheaves of modules are an exact functor and the sheaf of rings is a
projective sheaf of modules.
-/

universe v

open CategoryTheory Limits Opposite

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {C : Type*} [Category* C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{v}}

section

variable [HasSheafify J AddCommGrpCat.{v}] [J.WEqualsLocallyBijective AddCommGrpCat.{v}]

/-- The underlying abelian sheaf of an epimorphism of sheaves of modules is an epimorphism. -/
theorem epi_toSheaf_map {M N : SheafOfModules.{v} R} (g : M ⟶ N) [Epi g] :
    Epi ((SheafOfModules.toSheaf R).map g) := by
  let a := PresheafOfModules.sheafification (𝟙 R.obj)
  let adj := PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)
  have : PreservesFiniteColimits (a ⋙ SheafOfModules.toSheaf R) :=
    preservesFiniteColimits_of_natIso (PresheafOfModules.sheafificationCompToSheaf _).symm
  let e := Arrow.isoOfNatIso (asIso adj.counit) (Arrow.mk g)
  let f := (SheafOfModules.forget R ⋙ PresheafOfModules.restrictScalars (𝟙 R.obj)).map g
  have hf : Epi (a.map f) := ((MorphismProperty.epimorphisms _).arrow_iso_iff e).2 ‹_›
  refine ((MorphismProperty.epimorphisms _).arrow_iso_iff
    ((SheafOfModules.toSheaf R).mapArrow.mapIso e)).1 ?_
  have h := ((ShortComplex.mk f _ (cokernel.condition f)).exact_of_g_is_cokernel
    (cokernelIsCokernel f)).map_of_epi_of_preservesCokernel (a ⋙ SheafOfModules.toSheaf R)
    inferInstance inferInstance
  refine h.epi_f ?_
  have : a.map (cokernel.π f) = 0 := by
    rw [← cancel_epi (a.map f), ← a.map_comp, cokernel.condition, a.map_zero, comp_zero]
  exact (congrArg (SheafOfModules.toSheaf R).map this).trans (Functor.map_zero _ _ _)

variable [J.IsLocalSite]

/-- An epimorphism of sheaves of modules on a local site is surjective on global sections. -/
theorem surjective_app_terminal {M N : SheafOfModules.{v} R} (g : M ⟶ N) [Epi g] :
    Function.Surjective (g.val.app (op (⊤_ C))) := by
  intro s
  have := epi_toSheaf_map g
  have h : Sheaf.IsLocallySurjective ((SheafOfModules.toSheaf R).map g) :=
    (Sheaf.isLocallySurjective_iff_epi' _ _).2 this
  have h' := GrothendieckTopology.IsLocalSite.eq_top_of_mem _ (Presheaf.imageSieve_mem J
    ((SheafOfModules.toSheaf R).map g).hom (U := op (⊤_ C)) s)
  obtain ⟨t, ht⟩ := Sieve.id_mem_iff_eq_top.2 h'
  exact ⟨t, ht.trans (congrArg (fun f : N.val.presheaf.obj _ ⟶ _ ↦ f s) (N.val.presheaf.map_id _))⟩

end

section

variable {T : C} (hT : IsTerminal T) (M : SheafOfModules.{v} R)

/-- Global sections of a sheaf of modules are maps from the sheaf of rings. -/
noncomputable def unitHomEquivTerminal : (SheafOfModules.unit R ⟶ M) ≃+ M.val.obj (op T) where
  toFun f := f.val.app (op T) (1 : R.obj.obj (op T))
  invFun m := M.unitHomEquiv.symm (PresheafOfModules.sectionsMk
    (fun X ↦ M.val.map (hT.from X.unop).op m) fun X Y i ↦
      (M.val.map_comp_apply _ _ m).symm.trans (congrArg (fun j : op T ⟶ Y ↦ M.val.map j m)
        (Quiver.Hom.unop_inj (hT.hom_ext _ _))))
  left_inv f := by
    refine (Equiv.symm_apply_eq _).2 (PresheafOfModules.sections_ext _ _ fun X ↦ ?_)
    exact PresheafOfModules.sections_property (M.unitHomEquiv f) (hT.from X.unop).op
  right_inv m := by
    refine (congrArg (fun s : M.sections ↦ s.1 (op T)) (M.unitHomEquiv.apply_symm_apply _)).trans ?_
    refine (congrArg (fun j ↦ M.val.map j.op m) (hT.hom_ext _ (𝟙 T))).trans ?_
    exact congrArg (fun f : M.val.presheaf.obj _ ⟶ _ ↦ f m) (M.val.presheaf.map_id _)
  map_add' f g := rfl

end

/-- The sheaf of rings on a local site is a projective sheaf of modules. -/
instance [HasSheafify J AddCommGrpCat.{v}] [J.WEqualsLocallyBijective AddCommGrpCat.{v}]
    [J.IsLocalSite] : Projective (SheafOfModules.unit R) where
  factors {N M} f g _ := by
    obtain ⟨m, hm⟩ := surjective_app_terminal g (unitHomEquivTerminal terminalIsTerminal M f)
    refine ⟨(unitHomEquivTerminal terminalIsTerminal N).symm m,
      (unitHomEquivTerminal terminalIsTerminal M).injective (Eq.trans ?_ hm)⟩
    exact congrArg (g.val.app _) ((unitHomEquivTerminal terminalIsTerminal N).apply_symm_apply m)

end ComparisonTheorems.GeometricCanonicalBasis
