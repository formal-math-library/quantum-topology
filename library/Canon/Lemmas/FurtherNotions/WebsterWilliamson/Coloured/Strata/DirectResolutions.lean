import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Adic.SystemImage
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.AcyclicResolutions
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Levelwise.AcyclicObjects
import Canon.Lemmas.StatementNotions.EtaleCohomology.Cartan.Sections
import Canon.Lemmas.StatementNotions.WebsterWilliamson.InverseImage.Charts
import Canon.Lemmas.StatementNotions.WebsterWilliamson.LetterMaps
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.DirectImage
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.KernelSheaf
import Canon.StatementNotions.WebsterWilliamson.Charts.Site

/-!
# Direct images of resolutions

Let a smooth map of quotient stacks have fibre products with the charts of the target. The higher
direct images of a sheaf are the cohomology of the sections of a resolution over the fibre products,
if the sheaves of the resolution have no higher cohomology there.

## Main results

* `FurtherNotions.WebsterWilliamson.nonempty_homology_directImage_iso`
-/

universe w

open CategoryTheory Abelian DerivedCategory Opposite WebsterWilliamson QuotientStack
open StatementNotions.EtaleCohomology

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {φ : Map S T} {hφ : φ.IsSmooth} {R : Type} [CommRing R]
  {v : Chart T F ⥤ Chart S F} (adj : chartMap hφ ⊣ v)
  [HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} R))]

/-- The sheaves without higher cohomology on the fibre products with charts are adapted to the
direct image. -/
theorem isAcyclicClass_of_adjunction
    {G : Sheaf (etaleTopology S F) (ModuleCat.{0} R) ⥤ Sheaf (etaleTopology T F) (ModuleCat.{0} R)}
    [G.Additive] (a : inverseImage hφ R ⊣ G) :
    G.IsAcyclicClass (extAcyclic (.ofObj fun q : Chart T F ↦ (inverseImage hφ R).obj
      (Sheaf.freeYoneda (etaleTopology T F) q (ModuleCat.of R R)))) :=
  isAcyclicClass_extAcyclic fun X Y f hf ↦ by
    refine _root_.StatementNotions.WebsterWilliamson.epi_of_locally fun q y ↦
      ⟨⊤, GrothendieckTopology.top_mem _ _, fun q' g _ ↦ ?_⟩
    let y' := (G.obj Y).obj.map g.op y
    obtain ⟨b, hb⟩ := hf _ ⟨q'⟩ ((a.homEquiv _ _).symm (sectionEquiv.symm y'))
    refine ⟨sectionEquiv (a.homEquiv _ _ b), (sectionEquiv_comp _ _).symm.trans ?_⟩
    rw [← a.homEquiv_naturality_right, hb, Equiv.apply_symm_apply, AddEquiv.apply_symm_apply]

/-- The higher direct images of a sheaf are the cohomology of the sections of an acyclic resolution
over the fibre products with the charts. -/
theorem nonempty_homology_directImage_iso {L : Sheaf (etaleTopology S F) (ModuleCat.{0} R)}
    (K : RightResolution L) (hK : ∀ (q : Chart T F) (m n : ℕ) (x : Ext ((inverseImage hφ R).obj
      (Sheaf.freeYoneda (etaleTopology T F) q (ModuleCat.of R R))) (K.X m) (n + 1)), x = 0)
    (n : ℕ) :
    Nonempty ((Plus.homologyFunctor _ n).obj
        ((inverseImage hφ R).rightAdjoint.rightDerivedFunctorPlus.obj
          ((Plus.singleFunctor _ 0).obj L)) ≅
        (((adjointSections R adj).mapHomologicalComplex _).obj K.complex).homology n) := by
  have := (adjointSectionsAdjunction R adj).rightAdjoint_preservesLimits
  obtain ⟨e⟩ := K.nonempty_homology_iso
    (isAcyclicClass_of_adjunction (adjointSectionsAdjunction R adj)) (fun m ↦ by
    rintro _ ⟨q⟩ n x
    exact hK q m n x) n
  let i := (Adjunction.ofIsLeftAdjoint (inverseImage hφ R)).rightAdjointUniq
    (adjointSectionsAdjunction R adj)
  exact ⟨(Plus.homologyFunctor _ _).mapIso ((derivedMapIso i).app _) ≪≫ e⟩

end FurtherNotions.WebsterWilliamson
