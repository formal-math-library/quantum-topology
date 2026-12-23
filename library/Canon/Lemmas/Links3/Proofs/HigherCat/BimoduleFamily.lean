import Canon.Bridge.Proofs.HigherCat.Morita.RelativeNerveSpace
import Canon.Bridge.Proofs.InfinityCat.RelativeNerveComposite.Composite
import Canon.Other.Proofs.HigherCategory.Morita.BimoduleFamily

/-!
# Families of iterated bimodules

Some proofs write an `E_n`-monoidal quasicategory as a diagram of quasicategories on `(Δᵒᵖ)ⁿ`, and
iterated bimodules with a parameter in a simplex as sections of it. These are the maps over the base
to the relative nerve which are official algebras at every vertex of the simplex, and the composite
families are those which are official composite algebras there.

## Main definitions

* `Published3.Links.Bimodules.familyMap`: the map to the relative nerve given by a section.

## Main results

* `Published3.Links.Bimodules.bimoduleFamily_agreement`
* `Published3.Links.Bimodules.isRelativeTensorComposite_agreement`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite InfinityCat
open CartesianMonoidalCategory (fst snd lift)
open HigherCat.Bridge (diagramBase overDown overUp overChainIso downFunctor)
open Canon (NerveSection MultiSimplex BimoduleFamily relativeNerve moritaDomain moritaProjection
  moritaVertex)
open Canon.RelativeNerve (sectionEquiv uliftMap_sectionEquiv)

namespace Published3.Links.Bimodules

variable {n : ℕ}

/-- The first indices. -/
abbrev shape (v : MultiSimplex (n + 1)) : Fin n → SimplexCategory :=
  (MultiSimplex.firstIndices n).obj v

/-- The chains of maps into the first indices with a parameter in the last one. -/
abbrev Domain (v : MultiSimplex (n + 1)) : SSet.{u} :=
  NDelta.over.{u} (shape v) ⊗ SSet.stdSimplex.{u}.obj (v (Fin.last n))

/-- The chains with a parameter in the two universes. -/
def domainIso (v : MultiSimplex (n + 1)) :
    Domain.{u} v ≅ SSet.uliftFunctor.{u, 0}.obj (moritaDomain v ⦋0⦌) :=
  NatIso.ofComponents (fun _ => Equiv.toIso
    { toFun := fun x => ⟨(x.1 ⋙ (overDown (shape v)).op,
        (SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv x.2),
          SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)))⟩
      invFun := fun y => (y.down.1 ⋙ (overUp (shape v)).op,
        SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv y.down.2.1))
      left_inv := fun _ => rfl
      right_inv := fun _ => ULift.ext _ _ (Prod.ext rfl (Prod.ext rfl
        (SSet.stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)))) })
    fun _ => rfl

variable {G : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}} {v : MultiSimplex (n + 1)}

/-- The map to the relative nerve given by a section with a parameter. -/
def familyMap (s : NerveSection (moritaProjection v ⦋0⦌) G) : Domain v ⟶ relativeNerve G :=
  (domainIso v).hom ≫ (sectionEquiv s).1

/-- A map at a vertex of the parameter. -/
abbrev atVertex {C : SSet.{u}} (M : Domain v ⟶ C) (i : Fin ((v (Fin.last n)).len + 1)) :
    NDelta.over.{u} (shape v) ⟶ C :=
  lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ M

/-- The map of a section at a vertex of the parameter is the map of the section there. -/
theorem atVertex_familyMap (s : NerveSection (moritaProjection v ⦋0⦌) G) (i) :
    atVertex (familyMap s) i = sectionAlg (s.atVertex i 0) := by
  refine Eq.trans ?_ (congrArg ((overChainIso (shape v)).hom ≫ ·)
    (uliftMap_sectionEquiv s (moritaVertex v ⦋0⦌ i 0)))
  rfl

/-- The map of a section is a map over the base. -/
theorem familyMap_diagramBase (s : NerveSection (moritaProjection v ⦋0⦌) G) :
    familyMap s ≫ diagramBase G = fst _ _ ≫ NDelta.overProj (shape v) :=
  rfl

/-- The section given by a map over the base. -/
def ofMap (M : Domain v ⟶ relativeNerve G)
    (hM : M ≫ diagramBase G = fst _ _ ≫ NDelta.overProj (shape v)) :
    NerveSection (moritaProjection v ⦋0⦌) G :=
  sectionEquiv.symm ⟨(domainIso v).inv ≫ M, fun m x => by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app hM m) ((domainIso v).inv.app m x)
    exact congrArg (fun y : ComposableArrows (DeltaN.{u} n)ᵒᵖ m.unop.len =>
      y ⋙ (downFunctor n).op) h⟩

/-- The map of the section of a map is that map. -/
theorem familyMap_ofMap (M : Domain v ⟶ relativeNerve G)
    (hM : M ≫ diagramBase G = fst _ _ ≫ NDelta.overProj (shape v)) :
    familyMap (ofMap M hM) = M := by
  rw [familyMap, ofMap, Equiv.apply_symm_apply, Iso.hom_inv_id_assoc]

/-- A section is determined by its map. -/
theorem familyMap_injective :
    Function.Injective (familyMap : NerveSection (moritaProjection v ⦋0⦌) G → _) := fun _ _ h =>
  sectionEquiv.injective (Subtype.ext ((cancel_epi _).1 h))

variable [∀ c, Quasicategory (G.obj c)]

/-- **Families of bimodules.** The families of iterated bimodules with a parameter in a simplex are
the maps over the base to the relative nerve which are official algebras at every vertex of the
simplex. -/
theorem bimoduleFamily_agreement :
    ∃ e : BimoduleFamily G v ≃
        {M : NDelta.over.{u} (shape v) ⊗ SSet.stdSimplex.obj (v (Fin.last n)) ⟶ relativeNerve G //
          M ≫ diagramBase G = fst _ _ ≫ NDelta.overProj (shape v) ∧
            ∀ i, IsDeltaAlg (NDelta.overProj (shape v)) (diagramBase G) (atVertex M i)},
      ∀ t, (e t).1 = familyMap t.toSection := by
  refine ⟨Equiv.ofBijective (fun t => ⟨familyMap t.toSection, familyMap_diagramBase _, fun i => ?_⟩)
    ⟨fun t t' h => ?_, fun M => ?_⟩, fun _ => rfl⟩
  · rw [atVertex_familyMap]
    exact (isDeltaAlg_sectionAlg_iff _).2 (t.isAlgebra i)
  · obtain ⟨s, hs⟩ := t
    obtain ⟨s', hs'⟩ := t'
    obtain rfl : s = s' := familyMap_injective (congrArg Subtype.val h)
    rfl
  · refine ⟨⟨ofMap M.1 M.2.1, fun i => (isDeltaAlg_sectionAlg_iff _).1 ?_⟩,
      Subtype.ext (familyMap_ofMap _ M.2.1)⟩
    rw [← atVertex_familyMap, familyMap_ofMap]
    exact M.2.2 i

/-- **Relative tensor products.** If relative tensor products are good, a family of iterated
bimodules is composite exactly when its map to the relative nerve is an official composite algebra
at every vertex of the simplex. -/
theorem isRelativeTensorComposite_agreement [IsDeltaMonoidal n (diagramBase G)]
    (hgood : ∀ (k : Fin n) (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
      IsUnderlyingMonoidal (diagramBase G) k r → HasGoodRelativeTensorProducts r)
    (t : BimoduleFamily G v) :
    t.IsRelativeTensorComposite ↔
      ∀ i, DeltaAlg.IsComposite (diagramBase G) (shape v) (atVertex (familyMap t.toSection) i) := by
  refine forall_congr' fun i => ?_
  rw [atVertex_familyMap, DeltaAlg.isComposite_sectionAlg_iff _ hgood]
  exact (and_iff_right (t.isAlgebra i)).symm

end Published3.Links.Bimodules
