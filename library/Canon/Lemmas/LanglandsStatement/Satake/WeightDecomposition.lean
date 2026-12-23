import Canon.LanglandsStatement.Satake.Category
import Canon.LanglandsStatement.Satake.WeightFunctor
import Canon.Lemmas.LanglandsStatement.DeRhamDualityInputs
import Canon.Lemmas.LanglandsStatement.DeRhamStrata
import Canon.Lemmas.LanglandsStatement.Semipurity.PartVanishing
import Mathlib.Algebra.DirectSum.Module

/-!
# The decomposition of cohomology by weights

For an object of the Satake category at a level whose compactly supported cohomology on each
semi-infinite cell lives in the degree `⟨2ρ, l⟩`, the weight functors map bijectively to the
cohomology of the closures and split the cohomology, given that the semi-infinite cells decompose
the lattice ambient with comparable degrees at least two apart, and given the facts behind
Poincaré duality.

## Main results

* `LanglandsStatement.MatrixRealisation.bijective_weightFunctorToClosure_and_exists_split`
-/

noncomputable section

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands DerivedCategory Opposite
  ClassicalLanglands.ProperComparison DirectSum

universe u w

namespace LanglandsStatement.MatrixRealisation

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (Q : HolonomicPreservation.{w} k)
  (closedAdj : ∀ {X Y : SmoothVariety k} (g : X ⟶ Y), IsClosedImmersion (toSchemeHom g) →
    ∃ adj : Q.holPush g ⊣ Q.holPull g, IsIso adj.unit)
  (closedDual : ∀ {X Y : SmoothVariety k} (g : X ⟶ Y), IsClosedImmersion (toSchemeHom g) →
    Nonempty (Q.holDual X ⋙ Q.holPush g ≅ (Q.holPush g).op ⋙ Q.holDual Y))
  (graphComp : ∀ {X Y Z : SmoothVariety k} (g : X ⟶ pullbackVariety (toPoint Y) (toPoint Z)),
    IsClosedImmersion (toSchemeHom g) →
    Nonempty (Q.holPush g ⋙ Q.holPush (pullbackSnd (toPoint Y) (toPoint Z)) ≅
      Q.holPush (g ≫ pullbackSnd (toPoint Y) (toPoint Z))))
  (smoothDual : ∀ {U V : SmoothVariety k} (f : U ⟶ V) (d : ℕ),
    SmoothOfRelativeDimension d (toSchemeHom f) →
    Nonempty ((holonomicComplexes V.obj).ι.op ⋙ duality V.obj ⋙ derivedInverseImage f.hom ≅
      (holonomicComplexes V.obj).ι.op ⋙ (derivedInverseImage f.hom).op ⋙ duality U.obj))
  {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (ρ : MatrixRealisation k H) (P : HopfAlgebra.BorelTorus k H X) (N : ℕ)

attribute [local instance] smooth_latticeAmbient isProper_latticeAmbient

include closedAdj closedDual graphComp smoothDual in
/-- **Degeneration and splitting.** If each semi-infinite cell is concentrated in its degree, the
weight functor of a cocharacter maps bijectively to the cohomology of the closure, and the
cohomology in each degree is the sum of the weight functors of that degree. -/
theorem bijective_weightFunctorToClosure_and_exists_split [PartialOrder (X →+ ℤ)]
    (hdisj : Pairwise (Function.onFun Disjoint (ρ.semiInfiniteCell P N)))
    (hclosure : ∀ l, ρ.semiInfiniteClosure P N l = ⋃ m ≤ l, ρ.semiInfiniteCell P N m)
    (hfin : {l | (ρ.semiInfiniteCell P N l).Nonempty}.Finite)
    (hdeg : ∀ l m : X →+ ℤ, m < l →
      m P.twoRho ≠ l P.twoRho ∧ m P.twoRho + 1 ≠ l P.twoRho)
    (hcover : ∀ m, ρ.schubertVariety P N m ⊆ ⋃ l, ρ.semiInfiniteCell P N l)
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (hA : ρ.IsSatakeModule P N A)
    (hcell : ∀ (l : X →+ ℤ) (j : ℤ), j ≠ l P.twoRho →
      Subsingleton ((compactDeRham (ρ.latticeAmbient N k)
        (ρ.isLocallyClosed_semiInfiniteCell P N l) j).obj A)) :
    (∀ l : X →+ ℤ, Function.Bijective ((ρ.weightFunctorToClosure P N l).app A).hom) ∧
      ∃ f : ∀ e : ℤ, ((pointPushforward (ρ.latticeAmbient N k) e).obj A) ≃ₗ[k]
          ⨁ l : {l : X →+ ℤ // l P.twoRho = e}, (ρ.weightFunctor P N l.1).obj A,
        ∀ (l : X →+ ℤ) (a : (pointPushforward (ρ.latticeAmbient N k) (l P.twoRho)).obj A),
          ((ρ.weightFunctorToClosure P N l).app A).hom (f (l P.twoRho) a ⟨l, rfl⟩) =
            ((deRhamRestriction (ρ.latticeAmbient N k) (ρ.isClosed_semiInfiniteClosure P N l)
              (l P.twoRho)).app A).hom a := by
  let D : CellDecomposition (ρ.latticeAmbient N k).left.toTopCat (X →+ ℤ) :=
    { cell := ρ.semiInfiniteCell P N
      closure := ρ.semiInfiniteClosure P N
      isLocallyClosed := ρ.isLocallyClosed_semiInfiniteCell P N
      isClosed := ρ.isClosed_semiInfiniteClosure P N
      disjoint := hdisj
      closure_eq := hclosure
      finite := hfin }
  have hd := fun n => hasNatDuality_structureModuleOfDim_of_isProper Q closedAdj closedDual
    graphComp smoothDual (ρ.latticeAmbient N k) n
  have hO := fun n (a : ℤ) => (holonomicComplexes (ρ.latticeAmbient N k)).le_shift a _
    (holonomicComplexes_single (isHolonomicDModule_structureModuleOfDim n))
  have hM := fun a : ℤ =>
    (holonomicComplexes (ρ.latticeAmbient N k)).le_shift a _ (holonomicComplexes_single hA.1)
  have hsupp : ∀ x, x ∉ ⋃ l, ρ.semiInfiniteCell P N l → Limits.IsZero
      ((SheafOfModules.stalkAb (differentialOperatorSheaf (ρ.latticeAmbient N k)) x).obj A) := by
    obtain ⟨S, hS⟩ := hA.2.1
    intro x hx
    have hC : IsClosed (⋃ l ∈ S, ρ.schubertVariety P N l) :=
      (Set.toFinite (S : Set (X →+ ℤ))).isClosed_biUnion fun l _ =>
        isClosed_closure
    exact Semipurity.isZero_stalkAb_of_isZeroOn
      (hS ⟨_, hC.isOpen_compl⟩ disjoint_compl_left)
      fun h => hx (Set.iUnion₂_subset (fun l _ => hcover l) h)
  have h₁ := fun l => CellDecomposition.bijective_toClosure (δ := fun m : X →+ ℤ => m P.twoRho)
    _ hO hd hM D hcell hdeg l (ρ.isClosed_semiInfiniteClosure_diff_cell P N l)
  have h₂ := CellDecomposition.exists_linearEquiv_directSum (δ := fun m : X →+ ℤ => m P.twoRho)
    _ hO hd hM D hcell hdeg (ρ.isClosed_semiInfiniteClosure_diff_cell P N) hsupp
  exact ⟨h₁, h₂⟩

end LanglandsStatement.MatrixRealisation
