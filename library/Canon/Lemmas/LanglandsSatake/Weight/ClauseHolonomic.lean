import Canon.LanglandsStatement.Satake.Category
import Canon.LanglandsStatement.Satake.WeightFunctor
import Canon.Lemmas.ClassicalLanglands.SixOperations.PointDualCommutes
import Canon.Lemmas.LanglandsSatake.HolonomicOperations
import Canon.Lemmas.LanglandsStatement.DeRhamDualityHolonomic
import Canon.Lemmas.LanglandsStatement.DeRhamStrata
import Canon.Lemmas.LanglandsStatement.Satake.CellOrder
import Canon.Lemmas.LanglandsStatement.Satake.CellVanishing
import Canon.Lemmas.LanglandsStatement.Semipurity.PartVanishing
import Mathlib.Algebra.DirectSum.Module

/-!
# The weight clauses from the operations on holonomic complexes

With the six operations on holonomic complexes Poincaré duality holds on a smooth proper variety,
so the vanishing of the cohomology of a Satake module on each semi-infinite cell off one degree
gives the bijections to the closures and the splitting of cohomology by weights.

## Main results

* `LanglandsSatake.hasNatDuality_structureModuleOfDim`: Poincaré duality for each dimension.
* `LanglandsSatake.holonomicComplexes_shift_structureModuleOfDim`: the shifts are holonomic.
* `LanglandsSatake.weightClauses`: vanishing, the bijections and the splitting.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands
  ClassicalLanglands.ProperComparison DerivedCategory DirectSum LanglandsStatement

universe w u

namespace LanglandsSatake

section

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ Y : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom] [IsProper X.hom]

omit [IsAlgClosed k] in
/-- The shifts of the part of the structure module of each dimension are holonomic. -/
theorem holonomicComplexes_shift_structureModuleOfDim (n : ℕ) (a : ℤ) :
    holonomicComplexes X (((singleFunctor _ 0).obj (structureModuleOfDim X n))⟦a⟧) :=
  (holonomicComplexes X).le_shift a _
    (holonomicComplexes_single (isHolonomicDModule_structureModuleOfDim (X := X) n))

/-- Poincaré duality of the parts on a scheme equal to that of a smooth proper variety. -/
theorem hasNatDuality_structureModuleOfDim_of_obj_eq (V : SmoothVariety k)
    {Y : Over (Spec (CommRingCat.of k))}
    (hY : V.obj = Y) [Smooth Y.hom] [IsProper Y.hom] (n : ℕ) :
    HasNatDuality (holonomicComplexes Y) k ((singleFunctor _ 0).obj (structureModuleOfDim Y n))
      (((singleFunctor _ 0).obj (structureModuleOfDim Y n))⟦((2 * n : ℕ) : ℤ)⟧) := by
  subst hY
  obtain ⟨I⟩ := nonempty_holonomicInputs (holonomicPreservation (k := k))
  obtain ⟨hcomm⟩ :=
    holonomicPreservation.nonempty_pointDual nonempty_holDual_derivedInverseImage_iso V
  exact hasNatDuality_structureModuleOfDim_of_operations holonomicPreservation V I
    (I.nonempty_bang_iso_push_line fun U W =>
      holonomicPreservation.nonempty_projectionDual U W nonempty_holDual_derivedInverseImage_iso)
    hcomm n

/-- **Poincaré duality** on a smooth proper variety, for each dimension. -/
theorem hasNatDuality_structureModuleOfDim (n : ℕ) :
    HasNatDuality (holonomicComplexes X) k ((singleFunctor _ 0).obj (structureModuleOfDim X n))
      (((singleFunctor _ 0).obj (structureModuleOfDim X n))⟦((2 * n : ℕ) : ℤ)⟧) :=
  hasNatDuality_structureModuleOfDim_of_obj_eq ⟨X, ‹_›, inferInstance, inferInstance⟩ rfl n

end

attribute [local instance] MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (ρ : MatrixRealisation k H) (P : HopfAlgebra.BorelTorus k H X) (N : ℕ)

omit [ConnectedSpace (PrimeSpectrum H)] in
/-- Cells each concentrated in its degree give the bijections to the closures and the splitting of
cohomology, given Poincaré duality. -/
theorem bijective_toClosure_and_exists_split_of_cells
    [∀ Y : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
    [PartialOrder (X →+ ℤ)]
    (hdisj : Pairwise (Function.onFun Disjoint (ρ.semiInfiniteCell P N)))
    (hclosure : ∀ l, ρ.semiInfiniteClosure P N l = ⋃ m ≤ l, ρ.semiInfiniteCell P N m)
    (hfin : {l | (ρ.semiInfiniteCell P N l).Nonempty}.Finite)
    (hdeg : ∀ l m : X →+ ℤ, m < l → m P.twoRho ≠ l P.twoRho ∧ m P.twoRho + 1 ≠ l P.twoRho)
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
  have hd := fun n => hasNatDuality_structureModuleOfDim.{w} (ρ.latticeAmbient N k) n
  have hO := fun n a =>
    holonomicComplexes_shift_structureModuleOfDim.{w} (ρ.latticeAmbient N k) n a
  have hM := fun a : ℤ =>
    (holonomicComplexes (ρ.latticeAmbient N k)).le_shift a _ (holonomicComplexes_single hA.1)
  have hsupp : ∀ x, x ∉ ⋃ l, ρ.semiInfiniteCell P N l → Limits.IsZero
      ((SheafOfModules.stalkAb (differentialOperatorSheaf (ρ.latticeAmbient N k)) x).obj A) := by
    intro x hx
    obtain ⟨S, hS⟩ := hA.2.1
    refine Semipurity.isZero_stalkAb_of_isZeroOn
      (hS ⟨_, ((Set.toFinite (S : Set (X →+ ℤ))).isClosed_biUnion fun l _ =>
        isClosed_closure).isOpen_compl⟩ disjoint_compl_left) fun h => ?_
    exact hx (Set.iUnion₂_subset (fun l _ => hcover l) h)
  have h₁ := fun l =>
    CellDecomposition.bijective_toClosure (δ := fun m : X →+ ℤ => m P.twoRho) _ hO hd hM D hcell
      hdeg l (ρ.isClosed_semiInfiniteClosure_diff_cell P N l)
  have h₂ :=
    CellDecomposition.exists_linearEquiv_directSum (δ := fun m : X →+ ℤ => m P.twoRho) _ hO hd hM D
      hcell hdeg (ρ.isClosed_semiInfiniteClosure_diff_cell P N) hsupp
  exact ⟨h₁, h₂⟩

include hG in
/-- **The weight functors of a Satake module**: their vanishing off one degree, the bijections to
the closures and the splitting of cohomology. -/
theorem weightClauses
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (hA : ρ.IsSatakeModule P N A) :
    (∀ (l : X →+ ℤ) (j : ℤ), j ≠ l P.twoRho →
      Subsingleton ((compactDeRham (ρ.latticeAmbient N k)
        (ρ.isLocallyClosed_semiInfiniteCell P N l) j).obj A)) ∧
    (∀ l : X →+ ℤ, Function.Bijective ((ρ.weightFunctorToClosure P N l).app A).hom) ∧
      ∃ f : ∀ e : ℤ, ((pointPushforward (ρ.latticeAmbient N k) e).obj A) ≃ₗ[k]
          ⨁ l : {l : X →+ ℤ // l P.twoRho = e}, (ρ.weightFunctor P N l.1).obj A,
        ∀ (l : X →+ ℤ) (a : (pointPushforward (ρ.latticeAmbient N k) (l P.twoRho)).obj A),
          ((ρ.weightFunctorToClosure P N l).app A).hom (f (l P.twoRho) a ⟨l, rfl⟩) =
            ((deRhamRestriction (ρ.latticeAmbient N k) (ρ.isClosed_semiInfiniteClosure P N l)
              (l P.twoRho)).app A).hom a := by
  let _ := fun Y : Over (Spec (CommRingCat.of k)) =>
    HasDerivedCategory.standard (SheafOfModules.{u} (differentialOperatorSheaf Y))
  let _ : PartialOrder (X →+ ℤ) := P.dominanceOrder hG
  have hcell := fun l j (hj : j ≠ l P.twoRho) =>
    MatrixRealisation.subsingleton_compactDeRham_semiInfiniteCell hG P ρ hA l hj
  exact ⟨hcell, bijective_toClosure_and_exists_split_of_cells ρ P N
    (ρ.disjoint_semiInfiniteCell hG P) (ρ.semiInfiniteClosure_eq_iUnion_cells hG P)
    (ρ.finite_setOf_semiInfiniteCell_nonempty hG P)
    (fun l m h => P.twoRho_ne_of_dominanceLE hG h.le h.ne)
    (ρ.schubertVariety_subset_iUnion_cells hG P) hA hcell⟩

end LanglandsSatake

end
