/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.BottomClasses
import Canon.Lemmas.LanglandsSatake.Fibre.ConvolutionWindows
import Canon.Lemmas.LanglandsSatake.Fibre.EvalComposition

/-!
# The classes of cohomology on the bottom windows of convolution

The comparisons that the classes on the bottom windows need: the lift of level zero is the
inverse image along the lattice of a graph, and the inverse image of the functions of a base on
the graphs is that of the functions of the ambient variety, by evaluation.  With them cohomology
gives classes out of the functions of a base on the bottom windows of a convolution pairing,
natural for the chosen families of maps.

## Main definitions

* `LanglandsSatake.bottomTheta`, `LanglandsSatake.bottomKappa`: the two comparisons.

## Main results

* `LanglandsSatake.comp_map_bottomKappa`: the second one is the comparison of a composite.
* `LanglandsSatake.exists_bottomClasses_windowHom`: naturality on the windows.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
  ClassicalLanglands LanglandsStatement LanglandsStatement.MatrixRealisation

namespace LanglandsSatake

attribute [local instance] SheafOfModules.hasExt smooth_latticeAmbient isProper_latticeAmbient
  smooth_graphAmbient

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H)

/-- **The inverse image along the lattice of a graph is the lift of level zero**, on the modules
supported in the loops of the level. -/
def bottomTheta (b : ℕ) :
    (supportedModules ρ b).ι ⋙ modulePullback (graphLattice ρ 0 b) ≅
      (supportedModules ρ b).ι ⋙ graphLift ρ 0 b :=
  (nonempty_graphLift_zero_iso ρ b (supportedModules ρ b) fun _ h => h).some.symm

section Kappa

variable (b : ℕ) {T : Over (Spec (CommRingCat.of k))} [Smooth T.hom]
  (p : graphAmbient ρ 0 b ⟶ T)

omit [IsAlgClosed k] in
/-- **The functions of a base on a bottom window** are the inverse image of those of the ambient
variety. -/
def bottomKappa :
    (modulePullback p).obj (structureModule T) ≅
      (modulePullback (graphLattice ρ 0 b)).obj (structureModule (ρ.latticeAmbient b k)) :=
  transferPullbackEvalIso p ≪≫ (transferPullbackEvalIso (graphLattice ρ 0 b)).symm

omit [IsAlgClosed k] in
/-- When the map to the base factors through the ambient variety, the comparison is that of the
composite followed by evaluation. -/
theorem comp_map_bottomKappa {p' : ρ.latticeAmbient b k ⟶ T}
    (hp : graphLattice ρ 0 b ≫ p' = p)
    {γ : transferPullback p (structureModule T) ⟶
      transferPullback (graphLattice ρ 0 b) (transferPullback p' (structureModule T))}
    (hγ : IsPullbackComposition hp (structureModule T) γ) :
    γ ≫ (modulePullback (graphLattice ρ 0 b)).map (transferPullbackEvalIso p').hom =
      (bottomKappa ρ b p).hom := by
  rw [← cancel_mono (transferPullbackEvalIso (graphLattice ρ 0 b)).hom, bottomKappa,
    Iso.trans_hom, Iso.symm_hom, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact comp_map_transferPullbackEvalIso hp hγ

end Kappa

variable {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : HopfAlgebra.BorelTorus k H X}
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  (γ : ∀ n, Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n))
  (hγ : ∀ n, IsFundamentalClass (γ n)) {T : Over (Spec (CommRingCat.of k))} [Smooth T.hom]
  (p : ∀ b, graphAmbient ρ 0 b ⟶ T)

/-- **The classes on the bottom windows are natural** for the chosen families of maps. -/
theorem exists_bottomClasses_windowHom {A B : ρ.SatakeCategory P} (f : A ⟶ B) :
    ∃ n, ∀ b, n ≤ b → ∀ x : (ρ.cohomology P γ).obj A,
      gradedPost (bottomClasses ρ (bottomTheta ρ) (bottomKappa ρ b (p b)).hom γ hγ A x)
          (windowHom ρ P f 0 b) =
        bottomClasses ρ (bottomTheta ρ) (bottomKappa ρ b (p b)).hom γ hγ B
          (((ρ.cohomology P γ).map f).hom x) := by
  obtain ⟨n, hn⟩ := exists_bottomClasses_natural ρ (bottomTheta ρ) γ hγ f (representative ρ P f)
    (mk_representative ρ P f)
  exact ⟨n, fun b hb x => hn b hb _ x⟩

end LanglandsSatake

end
