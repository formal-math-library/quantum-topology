/-
The colour vectors of slab foams into and out of a web.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.SlabFoamMatrix
import Canon.Lemmas.LinkPoly.FoamEvaluation.IntegralLattice
import Canon.Lemmas.LinkPoly.FoamEvaluation.SlabFoamLattice

/-!
# Pairing slab foams over a web

A slab foam into a web has a colour vector and one out of it a colour covector, as foams between
webs have, with the same fillings.  If every colouring of the web can be filled, the value of the
stack of the two is the product of vector and covector.  When moreover the covectors separate the
lattice and every integral functional comes from it, the vector of a slab foam into the web is
that of a class of the state space.

* `GlFoam.SlabFoam.colourVector`, `GlFoam.SlabFoam.colourCovector`: the vectors.
* `GlFoam.SlabFoam.evaluation_stack`: the value of a stack.
* `GlFoam.IsDualWeb`: the lattice of the web is the dual of that of its covectors.
-/

namespace GlFoam

open Triangulation

set_option maxSynthPendingDepth 3

variable {N : ℕ} {Γ : PlaneWeb}

namespace SlabFoam

open Classical in
/-- The factor of a colouring of a slab foam into a web: its weight with a fixed filling above,
over that of the filling, and `0` where there is no filling. -/
noncomputable def lowerWeight (X : SlabFoam PlaneWeb.empty Γ)
    (x : Colouring N X.toFoam) : FractionRing (MvPolynomial (Fin N) ℤ) :=
  if hγ : FoamBetween.IsFillable (X.topPigments x) then
    let f := FoamBetween.filling _ hγ
    (X.glueColouring f.2.1.toSlab x (f.1.upperColouring _ f.2.2.1)
        (f.2.2.2.symm.trans (f.1.topPigments_lowerColouring _ _))).colourWeight /
      f.2.2.1.colourWeight
  else 0

open Classical in
/-- The factor of a colouring of a slab foam out of a web: its weight with a fixed filling below,
and `0` where there is no filling. -/
noncomputable def upperWeight (Y : SlabFoam Γ PlaneWeb.empty)
    (y : Colouring N Y.toFoam) : FractionRing (MvPolynomial (Fin N) ℤ) :=
  if hγ : FoamBetween.IsFillable (Y.bottomPigments y) then
    let f := FoamBetween.filling _ hγ
    (f.1.toSlab.glueColouring Y (f.1.lowerColouring _ f.2.2.1) y f.2.2.2).colourWeight
  else 0

/-- **Factorisation.**  A fillable colouring of a stack of slab foams over a web weighs the
product of the factors of its parts. -/
theorem colourWeight_stack (X : SlabFoam PlaneWeb.empty Γ)
    (Y : SlabFoam Γ PlaneWeb.empty) (c : Colouring N (X.stack Y).toFoam)
    (hfill : FoamBetween.IsFillable (X.topPigments (X.lowerColouring Y c))) :
    c.colourWeight =
      lowerWeight X (X.lowerColouring Y c) * upperWeight Y (X.upperColouring Y c) := by
  have hfill' : FoamBetween.IsFillable (Y.bottomPigments (X.upperColouring Y c)) :=
    X.topPigments_lowerColouring Y c ▸ hfill
  have key : ∀ (γ : Fin Γ.numEdges → Finset (Fin N)) (hγ : FoamBetween.IsFillable γ)
      (γ' : Fin Γ.numEdges → Finset (Fin N)) (hγ' : FoamBetween.IsFillable γ') (_ : γ = γ')
      (e₁ : X.topPigments (X.lowerColouring Y c) =
        (FoamBetween.filling γ hγ).2.1.toSlab.bottomPigments
          ((FoamBetween.filling γ hγ).1.upperColouring _ (FoamBetween.filling γ hγ).2.2.1))
      (e₂ : (FoamBetween.filling γ' hγ').1.toSlab.topPigments
          ((FoamBetween.filling γ' hγ').1.lowerColouring _ (FoamBetween.filling γ' hγ').2.2.1) =
        Y.bottomPigments (X.upperColouring Y c)),
      c.colourWeight = (X.glueColouring _ _ _ e₁).colourWeight /
        (FoamBetween.filling γ hγ).2.2.1.colourWeight *
          ((FoamBetween.filling γ' hγ').1.toSlab.glueColouring Y _ _ e₂).colourWeight := by
    intro γ hγ γ' hγ' hγγ' e₁ e₂
    subst hγγ'
    rw [div_mul_eq_mul_div,
      eq_div_iff ((FoamBetween.filling γ hγ).2.2.1.colourWeight_ne_zero)]
    exact colourWeight_exchange (F := X) (F' := (FoamBetween.filling γ hγ).1.toSlab) (G := Y)
      (G' := (FoamBetween.filling γ hγ).2.1.toSlab) (isClosed_of_empty _) (isClosed_of_empty _)
      (isClosed_of_empty _) (isClosed_of_empty _) (restrict_glueColouring _ _ _ _ e₁).1
      (restrict_glueColouring _ _ _ _ e₁).2 (restrict_glueColouring _ _ _ _ e₂).1
      (restrict_glueColouring _ _ _ _ e₂).2
  rw [lowerWeight, upperWeight, dif_pos hfill, dif_pos hfill']
  exact key _ hfill _ hfill' (X.topPigments_lowerColouring Y c) _ _

open Classical in
/-- The colour vector of a slab foam into a web. -/
noncomputable def colourVector (N : ℕ) (X : SlabFoam PlaneWeb.empty Γ) :
    ColourFunction N Γ := fun γ =>
  ∑ x ∈ Finset.univ.filter (fun x : Colouring N X.toFoam => X.topPigments x = γ),
    algebraMap (MvPolynomial (Fin N) ℤ) _ (X.numerator x) * lowerWeight X x

open Classical in
/-- The colour covector of a slab foam out of a web. -/
noncomputable def colourCovector (N : ℕ) (Y : SlabFoam Γ PlaneWeb.empty) :
    ColourFunction N Γ := fun γ =>
  ∑ y ∈ Finset.univ.filter (fun y : Colouring N Y.toFoam => Y.bottomPigments y = γ),
    algebraMap (MvPolynomial (Fin N) ℤ) _ (Y.numerator y) * upperWeight Y y

/-- A foam into a web has its own colour vector as a slab foam. -/
theorem colourVector_toSlab (F : FoamBetween PlaneWeb.empty Γ) :
    colourVector N F.toSlab = FoamBetween.colourVector N F :=
  rfl

/-- A foam out of a web has its own colour covector as a slab foam. -/
theorem colourCovector_toSlab (G : FoamBetween Γ PlaneWeb.empty) :
    colourCovector N G.toSlab = FoamBetween.colourCovector N G :=
  rfl

/-- The colour vector of a slab foam lives on the colourings of the web. -/
theorem colourVector_eq_zero (X : SlabFoam PlaneWeb.empty Γ)
    {γ : Fin Γ.numEdges → Finset (Fin N)} (hγ : ¬ Γ.IsColouring γ) :
    colourVector N X γ = 0 := by
  refine Finset.sum_eq_zero fun x hx => absurd ?_ hγ
  rw [← (Finset.mem_filter.1 hx).2]
  exact X.isColouring_topPigments x

open Classical in
/-- **Gluing.**  If every colouring of the web can be filled, the evaluation of a stack of slab
foams over it is vector times covector. -/
theorem evaluation_stack (X : SlabFoam PlaneWeb.empty Γ)
    (Y : SlabFoam Γ PlaneWeb.empty)
    (hΓ : ∀ γ : Fin Γ.numEdges → Finset (Fin N), Γ.IsColouring γ → FoamBetween.IsFillable γ) :
    (X.stack Y).evaluation N = colourVector N X ⬝ᵥ colourCovector N Y := by
  set ι := algebraMap (MvPolynomial (Fin N) ℤ) (FractionRing (MvPolynomial (Fin N) ℤ))
  have hsum : (X.stack Y).evaluation N = ∑ c : Colouring N (X.stack Y).toFoam,
      ι (X.numerator (X.lowerColouring Y c)) * lowerWeight X (X.lowerColouring Y c) *
        (ι (Y.numerator (X.upperColouring Y c)) * upperWeight Y (X.upperColouring Y c)) := by
    unfold DecoratedFoam.evaluation
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [DecoratedFoam.colourValue_eq, numerator_stack, map_mul,
      colourWeight_stack X Y c (hΓ _ (X.isColouring_topPigments _))]
    exact mul_mul_mul_comm _ _ _ _
  rw [hsum, sum_stack_colouring X Y fun x y =>
    ι (X.numerator x) * lowerWeight X x * (ι (Y.numerator y) * upperWeight Y y), dotProduct]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [← Finset.sum_mul_sum]
  rfl

end SlabFoam

/-- The colourings of the web can be filled, its covectors separate the lattice, and the lattice
is the dual of theirs. -/
structure IsDualWeb (N : ℕ) (Γ : PlaneWeb) : Prop where
  /-- Every colouring can be filled. -/
  isFillable : ∀ γ : Fin Γ.numEdges → Finset (Fin N), Γ.IsColouring γ → FoamBetween.IsFillable γ
  /-- The covectors separate the lattice. -/
  separate : CovectorsSeparate N Γ
  /-- Integral functionals come from the lattice. -/
  latticeIsDual : LatticeIsDual N Γ

namespace IsDualWeb

variable (hΓ : IsDualWeb N Γ)

include hΓ

/-- The value of a stack of slab foams over the web is vector times covector. -/
theorem algebraMap_integralValue_stack (X : SlabFoam PlaneWeb.empty Γ)
    (Y : SlabFoam Γ PlaneWeb.empty) :
    algebraMap (SymPoly N ℤ) (FractionRing (MvPolynomial (Fin N) ℤ))
        ((X.stack Y).toDecoratedFoam.integralValue N) =
      SlabFoam.colourVector N X ⬝ᵥ SlabFoam.colourCovector N Y :=
  (DecoratedFoam.algebraMap_integralValue _ N (SlabFoam.isClosed_of_empty _)).trans
    (SlabFoam.evaluation_stack X Y hΓ.isFillable)

/-- The colour vector of a slab foam into the web lies in the lattice. -/
theorem colourVector_mem (X : SlabFoam PlaneWeb.empty Γ) :
    SlabFoam.colourVector N X ∈ colourLattice N Γ :=
  hΓ.latticeIsDual _ (fun _ hγ => X.colourVector_eq_zero hγ) fun G =>
    ⟨_, hΓ.algebraMap_integralValue_stack X G.toSlab⟩

end IsDualWeb

end GlFoam
