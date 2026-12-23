import Canon.Lemmas.DerivedGeometry.EtaleLift.AnimatedLift
import Canon.Lemmas.DerivedGeometry.FlatDescent.DegreeZeroFlat
import Canon.Lemmas.FoundationalLemmas.CoCartesianUpToEquivalence.Transfer
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.EtaleInitial
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.Equivalence

/-!
# The identity of an étale algebra as an initial dg point

A map of semifree algebras with homology in degree zero only is coCartesian for the components if it
is étale on them.  So the identity of an étale algebra, as a dg point of the de Rham prestack of its
spectrum, is initial over the dg algebras under the base.

## Main results

* `DerivedGeometry.isCoCartesianEdge_algebraEdge_of_etale`: étale maps;
* `DerivedGeometry.isStronglyInitial_of_etale`: the initial dg point.
-/

universe u

open CategoryTheory Simplicial Opposite SSet CommDGAlgCat InfinityCat Limits

noncomputable section

/-- Flat maps are stable under equivalences. -/
theorem RingHom.Flat.of_ringEquiv {A B C D : Type u} [CommRing A] [CommRing B] [CommRing C]
    [CommRing D] {f : A →+* D} {σ : B →+* C} (hσ : σ.Flat) (a : A ≃+* B) (d : D ≃+* C)
    (h : ∀ x, σ (a x) = d (f x)) : f.Flat := by
  have e : f = (d.symm.toRingHom.comp σ).comp a.toRingHom :=
    RingHom.ext fun x => (d.symm_apply_eq.2 (h x)).symm
  rw [e]
  exact RingHom.Flat.respectsIso.2 _ a (RingHom.Flat.respectsIso.1 _ d.symm hσ)

namespace DerivedGeometry

open ClassicalPrestack (classicalPointAt obj_classicalPointAt)

variable {k : Type u} [CommRing k]

/-- The classical point of a dg point, in the reduced components of its algebra. -/
theorem exists_classicalPoints_eq {B : CommAlgCat.{u} k}
    {w : (affinePoints B) _⦋0⦌} {v : (DGAlgebra k) _⦋0⦌}
    (hw : (Prestack.dgPoints.algebra _).app _ w = v) [h : IsIso (classicalPointAt w).2] :
    ∃ y : B ⟶ (CommAlgCat.nilradicalReduction k).obj (componentsOf v), IsIso y ∧
      (ClassicalPrestack.classicalPoints _).app (op ⦋0⦌) w = nerveEquiv.symm ⟨_, y⟩ := by
  have h₁ : (classicalPointAt w).1 = (CommAlgCat.nilradicalReduction k).obj (componentsOf v) :=
    obj_classicalPointAt hw
  have h₂ : (ClassicalPrestack.classicalPoints _).app (op ⦋0⦌) w =
      nerveEquiv.symm (classicalPointAt w) := (nerveEquiv.symm_apply_apply _).symm
  revert h h₁ h₂
  generalize classicalPointAt w = p
  obtain ⟨C, y⟩ := p
  rintro h (rfl : C = _) h₂
  exact ⟨y, h, h₂⟩

variable [Algebra ℚ k]

/-- The components of a semifree algebra with reduced homology. -/
theorem isReduced_componentsOf (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
    [IsReduced R.1.zeroHomology] : IsReduced (componentsOf (algebraVertex R)) :=
  have : IsReduced (simplexAlgebra (algebraVertex R) (0 : Fin 1)).1.zeroHomology :=
    ‹IsReduced R.1.zeroHomology›
  isReduced_of_injective (zeroHomologyEquiv (algebraVertex R) (0 : Fin 1)).symm.toRingHom
    (zeroHomologyEquiv (algebraVertex R) (0 : Fin 1)).symm.injective

omit [Algebra ℚ k] in
/-- The map on components of an edge of dg algebras is that of its animated edge. -/
theorem etale_homEquiv_of_componentsHom {v w : (DGAlgebra k) _⦋0⦌} (e : SSet.Edge v w)
    (h : (componentsHom e).hom.toRingHom.Etale) : (nerve.homEquiv
      ((e.map (toAnimated k)).map (animatedAlgebras.piZero k))).hom.toRingHom.Etale :=
  h

variable {P R : {R : CommDGAlgCat.{u} k // IsSemifree R}} {g : P.1 ⟶ R.1}

/-- An étale map on components is flat. -/
theorem flat_homologyZeroMap_of_etale (h : (nerve.homEquiv
      (((algebraEdge g).map (toAnimated k)).map (animatedAlgebras.piZero k))).hom.toRingHom.Etale) :
    (homologyZeroMap g).Flat :=
  (RingHom.Etale.iff_flat_and_formallyUnramified.1 h).1.of_ringEquiv _ _
    (animatedAlgebras.homEquiv_algebraEdge_toAnimated g)

variable (hP : ∀ q ≠ 0, Subsingleton (P.1.homologyModule q))
  (hR : ∀ q ≠ 0, Subsingleton (R.1.homologyModule q))

include hP hR

/-- **An étale map between algebras in degree zero is coCartesian for the components.** -/
theorem isCoCartesianEdge_algebraEdge_of_etale (h : (nerve.homEquiv
      (((algebraEdge g).map (toAnimated k)).map (animatedAlgebras.piZero k))).hom.toRingHom.Etale) :
    IsCoCartesianEdge (toAnimated k ≫ animatedAlgebras.piZero k) (algebraEdge g).edge := by
  have hT := SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k
  have : Quasicategory (animatedAlgebras k) := animatedAlgebras.quasicategory k
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have := innerFibration_of_quasicategory_nerve (toAnimated k ≫ animatedAlgebras.piZero k)
  exact FoundationalLemmas.isCoCartesianEdge_comp_of_app hT
    (animatedAlgebras.isCoCartesianEdge_of_isEtale hT (animatedAlgebras.isEtale_algebraEdge
      (isFlatMap_of_subsingleton g (flat_homologyZeroMap_of_etale h) hP hR) h))

/-- **The initial point over an étale algebra.** -/
theorem isStronglyInitial_of_etale [IsReduced P.1.zeroHomology] [IsReduced R.1.zeroHomology]
    {φ : altSlice (SSet.const (algebraVertex P) : Δ[0] ⟶ DGAlgebra k) ⟶
      affinePoints ((CommAlgCat.nilradicalReduction k).obj (componentsOf (algebraVertex P)))}
    (hφ : φ ≫ Prestack.dgPoints.algebra _ = altSlice.forget _)
    (hφ₀ : (ClassicalPrestack.classicalPoints _).app (op ⦋0⦌) (φ.app (op ⦋0⦌)
      (altSlice.edgeVertex (algebraVertex P) (SSet.Edge.id _))) = nerveEquiv.symm ⟨_, 𝟙 _⟩)
    {B : CommAlgCat.{u} k}
    {ψ : (CommAlgCat.nilradicalReduction k).obj (componentsOf (algebraVertex P)) ⟶ B}
    (hψ : ψ.hom.toRingHom.Etale) {U : SSet.{u + 1}} {f : U ⟶ affinePoints B}
    {s : U ⟶ altSlice (SSet.const (algebraVertex P) : Δ[0] ⟶ DGAlgebra k)}
    (sq : IsPullback f s (affinePointsMap ψ) φ) {x : U _⦋0⦌}
    (hx : s.app _ x = altSlice.edgeVertex _ (algebraEdge g))
    {w : (affinePoints B) _⦋0⦌} (hxw : f.app _ x = w)
    (hw : (Prestack.dgPoints.algebra _).app _ w = algebraVertex R) [IsIso (classicalPointAt w).2] :
    IsStronglyInitial x := by
  subst hxw
  obtain ⟨y, hy, hxy⟩ := exists_classicalPoints_eq hw
  have := isReduced_componentsOf R
  have := isReduced_componentsOf P
  have h := etale_of_reduction hψ (comp_eq_map_componentsHom hφ hφ₀ sq hx hxy)
  exact isStronglyInitial_of_isCoCartesianEdge hφ hφ₀ sq hx hxy hψ
    (isCoCartesianEdge_algebraEdge_of_etale hP hR (etale_homEquiv_of_componentsHom _ h))

end DerivedGeometry
