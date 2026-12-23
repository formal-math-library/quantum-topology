import Canon.DerivedGeometry.QuasiCompactScheme
import Canon.Lemmas.DerivedGeometry.AffineOpenPoints
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.DiscreteGroups
import Canon.Lemmas.DerivedGeometry.ProperPushforward.LaftLocality
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.SpecSheaves

/-!
# The affine opens of an affine scheme

Over a `ℚ`-algebra, the spectrum of an animated algebra is a quasi-compact derived scheme, and if
the algebra is almost of finite type, then so is the algebra of every affine open.

## Main results

* `FurtherNotions.DerivedAlgebras.isAlmostFiniteType_ofAlgebra`
* `FurtherNotions.DerivedAlgebras.isQuasiCompactScheme_spec`
* `FurtherNotions.DerivedAlgebras.isAlmostFiniteType_spec_iff`
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry

noncomputable section

namespace FurtherNotions.DerivedAlgebras

variable {k : Type u} [CommRing k]

open DiscreteValues in
/-- **An algebra of finite type is almost of finite type** as an animated algebra. -/
theorem isAlmostFiniteType_ofAlgebra (B : CommAlgCat.{u} k) [Algebra.FiniteType k B] :
    animatedAlgebras.IsAlmostFiniteType
      ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (ComposableArrows.mk₀ B)) := by
  refine ⟨Algebra.FiniteType.equiv ‹_› (CommAlgCat.algEquivOfIso
    ((componentsAlgebraIso (m := op ⦋0⦌) (ComposableArrows.mk₀ B)).app (0 : Fin 1))).symm, ?_⟩
  rintro (_ | n)
  · exact Module.Finite.equiv
      (zeroGroupEquiv (m := op ⦋0⦌) (ComposableArrows.mk₀ B) (0 : Fin 1)).symm
  · have := subsingleton_homotopyGroup n (m := op ⦋0⦌) (ComposableArrows.mk₀ B) (0 : Fin 1)
    exact Module.Finite.of_finite

variable [Algebra ℚ k]

/-- **An affine prestack is a quasi-compact derived scheme.** -/
theorem isQuasiCompactScheme_spec (A : (animatedAlgebras k) _⦋0⦌) :
    (Prestack.Spec A).IsQuasiCompactScheme := by
  refine ⟨SatakeTheory.AnimatedEquivalence.isDerivedStack_spec A, 1, fun _ => Set.univ,
    fun _ => ⟨fun _ => ⟨⊤, fun _ _ => ⟨fun _ _ _ => trivial, fun _ => trivial⟩⟩, ?_⟩,
    fun x _ => ⟨0, trivial⟩⟩
  refine ⟨⟨Prestack.Spec.identityPoint A, fun _ => trivial⟩, fun n σ hσ => ?_⟩
  obtain ⟨τ, hτ⟩ := AffineOpenPoints.isStronglyInitial_identityPoint A n
    (σ ≫ (InfinityCat.fullSubcomplex (Prestack.Spec A).points Set.univ).ι)
    (congrArg Subtype.val hσ)
  exact AffineOpens.exists_extension_of_mem σ τ hτ

/-- The affine opens of an affine prestack have algebras almost of finite type exactly when its
algebra is almost of finite type. -/
theorem isAlmostFiniteType_spec_iff (A : (animatedAlgebras k) _⦋0⦌) :
    (∀ y, (Prestack.Spec A).IsAffineOpenPoint y →
      animatedAlgebras.IsAlmostFiniteType ((Prestack.Spec A).proj.app _ y)) ↔
        animatedAlgebras.IsAlmostFiniteType A := by
  have := animatedAlgebras.quasicategory k
  let v := Prestack.Spec.identityPoint A
  have hv : (Prestack.Spec A).IsAffineOpenPoint v :=
    AffineOpenPoints.isAffineOpenPoint_identityPoint A
  refine ⟨fun h => Prestack.Spec.proj_identityPoint A ▸ h v hv, fun h => ?_⟩
  have := (Prestack.Spec A).property.innerFibration
  have : Quasicategory (Prestack.Spec A).points :=
    quasicategory_of_innerFibration (Prestack.Spec A).proj
  have hT := SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k
  obtain ⟨y, e, he⟩ := Prestack.exists_chart_of_isAffineOpenPoint hT hv
  obtain ⟨I⟩ := he.nonempty_invStruct
  refine Prestack.isAlmostFiniteType_of_charts hT (c := fun _ : Unit => y)
    (fun x _ => ⟨(), ?_⟩) fun _ => ?_
  · exact (IsStronglyInitial.of_invStruct
      (AffineOpenPoints.isStronglyInitial_identityPoint A) I).nonempty_edge x
  · refine (animatedAlgebras.isAlmostFiniteType_iff_of_isInvertibleEdge (e.map _) (he.map _)).1 ?_
    rwa [Prestack.Spec.proj_identityPoint]

end FurtherNotions.DerivedAlgebras

end
