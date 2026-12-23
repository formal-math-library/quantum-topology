import Canon.Lemmas.DerivedGeometry.AnimatedInitial
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.DiscreteConerves
import Canon.Lemmas.DerivedGeometry.EtaleLift.AnimatedLift
import Canon.Lemmas.DerivedGeometry.EtaleLift.UnderPiZeroInitial
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.DiscreteEdges
import Canon.Lemmas.InfinityCat.CompositeTrivialFibration
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.InfinityCat.LeftFibrationWeakPushout
import Canon.Lemmas.InfinityCat.NerveTrivialFibration
import Canon.Lemmas.LanglandsSpectral.SL.ElementsFibre
import Canon.Lemmas.FurtherNotions.DerivedAlgebras.FunctorPrestackLaft
import Canon.Lemmas.FurtherNotions.DerivedAlgebras.LaftInvariance
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.Equivalence

/-!
# Spectra of étale algebras are locally almost of finite type

Let `B` be an animated algebra of which every edge from the ground ring is coCartesian over `π₀`,
for instance an étale algebra over a `ℚ`-algebra.  Then maps out of `B` are maps out of `π₀ B` on
`π₀`, so `Spec B` is the prestack of the functor of maps out of `π₀ B`.  If `π₀ B` has finite
presentation, this prestack is locally almost of finite type.

## Main results

* `FurtherNotions.DerivedAlgebras.isInitialOver_piZero_of_isEtale`
* `FurtherNotions.DerivedAlgebras.exists_isStronglyInitial_functorPrestack`
* `FurtherNotions.DerivedAlgebras.isLocallyAlmostOfFiniteType_spec`
* `FurtherNotions.DerivedAlgebras.isLocallyAlmostOfFiniteType_spec_etale`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open Limits DerivedGeometry DerivedGeometry.animatedAlgebras

noncomputable section

namespace FurtherNotions.DerivedAlgebras

variable {k : Type u} [CommRing k]

/-- An algebra of which every edge from the ground ring is coCartesian is initial over `π₀`. -/
theorem isInitialOver_piZero {B : (animatedAlgebras k) _⦋0⦌}
    (hB : ∀ e : SSet.Edge (ofAlgebra k : (animatedAlgebras k) _⦋0⦌) B,
      IsCoCartesianEdge (piZero k) e.edge) : IsInitialOver (piZero k) B := by
  have := animatedAlgebras.quasicategory k
  let A : (animatedAlgebras k) _⦋0⦌ := ofAlgebra k
  have hA : IsStronglyInitial A := isStronglyInitial_ofAlgebra
  let p : algebrasUnder A ⟶ animatedAlgebras k := altSlice.forget _
  have hp : trivialFibrations p := HomInitial.trivialFibrations_forget hA.isHomInitial
  let R : CommAlgCat.{u} k := (piZeroChain A).obj (0 : Fin 1)
  have hR : IsInitial R :=
    CommAlgCat.isInitialSelf.ofIso (DiscreteValues.nonempty_piZero_ofAlgebra (k := k) k).some.symm
  have hR₁ : (Under.forget R).Full := ⟨fun f => ⟨Under.homMk f (hR.hom_ext _ _), rfl⟩⟩
  have hg : trivialFibrations (nerveMap (Under.forget R)) :=
    trivialFibrations_nerveMap _ fun X => ⟨Under.mk (hR.to X), rfl⟩
  intro n σ τ hστ hσ
  obtain ⟨s, hs⟩ : ∃ s : (algebrasUnder A) _⦋0⦌, p.app _ s = B :=
    exists_vertex_app_eq_of_rlp hp B
  have hc : IsCoCartesianEdge (piZero k) (structureEdge A s) :=
    hB (SSet.Edge.mk (structureEdge A s)
      ((homotopyEdge (underCylinder A) s).src_eq.trans
        ((congrArg (fun φ => φ.app _ s) (ι₀_underCylinder A)).trans (SSet.const_app_vertex A s)))
      ((homotopyEdge (underCylinder A) s).tgt_eq.trans
        ((congrArg (fun φ => φ.app _ s) (ι₁_underCylinder A)).trans hs)))
  let o : (Δ[0] : SSet.{u + 1}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let v : (Δ[0] : SSet.{u + 1}) ⟶ (∂Δ[n + 1] : SSet.{u + 1}) := SSet.const (boundaryVertex n 0)
  have : Mono v := stdSimplex.isTerminalObj₀.mono_from _
  have sq : CommSq (SSet.const s) v p σ := ⟨by rw [SSet.const_comp, SSet.const_comp, hs, hσ]⟩
  have := hp v ‹_›
  have sq' : CommSq (sq.lift ≫ underPiZero A) ∂Δ[n + 1].ι (nerveMap (Under.forget R)) τ := ⟨by
    rw [Category.assoc]
    refine (congrArg (sq.lift ≫ ·) (nerveLift_comp_forget A)).trans ?_
    rw [← Category.assoc, sq.fac_right, hστ]⟩
  have := hg ∂Δ[n + 1].ι (inferInstanceAs (Mono _))
  obtain ⟨l, hl, hl'⟩ := isInitialOver_underPiZero A hc n sq.lift sq'.lift sq'.fac_left.symm
    ((congrArg (sq.lift.app _) (SSet.const_app_vertex _ o)).symm.trans
      ((congrArg (fun φ => φ.app _ o) sq.fac_left).trans (SSet.const_app_vertex s o)))
  refine ⟨l ≫ p, ?_, ?_⟩
  · rw [← Category.assoc, hl, sq.fac_right]
  · rw [Category.assoc]
    refine (congrArg (l ≫ ·) (nerveLift_comp_forget A)).symm.trans ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hl').trans sq'.fac_right)

/-- Étale algebras over the ground ring are initial over `π₀`. -/
theorem isInitialOver_piZero_of_isEtale [Algebra ℚ k] {B : (animatedAlgebras k) _⦋0⦌}
    {e : SSet.Edge (ofAlgebra k : (animatedAlgebras k) _⦋0⦌) B} (he : IsEtale e.edge) :
    IsInitialOver (piZero k) B := by
  have := animatedAlgebras.quasicategory k
  exact isInitialOver_piZero fun e' => isCoCartesianEdge_of_isEtale
    (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k)
    (IsEtale.of_homMk_eq (isInvertibleEdge_id _) (isInvertibleEdge_id _)
      (isStronglyInitial_ofAlgebra.hom_eq _ _) he)

/-- An algebra `B` that is initial over `π₀` corepresents the prestack of the maps out of
`π₀ B`. -/
theorem exists_isStronglyInitial_functorPrestack {B : (animatedAlgebras k) _⦋0⦌}
    (hB : IsInitialOver (piZero k) B) :
    ∃ v : (functorPrestack (coyoneda.obj (op (nerveEquiv ((piZero k).app _ B))))).points _⦋0⦌,
      IsStronglyInitial v ∧
        (functorPrestack (coyoneda.obj (op (nerveEquiv ((piZero k).app _ B))))).proj.app _ v =
          B := by
  let R : CommAlgCat.{u} k := nerveEquiv ((piZero k).app _ B)
  let F : CommAlgCat.{u} k ⥤ Type u := coyoneda.obj (op R)
  let a := ((fibreProduct (ClassicalPrestack.ofFunctor F).pointsProjection (piZero k)).ι ≫
    fst _ _) ≫ (liftElementsIso F).hom
  have sq : IsPullback a _ _ _ := isPullback_functorPrestack F
  let x : (liftValues F).Elements := ⟨R, ULift.up (𝟙 R)⟩
  have hx : IsInitial x := IsInitial.ofUniqueHom
    (fun y => CategoryOfElements.homMk x y (show R ⟶ y.1 from y.2.down)
      (ULift.ext _ _ (Category.id_comp (show R ⟶ y.1 from y.2.down))))
    fun y f => CategoryOfElements.ext _ _ _
      ((Category.id_comp f.1).symm.trans (congrArg ULift.down f.2))
  obtain ⟨v, hv₁, hv₂⟩ := ((Types.isPullback_iff _ _ _ _).1
    (sq.map ((CategoryTheory.evaluation _ _).obj (op ⦋0⦌)))).2.2 (nerveEquiv.symm x) B
      (ComposableArrows.ext₀ rfl)
  refine ⟨v, fun n σ hσ => ?_, hv₂⟩
  obtain ⟨l, hl⟩ := nerve_boundary_extension_of_isInitial hx n (σ ≫ a)
    ((congrArg (a.app _) hσ).trans hv₁)
  obtain ⟨L, hL, -⟩ := IsInitialOver.of_isPullback sq
    ((congrArg (IsInitialOver (piZero k)) hv₂).mpr hB) n σ l hl.symm hσ
  exact ⟨L, hL⟩

/-- **The spectrum of an algebra that is initial over `π₀`, with `π₀` of finite presentation, is
locally almost of finite type.** -/
theorem isLocallyAlmostOfFiniteType_spec {B : (animatedAlgebras k) _⦋0⦌}
    (hB : IsInitialOver (piZero k) B)
    [Algebra.FinitePresentation k (nerveEquiv ((piZero k).app _ B) : CommAlgCat.{u} k)] :
    (Prestack.Spec B).IsLocallyAlmostOfFiniteType := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨v, hv, hvB⟩ := exists_isStronglyInitial_functorPrestack hB
  have hs : IsStronglyInitial (Prestack.Spec.identityPoint B) :=
    HomInitial.isStronglyInitial_identity B
  let Y := functorPrestack (coyoneda.obj (op (nerveEquiv ((piZero k).app _ B))))
  obtain ⟨f, hf, hfv⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial Y.property
    (Prestack.Spec B).proj hs v (hvB.trans (Prestack.Spec.proj_identityPoint B).symm)
  have := preservesFilteredColimits_coyoneda (nerveEquiv ((piZero k).app _ B))
  exact isLocallyAlmostOfFiniteType_of_isEquivalence
    (ObjectProperty.homMk (Over.homMk f hf) : Prestack.Spec B ⟶ Y)
    (SSet.leftFibrations.isEquivalence_of_isStronglyInitial (Prestack.Spec B).property Y.property
      f hf hs (hfv.symm ▸ hv)) (isLocallyAlmostOfFiniteType_functorPrestack _)

/-- **The spectrum of an étale algebra is locally almost of finite type.** -/
theorem isLocallyAlmostOfFiniteType_spec_etale [Algebra ℚ k] (R : Type u) [CommRing R] [Algebra k R]
    [Algebra.Etale k R] :
    (Prestack.Spec (ofAlgebra (k := k) R)).IsLocallyAlmostOfFiniteType := by
  obtain ⟨i⟩ := DiscreteValues.nonempty_piZero_ofAlgebra (k := k) R
  have : Algebra.FinitePresentation k
      (nerveEquiv ((piZero k).app _ (ofAlgebra (k := k) R)) : CommAlgCat.{u} k) :=
    Algebra.FinitePresentation.equiv (CommAlgCat.algEquivOfIso i).symm
  exact isLocallyAlmostOfFiniteType_spec (isInitialOver_piZero_of_isEtale
    (e := DiscreteValues.ofAlgebraEdge (Algebra.ofId k R))
      (isEtale_ofAlgebra _ (RingHom.etale_algebraMap.2 ‹_›)))

end FurtherNotions.DerivedAlgebras

end
