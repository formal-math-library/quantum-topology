import Canon.LanglandsStatement.PerverseCrystal
import Canon.Lemmas.DerivedGeometry.DeRhamPoint
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilyLifts
import Canon.Lemmas.DerivedGeometry.StructureSheafHomology
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.SectionsTStructure
import Canon.Lemmas.InfinityCat.Stable.StableEquivalence
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.Charts

/-!
# Crystals on the point

The de Rham prestack of the point has contractible spaces of points, so crystals on it are `Vect`:
evaluation at a point over the ground algebra is an equivalence, and that point is a smooth
quasi-finite chart of dimension zero.

## Main results

* `LanglandsStatement.trivialFibrations_deRham_affineSpace_zero`
* `LanglandsStatement.exists_isEquivalence_crystals_point`
* `LanglandsStatement.isPerverse_structureSheaf_point`: given the orthogonality of the standard
  t-structure of `Vect`, the structure crystal is perverse.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  DerivedGeometry

noncomputable section

namespace LanglandsStatement

variable (k : Type u) [Field k] [CharZero k]

/-- The algebra of the point has one map to each algebra. -/
theorem subsingleton_affineSpaceRing_zero_hom (R : CommAlgCat.{u} k) :
    Subsingleton (affineSpaceRing k 0 ⟶ R) :=
  ⟨fun f g => CommAlgCat.hom_ext <| AlgHom.ext fun x => by
    obtain ⟨p, rfl⟩ := (affineSpaceRingEquiv k 0).symm.surjective x
    rw [MvPolynomial.eq_C_of_isEmpty p, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes,
      AlgHom.commutes, AlgHom.commutes]⟩

/-- The map from the algebra of the point. -/
def fromPointRing (R : CommAlgCat.{u} k) : affineSpaceRing k 0 ⟶ R :=
  CommAlgCat.ofHom ((Algebra.ofId k R).comp
    ((MvPolynomial.aeval fun _ : Fin 0 => (0 : k)).comp (affineSpaceRingEquiv k 0).toAlgHom))

/-- An algebra has one point in the point. -/
def pointsOfAlgebras : CommAlgCat.{u} k ⥤ (affineSpacePrestack k 0).obj where
  obj R := ⟨R, fromPointRing k R⟩
  map f := CategoryOfElements.homMk _ _ f ((subsingleton_affineSpaceRing_zero_hom k _).elim _ _)

/-- The spaces of points of the de Rham prestack of the point are contractible. -/
theorem trivialFibrations_deRham_affineSpace_zero :
    SSet.trivialFibrations (affineSpacePrestack k 0).deRham.proj := by
  let X := affineSpacePrestack k 0
  have hobj : ∀ a : X.obj, (pointsOfAlgebras k).obj (X.p.obj a) = a := fun a =>
    Sigma.ext rfl (heq_of_eq ((subsingleton_affineSpaceRing_zero_hom k _).elim _ _))
  have h₁ : X.p ⋙ pointsOfAlgebras k = 𝟭 X.obj := CategoryTheory.Functor.ext hobj <| by
    rintro ⟨R, x⟩ ⟨S, y⟩ f
    obtain rfl : fromPointRing k R = x := (subsingleton_affineSpaceRing_zero_hom k R).elim _ _
    obtain rfl : fromPointRing k S = y := (subsingleton_affineSpaceRing_zero_hom k S).elim _ _
    exact ((Category.id_comp _).trans ((Category.comp_id _).trans
      (CategoryOfElements.ext _ _ _ rfl))).symm
  have h₂ : pointsOfAlgebras k ⋙ X.p = 𝟭 _ := rfl
  have : IsIso X.pointsProjection :=
    ⟨nerveMap (pointsOfAlgebras k),
      show nerveMap (X.p ⋙ pointsOfAlgebras k) = _ from h₁ ▸ rfl,
      show nerveMap (pointsOfAlgebras k ⋙ X.p) = _ from h₂ ▸ rfl⟩
  exact MorphismProperty.of_isPullback (P := (MorphismProperty.monomorphisms SSet.{u + 1}).rlp)
    (isPullback_fibreProduct X.pointsProjection (animatedAlgebras.reducedPiZero k))
    (MorphismProperty.rlp_of_isIso _ X.pointsProjection)

/-- The ground algebra is its homology of degree zero. -/
def zeroHomologyGroundEquiv : (groundAlgebra k).zeroHomology ≃ₐ[k] k :=
  have h : CommDGAlgCat.zeroBoundaries (groundAlgebra k) = ⊥ :=
    eq_bot_iff.2 fun _ ⟨_, _, e⟩ => (Submodule.mem_bot _).2 (Subtype.ext (e.symm.trans rfl))
  (Ideal.quotientEquivAlgOfEq k h).trans ((AlgEquiv.quotientBot k _).trans
    (AlgEquiv.ofBijective (CommDGAlgCat.zeroCycles (groundAlgebra k)).val
      ⟨Subtype.val_injective, fun a =>
        ⟨⟨a, show a ∈ groundDeg k 0 by simp [groundDeg], rfl⟩, rfl⟩⟩))

omit [CharZero k] in
/-- The ground algebra is smooth and integral of dimension zero. -/
theorem isSmoothIntegral_ground : IsSmoothIntegralOfDimension (groundAlgebra k) 0 := by
  refine ⟨fun n hn => ⟨fun a b => Subtype.ext ?_⟩,
    Algebra.Smooth.of_equiv (zeroHomologyGroundEquiv k).symm,
    (zeroHomologyGroundEquiv k).toMulEquiv.isDomain,
    (ringKrullDim_eq_of_ringEquiv (zeroHomologyGroundEquiv k).toRingEquiv).trans
      (ringKrullDim_eq_zero_of_field k)⟩
  have : ∀ c : (groundAlgebra k).homologyModule n, c.1 = 0 := fun ⟨c, z, hz, e⟩ => by
    change c = 0
    rw [← e, show z = 0 from Subtype.ext (eq_zero_of_mem_groundDeg k hn hz), map_zero]
  rw [this a, this b]

variable {k}

/-- A point over the ground algebra is a chart of dimension zero. -/
theorem isChart_ground [IsAlgClosed k] (X : ClassicalPrestack k)
    {y : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌}
    (hy : (Prestack.dgPoints.algebra X.deRham).app _ y = algebraVertex (groundSemifree k)) :
    IsSmoothQuasiFiniteChart X 0 y := by
  have h : IsSmoothIntegralOfDimension
      (algebraOf ((Prestack.dgPoints.algebra X.deRham).app _ y)).1 0 := by
    rw [hy]
    exact isSmoothIntegral_ground k
  refine ⟨h, fun b hb => @Finite.of_subsingleton _ ⟨?_⟩⟩
  have hbase : X.p.obj (deRhamPointObject X y) = ((animatedAlgebras.reducedPiZero k).app _
      ((toAnimated k).app _ (algebraVertex (groundSemifree k)))).obj 0 :=
    (congrArg (fun s : ComposableArrows (CommAlgCat.{u} k) 0 => s.obj 0) y.1.1.2).trans
      (congrArg (fun A => ((animatedAlgebras.reducedPiZero k).app _ A).obj 0)
        (y.2.trans (congrArg ((toAnimated k).app _) hy)))
  let e : k ≃ₐ[k] X.p.obj (deRhamPointObject X y) :=
    ((Ideal.quotientEquivAlgOfEq k (nilradical_eq_zero k)).trans
      (AlgEquiv.quotientBot k k)).symm.trans
      ((nilradicalQuotientEquiv (zeroHomologyGroundEquiv k).symm).trans
        ((reducedPiZeroEquiv (algebraVertex (groundSemifree k))).trans
          (CommAlgCat.algEquivOfIso (eqToIso hbase.symm))))
  rintro ⟨f, -⟩ ⟨g, -⟩
  refine Subtype.ext (CommAlgCat.hom_ext (AlgHom.ext fun x => ?_))
  obtain ⟨c, rfl⟩ := e.surjective x
  have hc : c = algebraMap k k c := rfl
  rw [hc, AlgEquiv.commutes, AlgHom.commutes, AlgHom.commutes]

/-- Crystals on the point are `Vect`: there is a chart `y` of dimension zero evaluation at which
is an equivalence. -/
theorem exists_isEquivalence_crystals_point [IsAlgClosed k] :
    ∃ y, IsSmoothQuasiFiniteChart (affineSpacePrestack k 0) 0 y ∧
      ∃ e : (Prestack.QCoh (affineSpacePrestack k 0).deRham : SSet.{u + 1}) ⟶
          moduleCategory (groundSemifree k),
        InfinityCat.IsEquivalence e ∧ ∀ F,
          tupleOf ((moduleCategoryIncl (groundSemifree k)).app _ (e.app _ F)) =
            tupleOf (Prestack.sectionValue _ F y) := by
  obtain ⟨y, hy, e, he, hcomp⟩ := Prestack.exists_isEquivalence_vect
    (isCoCartesianFibration_moduleFamilyProj k) _ (trivialFibrations_deRham_affineSpace_zero k)
  refine ⟨y, isChart_ground _ hy, e, he, fun F => congrArg tupleOf ?_⟩
  refine (congrArg (fun f => f.app (op ⦋0⦌) F) hcomp).trans ?_
  obtain ⟨f, hf⟩ := (InfinityCat.homVertexEquiv _ _).surjective F.1.1.1
  refine (Prestack.evaluation_eq_section _ y F.1).trans ?_
  refine (congrArg (fun s => ((InfinityCat.homVertexEquiv _ _).symm s).app (op ⦋0⦌) y) hf.symm).trans ?_
  refine (congrArg (fun g : _ ⟶ moduleFamily k => g.app (op ⦋0⦌) y)
    ((InfinityCat.homVertexEquiv _ _).symm_apply_apply f)).trans ?_
  change f.app (op ⦋0⦌) y =
    (MonoidalClosed.uncurry (𝟙 ((ihom _).obj (moduleFamily k)))).app (op ⦋0⦌) (y, F.1.1.1)
  rw [← hf]
  rfl

/-- Given the orthogonality of the standard t-structure of `Vect`, the structure crystal of the
point is perverse. -/
theorem isPerverse_structureSheaf_point [IsAlgClosed k]
    (horth : ∀ {a b b' : (moduleCategory (groundSemifree k)) _⦋0⦌},
      (∀ l, ∀ i : ℤ, i < 0 →
        ((tupleOf ((moduleCategoryIncl (groundSemifree k)).app _ a)).obj l).toDGModule.HomologyVanishes
          i) →
      (∀ l, ∀ i : ℤ, 0 < i →
        ((tupleOf ((moduleCategoryIncl (groundSemifree k)).app _ b)).obj l).toDGModule.HomologyVanishes
          i) →
      InfinityCat.IsSuspension _ b' b → Subsingleton (hoObj a ⟶ hoObj b'))
    (hO : Prestack.structureSheaf (affineSpacePrestack k 0).deRham ∈
      perverseCoconnective (affineSpacePrestack k 0)) :
    IsPerverse (affineSpacePrestack k 0)
      (Prestack.structureSheaf (affineSpacePrestack k 0).deRham) := by
  obtain ⟨y, hy, e, he, hval⟩ := exists_isEquivalence_crystals_point (k := k)
  refine ⟨fun G hG G' hG' => ?_, hO⟩
  have := he.1
  have := he.2.1
  have h := horth (a := e.app _ (Prestack.structureSheaf _)) (b := e.app _ G) (b' := e.app _ G')
    (fun l i hi => by
      revert l
      rw [hval]
      exact Prestack.homologyVanishes_structureSheaf_of_neg _ y hi)
    (fun l i hi => by
      revert l
      rw [hval]
      exact hG 0 y hy i (show -((0 : ℕ) : ℤ) < i by simpa using hi))
    (InfinityCat.isSuspension_map (fun d v hc =>
      (InfinityCat.preservesSmallColimits_iff _).1 he.preservesSmallColimits.{u + 1} (Λ[2, 0] : SSet.{u + 1})
        (fun n => inferInstance) d v hc) (fun v hv => he.isZeroVertex_app hv) hG')
  have := InfinityCat.isEquivalence_hoFunctor_map he
  exact ⟨fun f g => (hoFunctor.map e).toFunctor.map_injective (h.elim _ _)⟩

end LanglandsStatement

end
