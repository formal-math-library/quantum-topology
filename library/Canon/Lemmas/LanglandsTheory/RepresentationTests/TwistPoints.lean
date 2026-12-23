import Canon.Lemmas.LanglandsTheory.RepresentationTests.CentralProduct
import Canon.Lemmas.LanglandsTheory.RepresentationTests.CentralWitness
import Canon.Lemmas.LanglandsTheory.RepresentationTests.TwistLine

/-!
# The centre of a commutative group twists bundles by multiplication

A commutative group is its own centre.  The twist of a bundle on a formal neighbourhood by a local
system `τ` has along each edge the product of the two automorphisms, the twist of the trivial
bundle is `τ` itself, and some twist is not the identity.

## Main results

* `LanglandsTheory.TwistPoints.exists_edgeElement_twist`: automorphisms multiply.
* `LanglandsTheory.TwistPoints.neighbourhoodRestriction_trivialSystem`: the trivial bundle.
* `LanglandsTheory.TwistPoints.exists_representationTwist_ne_id`: the multiplicative group.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat CartesianMonoidalCategory LanglandsStatement
open LanglandsStatement.CentralTwistFixtures LanglandsTheory.TwistAutomorphism
open LanglandsTheory.CentralProduct LanglandsTheory.CentralWitness LanglandsTheory.RepresentationObject

noncomputable section

namespace LanglandsTheory.TwistPoints

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  (hG : ∀ (R : CommAlgCat.{u} k) (a b : (affineGroupFunctor k H).obj R), a * b = b * a)
  {X : Over (Spec (CommRingCat.of k))} (τ : schemeDeRham X ⟶ reducedClassifying k H)

/-- Along an edge of bundles the automorphism of the twisted bundle at a point is the product of
that of the bundle there with that of the local system at the point of the curve. -/
theorem exists_edgeElement_twist
    (x : MappingSimplex (operationIncidence X)
      ((Over.pullback (operationTuples.toAlgebras X)).obj (reducedClassifying k H).obj) (op ⦋1⦌))
    (z : (Δ[1] : SSet.{u + 1}) ⟶ (operationIncidence X).left)
    (hz : z ≫ (operationIncidence X).hom = x.base) :
    ∃ (R : CommAlgCat.{u} k) (g h : (affineGroupFunctor k H).obj R),
      edgeElement (SSet.yonedaEquiv.symm ((pullback.fst (reducedClassifying k H).proj
        (operationTuples.toAlgebras X)).app _ (mappingFibration.evalSimplex x z hz))) = ⟨R, g⟩ ∧
      edgeElement (z ≫ operationIncidencePoint X ≫ Prestack.Hom.points τ) = ⟨R, h⟩ ∧
      edgeElement (SSet.yonedaEquiv.symm ((pullback.fst (reducedClassifying k H).proj
        (operationTuples.toAlgebras X)).app _ (mappingFibration.evalSimplex
          ((representationTwist X (productAction hG) τ).left.app _ x) z hz))) = ⟨R, g * h⟩ := by
  obtain ⟨h, e⟩ := evalSimplex_representationTwist X (productAction hG) τ x z hz
  obtain ⟨R, a, b, ha, hb, hab⟩ := exists_edgeElement_mul hG (pullback.lift _ _ h)
  rw [pullback.lift_fst] at ha
  rw [pullback.lift_snd] at hb
  refine ⟨R, a, b, ha, hb, (congrArg edgeElement ?_).trans hab⟩
  exact SSet.yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans
    (e.trans (SSet.yonedaEquiv_comp _ _).symm))

/-- Multiplying by the trivial torsor changes no chain of torsors. -/
theorem pointsMap_unit_mul :
    ClassicalPrestack.pointsMap (ClassicalPrestack.classifyingHom
        (ClassicalPrestack.groupPair (ClassicalPrestack.groupOne (affineGroupFunctor k H)) (𝟙 _))) ≫
      ClassicalPrestack.pointsMap
        (ClassicalPrestack.classifyingHom (ClassicalPrestack.groupMul _ hG)) = 𝟙 _ :=
  congrArg nerveMap (CategoryTheory.Functor.hext (F := (ClassicalPrestack.classifyingHom
      (ClassicalPrestack.groupPair (ClassicalPrestack.groupOne _) (𝟙 _))).toFunctor ⋙
        (ClassicalPrestack.classifyingHom (ClassicalPrestack.groupMul _ hG)).toFunctor)
    (G := 𝟭 _) (fun _ => rfl) fun _ _ f =>
      heq_of_eq (ActedFunctor.QuotientPoint.Hom.ext rfl (one_mul f.elem)))

/-- The trivial bundle over every algebra is the unit of the multiplication. -/
theorem lift_trivialSection_productAction {T : SSet.{u + 1}} (a : T ⟶ animatedAlgebras k)
    (w : T ⟶ (reducedClassifying k H).points)
    (h : (a ≫ trivialSection k H) ≫ (reducedClassifying k H).proj =
      w ≫ (reducedClassifying k H).proj) :
    pullback.lift (a ≫ trivialSection k H) w h ≫ (productAction hG).left = w := by
  have ha : a = w ≫ (reducedClassifying k H).proj := by
    rw [← h, Category.assoc, trivialSection_proj, Category.comp_id]
  have hp : pullback.lift (a ≫ trivialSection k H) w h ≫ pairChain k H =
      w ≫ bundleChain k H ≫ ClassicalPrestack.pointsMap (ClassicalPrestack.classifyingHom
        (ClassicalPrestack.groupPair (ClassicalPrestack.groupOne _) (𝟙 _))) := by
    refine (ClassicalPrestack.isPullback_classifyingPairs _).hom_ext ?_ ?_
    · rw [Category.assoc, pairChain_snd, pullback.lift_snd_assoc]
      rfl
    · rw [Category.assoc, pairChain_fst, pullback.lift_fst_assoc, Category.assoc, ha,
        Category.assoc]
      refine (congrArg (fun t => w ≫ t ≫ nerveMap (trivialFunctor k H))
        bundleChain_projection.symm :)
  refine (isPullback_fibreProduct _ _).hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (productAction_bundleChain hG)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hp).trans ?_)
    rw [Category.assoc, Category.assoc, pointsMap_unit_mul, Category.comp_id]
    rfl
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Over.w (productAction hG))).trans ?_)
    exact (pullback.lift_fst_assoc _ _ _ _).trans h

variable (X H) in
/-- The trivial bundle on the curve, as a local system. -/
def trivialSystem : schemeDeRham X ⟶ reducedClassifying k H :=
  ObjectProperty.homMk (Over.homMk ((schemeDeRham X).proj ≫ trivialSection k H)
    (by rw [Category.assoc, trivialSection_proj, Category.comp_id]))

/-- **The twist of the trivial bundle by a local system is the restriction of that system.** -/
theorem neighbourhoodRestriction_trivialSystem :
    neighbourhoodRestriction (trivialSystem H X) ≫
        (representationTwist X (productAction hG) τ).left = neighbourhoodRestriction τ :=
  TwistLine.neighbourhoodRestriction_representationTwist _ _ _ _
    (lift_trivialSection_productAction hG _ _ _)

/-- The trivial bundle has the automorphism `1` along every edge. -/
theorem edgeElement_trivialSection (w : (Δ[1] : SSet.{u + 1}) ⟶ animatedAlgebras k) :
    (edgeElement (w ≫ trivialSection k H)).2 = 1 :=
  rfl

/-- Systems with the same restrictions to the neighbourhoods have the same values there. -/
theorem eq_of_neighbourhoodRestriction_eq {W : Prestack k} {σ σ' : schemeDeRham X ⟶ W}
    (h : neighbourhoodRestriction σ = neighbourhoodRestriction σ') :
    operationIncidencePoint X ≫ Prestack.Hom.points σ =
      operationIncidencePoint X ≫ Prestack.Hom.points σ' := by
  have key : ∀ ρ : schemeDeRham X ⟶ W, ((operationIncidence X).hom ≫ neighbourhoodRestriction ρ) ≫
      (representationPoints X W).hom = 𝟙 _ ≫ (operationIncidence X).hom := fun ρ => by
    rw [Category.assoc, neighbourhoodRestriction_hom, Category.comp_id, Category.id_comp]
  have e := eval_neighbourhoodRestriction σ _ _ (key σ)
  have e' := eval_neighbourhoodRestriction σ' _ _ (key σ')
  rw [Category.id_comp] at e e'
  refine e.symm.trans (Eq.trans ?_ e')
  refine congrArg (· ≫ _) (pullback.hom_ext ?_ ?_)
  · rw [pullback.lift_fst, pullback.lift_fst, h]
  · rw [pullback.lift_snd, pullback.lift_snd]

/-- A local system with an automorphism other than `1` moves the trivial bundle. -/
theorem representationTwist_gaugedSystem_ne_id [CharZero k] (g : HopfAlgebra.Points k H k)
    (hg : pointAt g ((lineChain k).obj 1) ≠ 1) :
    representationTwist (spectrum k) (productAction hG) (gaugedSystem g) ≠ 𝟙 _ := by
  intro h
  have e := neighbourhoodRestriction_trivialSystem hG (gaugedSystem g)
  rw [h] at e
  have e' := congrArg (fun t => edgeElement (linePart g ≫ pointMark (spectrum k) _ 0 0 ≫ t))
    (eq_of_neighbourhoodRestriction_eq ((Category.comp_id _).symm.trans e))
  have key : ∀ p : Σ R : CommAlgCat.{u} k, (affineGroupFunctor k H).obj R,
      p = ⟨(lineChain k).obj 1, (pointAt g ((lineChain k).obj 1))⁻¹⟩ → p.2 = 1 → False := by
    rintro _ rfl hp
    exact hg (inv_eq_one.1 hp)
  exact key _ (e'.trans (exists_edge_automorphism g)) rfl

/-- **The multiplicative group over `ℚ` has a local system that twists some bundle.** -/
theorem exists_representationTwist_ne_id
    (hG : ∀ (R : CommAlgCat.{0} ℚ) (a b : (affineGroupFunctor ℚ (AddMonoidAlgebra ℚ ℤ)).obj R),
      a * b = b * a) :
    ∃ τ : schemeDeRham (spectrum ℚ) ⟶ reducedClassifying ℚ (AddMonoidAlgebra ℚ ℤ),
      representationTwist (spectrum ℚ) (productAction hG) τ ≠ 𝟙 _ := by
  obtain ⟨g, hg⟩ := exists_point_ne_one
  exact ⟨gaugedSystem g, representationTwist_gaugedSystem_ne_id hG g
    (hg _ nontrivial_lineChain_one)⟩

end LanglandsTheory.TwistPoints

end
