import Canon.Lemmas.ClassicalLanglands.Convolution.Orbit.Cosets
import Canon.Lemmas.LanglandsStatement.GrassmannianPoint.Position
import Canon.Lemmas.FurtherNotions.SchubertVariety.OrbitMap
import Canon.Lemmas.SatakeTheory.PointFibre.ToGrassmannian

/-!
# The relative position of the class of a loop

In a uniformiser at a rational point of the curve a point of the affine Grassmannian there is the
class of a loop.  Its relative position is a cocharacter exactly when the loop lies in the arc orbit
of the cocharacter.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Proposition 2.1.5.

## Main results

* `LanglandsStatement.GrassmannianPoint.exists_loop_hasPosition_iff`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsTheory
  SatakeTheory.PointFibre TrivialisedTorsor

namespace LanglandsStatement.GrassmannianPoint

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {x : testScheme (CommAlgCat.of k k) ⟶ X}

/-- A point over a rational one is over a constant tuple. -/
theorem points_eq_constantPoint {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
    {A : GrassmannianPoint X G (Fin 1) (CommAlgCat.of k k)} (hx : A.points 0 = x) (i : Fin 1) :
    A.points i = constantPoint (ratPoint x) (CommAlgCat.of k k) := by
  rw [Subsingleton.elim i 0, hx, ← testHom_ofId_comp, show CommAlgCat.ofHom
    (Algebra.ofId k (CommAlgCat.of k k)) = 𝟙 _ from CommAlgCat.hom_ext (Subsingleton.elim _ _),
    PuncturedDiscData.testHom_id]
  exact (Category.id_comp x).symm

/-- The disc around one point has one point. -/
instance uniqueTupleDiscPoints (p : Fin 1 → (testScheme (CommAlgCat.of k k) ⟶ X)) :
    Unique (tupleDisc p ∅).points where
  default := ⟨p 0, by simp [tupleDisc]⟩
  uniq := fun ⟨q, hq⟩ => by
    have h : p 0 = q := by simpa [tupleDisc] using hq
    exact Subtype.ext h.symm

variable [IsAlgClosed k] [CharZero k] [Algebra.FinitePresentation k H] {Λ : Type u} [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (P : HopfAlgebra.BorelTorus k H Λ)

/-- The class of a point over a rational one, on the disc with a uniformiser as its coordinate. -/
def fibreClass {t : X.left.presheaf.stalk (ratPointImage (ratPoint x))}
    (ht : IsUniformizerAt (ratPoint x) t)
    (A : GrassmannianPoint X (hopfGroup k H) (Fin 1) (CommAlgCat.of k k))
    (hA : ∀ i, A.points i = constantPoint (ratPoint x) (CommAlgCat.of k k)) :=
  A.2.pullback
    (testHom (CommAlgCat.ofHom
      (functionsEquiv (D := tupleDisc A.points ∅) ht (hA 0) (by simp)).toAlgHom :))
    (testHom (CommAlgCat.ofHom
      (puncturedFunctionsEquiv (D := tupleDisc A.points ∅) ht (hA 0) (by simp)).toAlgHom :))
    (by
      rw [← PuncturedDiscData.testHom_comp, ← PuncturedDiscData.testHom_comp]
      exact congrArg testHom (CommAlgCat.hom_ext (puncturedFunctionsEquiv_comp_puncture
        (D := tupleDisc A.points ∅) ht (hA 0) (by simp))))

/-- **The relative position of a loop** is the cocharacter of its arc orbit. -/
theorem exists_loop_hasPosition_iff {t : X.left.presheaf.stalk (ratPointImage (ratPoint x))}
    (ht : IsUniformizerAt (ratPoint x) t)
    (A : GrassmannianPoint X (hopfGroup k H) (Fin 1) (CommAlgCat.of k k)) (hx : A.points 0 = x) :
    ∃ g : LoopGroup k H k,
      fibreClass ht A (points_eq_constantPoint hx) =
        loopTorsorClass k H (CommAlgCat.of k k) g ∧
      ∀ l : Λ →+ ℤ, A.HasPosition (𝟙 _) P l ↔
        loopQuotientPoint k H (CommAlgCat.of k k) g ∈ P.arcOrbit l := by
  let hA := points_eq_constantPoint hx
  obtain ⟨c, hc⟩ := exists_loop A
  let φ := functionsEquiv (D := tupleDisc A.points ∅) ht (hA 0) (by simp)
  let ψ := puncturedFunctionsEquiv (D := tupleDisc A.points ∅) ht (hA 0) (by simp)
  have h : ∀ r, ψ ((tupleRestriction A.points).hom r) =
      LaurentSeries.ofPowerSeriesAlgHom k k (φ r) :=
    DFunLike.congr_fun (puncturedFunctionsEquiv_comp_puncture
      (D := tupleDisc A.points ∅) ht (hA 0) (by simp))
  refine ⟨(testPointsEquiv ψ c)⁻¹, ?_, fun l =>
    (hasPosition_iff_doubleCoset P A.map_id h hc l).trans ?_⟩
  · rw [fibreClass, hc, pullback_toClass_ofSection, loopTorsorClass, inv_inv]
    refine congrArg (fun s => (ofSection _ s).toClass) (Eq.symm ?_)
    exact (algHomEquivSpec_comp ψ.toAlgHom (algHomEquivSpec.symm c)).trans
      (congrArg (_ ≫ ·) (algHomEquivSpec.apply_symm_apply c))
  · rw [FurtherNotions.SchubertVariety.loopTranslation_self]
    constructor
    · rintro ⟨a, b, hab⟩
      refine ⟨a, loopQuotientPoint_ground_eq_iff.2 ⟨b, ?_⟩⟩
      rw [hab]
      group
    · rintro ⟨a, ha⟩
      obtain ⟨b, hb⟩ := loopQuotientPoint_ground_eq_iff.1 ha
      exact ⟨a, b, by rw [hb]; group⟩

end LanglandsStatement.GrassmannianPoint

end
