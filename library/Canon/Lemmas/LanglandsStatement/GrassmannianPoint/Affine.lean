import Canon.LanglandsStatement.Hecke.Local
import Canon.LanglandsStatement.SatakeFunctor.GrassmannianPoint
import Canon.Lemmas.ClassicalLanglands.CurveBridge.Places
import Canon.Lemmas.ClassicalLanglands.FormalDiscAtPoint.Laurent
import Canon.Lemmas.SatakeTheory.PointFibre.Charts

/-!
# The fibre of the Grassmannian at a rational point

Over the constant tuple at a rational point of a smooth projective curve the points of the
Beilinson–Drinfeld Grassmannian are those of the affine Grassmannian, in a uniformiser.

## Main results

* `LanglandsStatement.GrassmannianPoint.exists_equiv_torsorGrassmannian`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands SatakeTheory.PointFibre

namespace LanglandsStatement.GrassmannianPoint

section Torsor

variable {B : Scheme.{u}} {G : Over B} [GrpObj G] {U Y U' Y' : Over B} {j : U ⟶ Y} {j' : U' ⟶ Y'}

/-- Inverse image of classes along isomorphisms is bijective. -/
theorem pullback_bijective_of_isIso (f : Y' ⟶ Y) (g : U' ⟶ U) [IsIso f] [IsIso g]
    (w : g ≫ j = j' ≫ f) :
    Function.Bijective fun c : TrivialisedTorsor.Class G j => c.pullback f g w := by
  have w' : inv g ≫ j' = j ≫ inv f := by
    rw [IsIso.inv_comp_eq, ← Category.assoc, w, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  refine Function.bijective_iff_has_inverse.2 ⟨fun c => c.pullback (inv f) (inv g) w',
    fun c => ?_, fun c => ?_⟩
  · exact (c.pullback_eq_pullback_pullback w w' (IsIso.inv_hom_id f).symm (IsIso.inv_hom_id g).symm
      (by simp)).symm.trans (c.pullback_id _)
  · exact (c.pullback_eq_pullback_pullback w' w (IsIso.hom_inv_id f).symm (IsIso.hom_inv_id g).symm
      (by simp)).symm.trans (c.pullback_id _)

end Torsor

variable {k : Type u} [Field k] [IsAlgClosed k] {X G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  [IsSmoothProjectiveCurve X.hom] {I : Type} [Unique I]

variable {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage x)} (ht : IsUniformizerAt x t) {R S : CommAlgCat.{u} k}
  {y : I → (testScheme R ⟶ X)} (hy : ∀ i, y i = constantPoint x R)
  {z : I → (testScheme S ⟶ X)} (hz : ∀ i, z i = constantPoint x S)

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- There is one point in a constant tuple. -/
@[reducible] def uniquePoint : Unique {p // p ∈ (tupleDisc y ∅).points} where
  default := ⟨y default, (Set.Finite.mem_toFinset _).2 ⟨default, trivial, rfl⟩⟩
  uniq := fun ⟨p, hp⟩ => Subtype.ext (by
    obtain ⟨i, -, rfl⟩ := (Set.Finite.mem_toFinset _).1 hp
    exact congrArg y (Unique.eq_default i))

/-- The chart of the disc. -/
def chart : discOver k R ⟶ tupleDiscScheme y ∅ :=
  letI := uniquePoint (y := y)
  discChart (D := tupleDisc y ∅) ht (hy default) (by simp)

/-- The chart of the punctured disc. -/
def offChart : puncturedDiscOver k R ⟶ tupleDiscScheme y Set.univ :=
  letI := uniquePoint (y := y)
  puncturedChart (D := tupleDisc y ∅) ht (hy default) (by simp)

instance : IsIso (chart ht hy) :=
  letI := uniquePoint (y := y)
  isIso_algHomEquivSpec (functionsEquiv (D := tupleDisc y ∅) ht (hy default) (by simp))

instance : IsIso (offChart ht hy) :=
  letI := uniquePoint (y := y)
  isIso_algHomEquivSpec (puncturedFunctionsEquiv (D := tupleDisc y ∅) ht (hy default) (by simp))

/-- The charts commute with the inclusions. -/
theorem offChart_puncture :
    offChart ht hy ≫ tuplePuncture y = puncturedDiscInclusion k R ≫ chart ht hy :=
  letI := uniquePoint (y := y)
  puncturedChart_puncture (D := tupleDisc y ∅) ht (hy default) (by simp)

/-- The charts are natural. -/
theorem chart_naturality (f : R ⟶ S) (h : ∀ i, z i = testHom f ≫ y i) :
    chart ht hz ≫ tupleDiscMap f h ∅ = discOverMap f ≫ chart ht hy :=
  letI := uniquePoint (y := y)
  letI := uniquePoint (y := z)
  discChart_naturality (D := tupleDisc y ∅) (E := tupleDisc z ∅) ht (hy default) (by simp)
    (hz default) (by simp) (tupleDiscHom f h subset_rfl)

/-- The charts of the punctured discs are natural. -/
theorem offChart_naturality (f : R ⟶ S) (h : ∀ i, z i = testHom f ≫ y i) :
    offChart ht hz ≫ tupleDiscMap f h Set.univ = puncturedDiscOverMap f ≫ offChart ht hy :=
  letI := uniquePoint (y := y)
  letI := uniquePoint (y := z)
  puncturedChart_naturality (D := tupleDisc y ∅) (E := tupleDisc z ∅) ht (hy default) (by simp)
    (hz default) (by simp) (tupleDiscHom f h subset_rfl) (tupleDiscHom f h subset_rfl) rfl

/-- The point of the affine Grassmannian under a point over a rational one. -/
def fibreClass (A : GrassmannianPoint X G I R) (hA : ∀ i, A.points i = constantPoint x R) :
    (torsorGrassmannian G).obj R :=
  A.bundle.pullback (chart ht hA) (offChart ht hA) (offChart_puncture ht hA)

/-- It determines the point. -/
theorem fibreClass_injective {A B : GrassmannianPoint X G I R}
    {hA : ∀ i, A.points i = constantPoint x R} {hB : ∀ i, B.points i = constantPoint x R}
    (h : fibreClass ht A hA = fibreClass ht B hB) : A = B := by
  obtain ⟨y, c⟩ := A
  obtain ⟨z, d⟩ := B
  obtain rfl : y = z := funext fun i => (hA i).trans (hB i).symm
  obtain rfl := (pullback_bijective_of_isIso (chart ht hA) (offChart ht hA)
    (offChart_puncture ht hA)).1 h
  rfl

include hy in
/-- Every point of the affine Grassmannian arises. -/
theorem exists_fibreClass_eq (c : (torsorGrassmannian G).obj R) :
    ∃ (A : GrassmannianPoint X G I R) (hA : ∀ i, A.points i = constantPoint x R),
      fibreClass ht A hA = c :=
  ((pullback_bijective_of_isIso (chart ht hy) (offChart ht hy) (offChart_puncture ht hy)).2 c).elim
    fun c h => ⟨⟨y, c⟩, hy, h⟩

/-- It is natural in maps of algebras. -/
theorem fibreClass_map {A : GrassmannianPoint X G I R}
    {hA : ∀ i, A.points i = constantPoint x R}
    (f : R ⟶ S) (hB : ∀ i, (A.map f).points i = constantPoint x S) :
    fibreClass ht (A.map f) hB = (torsorGrassmannian G).map f (fibreClass ht A hA) :=
  (A.bundle.pullback_eq_pullback_pullback (tupleDiscMap_puncture f fun _ => rfl)
    (offChart_puncture ht hB) (chart_naturality ht hA hB f fun _ => rfl).symm
      (offChart_naturality ht hA hB f fun _ => rfl).symm (by
        rw [Category.assoc, offChart_puncture, ← Category.assoc, puncturedDiscOverMap_comp,
          Category.assoc])).symm.trans (A.bundle.pullback_eq_pullback_pullback
            (offChart_puncture ht hA) (puncturedDiscOverMap_comp f) rfl rfl _)

/-- **The fibre at a rational point** is the affine Grassmannian. -/
theorem exists_equiv_torsorGrassmannian (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) :
    ∃ Φ : ∀ R : CommAlgCat.{u} k, {A : GrassmannianPoint X G I R //
        ∀ i, A.points i = constantPoint x R} ≃ (torsorGrassmannian G).obj R,
      ∀ (R S : CommAlgCat.{u} k) (f : R ⟶ S) A B, B.1 = A.1.map f →
        Φ S B = (torsorGrassmannian G).map f (Φ R A) := by
  have := CurveBridge.isIntegral X.hom
  have := CurveBridge.isDiscreteValuationRing_stalk X.hom (isClosed_singleton_ratPointImage x)
  obtain ⟨t, ht⟩ := exists_isUniformizerAt x
  refine ⟨fun R => Equiv.ofBijective (fun A => fibreClass ht A.1 A.2)
    ⟨fun A B h => Subtype.ext (fibreClass_injective ht h), fun c => ?_⟩, fun R S f => ?_⟩
  · obtain ⟨A, hA, h⟩ := exists_fibreClass_eq (I := I) ht (fun _ => rfl) c
    exact ⟨⟨A, hA⟩, h⟩
  · rintro ⟨A, hA⟩ ⟨_, hB⟩ rfl
    exact fibreClass_map ht f hB

end LanglandsStatement.GrassmannianPoint
