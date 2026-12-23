/-
The central functor of the linear Gray category of words over a trivial algebroid.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.BraidedLift
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.Trivial
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.WordCentre

/-!
# The corner of the linear Gray category of words

A central functor to a linear Gray monoid gives one to the linear Gray category of words of free
left modules.  If one of the algebroids is trivial, the values at the unit are a morphism of linear
Gray categories with central functors from the corner of words over it.

## Main definitions

* `Algebroid.wordCentralCat hA hG hs J`: the linear Gray category of words with its central functor.
* `Algebroid.cornerHom hA hG hs J he`: the values at the unit.
-/

universe w u v₁ u₁

open CategoryTheory Bicategory HigherFusion MonoidalCategory

namespace FurtherProofs.MultifusionClassification

variable {k : Type w} [Field k] {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] [BraidedCategory E]

namespace Algebroid

open ModuleHom

variable {D : LinearGrayCat.{w, u} k (Fin 1)} {ι : Type} {G : ι → Type u}
  {A : ∀ i, Algebroid D (G i)} (hA : ∀ i, (A i).IsCoherent) (hG : ∀ i, Nonempty (G i))
  (hs : ∀ i, (A i).IsSplit) (J : D.CentralFunctor E)

/-- The linear Gray category of words with its central functor. -/
def wordCentralCat : CentralCat.{w, u} k ι E :=
  ⟨wordGray hA hG hs, restrictCentral J.lift (wordCore hA hG hs).toCentralFunctor⟩

variable {o : ι} {e : G o} (he : (A o).IsTrivial e)

/-- The values at the unit. -/
def cornerFunctor : (wordGray hA hG hs).reindex (fun _ : Fin 1 => o) ⟶ D :=
  (unitValueFunctor hA hG hs he).comp (ofCorner D)

/-- The value at the unit of a left multiplication. -/
theorem arr_cornerFunctor_leftTrans (c : D.CentralEnd) :
    mapArr ((cornerFunctor hA hG hs he).fn 0 0) (arr (B := (wordGray hA hG hs).hom o o)
      ((leftFunctor hA (words hA hG hs) o).obj c)) = arr (c.app 0) :=
  (arr_actRight D _ (c.app 0)).trans ((congrArg (rightArr D · (arr (c.app 0)))
    (he.value_eq (e, D.unit 0) e)).trans (rightArr_unit D _))

/-- The value at the unit of a map of left multiplications. -/
theorem mapFun_cornerFunctor_leftFunctor {c c' : D.CentralEnd} (f : c ⟶ c') :
    Cells.mapFun ((cornerFunctor hA hG hs he).fn 0 0) (Cells.cell (B := (wordGray hA hG hs).hom o o)
      ((leftFunctor hA (words hA hG hs) o).map f)) = Cells.cell (f.app 0) := by
  refine (valueAt_leftFunctor f (e, D.unit 0) e).trans ?_
  rw [he.value_eq]
  exact Cells.tensorRight_unit D _

/-- The half-braidings of a central endomorphism with the unit are trivial. -/
theorem cell_halfBraiding_eq_one (c : D.CentralEnd) {x : D.hom 0 0} (h : x = D.unit 0) :
    Cells.cell (c.halfBraiding x).hom = 1 := by
  subst h
  exact (cell_of_cell ((CentralEnd.cell_halfBraiding_unit c 0).trans
    (cell_id (c.app 0)).symm)).trans (Cells.cell_id _)

include he in
/-- Over a trivial algebroid the half-braidings of the unit are trivial. -/
theorem IsTrivial.cell_halfIso_inv (c : D.CentralEnd) {X : modules (hA o)} (hX : X.2 = D.unit 0) :
    Cells.cell (halfIso c (hA o) X).inv = 1 := by
  have h₀ : leftEnd c (hA o) X = rightEnd c (hA o) X := by
    refine he.hom_ext (eq_of_arr (Eq.trans (b := arr (c.app 0))
      ((arr_actRight D _ (c.app 0)).trans ?_)
      ((congrArg (leftArr D _) (arr_actLeft D X.2 (c.app 0))).trans ?_).symm))
    · exact (congrArg (rightArr D · (arr (c.app 0))) ((he.value_eq X e).trans hX)).trans
        (rightArr_unit D _)
    · rw [he.eq X.1, he.obj, hX, leftArr_unit, leftArr_unit]
  have h : Cells.cell (halfIso c (hA o) X).hom = 1 := by
    refine Eq.trans ?_ (Cells.cell_eqToHom h₀)
    refine congrArg _ (ext_valueFun (hA o) fun g => ?_)
    refine (cell_halfApp c (hA o) X g).trans ((cell_halfBraiding_eq_one c
      ((he.value_eq X g).trans hX)).trans ?_)
    exact ((congrArg _ (Cells.cell_eqToHom h₀)).trans (map_one _)).symm
  have h' := cell_hom_mul_inv (halfIso c (hA o) X)
  rwa [h, one_mul] at h'

/-- The value at the unit of a half-braiding. -/
theorem mapFun_cornerFunctor_leftHalf (c : D.CentralEnd) (U : (wordGray hA hG hs).hom o o) :
    Cells.mapFun ((cornerFunctor hA hG hs he).fn 0 0) (Cells.cell
      (leftHalf (P := words hA hG hs) c U.2).hom) =
        Cells.cell (c.halfBraiding ((cornerFunctor hA hG hs he).obj 0 0 U)).hom := by
  let X : (moduleFamily hA).hom o := (e, D.unit 0)
  have h := (multiplier hA c).cell_halfApp U.1 X
  have h' : Cells.cell ((multiplier hA c).iso X).inv = 1 := he.cell_halfIso_inv hA c (X := X) rfl
  rw [h', map_one, mul_one] at h
  exact (congrArg (Cells.mapFun (valueFun (hA o) e)) h).trans (cell_halfApp c (hA o) _ e)

/-- The comparison of the central functor of words with the unit. -/
theorem cell_unitIso_word (i : ι) :
    Cells.cell (Cells.unitIso (wordCentralCat hA hG hs J).central i).hom =
      Cells.cell ((leftFunctor hA (words hA hG hs) i).map (Functor.LaxMonoidal.ε J.lift)) := by
  refine (Cells.cell_comp (leftUnit hA (words hA hG hs) i).hom
    ((leftFunctor hA (words hA hG hs) i).map (Functor.LaxMonoidal.ε J.lift))).trans ?_
  rw [cell_leftUnit, one_mul]

/-- The comparison of the central functor of words with tensor products. -/
theorem cell_mulIso_word (i : ι) (x x' : E) :
    Cells.cell (Cells.mulIso (wordCentralCat hA hG hs J).central i x x').hom =
      Cells.cell ((leftFunctor hA (words hA hG hs) i).map (Functor.LaxMonoidal.μ J.lift x x')) := by
  refine (Cells.cell_comp (leftMultiplicative hA (words hA hG hs) i (J.lift.obj x)
    (J.lift.obj x')).hom ((leftFunctor hA (words hA hG hs) i).map
      (Functor.LaxMonoidal.μ J.lift x x'))).trans ?_
  rw [cell_leftMultiplicative, one_mul]

/-- The values at the unit of the central functor. -/
theorem endMap_cornerFunctor (i : Fin 1) (x : E) : ((cornerFunctor hA hG hs he).endMap i).obj
    (((wordCentralCat hA hG hs J).reindex fun _ : Fin 1 => o).central.fn i |>.obj x) =
      (J.fn i).obj x := by
  obtain rfl : i = 0 := Subsingleton.elim _ _
  exact eq_of_arr ((arr_endMap _ _).trans
    (arr_cornerFunctor_leftTrans hA hG hs he (J.lift.obj x)))

/-- A computation in a monoid. -/
private theorem mul_eq_mul_of_eq_one {M : Type*} [Monoid M] {a b c d : M} (hb : b = 1) (hc : c = 1)
    (h : a = d) : a * b = c * d := by rw [hb, hc, mul_one, one_mul, h]

/-- **The values at the unit**, as a morphism of linear Gray categories with central functors. -/
def cornerHom : (wordCentralCat hA hG hs J).reindex (fun _ : Fin 1 => o) ⟶ ⟨D, J⟩ :=
  have one (i x) := Cells.cell_eqToHom (endMap_cornerFunctor hA hG hs J he i x)
  Cells.centralHom (X := (wordCentralCat hA hG hs J).reindex (fun _ : Fin 1 => o)) (Y := ⟨D, J⟩)
    (cornerFunctor hA hG hs he) (fun i x => eqToIso (endMap_cornerFunctor hA hG hs J he i x))
    (fun i x x' a => mul_eq_mul_of_eq_one (one i x') (one i x) (by
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact mapFun_cornerFunctor_leftFunctor hA hG hs he (J.lift.map a)))
    (fun i => by
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact ((congrArg (_ * ·) (one 0 _)).trans (mul_one _)).trans ((congrArg _
        (cell_unitIso_word hA hG hs J o)).trans (mapFun_cornerFunctor_leftFunctor hA hG hs he _)))
    (fun i x x' => mul_eq_mul_of_eq_one (one i _) ((congrArg₂ (· * ·)
      ((congrArg _ (one i x)).trans (map_one _)) ((congrArg _ (one i x')).trans (map_one _))).trans
        (one_mul _)) (by
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact (congrArg _ (cell_mulIso_word hA hG hs J o x x')).trans
        (mapFun_cornerFunctor_leftFunctor hA hG hs he _)))
    (fun x i j U => mul_eq_mul_of_eq_one ((congrArg _ (one j x)).trans (map_one _))
      ((congrArg _ (one i x)).trans (map_one _)) (by
      obtain rfl : i = 0 := Subsingleton.elim _ _
      obtain rfl : j = 0 := Subsingleton.elim _ _
      exact mapFun_cornerFunctor_leftHalf hA hG hs he (J.obj x) U))

end Algebroid

end FurtherProofs.MultifusionClassification
