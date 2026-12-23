import Canon.Lemmas.DerivedGeometry.QCohSeparatePoints
import Canon.Lemmas.FurtherNotions.MovingPoints.AffineLine
import Canon.Lemmas.SatakeTheory.GlobalPoints
import Canon.Lemmas.SatakeTheory.Tori.Characters.DistinctFibre
import Canon.Lemmas.SatakeTheory.Tori.Characters.LabelPowers

/-!
# Tuples of rational points and diagonals

The diagonals act on the points of `(X^ι)_dR` given by tuples of rational points of `X`.  Over a
field different tuples give different points, so restriction of crystals from `X × X` to the
diagonal is not injective if `X` has two rational points, as the affine line does.

## Main results

* `SatakeTheory.Tori.rationalTuple_tuplesDiagonal`: the diagonals;
* `SatakeTheory.Tori.rationalTuple_app_ne`: different tuples;
* `SatakeTheory.Tori.not_injective_tuplesDiagonal`: restriction to diagonals;
* `SatakeTheory.Tori.not_injective_labelPower`: the same with independent values at the labels;
* `SatakeTheory.Tori.exists_rationalPoint_ne`: points of the affine line.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits Simplicial Opposite DerivedGeometry InfinityCat
  LanglandsStatement

noncomputable section

namespace SatakeTheory.Tori

/-- The diagonals act on tuples of rational points. -/
theorem rationalTuple_tuplesDiagonal {k : Type u} [CommRing k]
    {X : Over (Spec (CommRingCat.of k))} {ι κ : Type u}
    (x : κ → (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)) (φ : ι → κ) :
    rationalTuple x ≫ tuplesDiagonal X φ = rationalTuple (x ∘ φ) := by
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext (pullback.hom_ext ?_ ?_))
  · exact (Category.assoc _ _ _).trans ((congrArg (Prestack.Hom.points (rationalTuple x) ≫ ·)
      (elementsOverMap_fst _ _)).trans ((pullback.lift_fst _ _ _).trans
        (pullback.lift_fst _ _ _).symm))
  · refine (Category.assoc _ _ _).trans ((congrArg (Prestack.Hom.points (rationalTuple x) ≫ ·)
      (elementsOverMap_snd _ _)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pullback.lift_snd _ _ _)).trans
      (Eq.trans ?_ (pullback.lift_snd _ _ _).symm))
    rfl

/-- Over a field, different tuples of rational points give different points of `(X^ι)_dR` at every
algebra whose reduced components are not zero. -/
theorem rationalTuple_app_ne {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
    {ι : Type u} {x y : ι → (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)} (h : x ≠ y)
    (A : (animatedAlgebras k) _⦋0⦌)
    [Nontrivial (((animatedAlgebras.reducedPiZero k).app _ A).obj 0)] :
    (Prestack.Hom.points (rationalTuple x)).app _ A ≠
      (Prestack.Hom.points (rationalTuple y)).app _ A := by
  refine fun e => h (funext fun i => ?_)
  let R : CommAlgCat.{u} k := ((animatedAlgebras.reducedPiZero k).app _ A).obj 0
  have key : ∀ z : ι → (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X),
      (pullback.snd (animatedAlgebras.reducedPiZero k)
        (nerveMap (CategoryOfElements.π (tupleFunctor X ι)))).app (op ⦋0⦌)
          ((Prestack.Hom.points (rationalTuple z)).app _ A) =
        (nerveMap (rationalElements z)).app _ ((animatedAlgebras.reducedPiZero k).app _ A) :=
    fun z => ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_snd
      (f := animatedAlgebras.reducedPiZero k)
      (g := nerveMap (CategoryOfElements.π (tupleFunctor X ι))) (𝟙 _) _ _) (op ⦋0⦌)) A
  have h' := congrArg (fun c : ComposableArrows (tupleFunctor X ι).Elements 0 => c.obj 0)
    ((key x).symm.trans ((congrArg _ e).trans (key y)))
  have h'' := congrFun (congrArg ULift.down (eq_of_heq (Sigma.mk.inj
    (show (rationalElements x).obj R = (rationalElements y).obj R from h')).2)) i
  let f : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of k) :=
    (Over.mkIdTerminal.from (unop (specOver.obj R))).left
  have hf : f = Spec.map (CommRingCat.ofHom (algebraMap k R)) :=
    (Category.comp_id _).symm.trans (Over.w (Over.mkIdTerminal.from (unop (specOver.obj R))))
  obtain ⟨_, _⟩ : Flat f ∧ Surjective f := hf ▸ (flat_and_surjective_SpecMap_iff _).2
    (RingHom.faithfullyFlat_algebraMap_iff.2 inferInstance)
  have : Epi f := Flat.epi_of_flat_of_surjective f
  exact Over.OverMorphism.ext ((cancel_epi f).1 (congrArg CommaMorphism.left h''))

/-- **Restriction of crystals to a diagonal is not injective** if `X` has two rational points. -/
theorem not_injective_tuplesDiagonal {X : Over (Spec (CommRingCat.of ℚ))}
    {x y : Over.mk (𝟙 (Spec (CommRingCat.of ℚ))) ⟶ X} (h : x ≠ y) {ι κ : Type} (φ : ι → κ) {i j : ι}
    (hij : j ≠ i) (hφ : φ i = φ j) :
    ¬ Function.Injective ((Prestack.underlyingPullback (tuplesDiagonal X φ)).app (op ⦋0⦌)) := by
  classical
  let z : ι → (Over.mk (𝟙 (Spec (CommRingCat.of ℚ))) ⟶ X) := fun l => if l = i then x else y
  let A := (toAnimated ℚ).app _ (algebraVertex (groundSemifree ℚ))
  have hA : Nontrivial (((animatedAlgebras.reducedPiZero ℚ).app _ A).obj 0) :=
    (SatakeTheory.GlobalPoints.isField_ground ℚ).nontrivial
  have value : ∀ l, (Prestack.Hom.points (tuplesDiagonal X fun _ : Unit => l)).app _
      ((Prestack.Hom.points (rationalTuple z)).app _ A) =
        (Prestack.Hom.points (rationalTuple fun _ : Unit => z l)).app _ A := fun l =>
    congrArg (fun m => (Prestack.Hom.points m).app _ A) (rationalTuple_tuplesDiagonal z fun _ => l)
  refine Prestack.not_injective_underlyingPullback (tuplesDiagonal X φ)
    (p := tuplesDiagonal X fun _ : Unit => i) (q := tuplesDiagonal X fun _ : Unit => j) ?_
    ((Prestack.dgPointsMap (rationalTuple z)).app _ (Prestack.groundPoint ℚ)) rfl fun e => ?_
  · rw [← tuplesDiagonal_comp, ← tuplesDiagonal_comp]
    exact congrArg (tuplesDiagonal X) (funext fun _ => hφ)
  · refine rationalTuple_app_ne (x := fun _ : Unit => x) (y := fun _ => y)
      (fun e => h (congrFun e ())) A ?_
    have hi := value i
    have hj := value j
    rw [show z i = x from if_pos rfl] at hi
    rw [show z j = y from if_neg hij] at hj
    exact hi.symm.trans (e.trans hj)

/-- If `V` has two points, then the sheaves on the tuples with independent values in `V` at the labels
do not restrict injectively to a diagonal. -/
theorem not_injective_labelPower {X : Over (Spec (CommRingCat.of ℚ))}
    (s : Over.mk (𝟙 (Spec (CommRingCat.of ℚ))) ⟶ X) {V : Prestack ℚ} {v w : Prestack.point ℚ ⟶ V}
    (h : (Prestack.Hom.points v).app (op ⦋0⦌)
        ((toAnimated ℚ).app _ (algebraVertex (groundSemifree ℚ))) ≠
      (Prestack.Hom.points w).app _ ((toAnimated ℚ).app _ (algebraVertex (groundSemifree ℚ))))
    {ι κ : Type} (φ : ι → κ) {i j : ι} (hij : j ≠ i) (hφ : φ i = φ j) :
    ¬ Function.Injective ((Prestack.underlyingPullback
      (Prestack.prod.map (labelPower.change V φ) (tuplesDiagonal X φ))).app (op ⦋0⦌)) := by
  classical
  let d := Prestack.prod.map (labelPower.change V φ) (tuplesDiagonal X φ)
  let value (l : ι) : Prestack.prod (labelPower ι V) (tuplesDeRham X ι) ⟶ V :=
    Prestack.prod.fst _ _ ≫ labelPower.eval V l
  have hd (l : ι) : d ≫ value l = Prestack.prod.fst _ _ ≫ labelPower.eval V (φ l) := by
    have e : d ≫ Prestack.prod.fst _ _ = Prestack.prod.fst _ _ ≫ labelPower.change V φ :=
      ObjectProperty.hom_ext _ (Over.OverMorphism.ext (pullback.lift_fst _ _ _))
    rw [← Category.assoc, e, Category.assoc, labelPower.change_eval]
  let p (l : ι) : Prestack.point ℚ ⟶ V := if l = i then v else w
  let t : Prestack.point ℚ ⟶ Prestack.prod (labelPower ι V) (tuplesDeRham X ι) :=
    Prestack.prod.lift (labelPower.lift p) (rationalTuple fun _ => s)
  have ht (l : ι) : t ≫ value l = p l := by
    have e : t ≫ Prestack.prod.fst _ _ = labelPower.lift p :=
      ObjectProperty.hom_ext _ (Over.OverMorphism.ext (pullback.lift_fst _ _ _))
    rw [← Category.assoc, e, labelPower.lift_comp_eval]
  refine Prestack.not_injective_underlyingPullback d (p := value i) (q := value j)
    ((hd i).trans ((congrArg (fun l => _ ≫ labelPower.eval V l) hφ).trans (hd j).symm))
    ((Prestack.dgPointsMap t).app _ (Prestack.groundPoint ℚ)) rfl fun e => h ?_
  have hi := congrArg (fun m => (Prestack.Hom.points m).app (op ⦋0⦌)
    ((toAnimated ℚ).app _ (algebraVertex (groundSemifree ℚ)))) ((ht i).trans (if_pos rfl))
  have hj := congrArg (fun m => (Prestack.Hom.points m).app (op ⦋0⦌)
    ((toAnimated ℚ).app _ (algebraVertex (groundSemifree ℚ)))) ((ht j).trans (if_neg hij))
  exact hi.symm.trans (e.trans hj)

/-- The affine line over a field has two rational points. -/
theorem exists_rationalPoint_ne (k : Type u) [Field k] :
    ∃ x y : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ ClassicalLanglands.affineLine k, x ≠ y := by
  let s : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶
      (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k)) :=
    Over.homMk (𝟙 (Spec (CommRingCat.of k))) ((Category.id_comp _).trans (Spec.map_id _))
  refine ⟨s ≫ ClassicalLanglands.linePoint (0 : k), s ≫ ClassicalLanglands.linePoint (1 : k),
    fun h => zero_ne_one (α := k) ((ClassicalLanglands.bijective_linePoint (R := CommAlgCat.of k k)).1
      (Over.OverMorphism.ext ?_))⟩
  exact (Category.id_comp _).symm.trans ((congrArg (fun f => f.left) h).trans (Category.id_comp _))

end SatakeTheory.Tori

end
