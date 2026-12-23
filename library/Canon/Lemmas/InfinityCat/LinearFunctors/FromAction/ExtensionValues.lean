import Canon.Lemmas.InfinityCat.FamilySheaves.MemberTransfer
import Canon.Lemmas.InfinityCat.LinearFunctors.ArrowsInto
import Canon.Lemmas.InfinityCat.LinearFunctors.FromAction.FibredEval
import Canon.Lemmas.InfinityCat.LinearFunctors.FromAction.Points

/-!
# The extension of a family along `γ`

A coCartesian fibration `P` over `Δᵒᵖ × [1]` has an extension along `γ` to `LM^⊗`, whose fibre over
an object consists of the coCartesian sections of `P` over the arrows from this object to values of
`γ`.  If `P` satisfies the Segal condition, such a section is given by its values at the points of
the object, and the extension satisfies the Segal condition.

## Main definitions and results

* `InfinityCat.valuesOver`: the family over the arrows to values of a functor.
* `InfinityCat.LeftModuleApproximation.isEquivalence_pi_lift_fibredEval_of_points`
* `InfinityCat.LeftModuleApproximation.exists_isEquivalence_pi_lift_fibredSections`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat.DetectedFunctors (toCommaFiber isFibered_comma_fst)
open InfinityCat.KanExtension (isEquivalence_pi_lift_equiv)

attribute [local instance] uliftCategory

noncomputable section

namespace InfinityCat

section

variable {O J Q : Type u} [Category.{0} O] [Category.{0} J] [Category.{0} Q] {γ : J ⥤ O}
  {E : SSet.{u}} {P : E ⟶ nerve J}

variable (γ P) in
/-- The base change of a family along the targets of the arrows to the values of `γ`. -/
abbrev valuesOver : pullback P (nerveMap (Comma.snd (𝟭 O) γ)) ⟶ nerve (Comma (𝟭 O) γ) :=
  pullback.snd _ _

/-- Descent for the arrows from an object to the values of `γ`, as a fibre category. -/
theorem descends_toCommaFiber (hP : IsCoCartesianFibration P) {x : O} {d : Q ⥤ StructuredArrow x γ}
    (h : MarkedPair.Descends P (nerveMap (StructuredArrow.proj x γ)) (nerveMap d)) :
    MarkedPair.Descends (valuesOver γ P) (nerveMap Functor.Fiber.fiberInclusion)
      (nerveMap (d ⋙ toCommaFiber γ x)) := by
  have sq := IsPullback.of_hasPullback P (nerveMap (Comma.snd (𝟭 O) γ))
  let a : nerve (StructuredArrow x γ) ⟶ nerve ((Comma.fst (𝟭 O) γ).Fiber x) :=
    nerveMap (toCommaFiber γ x)
  have ha : IsEquivalence a := CoherentNerve.isEquivalence_nerveMap (toCommaFiber γ x).asEquivalence
  have e : a ≫ nerveMap Functor.Fiber.fiberInclusion ≫ nerveMap (Comma.snd (𝟭 O) γ) =
    nerveMap (StructuredArrow.proj x γ) := rfl
  rw [← e] at h
  have h₁ := (MarkedPair.descends_of_isEquivalence hP (nerveMap
    Functor.Fiber.fiberInclusion ≫ nerveMap (Comma.snd (𝟭 O) γ)) ha).comp h
  have h₂ := MarkedPair.Descends.of_isPullback sq hP h₁
  exact h₂

end

namespace LeftModuleApproximation

/-- A finite set, as a discrete category in a larger universe. -/
instance (n : ℕ) : IsDiscrete (ULift.{u} (Discrete (Fin n))) where
  subsingleton x y := inferInstanceAs (Subsingleton (x.down ⟶ y.down))
  eq_of_hom {x y} f :=
    ULift.ext _ _ (Discrete.ext (Discrete.eq_of_hom (X := x.down) (Y := y.down) f))

variable {E : SSet.{u}} {P : E ⟶ nerve (ULift.{u} (SimplexCategoryᵒᵖ × Fin 2))}
  (hP : IsCoCartesianFibration P) (hS : HasSegalFibres P)

include hP hS

/-- **The values of the extension of a family along `γ`** are given by those at the points. -/
theorem isEquivalence_pi_lift_fibredEval_of_points {x : ULift.{u} LM}
    {d : Fin x.down.n → StructuredArrow x lmGamma.{u}}
    (hd : ∀ i, (lmGamma.obj (d i).right).down.n = 1)
    (hd' : ∀ i j, (ULift.downFunctor.map (d i).hom).toAss.fibre j = [i])
    {y : Fin x.down.n → (nerve (Comma (𝟭 (ULift.{u} LM)) lmGamma.{u})) _⦋0⦌}
    (hy : ∀ i, y i = nerveEquiv.symm ((toCommaFiber lmGamma x).obj (d i)).1)
    (h : ∀ i, (nerveMap (Comma.fst _ _)).app _ (y i) = nerveEquiv.symm x) :
    IsEquivalence (Pi.lift fun i => fibredEval (p := valuesOver lmGamma P) (h i)) := by
  have sq := IsPullback.of_hasPullback P (nerveMap (Comma.snd (𝟭 (ULift.{u} LM)) lmGamma))
  have key := isEquivalence_pi_lift_fibredEval (π := Comma.fst (𝟭 (ULift.{u} LM)) lmGamma)
    (hP.of_isPullback sq).1 (descends_toCommaFiber hP (descends_of_points hd hd' hP hS))
    (y := fun k => y k.down.as) (fun k => hy k.down.as) (fun k => h k.down.as)
  exact isEquivalence_pi_lift_equiv (discreteEquiv.symm.trans Equiv.ulift.symm) key

/-- The value of the extension at a single point. -/
theorem isEquivalence_fibredEval_of_point {z : ULift.{u} LM} (hz : z.down.n = 1)
    {d : StructuredArrow z lmGamma.{u}} (hd : (lmGamma.obj d.right).down.n = 1)
    (hd' : ∀ i j, (ULift.downFunctor.map d.hom).toAss.fibre j = [i])
    {y : (nerve (Comma (𝟭 (ULift.{u} LM)) lmGamma.{u})) _⦋0⦌}
    (hy : y = nerveEquiv.symm ((toCommaFiber lmGamma z).obj d).1)
    (h : (nerveMap (Comma.fst _ _)).app _ y = nerveEquiv.symm z) :
    IsEquivalence (fibredEval (p := valuesOver lmGamma P) h) := by
  have key := isEquivalence_pi_lift_fibredEval_of_points hP hS (fun _ => hd) hd' (fun _ => hy)
    fun _ => h
  have : Unique (Fin z.down.n) := hz ▸ inferInstanceAs (Unique (Fin 1))
  have e := Pi.lift_π (fun _ : Fin z.down.n => fibredEval (p := valuesOver lmGamma P) h) default
  rw [← productUniqueIso_hom] at e
  rw [← e]
  have := key.2.1
  exact key.comp (isEquivalence_of_isIso _)

/-- **The extension of a family along `γ` satisfies the Segal condition.** -/
theorem exists_isEquivalence_pi_lift_fibredSections {x : ULift.{u} LM}
    {z : Fin x.down.n → ULift.{u} LM} (a : ∀ i, x ⟶ z i) (hz : ∀ i, (z i).down.n = 1)
    (ha : ∀ i j, (ULift.downFunctor.map (a i)).toAss.fibre j = [i]) :
    ∃ F : ∀ i, (fibre (fibredSectionsProj (Comma.fst _ _) (valuesOver lmGamma P))
        (nerveEquiv.symm x) : SSet.{u}) ⟶ fibre (fibredSectionsProj (Comma.fst _ _)
          (valuesOver lmGamma P)) (nerveEquiv.symm (z i)),
      (∀ i, IsAssociatedFunctor (fibredSectionsProj _ _) (nerve.edgeMk (a i)) (F i)) ∧
        IsEquivalence (Limits.Pi.lift F) := by
  have sq := IsPullback.of_hasPullback P (nerveMap (Comma.snd (𝟭 (ULift.{u} LM)) lmGamma))
  have : (Comma.fst (𝟭 (ULift.{u} LM)) lmGamma).IsFibered := isFibered_comma_fst lmGamma
  let d' (i) : StructuredArrow (z i) lmGamma :=
    (point (x := z i) ⟨0, (hz i).symm ▸ Nat.one_pos⟩).obj
  let d (i) : StructuredArrow x lmGamma := StructuredArrow.mk (a i ≫ (d' i).hom)
  let φ (i) : ((toCommaFiber lmGamma x).obj (d i)).1 ⟶
      ((toCommaFiber lmGamma (z i)).obj (d' i)).1 :=
    { left := a i
      right := 𝟙 _
      w := ((congrArg (_ ≫ ·) (lmGamma.map_id _)).trans (Category.comp_id _)).symm }
  choose F hF using fun i => IsAssociatedFunctor.exists_of_isCoCartesianFibration
    (isCoCartesianFibration_fibredSections (π := Comma.fst (𝟭 (ULift.{u} LM)) lmGamma)
      (hP.of_isPullback sq)) (nerve.edgeMk (a i))
  choose G hG using fun i => IsAssociatedFunctor.exists_of_isCoCartesianFibration hP
    ((nerve.edgeMk (φ i)).map (nerveMap (Comma.snd (𝟭 (ULift.{u} LM)) lmGamma)))
  refine ⟨F, hF, isEquivalence_pi_lift_of_fibredEval (hP.of_isPullback sq)
    (φ := fun i => nerve.edgeMk (φ i)) (fun i => ComposableArrows.ext₀ rfl)
    (fun i => ComposableArrows.ext₀ rfl) (fun i => nerveMap_app_mk₁ _ _) hF
    (fun i => (hG i).of_isPullback sq _) (fun i => ?_) ?_ fun i => ?_⟩
  · exact (IsAssociatedFunctor.isEquivalence_of_isInvertibleEdge hP ((congrArg _
      (nerveMap_app_mk₁ _ (φ i))).mpr ((isInvertibleEdge_iff_edge _).1
        (isInvertibleEdge_edgeMk_of_isIso (𝟙 _)))) (hG i)).iso_comp_iso (fibreIsoOfIsPullback sq _)
          (fibreIsoOfIsPullback sq _).symm
  · refine isEquivalence_pi_lift_fibredEval_of_points hP hS (d := d) (fun i => single_n _)
      (fun i j => ?_) (fun _ => rfl) _
    exact (List.flatMap_singleton _ _).trans (ha i _)
  · refine isEquivalence_fibredEval_of_point hP hS (hz i) (d := d' i) (single_n _) (fun k j => ?_)
      rfl _
    have : Subsingleton (Fin (z i).down.n) := Fin.subsingleton_iff_le_one.2 (hz i).le
    exact congrArg (fun k => [k]) (Subsingleton.elim _ _)

end LeftModuleApproximation

end InfinityCat
