import Canon.Lemmas.InfinityCat.CoherentNerveDiscrete
import Canon.Lemmas.InfinityCat.DescendsSmallModel
import Canon.Lemmas.InfinityCat.LinearFunctors.Detected
import Canon.Lemmas.InfinityCat.LinearFunctors.FibredRestriction

/-!
# Arrows to the values of a functor

The arrows from the objects of a category `O` to the values of a functor `γ : J ⥤ O` form a fibred
category over `O`, with fibres the categories of arrows from one object.  If a family over `O` is
detected by `γ` at `x`, its coCartesian sections over all arrows out of `x` are those over the
arrows from `x` to values of `γ`.

## Main definitions and results

* `InfinityCat.DetectedFunctors.isFibered_comma_fst`
* `InfinityCat.DetectedFunctors.toArrows`: the arrows to the values of `γ`, as arrows of `O`.
* `InfinityCat.DetectedFunctors.descends_of_isDetectedAt`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat.DetectedFunctors

variable {O J : Type u} [Category.{0} O] [Category.{0} J] (γ : J ⥤ O)

/-- The category of arrows to the values of a functor is fibred over the sources of the arrows. -/
theorem isFibered_comma_fst : (Comma.fst (𝟭 O) γ).IsFibered :=
  Functor.IsFibered.of_exists_isStronglyCartesian fun a R f => by
    let b : Comma (𝟭 O) γ := { left := R, right := a.right, hom := f ≫ a.hom }
    let φ : b ⟶ a := { left := f, right := 𝟙 _ }
    have : (Comma.fst (𝟭 O) γ).IsHomLift f φ := IsHomLift.map (Comma.fst (𝟭 O) γ) φ
    refine ⟨b, φ, { universal_property' := fun {c} g ψ hψ => ?_ }⟩
    have h : ψ.left = g ≫ f := (IsHomLift.fac' (Comma.fst (𝟭 O) γ) (g ≫ f) ψ).trans (by simp)
    have hw : g ≫ f ≫ a.hom = c.hom ≫ γ.map ψ.right := by
      rw [← Category.assoc, ← h]
      exact ψ.w
    let χ : c ⟶ b := { left := g, right := ψ.right, w := hw }
    refine ⟨χ, ⟨IsHomLift.map (Comma.fst (𝟭 O) γ) χ, ?_⟩, fun χ' hχ' => ?_⟩
    · exact Comma.hom_ext _ _ h.symm (Category.comp_id _)
    · have := hχ'.1
      refine Comma.hom_ext _ _ ((IsHomLift.fac' (Comma.fst (𝟭 O) γ) g χ').trans
        ((Category.id_comp _).trans (Category.comp_id _))) ?_
      exact (Category.comp_id _).symm.trans (congrArg CommaMorphism.right hχ'.2)

/-- The arrows from an object to the values of a functor, as a fibre category. -/
def toCommaFiber (x : O) : StructuredArrow x γ ⥤ (Comma.fst (𝟭 O) γ).Fiber x :=
  Functor.Fiber.inducedFunctor (F := Comma.preLeft (Functor.fromPUnit x) (𝟭 O) γ) rfl

instance (x : O) : (toCommaFiber γ x).IsEquivalence where
  faithful := ⟨fun {Y Z f g} h => StructuredArrow.hom_ext _ _
    (congrArg (fun φ => CommaMorphism.right (Subtype.val φ)) h)⟩
  full := ⟨fun {Y Z} f => by
    have := f.2
    have h : f.1.left = 𝟙 x := (IsHomLift.fac' (Comma.fst (𝟭 O) γ) (𝟙 x) f.1).trans
      ((Category.id_comp _).trans (Category.comp_id _))
    refine ⟨StructuredArrow.homMk f.1.right ?_, Subtype.ext (Comma.hom_ext _ _ h.symm rfl)⟩
    have hw : f.1.left ≫ Z.hom = Y.hom ≫ γ.map f.1.right := f.1.w
    exact hw.symm.trans ((congrArg (· ≫ Z.hom) h).trans (Category.id_comp _))⟩
  essSurj := ⟨fun ⟨Z, hZ⟩ => by
    subst hZ
    exact ⟨StructuredArrow.mk Z.hom, ⟨Iso.refl _⟩⟩⟩

/-- The arrows to the values of `γ`, as arrows of `O`. -/
abbrev toArrows : Comma (𝟭 O) (γ ⋙ 𝟭 O) ⥤ Arrow O :=
  Comma.preRight (𝟭 O) γ (𝟭 O)

variable {γ}

/-- If a family is detected by `γ` at `x`, its coCartesian sections over the arrows out of `x`
descend along the arrows to the values of `γ`. -/
theorem descends_of_isDetectedAt {N : SSet.{u}} {p : N ⟶ nerve O} (hp : IsCoCartesianFibration p)
    {x : O} (h : IsDetectedAt γ p x) : MarkedPair.Descends p
      (nerveMap (Functor.Fiber.fiberInclusion (p := Arrow.leftFunc (C := O)) (S := x)) ≫
        nerveMap Arrow.rightFunc)
      (nerveMap (compFiberFunctor Arrow.leftFunc (toArrows γ) x)) := by
  have h₀ : MarkedPair.Descends p (nerveMap (Under.forget x))
      (nerveMap (StructuredArrow.toUnder x γ)) :=
    descends_of_isEquivalence_coCartesianSectionsRestrict hp.1 _ _ h
  let b : nerve (Under x) ⟶ nerve ((Arrow.leftFunc (C := O)).Fiber x) :=
    nerveMap (toCommaFiber (𝟭 O) x)
  let a : nerve (StructuredArrow x γ) ⟶ nerve ((toArrows γ ⋙ Arrow.leftFunc).Fiber x) :=
    nerveMap (toCommaFiber (γ ⋙ 𝟭 O) x)
  have hb : IsEquivalence b :=
    CoherentNerve.isEquivalence_nerveMap (toCommaFiber (𝟭 O) x).asEquivalence
  have ha : IsEquivalence a :=
    CoherentNerve.isEquivalence_nerveMap (toCommaFiber (γ ⋙ 𝟭 O) x).asEquivalence
  have h₁ := (MarkedPair.descends_of_isEquivalence hp (nerveMap
    (Functor.Fiber.fiberInclusion (p := Arrow.leftFunc (C := O)) (S := x)) ≫
      nerveMap Arrow.rightFunc) hb).comp h₀
  exact .of_comp_right (MarkedPair.descends_of_isEquivalence hp _ ha) h₁

end InfinityCat.DetectedFunctors
