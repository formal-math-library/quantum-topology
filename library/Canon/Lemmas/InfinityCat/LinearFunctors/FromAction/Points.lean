import Canon.Lemmas.InfinityCat.LinearFunctors.ModuleSections

/-!
# Families over `Δᵒᵖ × [1]` with the Segal condition

The functor `γ` from `Δᵒᵖ × [1]` to the operad `LM^⊗` of left modules gives every object of
`Δᵒᵖ × [1]` a finite number of points.  A coCartesian fibration over `Δᵒᵖ × [1]` satisfies the Segal
condition if its fibre over an object is the product of those over the points of the object.  Then a
coCartesian section over the arrows from an object of `LM^⊗` to values of `γ` is determined by its
values at the arrows that select the points of the object.

## Main definitions and results

* `InfinityCat.LeftModuleApproximation.HasSegalFibres`
* `InfinityCat.LeftModuleApproximation.descends_of_points`
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits
open InfinityCat.KanExtension (AreLegs SplitFibre)

attribute [local instance] uliftCategory

noncomputable section

namespace InfinityCat.LeftModuleApproximation

variable {E : SSet.{u}} {P : E ⟶ nerve (ULift.{u} (SimplexCategoryᵒᵖ × Fin 2))}

variable (P) in
/-- **The Segal condition** for a family over `Δᵒᵖ × [1]`: for arrows from an object `s` that select
the single points of its value under `γ`, transport along these arrows makes the fibre over `s` the
product of the fibres over their targets. -/
def HasSegalFibres : Prop :=
  ∀ (s : ULift.{u} (SimplexCategoryᵒᵖ × Fin 2)) (t : Fin (lmGamma.obj s).down.n → ULift.{u} _)
    (f : ∀ i, s ⟶ t i), (∀ i, (lmGamma.obj (t i)).down.n = 1) →
      (∀ i j, (ULift.downFunctor.map (lmGamma.map (f i))).toAss.fibre j = [i]) →
        ∃ F : ∀ i, (fibre P (nerveEquiv.symm s) : SSet.{u}) ⟶ fibre P (nerveEquiv.symm (t i)),
          (∀ i, IsAssociatedFunctor P (nerve.edgeMk (f i)) (F i)) ∧ IsEquivalence (Pi.lift F)

variable {x : ULift.{u} LM}

/-- The selections of single points in values of `γ`. -/
abbrev IsSingleValue : ObjectProperty (ValueSelections x) := IsSingle.inverseImage (toSelections x)

/-- CoCartesian sections over the selections in values of `γ` are determined on single points. -/
theorem descends_isSingleValue (hP : IsCoCartesianFibration P) (hS : HasSegalFibres P) :
    MarkedPair.Descends P (nerveMap (ObjectProperty.ι _ ⋙ StructuredArrow.proj x lmGamma))
      (nerveMap (IsSingleValue (x := x)).ι) := by
  choose a ha using fun (y : ValueSelections x)
      (i : Fin ((toSelections x).obj y).obj.right.down.n) =>
    (bijective_map y (point (points ((toSelections x).obj y) i)) (isSingle_point _)).2
      (leg ((toSelections x).obj y) i)
  refine KanExtension.descends_ι_of_legs (a := fun y _ => a y) hP (fun y _ => ?_) (fun y _ => ?_)
    fun {y z} f hy hz => ?_
  · refine KanExtension.AreLegs.of_map (G := toSelections x) ?_ bijective_map
    rw [funext (ha y)]
    exact areLegs _
  · refine SplitFibre.of_map (w := 𝟙 _) (hS _ (fun i => (point _).obj.right)
      (fun i => (a y i).hom.right) (fun _ => single_n _) fun i j => ?_)
    exact (congrArg (fun f : (toSelections x).obj y ⟶ _ => (ULift.downFunctor.map
      f.hom.right).toAss.fibre j) (ha y i)).trans (fibre_leg ((toSelections x).obj y) i j)
  · have := isIso_of_isSingle ((toSelections x).map f) hy hz
    obtain ⟨k, hk⟩ := (bijective_map z y hy).2 (inv ((toSelections x).map f))
    exact ⟨k, (bijective_map _ _ hy).1 (Subsingleton.elim _ _),
      (bijective_map _ _ hz).1 (Subsingleton.elim _ _)⟩

/-- The functor from a finite discrete category with given values. -/
abbrev finFunctor {n : ℕ} {C : Type u} [Category.{0} C] (d : Fin n → C) :
    ULift.{u} (Discrete (Fin n)) ⥤ C :=
  ULift.downFunctor ⋙ Discrete.functor d

/-- A functor sends the functor with given values to that with the images as its values. -/
theorem finFunctor_comp {n : ℕ} {C C' : Type u} [Category.{0} C] [Category.{0} C'] (d : Fin n → C)
    (F : C ⥤ C') : finFunctor d ⋙ F = finFunctor fun i => F.obj (d i) :=
  Functor.hext (fun _ => rfl) fun i j f => by
    obtain ⟨i⟩ := i
    obtain ⟨j⟩ := j
    obtain rfl := Discrete.ext (Discrete.eq_of_hom (X := i) (Y := j) f)
    obtain rfl : f = 𝟙 _ := Subsingleton.elim (α := (i ⟶ i)) _ _
    exact heq_of_eq (((finFunctor d ⋙ F).map_id (ULift.up i)).trans
      ((finFunctor fun i => F.obj (d i)).map_id (ULift.up i)).symm)

variable {d : Fin x.down.n → StructuredArrow x lmGamma.{u}}
  (hd : ∀ i, (lmGamma.obj (d i).right).down.n = 1)
  (hd' : ∀ i j, (ULift.downFunctor.map (d i).hom).toAss.fibre j = [i])

include hd hd'

/-- **CoCartesian sections over the arrows to values of `γ`** are determined on arrows that select
the points. -/
theorem descends_of_points (hP : IsCoCartesianFibration P) (hS : HasSegalFibres P) :
    MarkedPair.Descends P (nerveMap (StructuredArrow.proj x lmGamma))
      (nerveMap (finFunctor d)) := by
  let b (i : Fin x.down.n) : ValueSelections x := ⟨d i, fun _ => i, hd' i⟩
  have hb (i) : Set.range (points ((toSelections x).obj (b i))) = {i} := by
    have h : IsSingle ((toSelections x).obj (b i)) := hd i
    rw [h.range_points ⟨0, Nat.one_pos.trans_eq (hd i).symm⟩]
    exact congrArg _ (List.singleton_inj.1 ((fibre_hom ((toSelections x).obj (b i)) _).symm.trans
      (hd' i _)))
  let H : ULift.{u} (Discrete (Fin x.down.n)) ⥤ (IsSingleValue (x := x)).FullSubcategory :=
    ObjectProperty.lift _ (finFunctor b) fun k => hd k.down.as
  have hs {y z : (IsSingleValue (x := x)).FullSubcategory} (f g : y ⟶ z) : f = g :=
    ObjectProperty.hom_ext _ ((bijective_map _ _ z.property).1 (Subsingleton.elim _ _))
  have : H.IsEquivalence :=
    { faithful := ⟨fun {_ _ f g} _ => Subsingleton.elim (α := (_ : Discrete _) ⟶ _) f g⟩
      full := ⟨fun {i j} f => by
        have h := nonempty_hom_iff.1 ⟨(toSelections x).map f.hom⟩
        have h' : j.down.as = i.down.as := by
          have := (hb j.down.as).symm.trans_le (h.trans_eq (hb i.down.as))
          simpa using this
        exact ⟨(Discrete.eqToHom h'.symm : i.down ⟶ j.down), hs _ _⟩⟩
      essSurj := ⟨fun y => by
        obtain ⟨i, hi⟩ := IsSingle.exists_range_points y.property
        obtain ⟨f⟩ := nonempty_hom_iff.2 (hi.trans (hb i).symm).ge
        obtain ⟨g⟩ := nonempty_hom_iff.2 (hi.trans (hb i).symm).le
        obtain ⟨f, -⟩ := (bijective_map _ (b i) (hd i)).2 f
        obtain ⟨g, -⟩ := (bijective_map _ y.obj y.property).2 g
        exact ⟨ULift.up ⟨i⟩, ⟨ObjectProperty.homMk g, ObjectProperty.homMk f, hs _ _, hs _ _⟩⟩⟩ }
  have h₁ : MarkedPair.Descends P (nerveMap (StructuredArrow.proj x lmGamma)) (nerveMap
      (ObjectProperty.ι fun y : StructuredArrow x lmGamma.{u} => SelectsPoints y.hom)) :=
    KanExtension.descends_of_adjunction hP (Adjunction.ofIsLeftAdjoint _) _
  have h₂ := h₁.comp ((descends_isSingleValue hP hS).comp
    (KanExtension.descends_of_adjunction hP H.asEquivalence.toAdjunction _))
  have e : H ⋙ (IsSingleValue (x := x)).ι ⋙ ObjectProperty.ι _ = finFunctor d := by
    have e₀ : H ⋙ (IsSingleValue (x := x)).ι = finFunctor b := rfl
    rw [← Functor.assoc, e₀]
    exact finFunctor_comp b _
  rw [← e]
  exact h₂

end InfinityCat.LeftModuleApproximation
