import Canon.LanglandsStatement.LanglandsFunctor
import Canon.Lemmas.InfinityCat.EquivalenceCalculus

/-!
# The unit of the Hecke action under maps of families

A map of families over the operators of Hecke actions carries the functors given by an operation to
the functors given by it.  So where the trivial representation acts by pullback along the
projection, it does so on the images.

## Main results

* `LanglandsStatement.IsTransportAlong.comp_heckeMap`: functors given by operations.
* `LanglandsStatement.IntertwinesHecke.exists_unit`: the unit.
-/

universe u

open CategoryTheory Simplicial Limits MonoidalCategory CartesianMonoidalCategory DerivedGeometry
  InfinityCat AlgebraicGeometry

noncomputable section

namespace LanglandsStatement

variable {A B P L C Q D : SSet.{u + 1}} {q : A ⟶ nerve HeckeActionOperad.{u + 1}}
  {qB : B ⟶ nerve HeckeActionOperad.{u + 1}} {Φ : A ⟶ B}

/-- A map of families carries the functor given by an operation to the one given by it. -/
theorem IsTransportAlong.comp_heckeMap {i : D ⟶ A} {t : (nerve HeckeActionOperad.{u + 1}) _⦋0⦌}
    {f : (nerve HeckeActionOperad.{u + 1}) _⦋1⦌} {F : D ⟶ fibre q t}
    (hF : IsTransportAlong q i f F) (hΦ : IsHeckeMap q qB Φ) :
    IsTransportAlong qB (i ≫ Φ) f (F ≫ fibreMap Φ hΦ.proj t) := by
  obtain ⟨h, hq, hc, h₀, h₁⟩ := hF
  refine ⟨h ≫ Φ, ?_, fun x => ?_, ?_, ?_⟩
  · rw [Category.assoc, hΦ.proj, hq]
  · exact hΦ.choose_spec.1 _ (hc x)
  · rw [← h₀, Category.assoc]
  · rw [reassoc_of% h₁, Category.assoc]
    exact congrArg (F ≫ ·) (SSet.Subcomplex.lift_ι _ _).symm

/-- The objects of a family over a Hecke operation with the colour `v`. -/
abbrev objectsOfColour {R : SSet.{u + 1}} (q : A ⟶ nerve HeckeActionOperad.{u + 1})
    (colours : A ⟶ R) (n : ℕ) (v : R _⦋0⦌) : SSet.{u + 1} :=
  fibre ((fibre q (ComposableArrows.mk₀ (HeckeActionOperad.heckeObject n))).ι ≫ colours) v

/-- The inclusion of the objects of one colour. -/
abbrev objectsOfColour.ι {R : SSet.{u + 1}} (q : A ⟶ nerve HeckeActionOperad.{u + 1})
    (colours : A ⟶ R) (n : ℕ) (v : R _⦋0⦌) : objectsOfColour q colours n v ⟶ A :=
  (fibre ((fibre q (ComposableArrows.mk₀ (HeckeActionOperad.heckeObject n))).ι ≫ colours) v).ι ≫
    (fibre q (ComposableArrows.mk₀ (HeckeActionOperad.heckeObject n))).ι

variable {k : Type u} [Field k] [CharZero k] {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {X : Over (Spec (CommRingCat.of k))} {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {coloursA : A ⟶ Q} {scalarsA : A ⟶ C} {coloursB : B ⟶ representationFamily X BG}
  {scalarsB : B ⟶ C} {S : representationFamily X BG ⟶ Q} {includeA : P ⟶ fibre q moduleVertex}
  {includeB : L ⟶ fibre qB moduleVertex} {Ψ : satakeDomain coloursA S ⟶ B}
  {e : P ⟶ fibre (pullback.fst coloursA S ≫ q) moduleVertex} {c : P ⟶ L}

/-- **The trivial representation acts on the images under an intertwining map by pullback along the
projection**: on the objects with such a colour the functors that the Hecke map and the projection
give on the images are naturally equivalent. -/
theorem IntertwinesHecke.exists_unit
    (h : IntertwinesHecke qB X η q scalarsA coloursB scalarsB includeA includeB Ψ e c) (n : ℕ)
    {v : (representationFamily X BG) _⦋0⦌} (hv : IsTrivialColour X η n v) :
    ∃ F F' : objectsOfColour (pullback.fst coloursA S ≫ q) (pullback.snd coloursA S) n v ⟶
        fibre qB (ComposableArrows.mk₀ (HeckeActionOperad.moduleObject (n + 1))),
      IsTransportAlong qB (objectsOfColour.ι _ _ n v ≫ Ψ)
          (ComposableArrows.mk₁ (HeckeActionOperad.heckeMap n)) F ∧
        IsTransportAlong qB (objectsOfColour.ι _ _ n v ≫ Ψ)
          (ComposableArrows.mk₁ (HeckeActionOperad.projectionMap n)) F' ∧
        AreNaturallyEquivalent F F' := by
  obtain ⟨hΨ, -, -, -, hu, -⟩ := h
  obtain ⟨F, F', hF, hF', hFF'⟩ := hu n v hv
  exact ⟨_, _, hF.comp_heckeMap hΨ, hF'.comp_heckeMap hΨ, hFF'.comp_right _⟩

end LanglandsStatement

end
