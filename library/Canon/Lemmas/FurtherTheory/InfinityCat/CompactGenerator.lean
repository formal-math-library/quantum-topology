import Canon.InfinityCat.CompactlyGenerated
import Canon.Lemmas.FurtherTheory.InfinityCat.CompactThickClosure
import Canon.Lemmas.InfinityCat.CompactTriangulated
import Canon.Lemmas.InfinityCat.HomotopyOfTStructure
import Canon.Lemmas.InfinityCat.LeftClasses.Compact
import Canon.Lemmas.InfinityCat.LeftClasses.TriangulatedInputs
import Canon.Lemmas.InfinityCat.SmallHomotopySubcategory
import Canon.Lemmas.InfinityCat.Stable.DetectsInvertible

/-!
# Stable quasicategories with one generator

Let a cocomplete stable quasicategory with locally small homotopy category have an object whose
shifts detect zero objects and which is compact in the homotopy category: every map from it to a
coproduct meets finitely many summands.  Then it is compactly generated, and an object is compact
exactly when it is compact in the homotopy category.

See more: Lurie, *Higher algebra*, Proposition 1.4.4.1.

## Main results

* `FurtherTheory.isCompactlyGenerated_of_generator`: the statement.
-/

universe w u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated SSet Simplicial
  MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat InfinityFoundations
  CategoryTheory.Triangulated.CompactThick
open scoped Cardinal

namespace FurtherTheory

/-- Compactness in an additive category passes to retracts. -/
theorem factorsFiniteSums_of_retract {D : Type*} [Category* D] [Preadditive D] {X Y : D}
    (r : Retract X Y) (hY : factorsFiniteSums.{w} D Y) : factorsFiniteSums.{w} D X :=
  fun J Z _ f => by
    obtain ⟨s, hs⟩ := hY Z (r.r ≫ f)
    refine ⟨s, ?_⟩
    have h := congrArg (r.i ≫ ·) hs
    simpa using h

variable {C : SSet.{u}} [UnivLE.{w, u}] [Small.{w} (ULift.{u} ℕ)] [HasShift (hoFunctor.obj C) ℤ]
  [HasZeroObject (hoFunctor.obj C)] [Preadditive (hoFunctor.obj C)]
  [∀ n : ℤ, (shiftFunctor (hoFunctor.obj C) n).Additive] [Pretriangulated (hoFunctor.obj C)]

/-- An object of a cocomplete stable quasicategory is compact when it is compact in the homotopy
category. -/
theorem isCardinalCompact_of_factorsFiniteSums (hC : IsStableCategory C)
    (hco : SSet.IsCocomplete.{w} C) {x : C _⦋0⦌}
    (hx : factorsFiniteSums.{w} (hoFunctor.obj C) (hoObj x)) :
    SSet.IsCardinalCompact.{w} ℵ₀ x := by
  have := hC.quasicategory
  let : Preadditive ((truncation 2).obj C).HomotopyCategory :=
    inferInstanceAs (Preadditive (hoFunctor.obj C))
  have : HasZeroObject ((truncation 2).obj C).HomotopyCategory :=
    inferInstanceAs (HasZeroObject (hoFunctor.obj C))
  exact isCardinalCompact_aleph0_of_meetsFinitely hC hco
    (LeftClass.meetsFinitely_of_factorsFiniteSums (D := ((truncation 2).obj C).HomotopyCategory) hx)
    (LeftClass.liftsAlong_of_isEquivalence (D := hoFunctor.obj C) (T := hoFunctor.obj C)
      (𝟭 (hoFunctor.obj C)) (hoObj x))

/-- **A compact object whose shifts detect zero objects generates.** -/
theorem isCompactlyGenerated_of_generator
    {φ : SuspensionIso C (shiftFunctor (hoFunctor.obj C) (1 : ℤ))}
    (hdist : ∀ T : Triangle (hoFunctor.obj C), T ∈ distTriang _ ↔ IsCofiberTriangle φ T)
    (hC : IsStableCategory C) (hco : SSet.IsCocomplete.{w} C)
    [LocallySmall.{w} (hoFunctor.obj C)] [HasCoproducts.{w} (hoFunctor.obj C)] {z : C _⦋0⦌}
    (hz : factorsFiniteSums.{w} (hoFunctor.obj C) (hoObj z))
    (hdet : ∀ Z : hoFunctor.obj C, (∀ (n : ℤ) (f : (hoObj z)⟦n⟧ ⟶ Z), f = 0) → IsZero Z) :
    InfinityCat.IsCompactlyGenerated.{w} C ∧
      ∀ x, SSet.IsCardinalCompact.{w} ℵ₀ x ↔
        factorsFiniteSums.{w} (hoFunctor.obj C) (hoObj x) := by
  have := hC.quasicategory
  have hloc : ∀ a b : C _⦋0⦌, ∃ (Y : SSet.{u}) (_ : ∀ n, Small.{w} (Y.obj n))
      (f : Y ⟶ homSpace C a b), SSet.IsWeakEquivalence f :=
    exists_small_homSpace_of_small_hom
      (fun n => hasColimitsOfShape_of_isCocomplete hco fun _ => inferInstance)
      fun x y => inferInstanceAs (Small.{w} (hoObj x ⟶ hoObj y))
  let r : ℤ → C _⦋0⦌ := fun n => ((hoObj z : hoFunctor.obj C)⟦n⟧).as.as
  let S : Set (C _⦋0⦌) := Set.range r
  have : Small.{w} S := small_of_surjective (Set.rangeFactorization_surjective (f := r))
  have hSfin : ∀ s ∈ S, factorsFiniteSums.{w} (hoFunctor.obj C) (hoObj s) := by
    rintro _ ⟨n, rfl⟩
    exact (factorsFiniteSums.{w} (hoFunctor.obj C)).le_shift n _ hz
  have hS : ∀ s ∈ S, SSet.IsCardinalCompact.{w} ℵ₀ s := fun s hs =>
    isCardinalCompact_of_factorsFiniteSums hC hco (hSfin s hs)
  have hSdet : DetectsInvertible S := by
    let E := ((truncation 2).obj C).HomotopyCategory
    let _ : HasShift E ℤ := ‹HasShift (hoFunctor.obj C) ℤ›
    let _ : Preadditive E := ‹Preadditive (hoFunctor.obj C)›
    have : HasZeroObject E := ‹HasZeroObject (hoFunctor.obj C)›
    have : ∀ n : ℤ, (shiftFunctor E n).Additive :=
      ‹∀ n : ℤ, (shiftFunctor (hoFunctor.obj C) n).Additive›
    let _ : Pretriangulated E := ‹Pretriangulated (hoFunctor.obj C)›
    refine detectsInvertible_of_isZero S ?_ fun Z hZ => hdet Z fun n f => hZ _ ⟨n, rfl⟩ f
    rintro _ ⟨n, rfl⟩
    exact ⟨r (n - 1), ⟨_, rfl⟩, ⟨((shiftFunctorAdd' (hoFunctor.obj C) (n - 1) (1 : ℤ) n
      (by omega)).app (hoObj z)).symm⟩⟩
  have hcg : InfinityCat.IsCompactlyGenerated.{w} C := by
    obtain ⟨G, hGsmall, -, hG, -, hgen⟩ :=
      exists_filteredGenerators hco hloc Cardinal.isRegular_aleph0 S hS hSdet
    refine ⟨inferInstance, hco, hloc, G, hGsmall, hG, fun x => ?_⟩
    obtain ⟨K, hK, h, hKf, hh, hk⟩ := hgen x
    obtain ⟨c, hc, ha⟩ := exists_coconeCylinder_eq (p := ι₀ ≫ h) h x rfl hh.1
    rw [← hc, ← ha] at hh
    exact ⟨K, hK, ι₀ ≫ h, c, hKf, hk, hh.sset, ha⟩
  have htri : ∀ w : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C,
      IsZeroVertex C (w.app _ (unitSquareVertex 0 1)) →
      IsPushoutSquare ((unitSquareTriangle 0 1).map w) ((unitSquareTriangle 1 0).map w) →
      ∃ (a : hoObj (w.app _ (unitSquareVertex 0 0)) ⟶ hoObj (w.app _ (unitSquareVertex 1 0)))
        (b : hoObj (w.app _ (unitSquareVertex 1 0)) ⟶ hoObj (w.app _ (unitSquareVertex 1 1)))
        (c : hoObj (w.app _ (unitSquareVertex 1 1)) ⟶
          (hoObj (w.app _ (unitSquareVertex 0 0)) : hoFunctor.obj C)⟦(1 : ℤ)⟧),
        Triangle.mk a b c ∈ distTriang (hoFunctor.obj C) := fun w hw hpo => by
    have hv : ∀ i j, squareCorner C (diagramVertex w) i j = w.app _ (unitSquareVertex i j) :=
      fun i j => by rw [squareCorner, homOfVertex_diagramVertex_eq]
    have h := exists_distTriang_of_isCoexactTriangle hdist hC (F := diagramVertex w)
      ⟨(congrArg (IsZeroVertex C) (hv 0 1)).mpr hw, by rwa [homOfVertex_diagramVertex_eq]⟩
    rw [hv, hv, hv] at h
    exact h
  refine ⟨hcg, fun x => ⟨fun hx => ?_, isCardinalCompact_of_factorsFiniteSums hC hco⟩⟩
  obtain ⟨o, ho⟩ := hC.exists_zero
  refine mem_of_isCardinalCompact (Q := {x | factorsFiniteSums.{w} (hoFunctor.obj C) (hoObj x)})
    hC hco hloc S hS hSdet hSfin ⟨o, ?_, ho⟩ (fun r hx => factorsFiniteSums_of_retract r hx)
    (fun w hw hpo h₀ h₁ => ?_) (fun w hw hpb h₁ h₂ => ?_) hx
  · exact fun J Y _ f => ⟨∅, (isZero_hoObj_of_isZeroVertex ho).eq_of_src _ _⟩
  · obtain ⟨a, b, c, h⟩ := htri w hw hpo
    exact (factorsFiniteSums.{w} (hoFunctor.obj C)).ext_of_isTriangulatedClosed₃ _ h h₀ h₁
  · obtain ⟨a, b, c, h⟩ := htri w hw ((isPullbackSquare_iff_isPushoutSquare hC w hw).1 hpb)
    exact (factorsFiniteSums.{w} (hoFunctor.obj C)).ext_of_isTriangulatedClosed₁ _ h h₁ h₂

end FurtherTheory
