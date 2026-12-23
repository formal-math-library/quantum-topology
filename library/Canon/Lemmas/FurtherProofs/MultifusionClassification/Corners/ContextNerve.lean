/-
Multifusion 2-categories with centre `sVect` and numbered summands of their units are the same as
contexts.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.Reflection
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.Completion
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.Homogeneous
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.Model
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Nerve.Zigzag

/-!
# Multifusion 2-categories with numbered summands and contexts

## Main results

* `FurtherProofs.MultifusionClassification.SplitMultifusion.zigzag_context_ofContext`: a
  multifusion 2-category is weakly equivalent to that of its context.
* `FurtherProofs.MultifusionClassification.SplitMultifusion.isWeakEquivalence_nerveMap_context`:
  the nerve of the multifusion 2-categories with centre `sVect` and `n + 1` numbered simple summands
  of their units is weakly equivalent to that of the contexts on `n + 1` objects.
-/

universe u

open CategoryTheory HigherFusion TensorCat

namespace FurtherProofs.MultifusionClassification

open LinearGrayCat.Functor (IsWeakEquivalence)

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- Multifusion 2-categories are premultifusion. -/
theorem _root_.HigherFusion.LinearGrayCat.IsMultifusion.isPremultifusion
    {C : LinearGrayCat.{u, u} k (Fin 1)} (hC : C.IsMultifusion) : IsPremultifusion C where
  isFiniteSemisimple := hC.isFiniteSemisimpleTwoCategory.isFiniteSemisimple
  hasAdjoints := hC.isFiniteSemisimpleTwoCategory.hasAdjoints
  hasDuals := hC.hasDuals
  exists_generates := by
    obtain ⟨c, hc⟩ := hC.isFiniteSemisimpleTwoCategory.exists_forall_retract
    refine ⟨1, fun _ => c, fun b => ?_⟩
    obtain ⟨l, r, η, ε, h⟩ := hc b
    exact ⟨1, fun _ => 0, fun _ => r, fun _ => l, fun _ => η, fun _ => ε,
      (Fin.sum_univ_one _).trans h⟩

namespace SplitMultifusion

variable [CharZero k] {n : ℕ}

/-- The multifusion 2-categories with projections as linear Gray monoids with projections. -/
def forget : SplitMultifusion k n ⥤ ObjectProperty.FullSubcategory
    (C := Framed.{u, u} k (Fin (n + 1)) (SuperVec k).1) Framed.IsSplit where
  obj X := ⟨X.toFramed, X.isSplit⟩
  map Φ := ObjectProperty.homMk Φ.1

/-- **A multifusion 2-category is weakly equivalent to that of its context.** -/
theorem zigzag_context_ofContext {S : Submonoid (Function.End (Fin (n + 1)))} (hS : IsRegular S)
    {K : CentralCat.{u, u} k (Fin 1) (SuperVec k).1 ⥤ CentralCat.{u, u} k (Fin 1) (SuperVec k).1}
    {η : 𝟭 _ ⟶ K} (hη : IsCompletion η) : Zigzag (context ⋙ ofContext hS hη) (𝟭 _) := by
  obtain ⟨R, p, q, hR⟩ := exists_homogeneous.{u, u} (k := k) (E := (SuperVec k).1) hS
  have hR' (X : SplitMultifusion k n) := hR (forget.obj X)
  have hX (X : SplitMultifusion k n) := X.isSplit.isMultifusion.isPremultifusion
  have h₁ (X : SplitMultifusion k n) : ((Framed.extend K η).obj X.toFramed).IsSplit :=
    ⟨(Framed.isDecomposed_iff ((Framed.toExtend K η).app _) (hη _ (hX X)).1).1
      X.isSplit.toIsDecomposed, (hη _ (hX X)).2,
      isEquivalence_lift_of_isWeakEquivalence _ (hη _ (hX X)).1 X.isSplit.isEquivalence_lift⟩
  have h₂ (X : SplitMultifusion k n) :
      IsWeakEquivalence (K.map (p.app (forget.obj X)).1).functor :=
    hη.isWeakEquivalence_map (hR' X).1 (hX X) (hR' X).2.1
  have h₃ (X : SplitMultifusion k n) :
      ((Framed.extend K η).obj (R.obj (forget.obj X))).IsSplit :=
    ⟨(Framed.isDecomposed_iff ((Framed.extend K η).map (p.app _)) (h₂ X)).2 (h₁ X).toIsDecomposed,
      (hη _ (hR' X).1).2, isEquivalence_lift_of_target _ (h₂ X) (h₁ X).isEquivalence_lift⟩
  let T₁ : SplitMultifusion k n ⥤ SplitMultifusion k n :=
    lift (forget ⋙ ObjectProperty.ι _ ⋙ Framed.extend K η) h₁ fun {X Y} Φ =>
      hη.isWeakEquivalence_map (hX X) (hX Y) Φ.2
  let T₂ : SplitMultifusion k n ⥤ SplitMultifusion k n :=
    lift (forget ⋙ R ⋙ Framed.extend K η) h₃ fun {X Y} Φ =>
      hη.isWeakEquivalence_map (hR' X).1 (hR' Y).1 (isWeakEquivalence_of_comp_right (hR' Y).2.1 (by
        have h : (R.map (forget.map Φ)).1.functor ≫ (p.app (forget.obj Y)).1.functor =
            (p.app (forget.obj X)).1.functor ≫ Φ.1.1.functor :=
          congrArg (fun Ψ : R.obj (forget.obj X) ⟶ Y.toFramed => Ψ.1.functor)
            (p.naturality (forget.map Φ))
        exact h ▸ (hR' X).2.1.comp Φ.2))
  refine (Zigzag.of_inv (j₂ := T₂) ?_).trans ((Zigzag.of_hom (j₂ := T₁) ?_).trans
    (Zigzag.of_inv ?_))
  · let Q := Functor.whiskerLeft forget (Functor.whiskerRight q (Framed.extend K η))
    exact
      { app := fun X => ⟨Q.app X, hη.isWeakEquivalence_map (hR' X).1
          (isPremultifusion_monomial hS (X.isSplit.isInvertible.isConnectedAt 0))
          (hR' X).2.2⟩
        naturality := fun _ _ Φ => Subtype.ext (Q.naturality Φ) }
  · let P := Functor.whiskerLeft forget (Functor.whiskerRight p (Framed.extend K η))
    exact
      { app := fun X => ⟨P.app X, h₂ X⟩
        naturality := fun _ _ Φ => Subtype.ext (P.naturality Φ) }
  · exact
      { app := fun X => ⟨(Framed.toExtend K η).app X.toFramed, (hη _ (hX X)).1⟩
        naturality := fun _ _ Φ => Subtype.ext ((Framed.toExtend K η).naturality Φ.1) }

/-- **Multifusion 2-categories with centre `sVect` and numbered summands of their units are the same
as contexts.** -/
theorem isWeakEquivalence_nerveMap_context :
    HigherCat.IsWeakEquivalence (nerveMap (context (k := k) (n := n))) := by
  obtain ⟨S, hS⟩ := exists_isRegular n
  obtain ⟨K, η, -, hη⟩ := exists_multifusion_completion k (SuperVec k).1
  exact isWeakEquivalence_nerveMap_of_zigzag context (ofContext hS hη)
    (zigzag_context_ofContext hS hη) (zigzag_ofContext_context hS hη)

end SplitMultifusion

end FurtherProofs.MultifusionClassification
