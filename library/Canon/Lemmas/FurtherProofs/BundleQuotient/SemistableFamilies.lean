import Canon.Lemmas.CategoryTheory.FiberedCategory.FullSubcategory
import Canon.Lemmas.ClassicalLanglands.BunG.Descent.Fibred
import Canon.Lemmas.ClassicalLanglands.Semistable.Adjoint
import Canon.Lemmas.StatementNotions.InducedBundle.AdjointBundle

/-!
# Semistable families of bundles

Inverse images of semistable families are semistable, so the semistable families are fibred in
groupoids over test schemes.

## Main results

* `ClassicalLanglands.Bun.HasSemistableAdjoint.of_hom`
* `ClassicalLanglands.Bun.isFiberedInGroupoids_hasSemistableAdjoint`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry

namespace ClassicalLanglands.Bun

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))}

/-- Inverse images of semistable bundles are semistable. -/
theorem HasSemistableAdjoint.of_hom {y z : Bun X ((Spec (.of H)).asOver (Spec (.of k)))} (f : z ⟶ y)
    (hy : y.HasSemistableAdjoint) : z.HasSemistableAdjoint := by
  refine fun K _ _ b s _ ↦ ⟨(hy K b (s ≫ f.base)).1, fun F i r _ hF ↦ ?_⟩
  let a : Bun X ((Spec (.of H)).asOver (Spec (.of k))) := ⟨_, z.torsor.pullback (X ◁ s)⟩
  let a' : Bun X ((Spec (.of H)).asOver (Spec (.of k))) :=
    ⟨_, y.torsor.pullback (X ◁ (s ≫ f.base))⟩
  let u : a ⟶ z := { base := s, map := .ofPullback _ _ }
  let u' : a' ⟶ y := { base := s ≫ f.base, map := .ofPullback _ _ }
  obtain ⟨χ, ⟨hχ, -⟩, -⟩ := Functor.IsFiberedInGroupoids.existsUnique_lift (p := toBase) u' (u ≫ f)
    (𝟙 a.base) (Category.id_comp _)
  have hw : χ.map.hom ≫ a'.torsor.proj = a.torsor.proj := by
    rw [χ.map.isPullback.w, show χ.base = 𝟙 _ from hχ, MonoidalCategory.whiskerLeft_id]
    exact Category.comp_id _
  obtain ⟨e⟩ := StatementNotions.nonempty_adjointBundle_iso (π := BialgEquiv.refl k H)
    (P := a'.torsor) (P' := a.torsor) ⟨χ.map.hom, hw, by
      rw [χ.map.act_hom]
      congr 2
      exact ((congrArg (_ ≫ ·) algHomEquivSpec_id).trans (Category.comp_id _)).symm⟩
  exact (hy K b (s ≫ f.base)).2 F (i ≫ e.inv) r (mono_comp i e.inv) hF

variable (X H) in
/-- The semistable bundles are fibred in groupoids. -/
theorem isFiberedInGroupoids_hasSemistableAdjoint :
    (ObjectProperty.ι (HasSemistableAdjoint (C := X) (H := H)) ⋙ toBase).IsFiberedInGroupoids :=
  .of_property fun _ _ f ↦ .of_hom f

end ClassicalLanglands.Bun
