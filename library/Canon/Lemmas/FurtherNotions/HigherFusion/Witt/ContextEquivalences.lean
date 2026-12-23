import Canon.Lemmas.HigherFusion.FusionTwo.ContextEquivalence
import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.MoritaSimplex

/-!
# Weak equivalences between strings of Witt equivalences

Every 1-morphism of a string of Witt equivalences generates the morphisms between its two objects.
So a strict functor between two strings is a weak equivalence as soon as it is an equivalence on the
braided categories of endomorphisms of the units.

## Main results

* `FurtherNotions.MugerFibre.generates_single`
* `FurtherNotions.MugerFibre.isWeakEquivalence_iff`
-/

universe w u v₁ u₁

open CategoryTheory HigherFusion FurtherProofs FurtherProofs.MultifusionClassification

namespace FurtherNotions.MugerFibre

variable {k : Type w} [Field k] {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] [BraidedCategory E] {n : ℕ}

/-- Every 1-morphism of a string of Witt equivalences generates the morphisms between its two
objects. -/
theorem generates_single (Y : ContextOver.{v₁, u₁, w, u} k E n) {i j : Fin (n + 1)}
    (x : Y.1.toGrayCat.hom i j) :
    (Y.1.toGrayCat.hom i j).Generates fun _ : PUnit.{1} => x := by
  let D := Y.1.toGrayCat
  have hW := ((Y.2.2.1 i j).2 x x).1
  obtain ⟨⟨y, hxy⟩, -⟩ := Y.2.2.2 x
  obtain ⟨f, g, s, r, h⟩ := exists_condensation_unit hW.isNondegenerateOver_left.isMultifusion hxy
    (fun f => ((Y.2.2.1 i i).2 _ _).2.2 f) (eq_zero_of_isWittEquivalence hW)
  have hu : (D.hom i i).IsCondensate (fun _ : PUnit.{1} => D.tensor x y) (D.unit i) :=
    ⟨1, fun _ => PUnit.unit, fun _ => f, fun _ => g, fun _ => s, fun _ => r, by simpa using h⟩
  have h₁ : (D.hom i j).Generates fun v => D.tensor x (D.tensor y v) := fun v => by
    have h₁ := hu.map (D.right v)
    simp only [D.unit_tensor, D.tensor_assoc] at h₁
    obtain ⟨m, a, f, g, s, r, hsum⟩ := h₁
    exact ⟨m, fun _ => v, f, g, s, r, hsum⟩
  refine h₁.trans fun v => ?_
  have h₂ : (D.hom i j).IsCondensate (fun _ : PUnit.{1} => D.tensor x (D.unit j))
    (D.tensor x (D.tensor y v)) := (Y.2.1 j (D.tensor y v)).map (D.left x)
  rwa [D.tensor_unit] at h₂

/-- **A strict functor between strings of Witt equivalences is a weak equivalence exactly when it is
an equivalence on the endomorphisms of each unit.** -/
theorem isWeakEquivalence_iff (X Y : ContextOver.{v₁, u₁, w, u} k E n)
    (F : X.1.toGrayCat ⟶ Y.1.toGrayCat) : LinearGrayCat.Functor.IsWeakEquivalence F ↔
      ∀ i, (LinearGrayCat.Functor.endMap F i).IsEquivalence := by
  refine ⟨isEquivalence_endMap, fun h => ⟨ShortProofs.HigherFusion.isEquivalence_map_of_endMap
    X.2.2.2 (fun i a b => ((X.2.2.1 i i).2 a b).2.1) X.2.1 F h, fun i j z => ?_⟩⟩
  obtain ⟨x⟩ := (X.2.2.1 i j).1
  obtain ⟨m, _, f, g, s, r, hz⟩ := generates_single Y (F.obj i j x) z
  exact ⟨m, fun _ => x, f, g, s, r, hz⟩

end FurtherNotions.MugerFibre
