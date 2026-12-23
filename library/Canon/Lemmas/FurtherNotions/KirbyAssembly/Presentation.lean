/-
The presentation of relative 2-handlebodies by Kirby tangles, from the realisation of normal forms.
-/
import Canon.Lemmas.FurtherNotions.KirbyAssembly.NormalForm
import Canon.Lemmas.FurtherNotions.KirbyAssembly.Steps
import Canon.Lemmas.FurtherNotions.KirbyHandles.Completeness
import Canon.Lemmas.FurtherNotions.KirbyHandles.Surjective
import Canon.Lemmas.FurtherNotions.KirbyStack.Cylinder
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.Placing
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.StandardUnique

/-!
# Relative 2-handlebodies and normal forms

Every class of Kirby tangles has a normal form, two normal forms have one class exactly when they
are joined by steps, every normal form is realised, in one way up to 2-equivalence, and the products
`M_s × [0, 1]` realise vertical strands.  So what remains for a value of relative 2-handlebodies to
present them by Kirby tangles is geometric: the two sides of a step are realised alike; the value
respects stacks and 2-equivalence, and that of a realised normal form is its class; and every
relative 2-handlebody is 2-equivalent to one that realises a normal form.

## Main results

* `FurtherNotions.RelativeHandlebody.isKirbyValue_of_realises`: these properties are enough.
-/

open CategoryTheory Kirby
open FurtherNotions.KirbyHandles

namespace FurtherNotions.RelativeHandlebody

variable {value : ∀ {s t : ℕ}, Handlebody s t → (KirbyTangleCat.mk (2 * s) ⟶ ⟨2 * t⟩)}

/-- Vertical strands are drawn by an identity. -/
theorem draws_strands {w : List Bool} {n : ℕ} (hw : w.length = n) :
    Undotted.Draws (𝟙 (Undotted.bundle n)) (FramedTangleB.strands w) := by
  subst hw
  exact (Undotted.DrawsClass.id w).draws (TangleB.FramedHom.isClassOf_mk (FramedTangleB.strands w)
    ⟨TangleB.strands_botWord w, TangleB.strands_topWord w⟩)

/-- Vertical strands are a normal form of the identity, which the products `M_s × [0, 1]` realise up
to 2-equivalence. -/
theorem exists_realises_cylinder (s : ℕ) : ∃ (x : NormalForm (2 * s) (2 * s)) (W : Handlebody s s),
    x.toHom = 𝟙 _ ∧ x.Realises W ∧ (Handlebody.cylinder s).TwoEquivalent W := by
  obtain ⟨w, hw⟩ : ∃ w : List Bool, w.length = 2 * s := ⟨.replicate _ true, List.length_replicate⟩
  let x : NormalForm (2 * s) (2 * s) := ⟨[], 𝟙 (Undotted.bundle (2 * s))⟩
  obtain ⟨W, hW, e⟩ := exists_isBuiltFrom_cylinder hw x.legNumber
  refine ⟨x, W, ?_, ⟨_, _, FramedTangleB.strands w, ?_, hW⟩, e⟩
  · exact (Category.id_comp _).trans (Undotted.toKirby.map_id _)
  · exact draws_strands hw

/-- **A value that is right on the realised normal forms presents the relative 2-handlebodies.** -/
theorem isKirbyValue_of_realises
    (sound : ∀ {s t : ℕ} {W W' : Handlebody s t}, W.TwoEquivalent W' → value W = value W')
    (stack : ∀ {s t u : ℕ} (W : Handlebody s t) (W' : Handlebody t u),
      value (W.stack W') = value W ≫ value W')
    (step : ∀ {s t : ℕ} {x y : NormalForm (2 * s) (2 * t)}, NormalForm.Step x y → x.Alike y)
    (value_eq : ∀ {s t : ℕ} {x : NormalForm (2 * s) (2 * t)} {W : Handlebody s t},
      x.Realises W → value W = idClass s ≫ x.toHom ≫ idClass t)
    (full : ∀ {s t : ℕ} (W : Handlebody s t), ∃ (x : NormalForm (2 * s) (2 * t))
      (W' : Handlebody s t), idClass s ≫ x.toHom ≫ idClass t = x.toHom ∧ x.Realises W' ∧
        W.TwoEquivalent W') :
    IsKirbyValue value :=
  isKirbyValue_of_normalForm (N := NormalForm) (toHom := NormalForm.toHom)
    (Step := NormalForm.Step) (Realises := fun x W => x.Realises W) sound stack
    (fun s => by
      obtain ⟨x, W, hx, hW, e⟩ := exists_realises_cylinder s
      rw [sound e, value_eq hW, hx, Category.id_comp, idClass_comp_idClass])
    (fun f => NormalForm.toHom_surjective f) (fun h => NormalForm.toHom_eq_iff.1 h)
    NormalForm.exists_realises NormalForm.Realises.twoEquivalent
    (fun h hW hW' => (step h).twoEquivalent NormalForm.Realises.twoEquivalent hW hW') value_eq full

end FurtherNotions.RelativeHandlebody
