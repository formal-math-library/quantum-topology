/-
The value of relative 2-handlebodies presents them by Kirby tangles.
-/
import Canon.Lemmas.FurtherNotions.KirbyAssembly.Presentation
import Canon.Lemmas.FurtherNotions.KirbyValue.LinkValue

/-!
# The value of a relative 2-handlebody

Every relative 2-handlebody has exactly one value, a linear combination of Kirby tangles.  If the
values do not change under slides and cancelling pairs, and if every normal form is realised by a
relative 2-handlebody with its class as value, then every value is a single Kirby tangle, and these
tangles present the relative 2-handlebodies up to 2-equivalence.

## Main results

* `FurtherNotions.RelativeHandlebody.exists_isKirbyValue`: the values as such a presentation.
-/

open CategoryTheory Kirby
open FurtherNotions.KirbyHandles FurtherNotions.KirbyPlug FurtherNotions.KirbyPlug.Enlargement

namespace FurtherNotions.RelativeHandlebody

attribute [local instance] KirbyValue.rightRigidCategory

/-- 2-equivalent relative 2-handlebodies have the same values. -/
theorem Handlebody.TwoEquivalent.hasVal_iff {s t : ℕ}
    (existsUnique_hasVal : ∀ W : Handlebody s t, ∃! a, W.HasVal a)
    (slide : ∀ {W W' : Handlebody s t} {a : Combination s t}, W.IsSlide W' →
      W.HasVal a → W'.HasVal a)
    (cancellingPair : ∀ {W W' : Handlebody s t} {a : Combination s t},
      W.IsCancellingPair W' → W.HasVal a → W'.HasVal a)
    {W W' : Handlebody s t} (h : W.TwoEquivalent W') (a : Combination s t) :
    W.HasVal a ↔ W'.HasVal a := by
  suffices key : ∀ {W W' : Handlebody s t}, (∀ a, W.HasVal a → W'.HasVal a) →
      ∀ a, W.HasVal a ↔ W'.HasVal a by
    revert a
    induction h with
    | rel W W' h =>
      refine key fun a ha => ?_
      obtain h | h | h := h
      exacts [ha.of_eqvGen (.rel _ _ h), cancellingPair h ha, slide h ha]
    | refl W => exact fun a => Iff.rfl
    | symm W W' _ ih => exact fun a => (ih a).symm
    | trans W W' W'' _ _ ih ih' => exact fun a => (ih a).trans (ih' a)
  intro W W' h a
  refine ⟨h a, fun ha => ?_⟩
  obtain ⟨b, hb, -⟩ := existsUnique_hasVal W
  rwa [(existsUnique_hasVal W').unique ha (h b hb)]

/-- Kirby tangles are equal when they are as linear combinations. -/
theorem linear_of_injective {A B : KirbyTangleCat} {f g : A ⟶ B}
    (h : (linear kirbyRings (ULift.{1} ℤ)).of f = (linear kirbyRings _).of g) : f = g :=
  LinearRibbon.of_injective (k := ULift.{1} ℤ) h

/-- **The value presents the relative 2-handlebodies by Kirby tangles.** -/
theorem exists_isKirbyValue
    (existsUnique_hasVal : ∀ {s t : ℕ} (W : Handlebody s t), ∃! a, W.HasVal a)
    (sound : ∀ {s t : ℕ} {W W' : Handlebody s t}, W.TwoEquivalent W' →
      ∀ a, W.HasVal a ↔ W'.HasVal a)
    (stack : ∀ {s t u : ℕ} {W : Handlebody s t} {W' : Handlebody t u}
      {f : KirbyTangleCat.mk (2 * s) ⟶ ⟨2 * t⟩} {g : KirbyTangleCat.mk (2 * t) ⟶ ⟨2 * u⟩},
      W.HasVal ((linear kirbyRings _).of f) → W'.HasVal ((linear kirbyRings _).of g) →
        (W.stack W').HasVal ((linear kirbyRings _).of (f ≫ g)))
    (step : ∀ {s t : ℕ} {x y : NormalForm (2 * s) (2 * t)}, NormalForm.Step x y → x.Alike y)
    (hasVal : ∀ {s t : ℕ} (x : NormalForm (2 * s) (2 * t)), ∃ W : Handlebody s t,
      x.Realises W ∧ W.HasVal ((linear kirbyRings _).of (idClass s ≫ x.toHom ≫ idClass t)))
    (full : ∀ {s t : ℕ} (W : Handlebody s t), ∃ (x : NormalForm (2 * s) (2 * t))
      (W' : Handlebody s t), idClass s ≫ x.toHom ≫ idClass t = x.toHom ∧ x.Realises W' ∧
        W.TwoEquivalent W') :
    ∃ value : ∀ {s t : ℕ}, Handlebody s t → (KirbyTangleCat.mk (2 * s) ⟶ ⟨2 * t⟩),
      IsKirbyValue value ∧ ∀ {s t : ℕ} (W : Handlebody s t),
        W.HasVal ((linear kirbyRings _).of (value W)) := by
  have eq_of_hasVal {s t : ℕ} {W : Handlebody s t} {f g : KirbyTangleCat.mk (2 * s) ⟶ ⟨2 * t⟩}
      (hf : W.HasVal ((linear kirbyRings _).of f)) (hg : W.HasVal ((linear kirbyRings _).of g)) :
      f = g :=
    linear_of_injective ((existsUnique_hasVal W).unique hf hg)
  have hasVal' {s t : ℕ} {x : NormalForm (2 * s) (2 * t)} {W : Handlebody s t}
      (hW : x.Realises W) :
      W.HasVal ((linear kirbyRings _).of (idClass s ≫ x.toHom ≫ idClass t)) := by
    obtain ⟨V, hV, h⟩ := hasVal x
    exact (sound (hV.twoEquivalent hW) _).1 h
  have exists_of {s t : ℕ} (W : Handlebody s t) :
      ∃ f, W.HasVal ((linear kirbyRings _).of f) := by
    obtain ⟨x, W', -, hx, h⟩ := full W
    exact ⟨_, (sound h _).2 (hasVal' hx)⟩
  have h {s t : ℕ} (W : Handlebody s t) := (exists_of W).choose_spec
  exact ⟨fun W => (exists_of W).choose, isKirbyValue_of_realises
    (fun e => eq_of_hasVal ((sound e _).1 (h _)) (h _))
    (fun W W' => eq_of_hasVal (h _) (stack (h W) (h W'))) step
    (fun e => eq_of_hasVal (h _) (hasVal' e)) full, h⟩

end FurtherNotions.RelativeHandlebody
