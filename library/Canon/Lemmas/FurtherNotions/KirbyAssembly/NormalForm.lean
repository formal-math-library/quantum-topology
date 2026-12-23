/-
A value of relative 2-handlebodies that is computed on normal forms presents them.
-/
import Canon.Lemmas.FurtherNotions.KirbyAssembly.Category

/-!
# From normal forms to the presentation of relative 2-handlebodies

Kirby tangles have normal forms, joined by steps exactly when they give one class; normal forms are
realised by relative 2-handlebodies, joined steps by 2-equivalent ones; and every relative
2-handlebody is 2-equivalent to one that realises a normal form.  Then a value that respects
2-equivalence, stacks and cylinders, and that is the right one for realised normal forms, tells the
2-equivalence classes apart and takes every value fixed by the identity diagrams.

## Main results

* `FurtherNotions.RelativeHandlebody.isKirbyValue_of_normalForm`: such a value presents the relative
  2-handlebodies up to 2-equivalence.
-/

open CategoryTheory Kirby

namespace FurtherNotions.RelativeHandlebody

variable {value : ∀ {s t : ℕ}, Handlebody s t → (KirbyTangleCat.mk (2 * s) ⟶ ⟨2 * t⟩)}
  {N : ℕ → ℕ → Type*} {toHom : ∀ {a b : ℕ}, N a b → (KirbyTangleCat.mk a ⟶ ⟨b⟩)}
  {Step : ∀ {a b : ℕ}, N a b → N a b → Prop}
  {Realises : ∀ {s t : ℕ}, N (2 * s) (2 * t) → Handlebody s t → Prop}

/-- Handlebodies that realise two normal forms joined by steps are 2-equivalent. -/
theorem twoEquivalent_of_eqvGen_step
    (exists_realises : ∀ {s t : ℕ} (x : N (2 * s) (2 * t)), ∃ W : Handlebody s t, Realises x W)
    (unique : ∀ {s t : ℕ} {x : N (2 * s) (2 * t)} {W W' : Handlebody s t},
      Realises x W → Realises x W' → W.TwoEquivalent W')
    (step : ∀ {s t : ℕ} {x y : N (2 * s) (2 * t)} {W W' : Handlebody s t},
      Step x y → Realises x W → Realises y W' → W.TwoEquivalent W')
    {s t : ℕ} {x y : N (2 * s) (2 * t)} (h : Relation.EqvGen Step x y) :
    ∀ {W W' : Handlebody s t}, Realises x W → Realises y W' → W.TwoEquivalent W' := by
  induction h with
  | rel _ _ h => exact fun hW hW' => step h hW hW'
  | refl _ => exact fun hW hW' => unique hW hW'
  | symm _ _ _ ih => exact fun hW hW' => (ih hW' hW).symm
  | trans _ y _ _ _ ih ih' =>
    obtain ⟨V, hV⟩ := exists_realises y
    exact fun hW hW' => (ih hW hV).trans _ _ _ (ih' hV hW')

/-- **A value that is computed on normal forms presents the relative 2-handlebodies.** -/
theorem isKirbyValue_of_normalForm
    (sound : ∀ {s t : ℕ} {W W' : Handlebody s t}, W.TwoEquivalent W' → value W = value W')
    (stack : ∀ {s t u : ℕ} (W : Handlebody s t) (W' : Handlebody t u),
      value (W.stack W') = value W ≫ value W')
    (cylinder : ∀ s : ℕ, value (Handlebody.cylinder s) = idClass s)
    (exists_toHom : ∀ {a b : ℕ} (f : KirbyTangleCat.mk a ⟶ ⟨b⟩), ∃ x : N a b, toHom x = f)
    (eqvGen_step : ∀ {a b : ℕ} {x y : N a b}, toHom x = toHom y → Relation.EqvGen Step x y)
    (exists_realises : ∀ {s t : ℕ} (x : N (2 * s) (2 * t)), ∃ W : Handlebody s t, Realises x W)
    (unique : ∀ {s t : ℕ} {x : N (2 * s) (2 * t)} {W W' : Handlebody s t},
      Realises x W → Realises x W' → W.TwoEquivalent W')
    (step : ∀ {s t : ℕ} {x y : N (2 * s) (2 * t)} {W W' : Handlebody s t},
      Step x y → Realises x W → Realises y W' → W.TwoEquivalent W')
    (value_eq : ∀ {s t : ℕ} {x : N (2 * s) (2 * t)} {W : Handlebody s t},
      Realises x W → value W = idClass s ≫ toHom x ≫ idClass t)
    (full : ∀ {s t : ℕ} (W : Handlebody s t), ∃ (x : N (2 * s) (2 * t)) (W' : Handlebody s t),
      idClass s ≫ toHom x ≫ idClass t = toHom x ∧ Realises x W' ∧ W.TwoEquivalent W') :
    IsKirbyValue value where
  eq_iff W W' := by
    refine ⟨fun h => ?_, sound⟩
    obtain ⟨x, V, hx, hV, hWV⟩ := full W
    obtain ⟨x', V', hx', hV', hWV'⟩ := full W'
    have e : toHom x = toHom x' := by
      rw [← hx, ← hx', ← value_eq hV, ← value_eq hV', ← sound hWV, ← sound hWV', h]
    exact (hWV.trans _ _ _ (twoEquivalent_of_eqvGen_step exists_realises unique step
      (eqvGen_step e) hV hV')).trans _ _ _ hWV'.symm
  stack := stack
  cylinder := cylinder
  fixed W := by
    obtain ⟨x, V, hx, hV, hWV⟩ := full W
    rw [sound hWV, value_eq hV, hx, hx]
  exists_eq f hf := by
    obtain ⟨x, rfl⟩ := exists_toHom f
    obtain ⟨W, hW⟩ := exists_realises x
    exact ⟨W, (value_eq hW).trans hf⟩

end FurtherNotions.RelativeHandlebody
