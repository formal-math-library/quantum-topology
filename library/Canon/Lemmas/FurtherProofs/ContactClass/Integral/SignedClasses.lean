/-
Generators that have the same classes over the integers up to sign.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.SpannedWindows

/-!
# Generators with the same classes over the integers

A generator of a vertex has one class up to sign in the direct limit over the integers for each
system of orientations.  Two generators that span the homology on joined windows have the same
classes.

## Main definitions

* `FurtherProofs.ContactClass.signedClasses n x`: the classes of a generator.
* `FurtherProofs.ContactClass.KeepsClasses n x n' x'`: the two generators have the same classes.

## Main result

* `FurtherProofs.ContactClass.JoinsWindows.keepsClasses`: generators that span.
-/

open FloerAnalysis HeegaardFloer OrderDual Set StatementNotions

namespace FurtherProofs.ContactClass

variable {X : BasedThreeManifold} {s : X.SpinClass} {n n' n'' : FloerVertex X Flavour.hat s}
  {x : n.diagram.Generator} {x' : n'.diagram.Generator} {x'' : n''.diagram.Generator}

/-- The classes of the generator `x` over the integers up to sign, one for each system of
orientations. -/
def signedClasses (n : FloerVertex X Flavour.hat s) (x : n.diagram.spinGenerators s) :
    Set (SignedFloerLimit X s) :=
  {c | ∃ o h, IsGeneratorClass x h ∧ c = SignedFloerLimit.of n o h}

/-- If the generator `x` lies in the structure of the vertex `n`, then `x'` lies in that of `n'`, and
the two have the same classes over the integers. -/
def KeepsClasses (n : FloerVertex X Flavour.hat s) (x : n.diagram.Generator)
    (n' : FloerVertex X Flavour.hat s) (x' : n'.diagram.Generator) : Prop :=
  ∀ hx : x ∈ n.diagram.spinGenerators s, ∃ hx' : x' ∈ n'.diagram.spinGenerators s,
    signedClasses n ⟨x, hx⟩ = signedClasses n' ⟨x', hx'⟩

theorem KeepsClasses.trans (h : KeepsClasses n x n' x') (h' : KeepsClasses n' x' n'' x'') :
    KeepsClasses n x n'' x'' := fun hx => by
  obtain ⟨hx', h1⟩ := h hx
  obtain ⟨hx'', h2⟩ := h' hx'
  exact ⟨hx'', h1.trans h2⟩

/-- **Generators that span** the homology on joined windows have the same classes. -/
theorem JoinsWindows.keepsClasses {κ : Type*} {W W' : κ → Set X.carrier}
    (h : JoinsWindows (windows W n) (windows W' n')) (hx : SpansWindows W n x)
    (hx' : SpansWindows W' n' x') : KeepsClasses n x n' x' := by
  obtain ⟨_, hx⟩ := hx
  obtain ⟨hs, hx'⟩ := hx'
  refine fun _ => ⟨hs, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨o, a, ha, rfl⟩
    exact h.1.exists_of_eq hx hx' o ha
  · rintro _ ⟨o, a, ha, rfl⟩
    exact h.2.exists_of_eq hx' hx o ha

end FurtherProofs.ContactClass
