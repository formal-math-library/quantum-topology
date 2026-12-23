import Canon.Lemmas.Skein.GoldmanCommutator

/-!
# Trace functions as invariant functions

The trace function of an element of a group is constant on the classes of conjugate representations
in `SL₂(ℂ)`.  The proofs about Goldman's bracket use it as an element of the ring of invariant
functions, `CharacterVariety.invariantTrace g`.

* `Published2.Links.CharacterVariety.coe_invariantTrace`: its values are those of the official trace
  function.
-/

namespace Published2.Links.CharacterVariety

/-- **The invariant trace function** of an element of a group is its official trace function on the
representations in `SL₂(ℂ)`. -/
theorem coe_invariantTrace {G : Type*} [Group G] (g : G) :
    (CharacterVariety.invariantTrace g).1 =
      CharacterVariety.traceFun Matrix.SpecialLinearGroup.coeMonoidHom g :=
  rfl

end Published2.Links.CharacterVariety
