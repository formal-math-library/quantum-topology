import Canon.Bridge.Proofs.CharacterVariety.Curve
import Canon.Published3.CharacterVariety.CharacterComorphism

/-!
# The pull-back of regular functions from the characters to the representations

`CharacterVariety.pullBack` and the official `Published3.characterComorphism` both turn a regular
function on the characters of a group into the regular function on its representations that takes
its value at the character of a representation.  They are equal.

## Main result

* `Published3.Links.pullBack_eq_characterComorphism`: the two homomorphisms are equal.
-/

namespace Published3.Links

/-- The pull-back of regular functions from the characters of a group to its representations is the
comorphism of the map that sends a representation to its character. -/
theorem pullBack_eq_characterComorphism (G : Type*) [Group G] :
    CharacterVariety.pullBack G = characterComorphism 2 G :=
  rfl

end Published3.Links
