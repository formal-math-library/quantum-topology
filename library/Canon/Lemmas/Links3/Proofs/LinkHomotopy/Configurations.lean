import Canon.Lemmas.LinkHomotopy.ClassGroup

/-!
# Configurations of strands and string links over the disc

`LinkHomotopy.Config.ofDisc` reads a string link over points of the disc as a configuration of
continuous strands. It sends the trivial string link to the straight configuration and stacks to
stacks, and link homotopy of string links is link homotopy of their configurations.

## Main results

* `straightConfig_eq_ofDisc`: the straight configuration.
* `stack_ofDisc_eq_ofDisc`: the stack.
* `homotopic_iff`, `homotopic_ofDisc_iff`: link homotopy.
-/

open DiscStringLink LinkHomotopy

namespace Published3.Links.Configurations

variable {n : ℕ} {p : Fin n ↪ openDisc}

/-- The straight configuration is that of the trivial string link. -/
theorem straightConfig_eq_ofDisc (p : Fin n ↪ openDisc) :
    straightConfig p = Config.ofDisc (DiscStringLink.trivial p) :=
  (Config.ofDisc_trivial p).symm

/-- The stack of the configurations of two string links is the configuration of their stack. -/
theorem stack_ofDisc_eq_ofDisc (γ δ : DiscStringLink p) :
    (Config.ofDisc γ).stack (Config.ofDisc δ) = Config.ofDisc (γ.stack δ) :=
  (Config.ofDisc_stack γ δ).symm

/-- Link homotopy of configurations is link homotopy of the families of their strands. -/
theorem homotopic_iff {p : Fin n → ℂ} {c d : Config p} :
    c.Homotopic d ↔ LinkHomotopic p c.curve d.curve :=
  Iff.rfl

/-- The configurations of two string links are link homotopic exactly when the string links are. -/
theorem homotopic_ofDisc_iff {γ δ : DiscStringLink p} :
    (Config.ofDisc γ).Homotopic (Config.ofDisc δ) ↔ LinkHomotopic (centres p) γ.curve δ.curve :=
  Config.homotopic_ofDisc_iff

end Published3.Links.Configurations
