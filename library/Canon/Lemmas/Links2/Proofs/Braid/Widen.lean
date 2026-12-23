import Canon.Other.Proofs.Lemmas.FiniteType.BraidBox.CancellingLayers
import Canon.Published2.Braid.Widen

/-!
# Braid words on more strands as layers

`Canon.BraidWord.Layer.widen` reads a braid word on more strands and writes it as a list of layers.
The layers are those of the word `Published2.Braid.widen`.

## Main results

* `Published2.Links.Braid.widen_eq_ofWord_widen`
-/

namespace Published2.Links.Braid

open Canon.BraidWord (Layer)

/-- **The words on more strands agree.** For every braid word `w` on `k ≤ m` strands
`Canon.BraidWord.Layer.widen` consists of the layers of the word `Published2.Braid.widen h w`. -/
theorem widen_eq_ofWord_widen {k m : ℕ} (h : k ≤ m) (w : List (Fin (k - 1) × Bool)) :
    Layer.widen h w = Layer.ofWord (Published2.Braid.widen h w) :=
  rfl

end Published2.Links.Braid
