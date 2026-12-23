/-
Colourings of the levels of a picture of seams.
-/
import Canon.Lemmas.FoamCategories.SpaceFoam.Words

/-!
# Colourings of the levels of a picture

A picture of seams cuts the square into regions.  The gaps between the strands of all levels of the
picture are coloured, so that every region has one colour away from the crossings and dots, and so
are the strands.

## Main definitions

* `FoamCat.SpaceFoam.NodeRule`: the colours next to a node.
* `FoamCat.SpaceFoam.IsLevelColouring`: the colourings of all levels.
-/

namespace FoamCat.SpaceFoam

variable {ι K : Type*}

/-- The colours next to a node.  From the node on, the gaps and strands of the level below it have
the colours `c t False` and `c t True`, and those of the level above it the colours `c' t False` and
`c' t True`.  A crossing is a disc with four marked points, numbered clockwise from `0`; the marked
point `r` is the one at the lower left.  The marked point `m` has the colour `e m`, and the interval
before it the colour `d m`.  A dot is a disc without marked points. -/
def NodeRule (d e : ℕ → K) (r : ℕ) : Node → (ℕ → Prop → K) → (ℕ → Prop → K) → Prop
  | .cup _, _, c' => c' 0 True = c' 1 True
  | .cap _, c, _ => c 0 True = c 1 True
  | .cross _ _, c, c' =>
    (d (r % 4) = c 1 False ∧ d ((r + 1) % 4) = c 0 False ∧ d ((r + 2) % 4) = c' 1 False ∧
      d ((r + 3) % 4) = c 2 False) ∧
    e (r % 4) = c 0 True ∧ e ((r + 1) % 4) = c' 0 True ∧ e ((r + 2) % 4) = c' 1 True ∧
      e ((r + 3) % 4) = c 1 True
  | .dot _ _ _, c, _ => d 0 = c 0 False

/-- The gaps and strands of the level number `k` of the picture `E` have the colours `Φ k t False`
and `Φ k t True`, with `t` strands on the left.  Every layer carries the name of its disc and the
number of the marked point at the lower left.  The numbers `t` run over all of `ℕ`: the colours
beyond the last strand are carried along. -/
structure IsLevelColouring (E : List (Layer × ι × ℕ)) (d e : ι → ℕ → K)
    (Φ : ℕ → ℕ → Prop → K) : Prop where
  gap : ∀ k (hk : k < E.length), ∀ t ≤ E[k].1.1.length, Φ (k + 1) t False = Φ k t False
  strand : ∀ k (hk : k < E.length), ∀ t < E[k].1.1.length, Φ (k + 1) t True = Φ k t True
  right : ∀ k (hk : k < E.length), ∀ t, E[k].1.1.length ≤ t → ∀ s,
    Φ (k + 1) (t + E[k].1.2.1.cod.length) s = Φ k (t + E[k].1.2.1.dom.length) s
  node : ∀ k (hk : k < E.length), NodeRule (d E[k].2.1) (e E[k].2.1) E[k].2.2 E[k].1.2.1
    (fun t => Φ k (E[k].1.1.length + t)) fun t => Φ (k + 1) (E[k].1.1.length + t)

end FoamCat.SpaceFoam
