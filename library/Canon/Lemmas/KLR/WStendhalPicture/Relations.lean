import Canon.Lemmas.KLR.StendhalPicture.Algebra
import Canon.Lemmas.KLR.WStendhalPicture.Span

/-!
# Relations between drawn `w`-Stendhal diagrams

The relations of Webster's bimodule `B̃_w` (Definition 6.3), between formal combinations of
`w`-Stendhal diagrams drawn in the strip: the local relations of Stendhal diagrams and the moves
(6.21a–c) of a strand over a crossing of two red strands, each of them inside a larger diagram.

## Main definitions

* `KLR.WStendhalPicture.HasLayers P U T V`: the picture `P` has the layers `U`, `T` and `V`.
* `KLR.WStendhalPicture.localRelations Q lam w ν`: the local relations of Stendhal diagrams.
* `KLR.WStendhalPicture.crossingMoves k lam w ν`: the moves (6.21a–c).
-/

universe u v

noncomputable section

namespace KLR.WStendhalPicture

variable {I : Type u} (k : Type v) [CommRing k] {l : ℕ} {lam lam₁ lam₂ : Fin l → I → ℕ}
  {t u v w : Equiv.Perm (Fin l)} {ν : Multiset I}

/-- The picture `P` consists of three layers: `U` at the top, `T` in the middle and `V` at the
bottom. -/
def HasLayers (P : WStendhalPicture lam w ν) (U : WStendhalPicture lam u ν)
    (T : WStendhalPicture lam₁ t ν) (V : WStendhalPicture lam₂ v ν) : Prop :=
  ∃ (x : Equiv.Perm (Fin l)) (M : WStendhalPicture lam₁ x ν), M.IsStack T V ∧ P.IsStack U M

variable (lam₁ w) in
/-- The pairs `(y, x)` in which the combination `x` arises from the combination `y` of Stendhal
diagrams by putting the picture `U` on top of each diagram of `y` and the picture `V` under it.
Diagrams of `y` that do not fit between `V` and `U` count as zero. -/
def insertions (U : WStendhalPicture lam u ν) (V : WStendhalPicture lam₂ v ν) :
    Submodule k (StendhalPicture.DrawnAlgebra k lam₁ ν × Span k lam w ν) :=
  Submodule.span k
    ({p | ∃ (S : StendhalPicture lam₁ ν) (P : WStendhalPicture lam w ν),
        P.HasLayers U S.toWPicture V ∧ p = (S.draw k, draw k P)} ∪
      {p | ∃ S : StendhalPicture lam₁ ν,
        (∀ P : WStendhalPicture lam w ν, ¬ P.HasLayers U S.toWPicture V) ∧ p = (S.draw k, 0)})

variable {k} in
/-- The **local relations of Stendhal diagrams inside `w`-Stendhal diagrams**: a picture `U` is put
on top of the diagrams of a local relation and a picture `V` under them. -/
def localRelations (Q : I → I → MvPolynomial (Fin 2) k) (lam : Fin l → I → ℕ)
    (w : Equiv.Perm (Fin l)) (ν : Multiset I) : Set (Span k lam w ν) :=
  {x | ∃ (lam₁ lam₂ : Fin l → I → ℕ) (u v : Equiv.Perm (Fin l)) (U : WStendhalPicture lam u ν)
    (V : WStendhalPicture lam₂ v ν), ∃ y ∈ StendhalPicture.localRelations Q lam₁ ν,
      (y, x) ∈ insertions k lam₁ w U V}

/-- The two sides of the **moves (6.21a–c)**, up to their order: in both pictures the same three
strands `x`, `y`, `z`, from the left at the bottom, cross each other, at most one of them is black,
and there are no other crossings and no dots. In `T` the strands `x` and `y` cross first, in `T'`
the strands `y` and `z`. -/
def IsCrossingMove (T T' : WStendhalPicture lam w ν) : Prop :=
  T'.label = T.label ∧ (∀ s t, T'.curve s 0 < T'.curve t 0 ↔ T.curve s 0 < T.curve t 0) ∧
    ∃ x y z : Strand l ν, T.curve x 0 < T.curve y 0 ∧ T.curve y 0 < T.curve z 0 ∧
      [x, y, z].countP Sum.isRight ≤ 1 ∧
        (∃ h₁ h₂ h₃, T.WeaklyReads [(h₁, s(x, y)), (h₂, s(x, z)), (h₃, s(y, z))]) ∧
          ∃ h₁ h₂ h₃, T'.WeaklyReads [(h₁, s(y, z)), (h₂, s(x, z)), (h₃, s(x, y))]

/-- The **moves (6.21a–c) inside `w`-Stendhal diagrams**: the differences of their two sides, with
the same picture `U` on top of both sides and the same picture `V` under them. -/
def crossingMoves (lam : Fin l → I → ℕ) (w : Equiv.Perm (Fin l)) (ν : Multiset I) :
    Set (Span k lam w ν) :=
  {x | ∃ (lam₁ lam₂ : Fin l → I → ℕ) (u t v : Equiv.Perm (Fin l)) (U : WStendhalPicture lam u ν)
    (T T' : WStendhalPicture lam₁ t ν) (V : WStendhalPicture lam₂ v ν)
    (P P' : WStendhalPicture lam w ν), IsCrossingMove T T' ∧ P.HasLayers U T V ∧
      P'.HasLayers U T' V ∧ draw k P - draw k P' = x}

end KLR.WStendhalPicture
