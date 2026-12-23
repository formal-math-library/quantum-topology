import Canon.FusionTheory.LevinWen

/-!
# The corners of the Levin–Wen loops, with one label for each corner

The vertex factor of a product of loop operators, one loop label for each of the three corners at
a vertex, with the junctions of the two sides of an edge as a bond. A junction is a basis vector
of some splitting space, so that junctions, vertex states and channels of two strings have one
type. On the left of an edge a string with label `s` has junctions `⟨s, x, x', ψ⟩`, on the right
`⟨x, dual s, x', χ⟩`, and on each edge the left junction comes first.

## Main definitions

* `LatticeConjectures.LevinWenNet.cornerL`, `cornerMid`, `cornerR`: the three corners.
* `LatticeConjectures.LevinWenNet.vertexCore`: the three corners one after another.
* `LatticeConjectures.LevinWenNet.IsBondGauge`: the properties of a change of variables on one
  edge that turns two strings on each side into one.
-/

namespace LatticeConjectures.LevinWenNet

open FusionTheory

universe u

variable {M : Type u} [Fintype M] [DecidableEq M] (T : FusionTheory M)

/-- A basis vector of some splitting space: a vertex state, a junction or a channel. -/
abbrev State : Type u := Σ a b c, T.V a b c

/-- The junctions on the left and on the right of an edge. -/
abbrev Bond : Type u := State T × State T

/-- The junction of a string with label `s` on the right of an edge. -/
def rightJunction (s : M) (χ : Σ x x', T.V x (T.dual s) x') : State T :=
  ⟨χ.1, T.dual s, χ.2⟩

/-- The corner between the root and the first leg, with junctions `j`, `k` on these two edges in
the order first leg, root. -/
noncomputable def cornerL (s : M) (j k : State T) : Matrix (State T) (State T) ℂ :=
  ∑ ψa : Σ x x', T.V s x x', ∑ ψc : Σ x x', T.V s x x',
    if j = ⟨s, ψa⟩ ∧ k = ⟨s, ψc⟩ then T.moveL s (some ψa) (some ψc) else 0

/-- The corner between the first and the second leg, with junctions `j`, `k` on these two edges in
this order. -/
noncomputable def cornerMid (s : M) (j k : State T) : Matrix (State T) (State T) ℂ :=
  ∑ χa : Σ x x', T.V x (T.dual s) x', ∑ ψb : Σ x x', T.V s x x',
    if j = rightJunction T s χa ∧ k = ⟨s, ψb⟩ then T.moveMid s (some χa) (some ψb) else 0

/-- The corner between the second leg and the root, with junctions `j`, `k` on these two edges in
this order. -/
noncomputable def cornerR (s : M) (j k : State T) : Matrix (State T) (State T) ℂ :=
  ∑ χb : Σ x x', T.V x (T.dual s) x', ∑ χc : Σ x x', T.V x (T.dual s) x',
    if j = rightJunction T s χb ∧ k = rightJunction T s χc then
      T.moveR s (some χb) (some χc) else 0

/-- The three corners of a splitting vertex, with labels `s` and bonds `ga`, `gb`, `gc` on the
first leg, the second leg and the root. -/
noncomputable def vertexCore (s : M × M × M) (ga gb gc : Bond T) :
    Matrix (State T) (State T) ℂ :=
  cornerR T s.2.2 gb.2 gc.2 * cornerMid T s.2.1 ga.2 gb.1 * cornerL T s.1 ga.1 gc.1

/-- The channel `i` is one of the strings `s` and `t`, the second one first. -/
def IsChannel (s t : M) (i : State T) : Prop :=
  i.1 = s ∧ i.2.1 = t

instance instDecidableIsChannel (s t : M) (i : State T) : Decidable (IsChannel T s t i) := by
  unfold IsChannel
  infer_instance

/-- The bond `m` can carry the channels `iL` on the left and `iR` on the right of an edge: its
junctions have the labels of the channels, and the left one ends where the right one starts. -/
def IsChannelBond (iL iR : State T) (m : Bond T) : Prop :=
  m.1.1 = iL.2.2.1 ∧ m.2.2.1 = T.dual iR.2.2.1 ∧ m.1.2.2.1 = m.2.1

instance instDecidableIsChannelBond (iL iR : State T) (m : Bond T) :
    Decidable (IsChannelBond T iL iR m) := by
  unfold IsChannelBond
  infer_instance

/-- A change of variables on one edge from two bonds to the channels on its two sides and one
bond: `K p q iL iR m` belongs to the strings `p` and `q`, the latter laid first. The vertex
factor of two strings, one after the other, is the sum over the channels of the vertex factor of
one string, with `K` at the edges that leave a splitting vertex and its conjugate at the one that
comes in; and `K` is unitary. -/
structure IsBondGauge (K : Bond T → Bond T → State T → State T → Bond T → ℂ) : Prop where
  /-- Two strings at a vertex are a sum of single ones. -/
  core_mul : ∀ (s t : M × M × M) (ga gb gc ga' gb' gc' : Bond T),
    vertexCore T s ga gb gc * vertexCore T t ga' gb' gc' =
      ∑ iL : State T, ∑ iM : State T, ∑ iR : State T, ∑ ma : Bond T, ∑ mb : Bond T,
        ∑ mc : Bond T,
        if IsChannel T s.1 t.1 iL ∧ IsChannel T s.2.1 t.2.1 iM ∧ IsChannel T s.2.2 t.2.2 iR then
          (K ga ga' iL iM ma * K gb gb' iM iR mb * star (K gc gc' iL iR mc)) •
            vertexCore T (iL.2.2.1, iM.2.2.1, iR.2.2.1) ma mb mc
        else 0
  /-- The changes of variables at the two ends of an edge cancel. -/
  orthonormal : ∀ (iL iR iL' iR' : State T) (m m' : Bond T),
    IsChannelBond T iL iR m → IsChannelBond T iL' iR' m' →
      ∑ p : Bond T, ∑ q : Bond T, K p q iL iR m * star (K p q iL' iR' m') =
        if iL = iL' ∧ iR = iR' ∧ m = m' then 1 else 0

end LatticeConjectures.LevinWenNet
