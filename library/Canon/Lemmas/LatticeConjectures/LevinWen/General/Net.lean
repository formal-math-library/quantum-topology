import Canon.Lemmas.LatticeConjectures.LevinWen.General.Corners

/-!
# Loops and open strings on a part of a Levin–Wen lattice

The operators act on the families of vertex states, one register at each vertex; the edges have
no registers of their own. A label `σ d` is given for each corner, the corner of the dart `d`
being the one between `d` and `rot d`; at the vertices outside a set `W` the registers stay. The
darts in a set `gl` are glued to their other ends, whose bond they share; the bonds at the other
darts are parameters. An operator of this kind vanishes off the families of states that agree on
the glued edges, so it is a product of loops and of open strings.

## Main definitions

* `LatticeConjectures.LevinWenNet.rootMatrix`: the vertex factor at a root.
* `LatticeConjectures.LevinWenNet.net`: the operator.
* `LatticeConjectures.LevinWenNet.IsRegion`, `IsStringLabelling`: the conditions on `W`, `gl` and
  on `σ`.
* `LatticeConjectures.LevinWenNet.dartGauge`: a bond gauge read at a dart.
-/

-- the sums over bonds need a larger search for instances
set_option synthInstance.maxSize 1024

namespace LatticeConjectures.LevinWenNet

open FusionTheory CombinatorialMapB

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] (T : FusionTheory M) (Γ : CombinatorialMapB D V E F) (dir : E → D)

/-- The labels of the corners at the root `r`: first leg and root, the two legs, second leg and
root. -/
def cornerLabels (σ : D → M) (r : D) : M × M × M :=
  if dir (Γ.edge r) = r then (σ r, σ (Γ.firstLeg dir r), σ (Γ.secondLeg dir r))
  else (σ (Γ.firstLeg dir r), σ (Γ.secondLeg dir r), σ r)

/-- The vertex factor at the root `r` for the corner labels `σ` and the bonds `g` at the darts. -/
noncomputable def rootMatrix (σ : D → M) (g : D → Bond T) (r : D) :
    Matrix (State T) (State T) ℂ :=
  if dir (Γ.edge r) = r then
    (vertexCore T (cornerLabels Γ dir σ r) (g (Γ.firstLeg dir r)) (g (Γ.secondLeg dir r))
      (g r)).map star
  else
    vertexCore T (cornerLabels Γ dir σ r) (g (Γ.firstLeg dir r)) (g (Γ.secondLeg dir r)) (g r)

/-- The operator of the strings with the corner labels `σ` on the vertices in `W`, glued along
the darts in `gl`, with the bonds `β` at the other darts. -/
noncomputable def net [Fintype V] [DecidableEq V] (W : Finset V) (gl : Finset D) (σ : D → M)
    (β : D → Bond T) : Matrix (V → State T) (V → State T) ℂ :=
  Matrix.of fun y' y =>
    if ∀ v, v ∉ W → y' v = y v then
      ∑ g : D → Bond T,
        if (∀ d ∈ gl, g (Γ.flip d) = g d) ∧ ∀ d, d ∉ gl → g d = β d then
          ∏ r ∈ Finset.univ.filter (fun r => Γ.IsRoot dir r ∧ Γ.vert r ∈ W),
            rootMatrix T Γ dir σ g r (y' (Γ.vert r)) (y (Γ.vert r))
        else 0
    else 0

/-- Glued darts come in pairs and stand at vertices in `W`. -/
structure IsRegion (W : Finset V) (gl : Finset D) : Prop where
  /-- The other end of a glued dart is glued. -/
  flip_mem : ∀ d ∈ gl, Γ.flip d ∈ gl
  /-- A glued dart stands at a vertex of the region. -/
  vert_mem : ∀ d ∈ gl, Γ.vert d ∈ W

/-- The corners at the two ends of a glued edge on one side have one label. -/
def IsStringLabelling {α : Type*} (gl : Finset D) (σ : D → α) : Prop :=
  ∀ d ∈ gl, σ (Γ.rot.symm (Γ.flip d)) = σ d

/-- A bond gauge read at the dart `d`, with a channel at each corner: itself where the edge of
`d` leaves along `dir`, its conjugate where it comes in. -/
noncomputable def dartGauge (K : Bond T → Bond T → State T → State T → Bond T → ℂ) (d : D)
    (i : D → State T) (p q m : Bond T) : ℂ :=
  if dir (Γ.edge d) = d then K p q (i d) (i (Γ.rot.symm d)) m
  else star (K p q (i (Γ.rot.symm d)) (i d) m)

end LatticeConjectures.LevinWenNet
