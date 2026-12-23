import Canon.Lemmas.LatticeConjectures.LevinWen.General.Net

/-!
# Bond gauges with vacuum strings and with a cut edge

The properties of a bond gauge that the disc argument uses beyond `IsBondGauge`: a vacuum string
changes nothing, and where two strings on one side of an edge meet at the vacuum label of the edge,
the channels carry the weights `d_u / (d_s d_a)`.

## Main definitions

* `LatticeConjectures.LevinWenNet.unitBond`: the bond of vacuum strings at an edge with label `x`.
* `LatticeConjectures.LevinWenNet.loopNet`: strings that do not reach the free darts.
* `LatticeConjectures.LevinWenNet.IsNormalisedGauge`.
-/

-- the sums over bonds need a larger search for instances
set_option synthInstance.maxSize 1024

namespace LatticeConjectures.LevinWenNet

open FusionTheory CombinatorialMapB

universe u

variable {M : Type u} [Fintype M] [DecidableEq M] (T : FusionTheory M)

/-- The junctions of vacuum strings on both sides of an edge with label `x`. -/
def unitBond (x : M) : Bond T :=
  (⟨T.one, x, x, T.unitR x⟩, ⟨x, T.one, x, T.unitL x⟩)

/-- The junctions where a string `s` on the left starts from the vacuum label of an edge. -/
def leftRise (s : M) : Bond T :=
  (⟨s, T.one, s, T.unitL s⟩, ⟨s, T.one, s, T.unitL s⟩)

/-- The junctions where a string on the left takes the label `a` of an edge to the vacuum. -/
def leftFall (a : M) : Bond T :=
  (⟨T.dual a, a, T.one, T.cupRev a⟩, ⟨T.one, T.one, T.one, T.unitL T.one⟩)

/-- The junctions where a string `s` on the right starts from the vacuum label of an edge. -/
def rightRise (s : M) : Bond T :=
  (⟨T.one, T.one, T.one, T.unitR T.one⟩, ⟨T.one, T.dual s, T.dual s, T.unitR (T.dual s)⟩)

/-- The junctions where a string on the right takes the label `a` of an edge to the vacuum. -/
def rightFall (a : M) : Bond T :=
  (⟨T.one, a, a, T.unitR a⟩, ⟨a, T.dual a, T.one, T.cup a⟩)

/-- A bond gauge with the normalisations of the vacuum and of a cut edge. -/
structure IsNormalisedGauge (K : Bond T → Bond T → State T → State T → Bond T → ℂ) : Prop
    extends IsBondGauge T K where
  /-- A vacuum string laid first changes nothing. -/
  mul_unit : ∀ (p : Bond T) (x : M) (iL iR : State T) (m : Bond T), p.1.2.2.1 = p.2.1 →
    K p (unitBond T x) iL iR m =
      if x = p.1.2.1 ∧ m = p ∧ iL = ⟨p.1.1, T.one, p.1.1, T.unitL p.1.1⟩ ∧
          iR = ⟨T.dual p.2.2.1, T.one, T.dual p.2.2.1, T.unitL (T.dual p.2.2.1)⟩ then 1 else 0
  /-- A vacuum string laid last changes nothing. -/
  unit_mul : ∀ (q : Bond T) (x : M) (iL iR : State T) (m : Bond T), q.1.2.2.1 = q.2.1 →
    K (unitBond T x) q iL iR m =
      if x = q.2.2.2.1 ∧ m = q ∧ iL = ⟨T.one, q.1.1, q.1.1, T.unitR q.1.1⟩ ∧
          iR = ⟨T.one, T.dual q.2.2.1, T.dual q.2.2.1, T.unitR (T.dual q.2.2.1)⟩ then 1 else 0
  /-- The weight of a channel at a cut edge, for strings on the left. -/
  left_cut : ∀ (s a u : M) (m m' : Bond T),
    IsChannelBond T ⟨T.one, u, u, T.unitR u⟩ ⟨T.one, T.one, T.one, T.unitR T.one⟩ m →
    m.1.2.1 = a → m.2.2.2.1 = s →
      ∑ i : T.V s (T.dual a) u,
          K (leftRise T s) (leftFall T a) ⟨s, T.dual a, u, i⟩
              ⟨T.one, T.one, T.one, T.unitR T.one⟩ m *
            star (K (leftRise T s) (leftFall T a) ⟨s, T.dual a, u, i⟩
              ⟨T.one, T.one, T.one, T.unitR T.one⟩ m') =
        if m = m' then ((T.qdim u / (T.qdim s * T.qdim a) : ℝ) : ℂ) else 0
  /-- The weight of a channel at a cut edge, for strings on the right. -/
  right_cut : ∀ (s a u : M) (m m' : Bond T),
    IsChannelBond T ⟨T.one, T.one, T.one, T.unitR T.one⟩ ⟨T.one, u, u, T.unitR u⟩ m →
    m.1.2.1 = a → m.2.2.2.1 = T.dual s →
      ∑ i : T.V s a u,
          K (rightRise T s) (rightFall T a) ⟨T.one, T.one, T.one, T.unitR T.one⟩
              ⟨s, a, u, i⟩ m *
            star (K (rightRise T s) (rightFall T a) ⟨T.one, T.one, T.one, T.unitR T.one⟩
              ⟨s, a, u, i⟩ m') =
        if m = m' then ((T.qdim u / (T.qdim s * T.qdim a) : ℝ) : ℂ) else 0

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D]
  (Γ : CombinatorialMapB D V E F) (dir : E → D)

/-- The darts at the vertices of a region that are not glued. -/
def freeDarts [DecidableEq V] (W : Finset V) (gl : Finset D) : Finset D :=
  Finset.univ.filter fun d => Γ.vert d ∈ W ∧ d ∉ gl

/-- The operator of strings that do not reach the free darts, which keep their labels. -/
noncomputable def loopNet [Fintype V] [DecidableEq V] (W : Finset V) (gl : Finset D) (σ : D → M) :
    Matrix (V → State T) (V → State T) ℂ :=
  ∑ β : D → Bond T,
    if (∀ d, d ∈ freeDarts Γ W gl → ∃ x, β d = unitBond T x) ∧
        (∀ d, d ∉ freeDarts Γ W gl → β d = unitBond T T.one) then
      net T Γ dir W gl σ β
    else 0

end LatticeConjectures.LevinWenNet
