/-
The stages of weak resolution.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Resolution.Chart
import Canon.Lemmas.FurtherNotions.WeightFiltration.Resolution.Order
import Canon.Lemmas.FurtherNotions.WeightFiltration.TorusQuotient.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-!
# The stages of weak resolution

Weighted blow-ups lead from a projective space to quotients of smooth varieties by tori.  To stay
with varieties we keep the torus: a stage is a smooth quasi-affine variety with the action of a
torus whose quotient is compact, and with equations.  In each step the centre of the equations is
cut off and the equations become less singular on its blow-up, so after finitely many steps the
centres cover the variety that one started with.

## Main definitions

* `FurtherNotions.WeightFiltration.TorusSpace κ`: an affine space with a diagonal action of a torus, and
  homogeneous coordinates with index set `κ` among its coordinates.
* `FurtherNotions.WeightFiltration.TorusVariety κ`: a smooth subvariety with a compact quotient.
* `FurtherNotions.WeightFiltration.Stage κ d`: a smooth subvariety of dimension at most `d` modulo the
  torus, given by its ring of functions, with equations.
* `FurtherNotions.WeightFiltration.Stage.weights X`: the lists of weights of the centres of the
  equations.
-/

namespace FurtherNotions.WeightFiltration

attribute [local instance] RingHom.ker_isPrime

/-- An affine space with a diagonal action of a torus.  For each factor of the torus there is a
block of coordinates on which it acts with positive weights and the later factors do not act at all;
we look at points at which no block vanishes.  One block consists of homogeneous coordinates of a
map to a projective space. -/
structure TorusSpace (κ : Type) where
  /-- The index set of the coordinates. -/
  ι : Type
  /-- There are finitely many coordinates. -/
  [fintype : Fintype ι]
  /-- The rank of the torus. -/
  rank : ℕ
  /-- The weights with which the torus acts on the coordinates. -/
  weight : ι → Fin rank → ℤ
  /-- The blocks of coordinates. -/
  block : Fin rank → Set ι
  weight_pos : ∀ j, ∀ i ∈ block j, 0 < weight i j
  weight_eq_zero : ∀ j, ∀ i ∈ block j, ∀ j', j < j' → weight i j' = 0
  /-- The homogeneous coordinates of the map to the projective space. -/
  base : κ → ι
  weight_base : ∀ k k', weight (base k) = weight (base k')
  exists_block_eq : ∃ j, block j = Set.range base

namespace TorusSpace

variable {κ : Type} (S : TorusSpace κ)

instance : Fintype S.ι :=
  S.fintype

/-- The points at which no block of coordinates vanishes. -/
def stable : Set (S.ι → ℂ) :=
  {y | ∀ j, ∃ i ∈ S.block j, y i ≠ 0}

/-- A set of points is bounded modulo the torus: each point has a translate whose coordinates are
bounded and in each block not all small. -/
def IsBounded (Y : Set (S.ι → ℂ)) : Prop :=
  ∃ C : ℝ, ∀ y ∈ Y, ∃ t, (∀ i, ‖torusAct S.weight t y i‖ ≤ C) ∧
    ∀ j, ∃ i ∈ S.block j, 1 ≤ C * ‖torusAct S.weight t y i‖

end TorusSpace

/-- A smooth subvariety of an affine space with a torus action whose quotient is compact. -/
structure TorusVariety (κ : Type) extends TorusSpace κ where
  /-- The points. -/
  carrier : Set (ι → ℂ)
  exists_isZariskiClosed : ∃ A, IsZariskiClosed A ∧ carrier = A ∩ toTorusSpace.stable
  isSubmanifoldAt : ∀ y ∈ carrier, IsSubmanifoldAt carrier y
  torusAct_mem : ∀ t, ∀ y ∈ carrier, torusAct weight t y ∈ carrier
  isBounded : toTorusSpace.IsBounded carrier

/-- The homogeneous coordinates of the points of the image in the projective space. -/
def TorusVariety.image {κ : Type} (Y : TorusVariety κ) : Set (κ → ℂ) :=
  (fun y k => y (Y.base k)) '' Y.carrier

/-- A **stage** of weak resolution: a smooth subvariety, given by its ring of functions, of an
affine space with a torus action, with a compact quotient of dimension at most `d`, and
equations. -/
structure Stage (κ : Type) (d : ℕ) extends TorusSpace κ where
  /-- The ring of functions. -/
  ring : Type
  /-- The ring operations. -/
  [commRing : CommRing ring]
  /-- The constant functions. -/
  [algebra : Algebra ℂ ring]
  /-- The coordinates as functions. -/
  coord : ι → ring
  adjoin_coord : Algebra.adjoin ℂ (Set.range coord) = ⊤
  /-- The action of the torus on the functions. -/
  act : (Fin rank → ℂˣ) → ring →ₐ[ℂ] ring
  act_coord : ∀ t i, act t (coord i) = ((∏ j, t j ^ weight i j : ℂˣ) : ℂ) • coord i
  exists_isChart : ∀ φ : ring →ₐ[ℂ] ℂ, (fun i => φ (coord i)) ∈ toTorusSpace.stable →
    ∃ n ≤ rank + d, ∃ x : Fin n → ring, IsChart φ x
  isBounded : toTorusSpace.IsBounded
    {y | y ∈ toTorusSpace.stable ∧ ∃ φ : ring →ₐ[ℂ] ℂ, ∀ i, y i = φ (coord i)}
  /-- The equations. -/
  eqs : Ideal ring
  act_mem_eqs : ∀ t, ∀ g ∈ eqs, act t g ∈ eqs

namespace Stage

variable {κ : Type} {d : ℕ}

instance (X : Stage κ d) : CommRing X.ring :=
  X.commRing

instance (X : Stage κ d) : Algebra ℂ X.ring :=
  X.algebra

noncomputable instance (X : Stage κ d) : Algebra ℚ X.ring :=
  Algebra.compHom X.ring (algebraMap ℚ ℂ)

/-- The points at which no block of coordinates vanishes. -/
def points (X : Stage κ d) : Set (X.ring →ₐ[ℂ] ℂ) :=
  {φ | (fun i => φ (X.coord i)) ∈ X.stable}

/-- The points at which the equations hold. -/
def zeros (X : Stage κ d) : Set (X.ring →ₐ[ℂ] ℂ) :=
  {φ ∈ X.points | ∀ g ∈ X.eqs, φ g = 0}

/-- The homogeneous coordinates of the image of the points in the projective space. -/
def pointImage (X : Stage κ d) : Set (κ → ℂ) :=
  (fun φ k => φ (X.coord (X.base k))) '' X.points

/-- The homogeneous coordinates of the image of the zeros in the projective space. -/
def image (X : Stage κ d) : Set (κ → ℂ) :=
  (fun φ k => φ (X.coord (X.base k))) '' X.zeros

/-- The equations as functions of weight one near a point. -/
def germs (X : Stage κ d) (φ : X.ring →ₐ[ℂ] ℂ) :
    Set (ℚ × Localization.AtPrime (RingHom.ker φ)) :=
  {p | p.1 = 1 ∧ p.2 ∈ X.eqs.map (algebraMap X.ring (Localization.AtPrime (RingHom.ker φ)))}

/-- The lists of weights of the centres of the equations at their zeros. -/
def weights (X : Stage κ d) : Set (List ℚ) :=
  {v | ∃ φ ∈ X.zeros, ∃ l, IsCentre [] (X.germs φ) l ∧
    (∀ q ∈ l, q.1 ∈ IsLocalRing.maximalIdeal (Localization.AtPrime (RingHom.ker φ))) ∧
    l.map Prod.snd = v}

/-- The weights of a centre satisfy the arithmetic of `IsWeightList`. -/
theorem isWeightList_of_mem_weights {X : Stage κ d} {v : List ℚ} (hv : v ∈ X.weights) :
    IsWeightList {1} v := by
  obtain ⟨φ, -, l, hl, -, rfl⟩ := hv
  exact hl.isChain.isWeightList fun p hp => by simp [hp.1]

end Stage

end FurtherNotions.WeightFiltration
