import Canon.CobordismSingularities.Structured.Bord
import Canon.Lemmas.FurtherNotions.LinkBundle.CollarMaps

/-!
# Bundles of manifolds with singularities and their placements in `ℝ^∞`

Definition 4.3.2 of Lurie asks of a singularity datum a fibre bundle over its labels whose fibres
are compact manifolds with singularities.  Here such a bundle is given by the tangent vectors of the
strata of its fibres as abstract sets, with their structures and the identifications of their
walls.  A placement sends the vectors to `ℝ^∞`, fibre by fibre; its images are links as in a
`StructuredSingularityDatum`.

## Main definitions

* `FurtherNotions.LinkBundle.FibreFamily X`: families of manifolds with singularities over the labels of
  the greatest codimension of the shape `X`.
* `FurtherNotions.LinkBundle.FibreFamily.place E e`: the shape whose links are the images of `E` under
  the placement `e`.
* `FurtherNotions.LinkBundle.FibreFamily.IsSmoothAlong π e e' p₀`: near the parameter `p₀` the
  placements `e'` are a smooth family of collar maps after `e`.
-/

open CobordismSingularities HigherBord

noncomputable section

namespace FurtherNotions.LinkBundle

variable {n k : ℕ}

/-- The labels of the greatest codimension of a shape, with their bundle. -/
abbrev topBundle (X : StructuredShape n (k + 1)) : StratumBundle (n - ((Fin.last k : ℕ) + 1)) :=
  X.bundle (Fin.last k).succ

/-- The stratum `j` of links of the greatest codimension whose vectors lie in `V`. -/
abbrev TopLink (X : StructuredShape n (k + 1)) (j : Fin (k + 1)) (V : Type) : Type :=
  Set ((V × (ℝ × (topBundle X).Total)) ×
    (X.bundle (j.castLE (Nat.succ_le_succ (Fin.last k).isLt.le))).Total)

/-- The identifications of walls inside links of the greatest codimension: of vectors in `V` of the
stratum of a wall with vectors in `V'` of the stratum above it. -/
abbrev TopWall (X : StructuredShape n (k + 1)) (V V' : Type) : Type :=
  Set ((((topBundle X).Base × V) × PointVector) × V')

/-- The shape with other links of the greatest codimension. -/
abbrev withTop (X : StructuredShape n (k + 1)) (L : ∀ j : Fin (k + 1), TopLink X j PointVector)
    (W : ∀ (i : Fin k) (_ : Fin ((i : ℕ) + 1)), TopWall X PointVector PointVector) :
    StructuredShape n (k + 1) :=
  ⟨X.bundle, Function.update X.link (Fin.last k) L, Function.update X.linkWall (Fin.last k) W⟩

section WithTop

variable (X : StructuredShape n (k + 1)) (L : ∀ j : Fin (k + 1), TopLink X j PointVector)
  (W : ∀ (i : Fin k) (_ : Fin ((i : ℕ) + 1)), TopWall X PointVector PointVector)

/-- The new links. -/
theorem link_withTop (j : Fin (k + 1)) : (withTop X L W).link (Fin.last k) j = L j := by
  show Function.update X.link (Fin.last k) L (Fin.last k) j = L j
  rw [Function.update_self]

/-- The new identifications of walls. -/
theorem linkWall_withTop (i : Fin k) (j : Fin ((i : ℕ) + 1)) :
    (withTop X L W).linkWall (Fin.last k) i j = W i j := by
  show Function.update X.linkWall (Fin.last k) W (Fin.last k) i j = W i j
  rw [Function.update_self]

/-- The shorter shape stays. -/
theorem truncate_withTop :
    (withTop X L W).truncate k (Nat.le_succ k) = X.truncate k (Nat.le_succ k) := by
  refine Sigma.ext rfl (heq_of_eq (Prod.ext ?_ ?_))
  · funext d j
    exact congrFun (Function.update_of_ne (Fin.castSucc_lt_last d).ne L X.link) j
  · funext d d' j
    exact congrFun (congrFun (Function.update_of_ne (Fin.castSucc_lt_last d).ne W X.linkWall) d') j

end WithTop

/-- A family of manifolds with singularities over the labels of the greatest codimension of a shape,
given by the tangent vectors of the strata of its fibres: the values of the vectors of a stratum
with a radial component and a vector at the label, and the identifications of the walls. -/
structure FibreFamily (X : StructuredShape n (k + 1)) where
  /-- The vectors of the strata. -/
  Vec : Fin (k + 1) → Type
  /-- The vectors of a stratum over their labels, with their values in the bundle of the stratum. -/
  link (j : Fin (k + 1)) : TopLink X j (Vec j)
  /-- The identifications of the walls. -/
  linkWall (i : Fin k) (j : Fin ((i : ℕ) + 1)) :
    TopWall X (Vec i.succ) (Vec (j.castLE (Nat.succ_le_succ i.isLt.le)))
  /-- The stratum of a wall consists of vectors of the fibre. -/
  exists_fst (i : Fin k) (j : Fin ((i : ℕ) + 1)) : ∀ w ∈ linkWall i j,
    ∃ z ∈ link i.succ, z.1.1 = w.1.1.2 ∧ z.1.2.2.proj = w.1.1.1
  /-- The wall consists of vectors of the fibre. -/
  exists_snd (i : Fin k) (j : Fin ((i : ℕ) + 1)) : ∀ w ∈ linkWall i j,
    ∃ z ∈ link (j.castLE (Nat.succ_le_succ i.isLt.le)), z.1.1 = w.2 ∧ z.1.2.2.proj = w.1.1.1

namespace FibreFamily

variable {X : StructuredShape n (k + 1)} (E : FibreFamily X)

/-- The vectors of the stratum `j` of the fibre over a label. -/
def vectors (j : Fin (k + 1)) (x : (topBundle X).Base) : Set (E.Vec j) :=
  {v | ∃ z ∈ E.link j, z.1.1 = v ∧ z.1.2.2.proj = x}

/-- The placements of a family in `ℝ^∞` over a space of parameters, in the first place that of the
labels: every vector of a stratum goes to a point and vector of `ℝ^∞`. -/
abbrev Placement (P : Type) : Type := ∀ j : Fin (k + 1), P → E.Vec j → PointVector

variable {E}

/-- The images of the fibres under a placement as links of the greatest codimension. -/
abbrev place (e : E.Placement (topBundle X).Base) : StructuredShape n (k + 1) :=
  withTop X (fun j => (fun z => ((e j z.1.2.2.proj z.1.1, z.1.2), z.2)) '' E.link j)
    fun i j => (fun w => (((w.1.1.1, e i.succ w.1.1.1 w.1.1.2), w.1.2),
      e (j.castLE (Nat.succ_le_succ i.isLt.le)) w.1.1.1 w.2)) '' E.linkWall i j

variable {P : Type} [TopologicalSpace P]

/-- On the set `U` of parameters, with labels `π`, the maps `ψ` of `ℝ^R` are, stratum by stratum, a
smooth family of collar maps that carries the placements `e` to the placements `e'`. -/
structure IsMove {R : ℕ} (π : P → (topBundle X).Base) (e e' : E.Placement P) (U : Set P) (ε : ℝ)
    (ψ : Fin (k + 1) → P → (Fin R → ℝ) → Fin R → ℝ) : Prop where
  /-- The families are smooth. -/
  smooth : ∀ j, IsSmoothFamily U (ψ j)
  /-- The maps are collar maps. -/
  collar : ∀ j, ∀ p ∈ U, IsCollarMap k ε (ψ j p)
  /-- The maps carry the vectors of the fibres to each other. -/
  map : ∀ j, ∀ p ∈ U, ∀ v ∈ E.vectors j (π p), vectorMap (ψ j p) (e j p v) = e' j p v

/-- Near the parameter `p₀` the placements `e'` are a smooth family of collar maps after `e`. -/
def IsSmoothAlong (π : P → (topBundle X).Base) (e e' : E.Placement P) (p₀ : P) : Prop :=
  ∃ (U : Set P) (R : ℕ) (ε : ℝ) (ψ : Fin (k + 1) → P → (Fin R → ℝ) → Fin R → ℝ),
    IsOpen U ∧ p₀ ∈ U ∧ k ≤ R ∧ 0 < ε ∧ IsMove π e e' U ε ψ

/-- The placements of the vectors over a parameter use the coordinates of the strata, and on a wall
they lie over those of its stratum. -/
structure FitsAt (π : P → (topBundle X).Base) (e : E.Placement P) (p : P) : Prop where
  /-- The coordinates of a stratum. -/
  coord : ∀ j, ∀ v ∈ E.vectors j (π p), ∀ c ∉ stratumCoords k (j : ℕ),
    (e j p v).1 c = 0 ∧ (e j p v).2 c = 0
  /-- The coordinates on a wall. -/
  wall : ∀ (i : Fin k) (j : Fin ((i : ℕ) + 1)), ∀ w ∈ E.linkWall i j, w.1.1.1 = π p →
    (stratumCoords k ((i : ℕ) + 1)).indicator
        (e (j.castLE (Nat.succ_le_succ i.isLt.le)) p w.2).1 = (e i.succ p w.1.1.2).1 ∧
      (stratumCoords k ((i : ℕ) + 1)).indicator
        (e (j.castLE (Nat.succ_le_succ i.isLt.le)) p w.2).2 = (e i.succ p w.1.1.2).2

end FibreFamily

end FurtherNotions.LinkBundle
