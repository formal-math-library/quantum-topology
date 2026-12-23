/-
Families of chains of the grid complex of a link indexed by the sets of its components.
-/
import Canon.Grid.Complex
import Canon.Lemmas.Grid.ComplexFiltered
import Canon.Lemmas.Grid.TotalAlexander
import Mathlib.Data.ZMod.Basic

/-!
# Cluster families

Let the components of a link be numbered by `Fin l` and sorted into clusters, in a cobordism the
components of the part of the surface below the link.  A cluster family of level `L` of a grid
diagram of the link, with a marked column `m t` on each component, is a chain `v T` of the grid
complex over the field with two elements for every set `T` of components such that

* `∂ (v T) = ∑_{t ∈ T} U_{m t} · v (T - t)`,
* `v T` is homogeneous of Maslov grading `c - #T`, for `c` clusters, and of total Alexander level
  at most `L - #T`,
* the coefficient of `v T` at the state `Grid.Diagram.topState`, into which no rectangle without
  `O` enters, is `1` exactly if `T` has one component in each cluster.

For a knot such a family of level `k + 1` is the same as a class of `Ĉ` of level `k`.  Grid moves,
births, deaths and saddles carry cluster families to cluster families, which makes the level
monotone along movies.

## Main definitions

* `Grid.Diagram.totalLevel`: the filtration by the total Alexander function.
* `Grid.Diagram.topState`, `Grid.Diagram.topCoeff`: the state and the functional.
* `Grid.IsTransversal`, `Grid.numClusters`: transversals and the number of the clusters.
* `Grid.Diagram.HasClusterFamily`: some cluster family of a level exists.
-/

namespace Grid

/-- The number of clusters of a map from the components to cluster names. -/
def numClusters {l : ℕ} (cl : Fin l → ℕ) : ℕ :=
  (Finset.univ.image cl).card

/-- A set of components meets every cluster in exactly one component. -/
def IsTransversal {l : ℕ} (cl : Fin l → ℕ) (T : Finset (Fin l)) : Prop :=
  ∀ i, ∃! t, t ∈ T ∧ cl t = cl i

namespace Diagram

variable {n l : ℕ}

/-- The level `K` of the filtration of the grid complex by the total Alexander function: the
span of the `U ^ a x` with `A(x) - ∑ a ≤ K`. -/
noncomputable def totalLevel (G : Diagram n) (K : ℤ) :
    Submodule (MvPolynomial (Fin n) (ZMod 2))
      (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) :=
  Submodule.span (MvPolynomial (Fin n) (ZMod 2))
    {c | ∃ (x : Equiv.Perm (Fin n)) (a : Fin n →₀ ℕ),
      G.totalAlexander x - ∑ i, (a i : ℤ) ≤ K ∧ c = Finsupp.single x (MvPolynomial.monomial a 1)}

/-- The state of the upper left corners of the squares with an `O`. -/
def topState (G : Diagram n) : Equiv.Perm (Fin n) :=
  G.O.trans (finRotate n)

/-- The constant coefficient of a chain at the state of the upper left corners of the `O`s. -/
noncomputable def topCoeff (G : Diagram n) :
    (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) →+ ZMod 2 :=
  MvPolynomial.constantCoeff.toAddMonoidHom.comp (Finsupp.applyAddHom G.topState)

/-- The family `v` is a cluster family of level `L` for the marked columns `m` and the clusters
`cl`. -/
structure IsClusterFamily (G : Diagram n) (m : Fin l → Fin n) (cl : Fin l → ℕ) (L : ℤ)
    (v : Finset (Fin l) → Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) : Prop where
  /-- The differential of a member is the combination of the smaller members. -/
  differential : ∀ T, G.differential (ZMod 2) (fun _ => 1) (v T) =
    ∑ t ∈ T, (MvPolynomial.X (m t) : MvPolynomial (Fin n) (ZMod 2)) • v (T.erase t)
  /-- The level of a member. -/
  level : ∀ T, v T ∈ G.totalLevel (L - T.card)
  /-- The Maslov grading of a member. -/
  degree : ∀ T, v T ∈ G.maslovPiece (ZMod 2) ((numClusters cl : ℤ) - T.card)
  /-- The coefficient at the top state finds the transversals. -/
  topCoeff_eq : ∀ T, (IsTransversal cl T → G.topCoeff (v T) = 1) ∧
    (¬ IsTransversal cl T → G.topCoeff (v T) = 0)

/-- The diagram has a cluster family of level `L` for the marked columns and the clusters. -/
def HasClusterFamily (G : Diagram n) (m : Fin l → Fin n) (cl : Fin l → ℕ) (L : ℤ) : Prop :=
  ∃ v, G.IsClusterFamily m cl L v

end Diagram

end Grid
