import Canon.Lemmas.Khovanov.ArcAlgebra.DiagonalCollapse
import Canon.Lemmas.SingularCohomology.ClosedMayerVietoris

/-!
# Mayer-Vietoris for two unions of diagonals

A closed set `X` of configurations in a cube that is invariant and is the union of two unions of
diagonals `S` and `T` satisfies Mayer-Vietoris for `S` and `T`: their collapse neighbourhoods
form an open cover with the same cohomology.

## Main definitions

* `DiagonalCollapse.part X R`: a union of diagonals as a subset of the space `X`.

## Main results

* `DiagonalCollapse.exists_map_eq_of_diagonal_cover`: exactness at the middle.
* `DiagonalCollapse.eq_zero_of_diagonal_cover`,
  `DiagonalCollapse.eq_zero_of_diagonal_cover_zero`: injectivity.
-/

universe v w

open AlgebraicTopology

namespace DiagonalCollapse

variable {ι : Type} [Fintype ι] {κ κ₁ κ₂ : Type*} {X : Set (ι → ℝ)}
  {R : Type w} [CommRing R] {A : Type v} [AddCommGroup A] [Module R A]

/-- A union of diagonals, as a subset of the space `X`. -/
def part (X : Set (ι → ℝ)) (E : κ → Set (ι × ι)) : Set X :=
  {x | (x : ι → ℝ) ∈ diagonalSet X E}

/-- The neighbourhood of a union of diagonals, as a subset of the space `X`. -/
def thickPart (X : Set (ι → ℝ)) (E : κ → Set (ι × ι)) : Set X :=
  {x | (x : ι → ℝ) ∈ linkedSet X E}

/-- A union of diagonals lies in its neighbourhood. -/
theorem part_subset_thickPart (X : Set (ι → ℝ)) (E : κ → Set (ι × ι)) :
    part X E ⊆ thickPart X E := fun _ hx => diagonalSet_subset_linkedSet X E hx

/-- The neighbourhood is open. -/
theorem isOpen_thickPart (X : Set (ι → ℝ)) (E : κ → Set (ι × ι)) : IsOpen (thickPart X E) :=
  isOpen_linkedSet X E

/-- The common part of two unions of diagonals is the union of their intersections. -/
theorem part_inter (X : Set (ι → ℝ)) (E₁ : κ₁ → Set (ι × ι)) (E₂ : κ₂ → Set (ι × ι)) :
    part X E₁ ∩ part X E₂ = part X (fun k : κ₁ × κ₂ => E₁ k.1 ∪ E₂ k.2) := by
  ext x
  constructor
  · rintro ⟨⟨hx, a, ha⟩, -, b, hb⟩
    exact ⟨hx, (a, b), fun pq hpq => hpq.elim (ha pq) (hb pq)⟩
  · rintro ⟨hx, k, hk⟩
    exact ⟨⟨hx, k.1, fun pq h => hk pq (Or.inl h)⟩, hx, k.2, fun pq h => hk pq (Or.inr h)⟩

/-- The common part of two neighbourhoods is the neighbourhood of the common part. -/
theorem thickPart_inter (X : Set (ι → ℝ)) (E₁ : κ₁ → Set (ι × ι)) (E₂ : κ₂ → Set (ι × ι)) :
    thickPart X E₁ ∩ thickPart X E₂ = thickPart X (fun k : κ₁ × κ₂ => E₁ k.1 ∪ E₂ k.2) := by
  ext x
  constructor
  · rintro ⟨⟨hx, a, ha⟩, -, b, hb⟩
    exact ⟨hx, (a, b), fun pq hpq => hpq.elim (ha pq) (hb pq)⟩
  · rintro ⟨hx, k, hk⟩
    exact ⟨⟨hx, k.1, fun pq h => hk pq (Or.inl h)⟩, hx, k.2, fun pq h => hk pq (Or.inr h)⟩

/-- A subset of `X` given by a set of configurations inside `X` is homeomorphic to that set. -/
def subsetHomeomorph {S : Set (ι → ℝ)} (h : S ⊆ X) :
    {x : X | (x : ι → ℝ) ∈ S} ≃ₜ S where
  toFun x := ⟨x.1.1, x.2⟩
  invFun y := ⟨⟨y.1, h y.2⟩, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Restriction from the neighbourhood to the union of diagonals is bijective in cohomology. -/
theorem bijective_map_thickPart (hX : Invariant X) (E : κ → Set (ι × ι)) (k : ℕ) :
    Function.Bijective
      (singularCohomologyB.map R A k (inclusionMap (part_subset_thickPart X E))) :=
  singularCohomologyB.bijective_map_of_homotopyEquiv
    (((subsetHomeomorph fun _ hx => hx.1).toHomotopyEquiv.trans
      (diagonalHomotopyEquiv hX E)).trans
      (subsetHomeomorph fun _ hx => hx.1).symm.toHomotopyEquiv)
    _ rfl k

/-- Restriction from the common part of two neighbourhoods to the common part of two unions of
diagonals is bijective in cohomology. -/
theorem bijective_map_thickPart_inter (hX : Invariant X) (E₁ : κ₁ → Set (ι × ι))
    (E₂ : κ₂ → Set (ι × ι)) (k : ℕ) :
    Function.Bijective (singularCohomologyB.map R A k (inclusionMap
      (Set.inter_subset_inter (part_subset_thickPart X E₁) (part_subset_thickPart X E₂)))) := by
  have h : ∀ {S T : Set X} (hST : S ⊆ T), S = part X (fun k : κ₁ × κ₂ => E₁ k.1 ∪ E₂ k.2) →
      T = thickPart X (fun k : κ₁ × κ₂ => E₁ k.1 ∪ E₂ k.2) →
      Function.Bijective (singularCohomologyB.map R A k (inclusionMap hST)) := by
    intro S T hST hS hT
    subst hS hT
    exact bijective_map_thickPart hX _ k
  exact h _ (part_inter X E₁ E₂) (thickPart_inter X E₁ E₂)

variable {E₁ : κ₁ → Set (ι × ι)} {E₂ : κ₂ → Set (ι × ι)}

/-- The neighbourhoods cover when the unions of diagonals do. -/
theorem thickPart_union_eq_univ (hcov : part X E₁ ∪ part X E₂ = Set.univ) :
    thickPart X E₁ ∪ thickPart X E₂ = Set.univ :=
  Set.eq_univ_iff_forall.2 fun x => (Set.eq_univ_iff_forall.1 hcov x).imp
    (fun h => part_subset_thickPart X E₁ h) fun h => part_subset_thickPart X E₂ h

/-- Two classes of the two parts with the same restriction to their common part are the
restrictions of a class of `X`. -/
theorem exists_map_eq_of_diagonal_cover (hX : Invariant X)
    (hcov : part X E₁ ∪ part X E₂ = Set.univ) {k : ℕ}
    (α : singularCohomologyB R (part X E₁) A k) (β : singularCohomologyB R (part X E₂) A k)
    (h : singularCohomologyB.map R A k (inclusionMap Set.inter_subset_left) α =
      (singularCohomologyB.map R A k (inclusionMap Set.inter_subset_right) β :
        singularCohomologyB R ↥(part X E₁ ∩ part X E₂) A k)) :
    ∃ γ : singularCohomologyB R X A k,
      singularCohomologyB.map R A k (subsetInclusion (part X E₁)) γ = α ∧
        singularCohomologyB.map R A k (subsetInclusion (part X E₂)) γ = β :=
  singularCohomologyB.exists_map_eq_of_thickening (isOpen_thickPart X E₁) (isOpen_thickPart X E₂)
    (thickPart_union_eq_univ hcov) (part_subset_thickPart X E₁) (part_subset_thickPart X E₂)
    (bijective_map_thickPart hX E₁ k) (bijective_map_thickPart hX E₂ k)
    (bijective_map_thickPart_inter hX E₁ E₂ k) α β h

/-- If every class of degree `k` of the common part is a sum of classes restricted from the two
parts, a class of degree `k + 1` of `X` that restricts to zero on both parts is zero. -/
theorem eq_zero_of_diagonal_cover (hX : Invariant X)
    (hcov : part X E₁ ∪ part X E₂ = Set.univ) {k : ℕ}
    (hsurj : ∀ g : singularCohomologyB R ↥(part X E₁ ∩ part X E₂) A k,
      ∃ (α : singularCohomologyB R (part X E₁) A k) (β : singularCohomologyB R (part X E₂) A k),
      singularCohomologyB.map R A k (inclusionMap Set.inter_subset_left) α +
        singularCohomologyB.map R A k (inclusionMap Set.inter_subset_right) β = g)
    (γ : singularCohomologyB R X A (k + 1))
    (hγ₁ : singularCohomologyB.map R A (k + 1) (subsetInclusion (part X E₁)) γ = 0)
    (hγ₂ : singularCohomologyB.map R A (k + 1) (subsetInclusion (part X E₂)) γ = 0) : γ = 0 :=
  singularCohomologyB.eq_zero_of_thickening (isOpen_thickPart X E₁) (isOpen_thickPart X E₂)
    (thickPart_union_eq_univ hcov) (part_subset_thickPart X E₁) (part_subset_thickPart X E₂)
    (bijective_map_thickPart hX E₁) (bijective_map_thickPart hX E₂)
    (bijective_map_thickPart_inter hX E₁ E₂) hsurj γ hγ₁ hγ₂

/-- A class of degree zero of `X` that restricts to zero on both parts is zero. -/
theorem eq_zero_of_diagonal_cover_zero (hX : Invariant X)
    (hcov : part X E₁ ∪ part X E₂ = Set.univ) (γ : singularCohomologyB R X A 0)
    (hγ₁ : singularCohomologyB.map R A 0 (subsetInclusion (part X E₁)) γ = 0)
    (hγ₂ : singularCohomologyB.map R A 0 (subsetInclusion (part X E₂)) γ = 0) : γ = 0 :=
  singularCohomologyB.eq_zero_of_thickening_zero (isOpen_thickPart X E₁) (isOpen_thickPart X E₂)
    (thickPart_union_eq_univ hcov) (part_subset_thickPart X E₁) (part_subset_thickPart X E₂)
    (bijective_map_thickPart hX E₁ 0) (bijective_map_thickPart hX E₂ 0) γ hγ₁ hγ₂

end DiagonalCollapse
