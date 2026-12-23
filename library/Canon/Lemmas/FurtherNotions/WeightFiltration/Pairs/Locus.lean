/-
Closed conditions on the points of finitely many smooth projective varieties.
-/
import Canon.AlgebraicGeometry.Grassmannian.WeightFiltration
import Canon.Lemmas.FurtherNotions.WeightFiltration.Pairs.Product

/-!
# Closed sets of families of points

The families of points of finitely many smooth projective varieties are the points of one projective
variety.  The families on which two regular maps agree form a closed set, so fibre products and the
matching objects of semi-simplicial varieties are projective varieties.

## Main definitions

* `FurtherNotions.WeightFiltration.IsClosedLocus X R`: the set `R` of families of points is Zariski
  closed.

## Main results

* `FurtherNotions.WeightFiltration.isClosedLocus_univ`, `isClosedLocus_iInter`, `isClosedLocus_eq`.
-/

open Module Module.Grassmannian Set Topology

namespace FurtherNotions.WeightFiltration

attribute [local instance] Grassmannian.classicalTopology

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The coordinates of finitely many vectors, in one sequence. -/
noncomputable def coordinateEquiv (n : ι → ℕ) :
    (Fin (∑ i, n i) → ℂ) ≃ₗ[ℂ] ∀ i, Fin (n i) → ℂ :=
  (LinearEquiv.funCongrLeft ℂ ℂ (finSumEquivSigma n).symm).trans
    (LinearEquiv.piCurry ℂ fun (_ : ι) (_ : Fin (n _)) => ℂ)

variable (X : ι → SmoothProjectiveVariety)

/-- The pair of subspaces of one space that stands for a family of points. -/
noncomputable def familyPoint (x : ∀ i, (X i).points) :
    Grassmannian ℂ (Fin (∑ i, (X i).dim) → ℂ) (∑ i, (X i).codimFst) ×
      Grassmannian ℂ (Fin (∑ i, (X i).dim) → ℂ) (∑ i, (X i).codimSnd) :=
  productPair (coordinateEquiv fun i => (X i).dim) (fun i => (X i).points) x

/-- The set `R` of families of points of the varieties `X i` is **Zariski closed** in their
product. -/
def IsClosedLocus (R : Set (∀ i, (X i).points)) : Prop :=
  IsZariskiClosedPair (familyPoint X '' R)

variable {X}

/-- The set of all families of points is Zariski closed. -/
theorem isClosedLocus_univ : IsClosedLocus X univ := by
  rw [IsClosedLocus, image_univ]
  exact isZariskiClosedPair_range_productPair _ _ fun i => (X i).isZariskiClosed

/-- Closed sets are closed under intersections. -/
theorem isClosedLocus_iInter {κ : Sort*} {R : κ → Set (∀ i, (X i).points)}
    (hR : ∀ k, IsClosedLocus X (R k)) : IsClosedLocus X (⋂ k, R k) := by
  have h := isZariskiClosedPair_inter isClosedLocus_univ (isZariskiClosedPair_iInter hR)
  rw [IsClosedLocus]
  convert h using 1
  ext W
  rw [mem_inter_iff, mem_iInter]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, mem_univ x, rfl⟩, fun k => ⟨x, mem_iInter.1 hx k, rfl⟩⟩
  · rintro ⟨⟨x, -, rfl⟩, h⟩
    refine ⟨x, mem_iInter.2 fun k => ?_, rfl⟩
    obtain ⟨y, hy, hyx⟩ := h k
    exact productPair_injective _ _ hyx ▸ hy

/-- The families whose members have the same image under two regular maps form a closed set. -/
theorem isClosedLocus_eq {V : Type*} [AddCommGroup V] [Module ℂ V] {a b : ℕ}
    {Y : Set (Grassmannian ℂ V a × Grassmannian ℂ V b)} (i j : ι) {f : (X i).points → Y}
    {g : (X j).points → Y} (hf : IsRegularPairMap _ _ f) (hg : IsRegularPairMap _ _ g) :
    IsClosedLocus X {x | f (x i) = g (x j)} := by
  let E := coordinateEquiv fun i => (X i).dim
  have h := isZariskiClosedPair_eqLocus
    (isZariskiClosedPair_range_productPair E _ fun i => (X i).isZariskiClosed)
    (isRegularPairMap_comp hf (isRegularPairMap_factor E (fun i => (X i).points) i))
    (isRegularPairMap_comp hg (isRegularPairMap_factor E (fun i => (X i).points) j))
  rw [IsClosedLocus]
  convert h using 1
  ext W
  have hx : ∀ x, factor E (fun i => (X i).points) ⟨familyPoint X x, x, rfl⟩ = x :=
    factor_productPair E fun i => (X i).points
  constructor
  · rintro ⟨x, h, rfl⟩
    exact ⟨⟨x, rfl⟩, by rw [hx]; exact h⟩
  · rintro ⟨⟨x, rfl⟩, h⟩
    exact ⟨x, (congrArg (fun y : ∀ i, (X i).points => f (y i) = g (y j)) (hx x)).mp h, rfl⟩

end FurtherNotions.WeightFiltration
