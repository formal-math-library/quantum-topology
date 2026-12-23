/-
Product submanifolds of the cylinder over a manifold.
-/
import Canon.Lemmas.InstantonFloer.CylinderProductChart
import Canon.Lemmas.InstantonFloer.OrientedCylinder

/-!
# Product submanifolds of the cylinder

For a manifold `Y` of dimension `m` and a set `K` of points of `Y`, the product `[0, 1] × K` is
a subset of the cylinder `[0, 1] × Y`, charted over the half-space of dimension `m + 1`
(`InstantonFloer.OrientedCylinder.Space m Y`).

* `InstantonFloer.OrientedCylinder.cylinderOver K`: the product `[0, 1] × K`.
* `InstantonFloer.OrientedCylinder.isSmoothSubmanifold_cylinderOver`: the product of the segment
  with a smooth submanifold of codimension two is a smooth submanifold of codimension two.
* `InstantonFloer.preimage_incl_cylinderOver`: the product meets the two ends of the cylinder
  cobordism in the two copies of `K`.
* `InstantonFloer.image_cylinderOver`: the diffeomorphism of the cylinder onto `Y × [0, 1]`
  carries the product onto `K × [0, 1]`.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Manifold.ProdOverHalfSpace

noncomputable section

namespace InstantonFloer.OrientedCylinder

variable {m : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Y]

/-- The product `[0, 1] × K` in the cylinder over `Y`, for a set `K` of points of `Y`. -/
def cylinderOver (K : Set Y) : Set (Space m Y) :=
  {p | (toProd p).2 ∈ K}

/-- A point of the cylinder lies in `[0, 1] × K` exactly when its point of `Y` lies in `K`. -/
theorem mem_cylinderOver {K : Set Y} {p : Space m Y} : p ∈ cylinderOver K ↔ (toProd p).2 ∈ K :=
  Iff.rfl

/-- The point `(a, y)` of the cylinder lies in `[0, 1] × K` exactly when `y` lies in `K`. -/
theorem ofProd_mem_cylinderOver {K : Set Y} (a : Icc (0 : ℝ) 1) (y : Y) :
    (ofProd (a, y) : Space m Y) ∈ cylinderOver K ↔ y ∈ K :=
  Iff.rfl

/-- The product of the segment with the empty set is empty. -/
@[simp]
theorem cylinderOver_empty : cylinderOver (∅ : Set Y) = (∅ : Set (Space m Y)) :=
  rfl

/-- The product of the segment with a closed set is closed. -/
theorem isClosed_cylinderOver {K : Set Y} (hK : IsClosed K) :
    IsClosed (cylinderOver K : Set (Space m Y)) :=
  hK.preimage (continuous_snd.comp
    (ModelChange.homeomorph _ (Icc (0 : ℝ) 1 × Y) _).symm.continuous)

/-- The product of the segment with a smooth submanifold of codimension two of `Y` is a smooth
submanifold of codimension two of the cylinder `[0, 1] × Y`, cut out near its boundary points
by half-planes. -/
theorem isSmoothSubmanifold_cylinderOver [IsManifold (𝓡 m) ∞ Y] (hm : 2 ≤ m) {K : Set Y}
    (hK : IsSmoothSubmanifold (𝓡 m) K) :
    IsSmoothSubmanifold (𝓡∂ (m + 1)) (cylinderOver K : Set (Space m Y)) := by
  refine ⟨isClosed_cylinderOver hK.1, fun p hp => ?_⟩
  obtain ⟨φ, hφ, hpφ, hφK⟩ := hK.2 _ hp
  refine ⟨prodChart (toProd p).1 φ, prodChart_mem_maximalAtlas _ hφ,
    (mem_prodChart_source _ _ _).2 ⟨mem_chart_source _ _, hpφ⟩, fun q hq => ?_⟩
  obtain ⟨-, hq2⟩ := (mem_prodChart_source _ _ _).1 hq
  rw [mem_cylinderOver, hφK _ hq2]
  constructor
  · intro h i hi
    have hi0 : i ≠ 0 := by
      rintro rfl
      simp at hi
      omega
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hi0
    have := h j (by simpa using hi)
    rw [modelWithCornersSelf_coe, id] at this
    change (prodChart (toProd p).1 φ q).1 j.succ = 0
    rw [prodChart_apply_succ, this]
  · intro h j hj
    have := h j.succ (by simp; omega)
    change (prodChart (toProd p).1 φ q).1 j.succ = 0 at this
    rwa [prodChart_apply_succ] at this

end InstantonFloer.OrientedCylinder

namespace InstantonFloer

open OrientedCylinder

variable {m : ℕ} (M : BordismB.ClosedOrientedManifold m)

/-- The product `[0, 1] × K` meets the two ends of the cylinder over `M` in the copies of
`K`. -/
theorem preimage_incl_cylinderOver (K : Set M.carrier) :
    (BordismB.cylinder M).toCobordism.incl ⁻¹' (cylinderOver K : Set (Space m M.carrier)) =
      Sum.inl '' K ∪ Sum.inr '' K := by
  have h1 : ∀ y, (BordismB.cylinder M).toCobordism.incl (Sum.inl y) ∈
      (cylinderOver K : Set (Space m M.carrier)) ↔ y ∈ K := fun y =>
    iff_of_eq (congrArg (fun p : Space m M.carrier => p ∈ cylinderOver K) (cylinder_incl_inl M y))
  have h2 : ∀ y, (BordismB.cylinder M).toCobordism.incl (Sum.inr y) ∈
      (cylinderOver K : Set (Space m M.carrier)) ↔ y ∈ K := fun y =>
    iff_of_eq (congrArg (fun p : Space m M.carrier => p ∈ cylinderOver K) (cylinder_incl_inr M y))
  ext (y | y)
  · exact (h1 y).trans (by simp)
  · exact (h2 y).trans (by simp)

/-- The diffeomorphism of the cylinder over `M` onto `M × [0, 1]` carries the product
`[0, 1] × K` onto `K × [0, 1]`. -/
theorem image_cylinderOver (K : Set M.carrier) :
    BordismB.cylinderDiffeomorphSwap M '' (cylinderOver K : Set (Space m M.carrier)) =
      K ×ˢ (univ : Set (Icc (0 : ℝ) 1)) := by
  ext ⟨y, t⟩
  constructor
  · rintro ⟨p, hp, hpy⟩
    have h2 : (toProd (m := m) (P := Icc (0 : ℝ) 1 × M.carrier) p).2 = y :=
      congrArg Prod.fst hpy
    exact ⟨h2 ▸ hp, mem_univ _⟩
  · rintro ⟨hy, -⟩
    exact ⟨(ofProd (t, y) : Space m M.carrier), hy, rfl⟩

end InstantonFloer
