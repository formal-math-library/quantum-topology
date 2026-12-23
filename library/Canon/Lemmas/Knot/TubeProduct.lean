import Canon.Lemmas.Knot.TubeTopology
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Homotopy.Product

/-!
# The open solid torus of a tube is a product

Let `T : Knot.Tube L` be a tubular neighbourhood of a link in a 3-manifold `M`.  The
parametrization `T i : ℝ × ℂ → M` of the `i`-th solid torus is `2π`-periodic in the first
variable and otherwise injective, and it is an open map.  So it induces a homeomorphism of the
product of the circle `ℝ / 2πℤ` and the plane onto its image, which is therefore homotopy
equivalent to a circle.

## Main definitions and results

* `Knot.Tube.circleMap T i`: the map of `AddCircle (2 * π) × ℂ` induced by `T i`.
* `Knot.Tube.isOpenEmbedding_circleMap`: it is an open embedding.
* `Knot.Tube.rangeHomeomorph T i`: the homeomorphism of `AddCircle (2 * π) × ℂ` onto the image
  of `T i`.
* `Knot.Tube.nonempty_homotopyEquiv_range_circle`: the image of `T i` is homotopy equivalent to
  the circle.
-/

open scoped Manifold
open Set Topology

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- The parametrization of the `i`-th solid torus of a tube as a map of the product of the
circle `ℝ / 2πℤ` and the plane: the class of `t` and the point `w` go to `T i (t, w)`. -/
noncomputable def circleMap (T : Tube L) (i : Fin n) (x : AddCircle (2 * Real.pi) × ℂ) : M :=
  Function.Periodic.lift (f := fun t : ℝ => T i (t, x.2)) (fun t => T.periodic i t x.2) x.1

/-- The value of `Knot.Tube.circleMap` at the class of `t` and the point `w` is `T i (t, w)`. -/
@[simp]
theorem circleMap_coe (T : Tube L) (i : Fin n) (t : ℝ) (w : ℂ) :
    T.circleMap i ((t : AddCircle (2 * Real.pi)), w) = T i (t, w) :=
  rfl

/-- The projection of `ℝ × ℂ` onto the product of the circle `ℝ / 2πℤ` and the plane is an open
quotient map. -/
theorem isOpenQuotientMap_prodMap_coe :
    IsOpenQuotientMap (Prod.map ((↑) : ℝ → AddCircle (2 * Real.pi)) (id : ℂ → ℂ)) :=
  QuotientAddGroup.isOpenQuotientMap_mk.prodMap IsOpenQuotientMap.id

/-- The parametrization `T i` is the projection onto the product of the circle and the plane
followed by `Knot.Tube.circleMap`. -/
theorem circleMap_comp_prodMap (T : Tube L) (i : Fin n) :
    T.circleMap i ∘ Prod.map ((↑) : ℝ → AddCircle (2 * Real.pi)) (id : ℂ → ℂ) = T i :=
  rfl

/-- The map `Knot.Tube.circleMap` is continuous. -/
theorem continuous_circleMap (T : Tube L) (i : Fin n) : Continuous (T.circleMap i) :=
  isOpenQuotientMap_prodMap_coe.isQuotientMap.continuous_iff.2 (T.continuous i)

/-- The map `Knot.Tube.circleMap` is injective. -/
theorem injective_circleMap (T : Tube L) (i : Fin n) : Function.Injective (T.circleMap i) := by
  rintro ⟨a, w⟩ ⟨b, w'⟩ h
  induction a using QuotientAddGroup.induction_on with
  | H s =>
    induction b using QuotientAddGroup.induction_on with
    | H t =>
      obtain ⟨-, rfl, k, hk⟩ := T.apply_eq_iff.1 (show T i (s, w) = T i (t, w') from h)
      refine Prod.ext ((QuotientAddGroup.eq (s := AddSubgroup.zmultiples (2 * Real.pi))).2 ?_) rfl
      exact AddSubgroup.mem_zmultiples_iff.2 ⟨-k, by rw [zsmul_eq_mul]; push_cast; linarith⟩

/-- The map `Knot.Tube.circleMap` is open. -/
theorem isOpenMap_circleMap (T : Tube L) (i : Fin n) : IsOpenMap (T.circleMap i) := by
  intro W hW
  have h : T.circleMap i '' W =
      T i '' (Prod.map ((↑) : ℝ → AddCircle (2 * Real.pi)) (id : ℂ → ℂ) ⁻¹' W) := by
    rw [← T.circleMap_comp_prodMap i, image_comp,
      image_preimage_eq _ isOpenQuotientMap_prodMap_coe.surjective]
  rw [h]
  exact T.isOpenMap i _ (hW.preimage isOpenQuotientMap_prodMap_coe.continuous)

/-- The map `Knot.Tube.circleMap` is an open embedding of the product of the circle and the
plane. -/
theorem isOpenEmbedding_circleMap (T : Tube L) (i : Fin n) : IsOpenEmbedding (T.circleMap i) :=
  .of_continuous_injective_isOpenMap (T.continuous_circleMap i) (T.injective_circleMap i)
    (T.isOpenMap_circleMap i)

/-- The image of `Knot.Tube.circleMap` is the image of the parametrization `T i`. -/
theorem range_circleMap (T : Tube L) (i : Fin n) : range (T.circleMap i) = range (T i) := by
  rw [← T.circleMap_comp_prodMap i, range_comp, isOpenQuotientMap_prodMap_coe.surjective.range_eq,
    image_univ]

/-- The image of the `i`-th parametrization of a tube is homeomorphic to the product of the
circle `ℝ / 2πℤ` and the plane. -/
noncomputable def rangeHomeomorph (T : Tube L) (i : Fin n) :
    AddCircle (2 * Real.pi) × ℂ ≃ₜ ↥(range (T i)) :=
  (T.isOpenEmbedding_circleMap i).toIsEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (T.range_circleMap i))

/-- The homeomorphism `Knot.Tube.rangeHomeomorph` sends the class of `t` and the point `w` to
`T i (t, w)`. -/
@[simp]
theorem coe_rangeHomeomorph_coe (T : Tube L) (i : Fin n) (t : ℝ) (w : ℂ) :
    (T.rangeHomeomorph i ((t : AddCircle (2 * Real.pi)), w) : M) = T i (t, w) :=
  rfl

/-- The image of the `i`-th parametrization of a tube, an open solid torus, is homotopy
equivalent to the circle. -/
theorem nonempty_homotopyEquiv_range_circle (T : Tube L) (i : Fin n) :
    Nonempty (ContinuousMap.HomotopyEquiv ↥(range (T i)) Circle) := by
  obtain ⟨c⟩ := ContractibleSpace.hequiv ℂ Unit
  exact ⟨(T.rangeHomeomorph i).symm.toHomotopyEquiv.trans
    (((ContinuousMap.HomotopyEquiv.refl (AddCircle (2 * Real.pi))).prodCongr c).trans
      ((Homeomorph.prodPUnit (AddCircle (2 * Real.pi))).trans
        AddCircle.homeomorphCircle').toHomotopyEquiv)⟩

end Knot.Tube
