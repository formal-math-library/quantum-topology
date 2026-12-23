/-
The coloured configurations of the slices are the labelled ones.
-/
import Canon.Lemmas.Links2.Proofs.TangleGeneral.SmoothCurves
import Canon.Published2.LabelledConfiguration
import Canon.TangleGeneral.Slices.Proofs.LabelledZero.Coloured
import Mathlib.AlgebraicTopology.SingularSet

/-!
# Coloured configurations are labelled configurations

In a coloured configuration over the standard simplex each curve carries a continuous map of the
simplex to a space `X`.  These are the labelled configurations with labels in the singular
simplices of `X`.  Coloured configurations are pulled back along all affine maps of simplices,
labelled ones along those that send vertices to vertices in their order.

## Main results

* `Published2.Links.LabelledConfiguration.colouredEquiv`: the two are the same.
* `Published2.Links.LabelledConfiguration.colouredEquiv_pull`: the pullbacks agree.
-/

open CategoryTheory Simplicial Opposite InfinityCat
open Canon (TopologicalSimplex)
open Published2.LabelledConfiguration (MovingPoint Simplex)
open TangleGeneral.DimensionZero (Curve Coloured colourPull)
open scoped Manifold

noncomputable section

namespace Published2.Links.LabelledConfiguration

variable (X : Type) [TopologicalSpace X] {d : ℕ} (K : Fin d → SimplexCategory) (q : ℕ)

/-- A curve with its colour and its cell is a moving point: the colour is a singular simplex. -/
def movingPointEquiv : C(TopologicalSimplex q, X) × (Curve d q × DeltaN.Cell K) ≃
    MovingPoint (TopCat.toSSet.obj (TopCat.of X)) (fun i => (K i).len) q where
  toFun a := ⟨SmoothCurves.curveEquiv d q a.2.1,
    (TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋q⦌)).symm a.1, a.2.2⟩
  invFun p := (TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋q⦌) p.label,
    (SmoothCurves.curveEquiv d q).symm p.place, p.box)
  left_inv a := by simp
  right_inv p := by simp

/-- **The coloured configurations** over the standard simplex **are the labelled configurations**
with labels in the singular simplices. -/
@[simps apply_points]
def colouredEquiv : Coloured X K q ≃
    Simplex (TopCat.toSSet.obj (TopCat.of X)) (fun i => (K i).len) q where
  toFun σ :=
    { points := movingPointEquiv X K q '' σ.points
      finite_points := σ.points.finite_toSet.image _
      place_ne := by
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ h s hs
        exact h (congrArg _ (σ.eq_of_toFun_eq a ha b hb s hs))
      place_lt := by
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
        exact σ.lt_of_cell_lt a ha b hb }
  invFun c :=
    { points := (c.finite_points.image (movingPointEquiv X K q).symm).toFinset
      eq_of_toFun_eq := by
        simp only [Set.Finite.mem_toFinset]
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ s hs
        by_contra h
        exact c.place_ne a ha b hb (fun e => h (congrArg _ e)) s hs
      lt_of_cell_lt := by
        simp only [Set.Finite.mem_toFinset]
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
        exact c.place_lt a ha b hb }
  left_inv σ := by
    refine Coloured.ext (Finset.coe_injective ?_)
    simp [Set.image_image]
  right_inv c := by
    refine Simplex.ext ?_
    simp [Set.image_image]

variable {X K q} {r : ℕ}

/-- The affine map that sends vertices to vertices. -/
theorem affinePoint_vertex_comp (f : Fin (r + 1) → Fin (q + 1)) (z : TopologicalSimplex r) :
    TopologicalSimplex.affinePoint (fun k => stdSimplex.vertex (f k)) z = stdSimplex.map f z := by
  refine Subtype.ext (funext fun j => ?_)
  rw [TopologicalSimplex.affinePoint_apply]
  change _ = FunOnFinite.linearMap ℝ ℝ f z j
  simp [FunOnFinite.linearMap_apply_apply, Pi.single_apply, Finset.sum_filter, eq_comm]
  rfl

/-- **The pullbacks agree** for the affine maps that send vertices to vertices in their order. -/
theorem colouredEquiv_pull (f : ⦋r⦌ ⟶ ⦋q⦌) (σ : Coloured X K q) :
    colouredEquiv X K r (σ.pull fun k => stdSimplex.vertex (f.toOrderHom k)) =
      (colouredEquiv X K q σ).pull f := by
  have key : ∀ a : C(TopologicalSimplex q, X) × (Curve d q × DeltaN.Cell K),
      movingPointEquiv X K r (colourPull (fun k => stdSimplex.vertex (f.toOrderHom k)) a.1,
        a.2.1.pull fun k => stdSimplex.vertex (f.toOrderHom k), a.2.2) =
          (movingPointEquiv X K q a).pull f := fun a => by
    refine MovingPoint.ext ?_ ?_ rfl
    · refine Subtype.ext (funext fun z => ?_)
      exact congrArg a.2.1.toFun (affinePoint_vertex_comp _ z)
    · refine (TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋r⦌)).injective (ContinuousMap.ext fun z => ?_)
      exact congrArg a.1 (affinePoint_vertex_comp _ z)
  refine Simplex.ext ?_
  simp only [colouredEquiv_apply_points, Coloured.pull, Finset.coe_image, Set.image_image, key]
  exact (Set.image_image (MovingPoint.pull f) (movingPointEquiv X K q) σ.points).symm

end Published2.Links.LabelledConfiguration

end
