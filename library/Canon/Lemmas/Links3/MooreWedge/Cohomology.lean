/-
The cohomology of a finite wedge of well-pointed spaces.
-/
import Canon.Lemmas.RelativeCohomology.Pointed
import Canon.Lemmas.Topology.WedgeWellPointed

/-!
# The cohomology of a finite wedge

A wedge of pointed spaces retracts onto each of its summands, by the map that is constant on the
others.  So every family of classes of the summands comes from a class of the wedge when there are
finitely many summands, and the reduced cohomology of the wedge is the product of those of the
summands.

## Main results

* `Published3.MooreWedge.bijective_restrict`: the restrictions to the summands are bijective.
-/

open CategoryTheory Limits AlgebraicTopology PointedTopCat

universe u v w

noncomputable section

namespace Published3.MooreWedge

variable {J : Type u} (X : J → PointedTopCat.{u})

/-- The constant pointed map. -/
def constMap (A B : PointedTopCat.{u}) : A ⟶ B :=
  Under.homMk (TopCat.ofHom (ContinuousMap.const _ B.pt)) (by ext ⟨⟩; rfl)

open Classical in
/-- The retraction of the wedge onto a summand, which is constant on the other summands. -/
def retraction (j : J) : iWedge X ⟶ X j :=
  (iWedgeIsColimit X).desc (Cofan.mk (X j) fun i =>
    if h : i = j then eqToHom (congrArg X h) else constMap (X i) (X j))

theorem ι_retraction_self (j : J) : iWedge.ι X j ≫ retraction X j = 𝟙 (X j) := by
  refine ((iWedgeIsColimit X).fac _ ⟨j⟩).trans ?_
  simp

theorem ι_retraction_of_ne {i j : J} (h : i ≠ j) :
    iWedge.ι X i ≫ retraction X j = constMap (X i) (X j) := by
  refine ((iWedgeIsColimit X).fac _ ⟨i⟩).trans ?_
  simp [h]

variable (R : Type w) [CommRing R] (A : Type v) [AddCommGroup A] [Module R A] (n : ℕ)

/-- The restriction of the classes of the wedge to the summands. -/
def restrict : relativeCohomology R (iWedge X).right A {(iWedge X).pt} n →ₗ[R]
    ∀ j, relativeCohomology R (X j).right A {(X j).pt} n :=
  LinearMap.pi fun j => relativeCohomology.pointedMap R A n (iWedge.ι X j).right.hom
    (iWedge_ι_pt X j)

theorem restrict_apply (c : relativeCohomology R (iWedge X).right A {(iWedge X).pt} n) (j : J) :
    restrict X R A n c j = relativeCohomology.pointedMap R A n (iWedge.ι X j).right.hom
      (iWedge_ι_pt X j) c := rfl

/-- **The cohomology of a finite wedge** is the product of the cohomologies of the summands. -/
theorem bijective_restrict [Finite J] (hX : ∀ j, (X j).IsWellPointed) :
    Function.Bijective (restrict X R A n) := by
  classical
  have := Fintype.ofFinite J
  refine ⟨(injective_iff_map_eq_zero _).2 fun c hc =>
    eq_zero_of_forall_pointedMap_ι_eq_zero R A hX fun j => by
      rw [← restrict_apply, hc, Pi.zero_apply], fun c => ?_⟩
  have hr : ∀ j, (retraction X j).right.hom (iWedge X).pt = (X j).pt := fun j =>
    ConcreteCategory.congr_hom (Under.w (retraction X j)) PUnit.unit
  refine ⟨∑ j, relativeCohomology.pointedMap R A n (retraction X j).right.hom (hr j) (c j),
    funext fun i => ?_⟩
  rw [restrict_apply, map_sum, Finset.sum_eq_single i]
  · have h : ∀ x, (retraction X i).right.hom ((iWedge.ι X i).right.hom x) = x := fun x =>
      congrArg (fun f : X i ⟶ X i => f.right.hom x) (ι_retraction_self X i)
    exact (relativeCohomology.pointedMap_pointedMap_of_eq R A n _ _ (ContinuousMap.id _)
      (iWedge_ι_pt X i) (hr i) rfl h _).trans (relativeCohomology.pointedMap_id R A n _ rfl _)
  · intro j _ hj
    have h : ∀ x, (retraction X j).right.hom ((iWedge.ι X i).right.hom x) = (X j).pt := fun x =>
      congrArg (fun f : X i ⟶ X j => f.right.hom x) (ι_retraction_of_ne X hj.symm)
    exact (relativeCohomology.pointedMap_pointedMap_of_eq R A n _ _
      (ContinuousMap.const _ (X j).pt) (iWedge_ι_pt X i) (hr j) rfl h _).trans
        (relativeCohomology.pointedMap_of_forall_eq_pt R A n _ _ (fun _ => rfl) _)
  · exact fun h => absurd (Finset.mem_univ i) h

end Published3.MooreWedge

end
