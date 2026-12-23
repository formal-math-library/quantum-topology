/-
Homology classes of closed curves, in a space and on the torus.
-/
import Canon.FundamentalGroup.FreeLoop
import Canon.Lemmas.FundamentalGroup.Torus
import Canon.Lemmas.FundamentalGroup.TorusFreeLoop
import Canon.Lemmas.Links2.Homology.Hurewicz
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Canon.Published2.Homology.HurewiczIso

/-!
# Homology classes of closed curves

The homology class of a closed curve is the image under the Hurewicz map of every element of the
fundamental group that represents the curve.  On the torus the classes are the pairs of winding
numbers.

## Main results

* `Published2.HeegaardHomology.hurewiczMap_circleLoop`
* `Published2.HeegaardHomology.exists_torusHomologyEquiv`
-/

noncomputable section

universe u

open AlgebraicTopology FundamentalGroup

namespace Published2.HeegaardHomology

variable {X : Type u} [TopologicalSpace X]

/-- The first homology group. -/
abbrev H1 (X : Type u) [TopologicalSpace X] : ModuleCat.{u} ℤ :=
  ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).obj
    (TopCat.of X)

/-- The class of a closed curve is that of every element that represents it. -/
theorem hurewiczMap_circleLoop {x₀ : X} {g : FundamentalGroup X x₀} {c : C(Circle, X)}
    (h : RepresentsLoop g c) :
    Homology.hurewiczMap (c 1) (fromPath (.mk (circleLoop c))) = Homology.hurewiczMap x₀ g := by
  obtain ⟨q, hq⟩ := h
  apply Multiplicative.toAdd.injective
  rw [Homology.toAdd_hurewiczMap, Homology.toAdd_hurewiczMap, ← hq]
  exact Hurewicz.loopClass_fundamentalGroupMulEquivOfPath _ q (Additive.ofMul g)

/-- On the torus the classes of closed curves are the pairs of winding numbers. -/
theorem exists_torusHomologyEquiv : ∃ E : H1 (Circle × Circle) ≃+ ℤ × ℤ,
    ∀ c : C(Circle, Circle × Circle),
      E (Homology.hurewiczMap (c 1) (fromPath (.mk (circleLoop c)))).toAdd =
        (Torus.loopClass c 0, Torus.loopClass c 1) := by
  let f := Homology.hurewiczMap ((1, 1) : Circle × Circle)
  have hf := Homology.bijective_lift_hurewiczMap ((1, 1) : Circle × Circle)
  -- the Hurewicz map is injective since the fundamental group is commutative
  have hinj : Function.Injective f := by
    refine (injective_iff_map_eq_one _).2 fun g hg => ?_
    have h : Abelianization.of g = 1 :=
      (injective_iff_map_eq_one _).1 hf.1 (Abelianization.of g) hg
    refine (torusEquiv 1 1).injective ?_
    rw [map_one, ← MulEquiv.coe_toMonoidHom, ← Abelianization.lift_apply_of, h, map_one]
  have hsurj : Function.Surjective f := fun y => by
    obtain ⟨a, ha⟩ := hf.2 y
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
    exact ⟨g, ha⟩
  let e := (MulEquiv.ofBijective f ⟨hinj, hsurj⟩).symm.trans (torusEquiv 1 1)
  let E : H1 (Circle × Circle) ≃+ ℤ × ℤ :=
    { toFun := fun x => ((e (.ofAdd x)).1.toAdd, (e (.ofAdd x)).2.toAdd)
      invFun := fun p => (e.symm (.ofAdd p.1, .ofAdd p.2)).toAdd
      left_inv := fun x => by simp
      right_inv := fun p => by simp
      map_add' := fun x y => by simp [ofAdd_add] }
  refine ⟨E, fun c => ?_⟩
  obtain ⟨g, hg⟩ := exists_representsLoop ((1, 1) : Circle × Circle) c
  obtain ⟨h1, h2⟩ := (Torus.representsLoop_iff c g).1 hg
  have he : e (f g) = torusEquiv 1 1 g :=
    congrArg (torusEquiv 1 1) ((MulEquiv.ofBijective f ⟨hinj, hsurj⟩).symm_apply_apply g)
  rw [hurewiczMap_circleLoop hg]
  exact Prod.ext (congrArg (fun p => p.1.toAdd) he |>.trans (congrArg Multiplicative.toAdd h1))
    (congrArg (fun p => p.2.toAdd) he |>.trans (congrArg Multiplicative.toAdd h2))

end Published2.HeegaardHomology
