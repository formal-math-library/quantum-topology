/-
Double covers of products with the circle.
-/
import Canon.Lemmas.FundamentalGroup.Product
import Canon.Lemmas.StatementNotions.NullType.Twist

/-!
# Double covers of products with the circle

The value of a double cover of the product of a space and the circle on a closed curve is the
product of its value on the projection of the curve to the space and of a sign, which depends on the
degree of the other projection.  So a double cover of the three-torus is given by three numbers.

## Main results

* `InstantonKnot.exists_toFun_circleLoop_prod_eq`: the product of a space and the circle.
* `InstantonKnot.exists_toFun_circleLoop_torus_eq`: the three-torus.
-/

open FundamentalGroup StatementNotions.NullType

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- A sign is a power of minus one. -/
theorem exists_neg_one_zpow_eq (u : ℤˣ) : ∃ k : ℤ, (-1) ^ k = u := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact ⟨0, zpow_zero _⟩
  · exact ⟨1, zpow_one _⟩

/-- The value of a double cover on a closed curve is its holonomy. -/
theorem toFun_eq_holonomyHom {X : Type*} [TopologicalSpace X] (ρ : PathTransport X ℤˣ) {x : X}
    {g : FundamentalGroup X x} {γ : C(Circle, X)} (h : RepresentsLoop g γ) :
    ρ.toFun (circleLoop γ) = ρ.holonomyHom x g := by
  obtain ⟨a, ha⟩ := exists_holonomyHom_eq_of_representsLoop ρ h
  rw [ha, mul_comm a, mul_inv_cancel_right, Int.units_inv_eq_self]

/-- A double cover of the circle is given by a number. -/
theorem exists_toFun_circleLoop_circle_eq (ρ : PathTransport Circle ℤˣ) :
    ∃ k : ℤ, ∀ γ : C(Circle, Circle), ρ.toFun (circleLoop γ) = (-1) ^ (k * Circle.degree γ) := by
  let χ := (ρ.holonomyHom 1).comp (Circle.fundamentalGroupEquiv 1).symm.toMonoidHom
  obtain ⟨k, hk⟩ := exists_neg_one_zpow_eq (χ (.ofAdd 1))
  refine ⟨k, fun γ => ?_⟩
  obtain ⟨g, hg⟩ := exists_representsLoop (1 : Circle) γ
  have h1 := MonoidHom.apply_mint _ χ (.ofAdd (Circle.degree γ))
  rw [← hk, ← zpow_mul] at h1
  rw [toFun_eq_holonomyHom ρ hg]
  exact (congrArg _ ((MulEquiv.eq_symm_apply _).2 ((Circle.representsLoop_iff _ _).1 hg))).trans h1

/-- **A double cover of the product of a space and the circle** on a closed curve. -/
theorem exists_toFun_circleLoop_prod_eq {X : Type} [TopologicalSpace X] [PathConnectedSpace X]
    (ρ : PathTransport (X × Circle) ℤˣ) :
    ∃ k : ℤ, ∀ γ : C(Circle, X × Circle), ρ.toFun (circleLoop γ) =
      (ρ.comap (sliceLeft 1)).toFun (circleLoop (ContinuousMap.fst.comp γ)) *
        (-1) ^ (k * Circle.degree (ContinuousMap.snd.comp γ)) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨k, hk⟩ := exists_toFun_circleLoop_circle_eq (ρ.comap (sliceRight x))
  refine ⟨k, fun γ => ?_⟩
  obtain ⟨g, hg⟩ := exists_representsLoop (x, (1 : Circle)) γ
  let u : FundamentalGroup (X × Circle) (x, 1) := map (sliceLeft 1) x (map .fst (x, 1) g)
  let v : FundamentalGroup (X × Circle) (x, 1) := map (sliceRight x) 1 (map .snd (x, 1) g)
  have h1 : g = u * v := (prodMulEquiv x (1 : Circle)).injective <| by
    rw [map_mul]
    exact (Prod.ext (mul_one _) (one_mul _)).symm.trans
      (congrArg₂ (· * ·) (prodMulEquiv_map_inl _ _ _) (prodMulEquiv_map_inr _ _ _)).symm
  have h2 {Y : Type} [TopologicalSpace Y] (f : C(Y, X × Circle)) (y : Y)
      (c : FundamentalGroup Y y) :
      (ρ.comap f).holonomyHom y c = ρ.holonomyHom (f y) (map f y c) := by
    induction c using Quotient.inductionOn with
    | _ p => rfl
  rw [← hk, toFun_eq_holonomyHom _ (hg.map .fst), toFun_eq_holonomyHom _ (hg.map .snd), h2, h2]
  exact (toFun_eq_holonomyHom ρ hg).trans ((congrArg _ h1).trans (map_mul _ u v))

/-- **A double cover of the three-torus** is given by three numbers. -/
theorem exists_toFun_circleLoop_torus_eq (ρ : PathTransport ((Circle × Circle) × Circle) ℤˣ) :
    ∃ a b c : ℤ, ∀ γ : C(Circle, (Circle × Circle) × Circle), ρ.toFun (circleLoop γ) =
      (-1) ^ (a * Circle.degree (ContinuousMap.fst.comp (ContinuousMap.fst.comp γ)) +
        b * Circle.degree (ContinuousMap.snd.comp (ContinuousMap.fst.comp γ)) +
          c * Circle.degree (ContinuousMap.snd.comp γ)) := by
  obtain ⟨c, hc⟩ := exists_toFun_circleLoop_prod_eq ρ
  obtain ⟨b, hb⟩ := exists_toFun_circleLoop_prod_eq (ρ.comap (sliceLeft 1))
  obtain ⟨a, ha⟩ := exists_toFun_circleLoop_circle_eq ((ρ.comap (sliceLeft 1)).comap (sliceLeft 1))
  exact ⟨a, b, c, fun γ => by rw [hc, hb, ha, zpow_add, zpow_add]⟩

end FurtherProofs.InstantonKnot
