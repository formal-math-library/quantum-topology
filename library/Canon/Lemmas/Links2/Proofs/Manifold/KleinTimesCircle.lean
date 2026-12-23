/-
The product of the Klein bottle and a circle in the proofs and in the library.
-/
import Canon.Other.Proofs.Lemmas.Manifold.KleinBottle.TimesCircle
import Canon.Published2.KleinBottle
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The product of the Klein bottle and a circle

The proofs define this 3-manifold as the quotient of the three-torus `(ℝ / ℤ)³` by the involution
`(a, b, c) ↦ (a + 1/2, -b, c)`.  The official notion is the product of the Klein bottle, a quotient
of the plane, and the circle.

## Main result

* `Published2.Links.KleinTimesCircle.homeo`: the two spaces are homeomorphic.
-/

open Topology Real

noncomputable section

namespace Published2.Links.KleinTimesCircle

open Canon Canon.KleinBottleTimesCircle

/-- The point of the Klein bottle given by a point of the plane. -/
def point (x y : ℝ) : KleinBottle.Space := Quot.mk _ (x, y)

/-- The glide reflection does not change the point of the Klein bottle. -/
theorem point_glide (x y : ℝ) : point (1 + x) (-y) = point x y :=
  (Quot.sound (r := fun p q : ℝ × ℝ => q = (1 + p.1, -p.2) ∨ q = (p.1, 1 + p.2))
    (a := (x, y)) (Or.inl rfl)).symm

/-- Nor does the translation in the second coordinate. -/
theorem periodic_point (x : ℝ) : Function.Periodic (point x) 1 := fun y => by
  rw [add_comm]
  exact (Quot.sound (r := fun p q : ℝ × ℝ => q = (1 + p.1, -p.2) ∨ q = (p.1, 1 + p.2))
    (a := (x, y)) (Or.inr rfl)).symm

/-- Nor does the translation by `2` in the first coordinate. -/
theorem periodic_two : Function.Periodic point 2 := fun x => funext fun y => by
  have h := point_glide (1 + x) (-y)
  rw [neg_neg, point_glide] at h
  rw [← h]
  congr 1
  ring

/-- The point of the product given by a point of Euclidean space. -/
def productPoint (v : EuclideanSpace ℝ (Fin 3)) : KleinBottle.TimesCircle :=
  (point (2 * v 0) (v 1), Circle.exp (2 * π * v 2))

theorem continuous_productPoint : Continuous productPoint := by
  refine Continuous.prodMk (continuous_quot_mk.comp ?_) ?_ <;> fun_prop

/-- Points with the same image in the three-torus have the same image in the product. -/
theorem productPoint_eq_of_quot_eq {v w : EuclideanSpace ℝ (Fin 3)}
    (h : FlatTorus.quot v = FlatTorus.quot w) : productPoint v = productPoint w := by
  rw [FlatTorus.quot_eq_iff] at h
  obtain ⟨k, hk⟩ := h 0
  obtain ⟨m, hm⟩ := h 1
  obtain ⟨n, hn⟩ := h 2
  refine Prod.ext ?_ ?_
  · change point (2 * v 0) (v 1) = point (2 * w 0) (w 1)
    rw [hk, hm, mul_add, mul_comm (2 : ℝ) (k : ℝ), periodic_two.int_mul k (2 * w 0)]
    simpa using (periodic_point (2 * w 0)).int_mul m (w 1)
  · change Circle.exp (2 * π * v 2) = Circle.exp (2 * π * w 2)
    exact Circle.exp_eq_exp.2 ⟨n, by rw [hn]; ring⟩

/-- Points with the same image in the quotient of the three-torus have the same image in the
product. -/
theorem productPoint_eq_of_proj_eq {v w : EuclideanSpace ℝ (Fin 3)} (h : proj v = proj w) :
    productPoint v = productPoint w := by
  rcases fold_eq_iff.1 h with h | h
  · exact productPoint_eq_of_quot_eq h
  · have h' : FlatTorus.quot v = FlatTorus.quot !₂[w 0 + 1 / 2, -w 1, w 2] := by
      refine h.trans ?_
      funext i
      fin_cases i <;> rfl
    refine (productPoint_eq_of_quot_eq h').trans (Prod.ext ?_ rfl)
    change point (2 * (w 0 + 1 / 2)) (-w 1) = point (2 * w 0) (w 1)
    rw [← point_glide (2 * w 0) (w 1)]
    congr 1
    ring

/-- The Klein bottle at height `c` in the quotient of the three-torus. -/
def atHeight (c : ℝ) : KleinBottle.Space → Space :=
  Quot.lift (fun p : ℝ × ℝ => proj !₂[p.1 / 2, p.2, c]) (by
    rintro ⟨x, y⟩ _ (rfl | rfl)
    · refine fold_eq_iff.2 (Or.inr (funext fun i => ?_))
      fin_cases i
      · change ((x / 2 : ℝ) : UnitAddCircle) = (((1 + x) / 2 : ℝ) : UnitAddCircle) +
          ((1 / 2 : ℝ) : UnitAddCircle)
        rw [← AddCircle.coe_add, ← AddCircle.coe_add_period 1 (x / 2)]
        congr 1
        ring
      · exact (neg_neg (y : UnitAddCircle)).symm
      · rfl
    · refine fold_eq_iff.2 (Or.inl (FlatTorus.quot_eq_iff.2 fun i => ?_))
      fin_cases i
      · exact ⟨0, by simp⟩
      · exact ⟨-1, by simp⟩
      · exact ⟨0, by simp⟩)

theorem continuous_atHeight (c : ℝ) : Continuous (atHeight c) := by
  refine continuous_quot_lift _ (isLocalHomeomorph_proj.continuous.comp ?_)
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact continuous_fst.div_const 2
  · exact continuous_snd
  · exact continuous_const

/-- A point of Euclidean space lies in the quotient of the three-torus at its height. -/
theorem atHeight_point (v : EuclideanSpace ℝ (Fin 3)) {c : ℝ}
    (h : Circle.exp (2 * π * c) = Circle.exp (2 * π * v 2)) :
    atHeight c (point (2 * v 0) (v 1)) = proj v := by
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 h
  have hc : c = v 2 + n := mul_left_cancel₀ two_pi_pos.ne' (hn.trans (by ring))
  refine fold_eq_iff.2 (Or.inl (FlatTorus.quot_eq_iff.2 fun i => ?_))
  fin_cases i
  · exact ⟨0, by simp⟩
  · exact ⟨0, by simp⟩
  · exact ⟨n, hc⟩

/-- Two points of Euclidean space have the same image in the product exactly if they have the same
image in the quotient of the three-torus. -/
theorem productPoint_eq_iff {v w : EuclideanSpace ℝ (Fin 3)} :
    productPoint v = productPoint w ↔ proj v = proj w := by
  refine ⟨fun h => ?_, productPoint_eq_of_proj_eq⟩
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  rw [← atHeight_point v rfl, ← atHeight_point w h2]
  exact congrArg (atHeight (v 2)) h1

/-- The Klein bottle is Hausdorff. -/
theorem t2Space : T2Space KleinBottle.Space := by
  refine .of_injective_continuous (f := atHeight 0) ?_ (continuous_atHeight 0)
  rintro ⟨x, y⟩ ⟨x', y'⟩ h
  have h' := congrArg Prod.fst (productPoint_eq_of_proj_eq
    (v := !₂[x / 2, y, 0]) (w := !₂[x' / 2, y', 0]) h)
  change point (2 * (x / 2)) y = point (2 * (x' / 2)) y' at h'
  rwa [mul_div_cancel₀ _ two_ne_zero, mul_div_cancel₀ _ two_ne_zero] at h'

/-- Every point of the product is given by a point of Euclidean space. -/
theorem surjective_productPoint : Function.Surjective productPoint := by
  rintro ⟨⟨x, y⟩, z⟩
  obtain ⟨t, rfl⟩ : ∃ t, Circle.exp t = z := ⟨_, Circle.exp_arg z⟩
  refine ⟨!₂[x / 2, y, t / (2 * π)], Prod.ext ?_ ?_⟩
  · change point (2 * (x / 2)) y = point x y
    rw [mul_div_cancel₀ _ two_ne_zero]
  · change Circle.exp (2 * π * (t / (2 * π))) = Circle.exp t
    rw [mul_div_cancel₀ _ two_pi_pos.ne']

/-- The projection from Euclidean space to the quotient of the three-torus is a quotient map. -/
theorem isQuotientMap_proj : IsQuotientMap proj :=
  isLocalHomeomorph_proj.isOpenMap.isQuotientMap isLocalHomeomorph_proj.continuous surjective_proj

/-- The map from the quotient of the three-torus to the product. -/
def toProduct : C(Space, KleinBottle.TimesCircle) :=
  isQuotientMap_proj.lift (f := ⟨proj, isLocalHomeomorph_proj.continuous⟩)
    ⟨productPoint, continuous_productPoint⟩ fun _ _ h => productPoint_eq_of_proj_eq h

theorem toProduct_proj (v : EuclideanSpace ℝ (Fin 3)) : toProduct (proj v) = productPoint v :=
  DFunLike.congr_fun (isQuotientMap_proj.lift_comp
    (f := ⟨proj, isLocalHomeomorph_proj.continuous⟩) ⟨productPoint, continuous_productPoint⟩
    fun _ _ h => productPoint_eq_of_proj_eq h) v

theorem bijective_toProduct : Function.Bijective toProduct := by
  refine ⟨fun a b h => ?_, fun c => ?_⟩
  · obtain ⟨v, rfl⟩ := surjective_proj a
    obtain ⟨w, rfl⟩ := surjective_proj b
    rw [toProduct_proj, toProduct_proj] at h
    exact productPoint_eq_iff.1 h
  · obtain ⟨v, rfl⟩ := surjective_productPoint c
    exact ⟨proj v, toProduct_proj v⟩

/-- **The product of the Klein bottle and a circle.**  The quotient of the three-torus of the proofs
is homeomorphic to the official product: the point of the torus with the coordinates `(a, b, c)`
goes to the point `(2a, b)` of the Klein bottle and the point `exp (2πic)` of the circle. -/
def homeo : Space ≃ₜ KleinBottle.TimesCircle :=
  have := t2Space
  have : T2Space KleinBottle.TimesCircle :=
    inferInstanceAs (T2Space (KleinBottle.Space × Circle))
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective toProduct bijective_toProduct)
    toProduct.continuous

/-- The value of the homeomorphism. -/
theorem homeo_proj (v : EuclideanSpace ℝ (Fin 3)) :
    homeo (proj v) = (Quot.mk _ (2 * v 0, v 1), Circle.exp (2 * π * v 2)) :=
  toProduct_proj v

end Published2.Links.KleinTimesCircle
