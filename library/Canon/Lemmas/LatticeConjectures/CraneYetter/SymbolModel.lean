/-
The symbol of a lifted tetrahedron at the coupons of junctions.
-/
import Canon.Lemmas.LatticeConjectures.CraneYetter.LiftModel
import Canon.Lemmas.LatticeConjectures.CraneYetter.SideFaces
import Canon.Lemmas.LatticeConjectures.CraneYetter.StageModel
import Canon.Lemmas.LatticeConjectures.CraneYetter.TheorySymbol

/-!
# The symbol of a lifted tetrahedron is the trace of its model

A junction of the strands of two edges with the label of a triangle is, bent, a coupon over that
triangle, with its adjoint as the coupon back. At these coupons the symbol of the lift of a
tetrahedron, of either sign and with its vertex at any of the four places, is the trace of the
local model, conjugated at a negative tetrahedron, over the dimension of the middle label of the
coupon that carries the dual vector.

## Main definitions

* `LatticeConjectures.firstPair`, `middlePair`, `lastPair`: the coupons of a junction.

## Main results

* `LatticeConjectures.theorySymbol_eq_modelTrace₀` and its three companions.
-/

open CategoryTheory MonoidalCategory FusionTheory

universe u

namespace LatticeConjectures

open Modular LocalModel Skein.Splittings

noncomputable section

attribute [local instance] labelPairing labelPairingReverse

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} (B : T.Braiding)
  {x y z a c : M}

/-- The coupons of a junction over a triangle with the lifted vertex first. -/
def firstPair
    (J : ((simpleObj T (T.dual x) ⊗ simpleObj T y) ⊗ simpleObj T a).carrier c) :
    CouponPair T x c y a :=
  (bendFirst (component J), bendFirstBack (coordinate J))

/-- The coupons of a junction over a triangle with the lifted vertex in the middle. -/
def middlePair
    (J : ((simpleObj T x ⊗ simpleObj T (T.dual z)) ⊗ simpleObj T a).carrier c) :
    CouponPair T x a c z :=
  letI := B.braidedCategory
  (bendMiddle (coordinate J), bendMiddleBack (component J))

/-- The coupons of a junction over a triangle with the lifted vertex last, scaled by the spin of
the second strand. -/
def lastPair
    (J : ((simpleObj T (T.dual x) ⊗ simpleObj T y) ⊗ simpleObj T a).carrier c) :
    CouponPair T c x a y :=
  letI := B.braidedCategory
  ((T.topologicalSpin B y)⁻¹ • bendLast (component J),
    T.topologicalSpin B y • bendLastBack (coordinate J))

/-- The coupon back of a first junction is adjoint to its coupon. -/
theorem adjointHom_firstPair
    (J : ((simpleObj T (T.dual x) ⊗ simpleObj T y) ⊗ simpleObj T a).carrier c) :
    adjointHom (firstPair J).1 = (firstPair J).2 ∧
      adjointHom (firstPair J).2 = (firstPair J).1 := by
  have h : adjointHom (firstPair J).1 = (firstPair J).2 :=
    adjointHom_bendFirst x (component J)
  exact ⟨h, by rw [← h, adjointHom_adjointHom]⟩

/-- The coupon back of a middle junction is adjoint to its coupon. -/
theorem adjointHom_middlePair
    (J : ((simpleObj T x ⊗ simpleObj T (T.dual z)) ⊗ simpleObj T a).carrier c) :
    adjointHom (middlePair B J).1 = (middlePair B J).2 ∧
      adjointHom (middlePair B J).2 = (middlePair B J).1 := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  have h : adjointHom (middlePair B J).1 = (middlePair B J).2 :=
    (adjointHom_bendMiddle z B (coordinate J)).trans
      (congrArg bendMiddleBack (adjointHom_coordinate J))
  exact ⟨h, by rw [← h, adjointHom_adjointHom]⟩

/-- The coupon back of a last junction is adjoint to its coupon. -/
theorem adjointHom_lastPair
    (J : ((simpleObj T (T.dual x) ⊗ simpleObj T y) ⊗ simpleObj T a).carrier c) :
    adjointHom (lastPair B J).1 = (lastPair B J).2 ∧
      adjointHom (lastPair B J).2 = (lastPair B J).1 := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  have h : adjointHom (lastPair B J).1 = (lastPair B J).2 :=
    (adjointHom_smul _ _).trans (congrArg₂ (· • ·)
      ((star_inv₀ _).trans (inv_eq_of_mul_eq_one_right (B.star_topologicalSpin_mul y)))
      (adjointHom_bendLast x B (component J)))
  exact ⟨h, by rw [← h, adjointHom_adjointHom]⟩

/-- The composite of a positive four-simplex has the conjugate trace of a negative one at the
adjoint coupons. -/
theorem qtrace_networkComposite {X₀₃₄ X₀₂₃ X₀₁₂ X₀₁₃ X₁₂₃ X₀₁₄ X₁₃₄ X₁₂₄ X₂₃₄ X₀₂₄ : T.Obj}
    (u₄ : X₀₁₂ ⊗ X₀₂₃ ⟶ X₀₁₃ ⊗ X₁₂₃) (u₂ : X₀₁₃ ⊗ X₀₃₄ ⟶ X₀₁₄ ⊗ X₁₃₄)
    (u₀ : X₁₂₃ ⊗ X₁₃₄ ⟶ X₁₂₄ ⊗ X₂₃₄) (g₃ : X₀₁₄ ⊗ X₁₂₄ ⟶ X₀₁₂ ⊗ X₀₂₄)
    (g₁ : X₀₂₄ ⊗ X₂₃₄ ⟶ X₀₂₃ ⊗ X₀₃₄) :
    letI := B.braidedCategory
    qtrace (networkComposite u₄ u₂ u₀ g₃ g₁) = star (qtrace (networkMirrorComposite
      (adjointHom g₁) (adjointHom g₃) (adjointHom u₀) (adjointHom u₂) (adjointHom u₄))) := by
  rw [qtrace_networkMirrorComposite]
  simp only [adjointHom_adjointHom, star_star]

section Places

variable {a₃ a₁ a₂ a₀ c₃ c₁ c₂ c₀ : M} (positive : Prop) [Decidable positive]
  (iγ : splitIndex T a₃ a₁ a₂ a₀)

/-- **The lift of the first vertex.** -/
theorem theorySymbol_eq_modelTrace₀ (iβ : splitIndex T c₃ c₁ c₂ a₀)
    (J₃ : ((simpleObj T (T.dual x) ⊗ simpleObj T y) ⊗ simpleObj T a₃).carrier c₃)
    (J₁ : ((simpleObj T (T.dual y) ⊗ simpleObj T z) ⊗ simpleObj T a₁).carrier c₁)
    (J₂ : ((simpleObj T (T.dual x) ⊗ simpleObj T z) ⊗ simpleObj T a₂).carrier c₂) :
    theorySymbol B positive (firstPair J₃) (firstPair J₁) (couponPair iγ) (firstPair J₂)
        (couponPair iβ) =
      if positive then (T.qdim iβ.1 : ℂ)⁻¹ * modelTrace₀ B x y z (theoryCoupon iγ) (component J₃)
        (component J₁) (coordinate J₂) (theoryCouponDual iβ)
      else (T.qdim iγ.1 : ℂ)⁻¹ * star (modelTrace₀ B x y z (theoryCoupon iγ) (component J₃)
        (component J₁) (coordinate J₂) (theoryCouponDual iβ)) := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  have h := qtrace_lift₀_eq_modelTrace₀ B (theoryCoupon iγ) (component J₃) (component J₁)
    (coordinate J₂) (theoryCouponDual iβ)
  by_cases hp : positive
  · simp only [theorySymbol, if_pos hp]
    simp [firstPair, couponPair, networkComposite, Linear.comp_smul, qtrace_smul] at *
    simp [h]
  · simp only [theorySymbol, if_neg hp]
    rw [qtrace_networkMirrorComposite, (adjointHom_firstPair J₃).2, (adjointHom_firstPair J₁).2,
      (adjointHom_firstPair J₂).1, couponPair, couponPair, adjointHom_smul,
      theoryCouponDual_eq_adjointHom iγ, adjointHom_adjointHom,
      ← theoryCouponDual_eq_adjointHom iβ]
    simp [firstPair, networkComposite,
      Linear.smul_comp, Linear.comp_smul, qtrace_smul] at *
    simp [h]

/-- **The lift of the second vertex**; the four-simplex has the sign opposite to the
tetrahedron. -/
theorem theorySymbol_eq_modelTrace₁ (iβ : splitIndex T c₃ a₁ c₂ c₀)
    (J₃ : ((simpleObj T x ⊗ simpleObj T (T.dual y)) ⊗ simpleObj T a₃).carrier c₃)
    (J₂ : ((simpleObj T x ⊗ simpleObj T (T.dual z)) ⊗ simpleObj T a₂).carrier c₂)
    (J₀ : ((simpleObj T (T.dual y) ⊗ simpleObj T z) ⊗ simpleObj T a₀).carrier c₀) :
    theorySymbol B positive (middlePair B J₃) (couponPair iβ) (firstPair J₀) (middlePair B J₂)
        (couponPair iγ) =
      if positive then (T.qdim iγ.1 : ℂ)⁻¹ * star (modelTrace₁ B x y z (theoryCoupon iγ)
        (component J₃) (coordinate J₂) (coordinate J₀) (theoryCouponDual iβ))
      else (T.qdim iβ.1 : ℂ)⁻¹ * modelTrace₁ B x y z (theoryCoupon iγ) (component J₃)
        (coordinate J₂) (coordinate J₀) (theoryCouponDual iβ) := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  have h := qtrace_lift₁_eq_modelTrace₁ B (theoryCoupon iγ) (component J₃) (coordinate J₂)
    (coordinate J₀) (theoryCouponDual iβ)
  by_cases hp : positive
  · simp only [theorySymbol, if_pos hp]
    rw [qtrace_networkComposite, (adjointHom_middlePair B J₃).1, (adjointHom_firstPair J₀).1,
      (adjointHom_middlePair B J₂).2, couponPair, couponPair, adjointHom_smul,
      theoryCouponDual_eq_adjointHom iγ, adjointHom_adjointHom,
      ← theoryCouponDual_eq_adjointHom iβ]
    simp [firstPair, middlePair,
      networkMirrorComposite, Linear.smul_comp, qtrace_smul] at *
    simp [h]
  · simp only [theorySymbol, if_neg hp]
    simp [firstPair, middlePair, couponPair,
      networkMirrorComposite, Linear.smul_comp, Linear.comp_smul, qtrace_smul] at *
    simp [h]

/-- **The lift of the third vertex.** -/
theorem theorySymbol_eq_modelTrace₂ (iβ : splitIndex T c₃ c₁ a₂ c₀)
    (J₃ : ((simpleObj T (T.dual x) ⊗ simpleObj T y) ⊗ simpleObj T a₃).carrier c₃)
    (J₁ : ((simpleObj T x ⊗ simpleObj T (T.dual z)) ⊗ simpleObj T a₁).carrier c₁)
    (J₀ : ((simpleObj T y ⊗ simpleObj T (T.dual z)) ⊗ simpleObj T a₀).carrier c₀) :
    theorySymbol B positive (lastPair B J₃) (couponPair iγ) (middlePair B J₀) (couponPair iβ)
        (middlePair B J₁) =
      if positive then (T.qdim iβ.1 : ℂ)⁻¹ * modelTrace₂ B x y z (theoryCoupon iγ) (component J₃)
        (component J₁) (coordinate J₀) (theoryCouponDual iβ)
      else (T.qdim iγ.1 : ℂ)⁻¹ * star (modelTrace₂ B x y z (theoryCoupon iγ) (component J₃)
        (component J₁) (coordinate J₀) (theoryCouponDual iβ)) := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  have h := qtrace_lift₂_eq_modelTrace₂ B (theoryCoupon iγ) (component J₃) (component J₁)
    (coordinate J₀) (theoryCouponDual iβ)
  have hy := B.topologicalSpin_ne_zero y
  by_cases hp : positive
  · simp only [theorySymbol, if_pos hp]
    simp [middlePair, lastPair, couponPair, networkComposite,
      Linear.smul_comp, Linear.comp_smul, qtrace_smul] at *
    simp [h, hy]
  · simp only [theorySymbol, if_neg hp]
    rw [qtrace_networkMirrorComposite, (adjointHom_lastPair B J₃).2, (adjointHom_middlePair B J₀).2,
      (adjointHom_middlePair B J₁).1, couponPair, couponPair, adjointHom_smul,
      theoryCouponDual_eq_adjointHom iγ, adjointHom_adjointHom,
      ← theoryCouponDual_eq_adjointHom iβ]
    simp [middlePair, lastPair, networkComposite,
      Linear.smul_comp, Linear.comp_smul, qtrace_smul] at *
    simp [h, hy]

/-- **The lift of the last vertex**; the four-simplex has the sign opposite to the
tetrahedron. -/
theorem theorySymbol_eq_modelTrace₃ (iβ : splitIndex T a₃ c₁ c₂ c₀)
    (J₁ : ((simpleObj T (T.dual x) ⊗ simpleObj T z) ⊗ simpleObj T a₁).carrier c₁)
    (J₂ : ((simpleObj T (T.dual x) ⊗ simpleObj T y) ⊗ simpleObj T a₂).carrier c₂)
    (J₀ : ((simpleObj T (T.dual y) ⊗ simpleObj T z) ⊗ simpleObj T a₀).carrier c₀) :
    theorySymbol B positive (couponPair iβ) (lastPair B J₂) (lastPair B J₀) (couponPair iγ)
        (lastPair B J₁) =
      if positive then (T.qdim iγ.1 : ℂ)⁻¹ * star (modelTrace₃ B x y z (theoryCoupon iγ)
        (component J₁) (coordinate J₂) (coordinate J₀) (theoryCouponDual iβ))
      else (T.qdim iβ.1 : ℂ)⁻¹ * modelTrace₃ B x y z (theoryCoupon iγ) (component J₁)
        (coordinate J₂) (coordinate J₀) (theoryCouponDual iβ) := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  have h := qtrace_lift₃_eq_modelTrace₃ B (theoryCoupon iγ) (component J₁) (coordinate J₂)
    (coordinate J₀) (theoryCouponDual iβ)
  have hy := B.topologicalSpin_ne_zero y
  have hz := B.topologicalSpin_ne_zero z
  by_cases hp : positive
  · simp only [theorySymbol, if_pos hp]
    rw [qtrace_networkComposite, (adjointHom_lastPair B J₂).1, (adjointHom_lastPair B J₀).1,
      (adjointHom_lastPair B J₁).2, couponPair, couponPair, adjointHom_smul,
      theoryCouponDual_eq_adjointHom iγ, adjointHom_adjointHom,
      ← theoryCouponDual_eq_adjointHom iβ]
    simp [lastPair,
      networkMirrorComposite, Linear.smul_comp, Linear.comp_smul, qtrace_smul] at h ⊢
    simp [h]
    have hyc := (map_ne_zero (starRingEnd ℂ)).2 hy
    have hzc := (map_ne_zero (starRingEnd ℂ)).2 hz
    field_simp
  · simp only [theorySymbol, if_neg hp]
    simp [lastPair, couponPair,
      networkMirrorComposite, Linear.smul_comp, Linear.comp_smul, qtrace_smul] at *
    simp [h, hy, hz]

end Places

end

end LatticeConjectures
