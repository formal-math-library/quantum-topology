/-
The fusions of products of the two loops of a handle.
-/
import Canon.Lemmas.FurtherTheory.CharacterVariety.MomentFamily

/-!
# Products of the two loops of a handle

In a group let `a`, `b` be the loops of a handle on one object, `x`, `y` those on another, moved to
the first by the R-matrix, and `Q` the double braiding.  The laws of the handle give the fusions of
`b a`, `b a⁻¹`, `b a⁻¹ b⁻¹` and `a⁻¹ b⁻¹ a`, up to powers of `Q`.

* `FurtherNotions.ModuliAlgebra.HandleLaws`: the laws.
-/

namespace FurtherNotions.ModuliAlgebra

/-- **The laws of a handle.** -/
structure HandleLaws {H : Type*} [Group H] (Q a b x y : H) : Prop where
  reflection_a : SemiconjBy a x (Q⁻¹ * x * Q)
  commute_a : Commute a (x * Q)
  reflection_b : SemiconjBy b y (Q⁻¹ * y * Q)
  commute_b : Commute b (y * Q)
  exchange_b : SemiconjBy b (x * Q) (Q⁻¹ * x * Q)
  exchange_a : SemiconjBy a y (y * Q)

namespace HandleLaws

variable {H : Type*} [Group H] {Q a b x y : H} (h : HandleLaws Q a b x y)
include h

/-- The double braiding commutes with the product `a x`. -/
theorem commute_ax : Commute Q (a * x) := calc
  Q * (a * x) = x * Q * a := by rw [h.reflection_a.eq]; group
  _ = a * x * Q := by rw [← h.commute_a.eq]; group

/-- The double braiding commutes with the product `b y`. -/
theorem commute_by : Commute Q (b * y) := calc
  Q * (b * y) = y * Q * b := by rw [h.reflection_b.eq]; group
  _ = b * y * Q := by rw [← h.commute_b.eq]; group

/-- The conjugate `a⁻¹ b⁻¹ a` commutes with `y`. -/
theorem commute_conj : Commute (a⁻¹ * b⁻¹ * a) y :=
  (h.exchange_a.inv_symm_left.mul_left h.commute_b.inv_left).mul_left h.exchange_a

/-- The exchange of `a⁻¹ b⁻¹ a` with `a`. -/
theorem exchange_conj : SemiconjBy (a⁻¹ * b⁻¹ * a) x (x * Q) :=
  (SemiconjBy.mul_left h.commute_a.inv_left h.exchange_b.inv_symm_left).mul_left h.reflection_a

/-- The exchange of `b` with `b a⁻¹ b⁻¹`. -/
theorem exchange_conj' : SemiconjBy b (y * x⁻¹ * y⁻¹) (y * x⁻¹ * y⁻¹ * Q) := by
  have key : ∀ {z w : H}, SemiconjBy b z w → MulAut.conj b z = w := fun h =>
    mul_inv_eq_iff_eq_mul.2 h.eq
  have hx : y * x⁻¹ * y⁻¹ = y * (Q * (x * Q)⁻¹) * y⁻¹ := by group
  have hQ : Q = y⁻¹ * (y * Q) := by group
  have h1 : MulAut.conj b Q = (Q⁻¹ * y * Q)⁻¹ * (y * Q) := by
    conv_lhs => rw [hQ]
    rw [map_mul, map_inv, key h.reflection_b, key h.commute_b]
  refine mul_inv_eq_iff_eq_mul.1 (show MulAut.conj b _ = _ from ?_)
  conv_lhs => rw [hx]
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, key h.reflection_b, key h.exchange_b, h1]
  group

/-- The exchange of `a` with `b a`. -/
theorem exchange_mul : SemiconjBy a (y * x) (y * x * Q) := by
  have e : y * x * Q = y * Q * (Q⁻¹ * x * Q) := by group
  exact e ▸ h.exchange_a.mul_right h.reflection_a

/-- The exchange of `a` with `b a⁻¹`. -/
theorem exchange_div : SemiconjBy a (y * x⁻¹) (y * x⁻¹ * Q) := by
  have e : y * x⁻¹ * Q = y * Q * (Q⁻¹ * x * Q)⁻¹ := by group
  exact e ▸ h.exchange_a.mul_right h.reflection_a.inv_right

/-- The fusion of `b a`. -/
theorem fusion_mul : Q * (b * y * (a * x)) = b * a * (y * x) := by
  rw [← mul_assoc, h.commute_by.eq]
  calc b * y * Q * (a * x) = b * (y * Q * a) * x := by group
    _ = b * a * (y * x) := by rw [← h.exchange_a.eq]; group

/-- The fusion of `b a⁻¹`. -/
theorem fusion_div : Q⁻¹ * (b * y * (a * x)⁻¹) = b * a⁻¹ * (y * x⁻¹) := by
  rw [← mul_assoc, h.commute_by.inv_left.eq]
  have h1 : (x * Q)⁻¹ * a⁻¹ = a⁻¹ * (x * Q)⁻¹ := h.commute_a.inv_inv.eq.symm
  have h2 : a⁻¹ * (y * Q) = y * a⁻¹ := h.exchange_a.inv_symm_left.eq
  calc b * y * Q⁻¹ * (a * x)⁻¹ = b * y * ((x * Q)⁻¹ * a⁻¹) := by group
    _ = b * (y * a⁻¹) * Q⁻¹ * x⁻¹ := by rw [h1]; group
    _ = b * a⁻¹ * (y * x⁻¹) := by rw [← h2]; group

/-- The fusion of `b a⁻¹ b⁻¹`. -/
theorem fusion_conj' : Q⁻¹ * Q⁻¹ * (b * y * (a * x)⁻¹ * (b * y)⁻¹) =
    b * a⁻¹ * b⁻¹ * (y * x⁻¹ * y⁻¹) := by
  have h1 : b * y * (a * x)⁻¹ = Q * (b * a⁻¹ * (y * x⁻¹)) := by
    rw [← h.fusion_div]; group
  have h2 : y * x⁻¹ * y⁻¹ * b⁻¹ = b⁻¹ * (y * x⁻¹ * y⁻¹ * Q) :=
    h.exchange_conj'.inv_symm_left.eq.symm
  have h3 : Commute (b * y * (a * x)⁻¹ * (b * y)⁻¹) Q⁻¹ :=
    ((h.commute_by.mul_right h.commute_ax.inv_right).mul_right h.commute_by.inv_right).inv_left.symm
  calc Q⁻¹ * Q⁻¹ * (b * y * (a * x)⁻¹ * (b * y)⁻¹) =
      Q⁻¹ * ((b * y * (a * x)⁻¹ * (b * y)⁻¹) * Q⁻¹) :=
        (mul_assoc _ _ _).trans (congrArg (Q⁻¹ * ·) h3.eq.symm)
    _ = b * a⁻¹ * (y * x⁻¹ * y⁻¹ * b⁻¹) * Q⁻¹ := by rw [h1]; group
    _ = b * a⁻¹ * b⁻¹ * (y * x⁻¹ * y⁻¹) := by rw [h2]; group

/-- The fusion of `a⁻¹ b⁻¹ a`. -/
theorem fusion_conj : Q⁻¹ * Q⁻¹ * ((a * x)⁻¹ * (b * y)⁻¹ * (a * x)) =
    a⁻¹ * b⁻¹ * a * (x⁻¹ * y⁻¹ * x) := by
  have h1 := FurtherTheory.CharacterVariety.handle_commutator h.reflection_a h.commute_a
    h.reflection_b h.commute_b h.exchange_b h.exchange_a
  have h2 : Commute (Q⁻¹ * Q⁻¹) (b * y)⁻¹ :=
    (h.commute_by.inv_left.mul_left h.commute_by.inv_left).inv_right
  calc Q⁻¹ * Q⁻¹ * ((a * x)⁻¹ * (b * y)⁻¹ * (a * x)) = Q⁻¹ * Q⁻¹ * (b * y)⁻¹ *
      (b * y * (a * x)⁻¹ * (b * y)⁻¹ * (a * x)) := by group
    _ = (b * y)⁻¹ * (b * a⁻¹ * b⁻¹ * a * (y * x⁻¹ * y⁻¹ * x)) := by
      rw [h2.eq, mul_assoc, h1]
    _ = y⁻¹ * (a⁻¹ * b⁻¹ * a * y) * (x⁻¹ * y⁻¹ * x) := by group
    _ = a⁻¹ * b⁻¹ * a * (x⁻¹ * y⁻¹ * x) := by rw [h.commute_conj.eq]; group

/-- The laws of the loops times elements that commute with them. -/
theorem scale {u v : H} (hux : Commute u x) (huy : Commute u y) (huQ : Commute u Q)
    (hva : Commute v a) (hvb : Commute v b) (hvQ : Commute v Q) (huv : Commute u v) :
    HandleLaws Q (u * a) (u * b) (v * x) (v * y) := by
  have hu : ∀ {c z w : H}, SemiconjBy c z w → Commute v c → Commute u w →
      SemiconjBy (u * c) (v * z) (v * w) := fun h hc hw =>
    SemiconjBy.mul_left (huv.mul_right hw) (SemiconjBy.mul_right hc.symm h)
  have e : ∀ z : H, Q⁻¹ * (v * z) * Q = v * (Q⁻¹ * z * Q) := fun z => by
    rw [← mul_assoc, hvQ.symm.inv_left.eq]; group
  have e' : ∀ z : H, v * z * Q = v * (z * Q) := fun z => mul_assoc _ _ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e]; exact hu h.reflection_a hva ((huQ.inv_right.mul_right hux).mul_right huQ)
  · rw [e']; exact hu h.commute_a hva (hux.mul_right huQ)
  · rw [e]; exact hu h.reflection_b hvb ((huQ.inv_right.mul_right huy).mul_right huQ)
  · rw [e']; exact hu h.commute_b hvb (huy.mul_right huQ)
  · rw [e', e]; exact hu h.exchange_b hvb ((huQ.inv_right.mul_right hux).mul_right huQ)
  · rw [e']; exact hu h.exchange_a hva (huy.mul_right huQ)

end HandleLaws

end FurtherNotions.ModuliAlgebra
