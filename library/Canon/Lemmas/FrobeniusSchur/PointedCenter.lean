import Canon.FrobeniusSchur.Generalized
import Canon.Lemmas.FrobeniusSchur.GenRotation
import Canon.Lemmas.FrobeniusSchur.Pointed
import Canon.Lemmas.TensorCat.PointedPivotal

/-!
# Generalized Frobenius–Schur indicators of a pointed category

In the pointed category `TensorCat.Pointed b` of a bicharacter `b` on a group `G`, with any
pivotal structure, let `(g, χ)` be the object `TensorCat.Pointed.centerObj g χ hχ` of the centre:
the object of degree `g` whose half-braiding with the object of degree `u` is the scalar `χ u`.
The rotation around `(g, χ)` multiplies a morphism into a tensor power of an object `x` by the
inverse of `j χ(deg x)`, where `j` is the scalar of the pivotal isomorphism of `x`.  Hence the
generalized indicator `ν^{(g,χ)}_{m,l}(x)` is `(j χ(deg x))^{-l}` when `g = m • deg x` and zero
otherwise (`FrobeniusSchur.genIndicator_centerObj`), and the Frobenius–Schur indicator `ν_n(x)`
is `j⁻¹` when `n • deg x = 0` and zero otherwise (`FrobeniusSchur.indicator_succ_pointed`).
-/

universe v u

namespace FrobeniusSchur

open CategoryTheory MonoidalCategory TensorCat TensorCat.Pointed BraidRep

section Ring

variable {G : Type u} {R : Type v} [AddCommGroup G] [CommRing R] {b : Bicharacter G R}
  [PivotalCategoryB (Pointed b)]

namespace genIndicator

/-- The rotation around the object `(g, χ)` of the centre of a pointed category multiplies the
scalar of a morphism into a tensor power of `x` by the inverse of the pivotal scalar of `x` and
the inverse of the value of `χ` at the degree of `x`. -/
theorem scalar_rotate_centerObj (χ : G → Rˣ) (hχ : ∀ u v, χ (u + v) = χ u * χ v) (g : G)
    (x : Pointed b) (m : ℕ) (f : (centerObj (b := b) g χ hχ).1 ⟶ tensorPow x m) :
    scalar (rotate (centerObj g χ hχ) x m f) =
      scalar (PivotalCategoryB.pivotalIso x).inv * ↑(χ x.deg)⁻¹ * scalar f := by
  simp [rotate, scalar_tensorPowShift_hom]
  ring

/-- The reverse rotation around the object `(g, χ)` of the centre of a pointed category
multiplies the scalar of a morphism into a tensor power of `x` by the pivotal scalar of `x` and
the value of `χ` at the degree of `x`. -/
theorem scalar_rotateInv_centerObj (χ : G → Rˣ) (hχ : ∀ u v, χ (u + v) = χ u * χ v) (g : G)
    (x : Pointed b) (m : ℕ) (f : (centerObj (b := b) g χ hχ).1 ⟶ tensorPow x m) :
    scalar (rotateInv (centerObj g χ hχ) x m f) =
      scalar (PivotalCategoryB.pivotalIso x).hom * χ x.deg * scalar f := by
  simp [rotateInv, scalar_tensorPowShift_inv]
  ring

end genIndicator

omit [PivotalCategoryB (Pointed b)] in
/-- The object of degree zero of a pointed category, with the half-braidings of scalar one, is
the unit object of the centre. -/
theorem centerObj_zero_eq_tensorUnit :
    centerObj (b := b) 0 (fun _ => 1) (fun _ _ => (one_mul 1).symm) =
      𝟙_ (Center (Pointed b)) := by
  have key : ∀ {X : Pointed b} (h h' : HalfBraiding X), h.β = h'.β → h = h' := by
    intro X h h' e
    cases h
    cases h'
    cases e
    rfl
  refine Sigma.ext rfl (heq_of_eq (key _ _ (funext fun u => Iso.ext (hom_ext ?_))))
  show 1 = scalar ((λ_ u).hom ≫ (ρ_ u).inv)
  simp

end Ring

section Field

variable {G : Type u} {k : Type v} [AddCommGroup G] [Field k] {b : Bicharacter G k}
  [PivotalCategoryB (Pointed b)]

namespace genIndicator

/-- The scalar of the pivotal isomorphism of an object of a pointed category over a field is
the inverse of the scalar of its inverse. -/
theorem scalar_pivotalIso_inv_eq_inv (x : Pointed b) :
    scalar (PivotalCategoryB.pivotalIso x).inv =
      (scalar (PivotalCategoryB.pivotalIso x).hom)⁻¹ :=
  eq_inv_of_mul_eq_one_right (scalar_pivotalIso_hom_mul_inv x)

/-- The operator `E^{(m,l)}` around the object `(g, χ)` of the centre of a pointed category
over a field multiplies scalars by the `(-l)`-th power of the pivotal scalar of `x` times the
value of `χ` at the degree of `x`, for every integer `l`. -/
theorem scalar_rotationPow_centerObj (χ : G → kˣ) (hχ : ∀ u v, χ (u + v) = χ u * χ v) (g : G)
    (x : Pointed b) (m : ℕ) (l : ℤ) (f : (centerObj (b := b) g χ hχ).1 ⟶ tensorPow x m) :
    scalar (rotationPow k (centerObj g χ hχ) x m l f) =
      (scalar (PivotalCategoryB.pivotalIso x).hom * χ x.deg)⁻¹ ^ l * scalar f := by
  have hpos : ∀ (n : ℕ) (f : (centerObj (b := b) g χ hχ).1 ⟶ tensorPow x m),
      scalar ((rotation k (centerObj g χ hχ) x m ^ n) f) =
        (scalar (PivotalCategoryB.pivotalIso x).hom * χ x.deg)⁻¹ ^ n * scalar f := by
    intro n
    induction n with
    | zero => intro f; simp
    | succ n ih =>
      intro f
      rw [pow_succ, Module.End.mul_apply, ih]
      have h := scalar_rotate_centerObj χ hχ g x m f
      simp only [rotation, LinearMap.coe_mk, AddHom.coe_mk]
      rw [h, scalar_pivotalIso_inv_eq_inv]
      simp only [Units.val_inv_eq_inv_val, mul_inv]
      ring
  have hneg : ∀ (n : ℕ) (f : (centerObj (b := b) g χ hχ).1 ⟶ tensorPow x m),
      scalar ((rotationInv k (centerObj g χ hχ) x m ^ n) f) =
        (scalar (PivotalCategoryB.pivotalIso x).hom * χ x.deg) ^ n * scalar f := by
    intro n
    induction n with
    | zero => intro f; simp
    | succ n ih =>
      intro f
      rw [pow_succ, Module.End.mul_apply, ih]
      have h := scalar_rotateInv_centerObj χ hχ g x m f
      simp only [rotationInv, LinearMap.coe_mk, AddHom.coe_mk]
      rw [h]
      ring
  unfold rotationPow
  split_ifs with hl
  · rw [hpos]
    congr 1
    conv_rhs => rw [← Int.toNat_of_nonneg hl]
    rw [zpow_natCast]
  · rw [hneg]
    congr 1
    have hl' : l = -((-l).toNat : ℤ) := by omega
    conv_rhs => rw [hl']
    rw [zpow_neg, zpow_natCast, inv_pow, inv_inv]

end genIndicator

/-- The generalized indicators of the pointed category of a group `G` over a field, with any
pivotal structure: for the object `(g, χ)` of the centre and an object `x`, the indicator
`ν^{(g,χ)}_{m,l}(x)` is the `(-l)`-th power of the pivotal scalar of `x` times the value of `χ`
at the degree of `x` when `g` is `m` times that degree, and zero otherwise, for all integers
`m` and `l`. -/
theorem genIndicator_centerObj [DecidableEq G] (χ : G → kˣ) (hχ : ∀ u v, χ (u + v) = χ u * χ v)
    (g : G) (x : Pointed b) (m l : ℤ) :
    genIndicator k (centerObj g χ hχ) x m l =
      if g = m • x.deg then (scalar (PivotalCategoryB.pivotalIso x).hom * χ x.deg)⁻¹ ^ l
      else 0 := by
  cases m with
  | ofNat m =>
    refine (trace_eq_of_scalar _ _
      (genIndicator.scalar_rotationPow_centerObj χ hχ g x m l)).trans ?_
    simp [centerObj_fst, deg_tensorPow]
  | negSucc m =>
    refine (trace_eq_of_scalar _ _
      (genIndicator.scalar_rotationPow_centerObj χ hχ g (xᘁ : Pointed b) (m + 1) (-l))).trans ?_
    simp only [centerObj_fst, deg_tensorPow, deg_rightDual, scalar_pivotalIso_rightDual,
      genIndicator.scalar_pivotalIso_inv_eq_inv, map_neg_of_map_add χ hχ, Int.negSucc_eq,
      neg_smul, smul_neg]
    congr 1
    · rw [← Nat.cast_succ, natCast_zsmul]
    · simp only [Units.val_inv_eq_inv_val, zpow_neg, ← mul_inv, inv_inv, inv_zpow]

/-- The generalized indicators of a pointed category at the unit object of the centre, with any
pivotal structure: `ν^𝟙_{m,l}(x)` is the `(-l)`-th power of the pivotal scalar of `x` when `m`
times the degree of `x` is zero, and zero otherwise. -/
theorem genIndicator_tensorUnit_pointed [DecidableEq G] (x : Pointed b) (m l : ℤ) :
    genIndicator k (𝟙_ (Center (Pointed b))) x m l =
      if m • x.deg = 0 then (scalar (PivotalCategoryB.pivotalIso x).hom)⁻¹ ^ l else 0 := by
  rw [← centerObj_zero_eq_tensorUnit, genIndicator_centerObj]
  simp [eq_comm]

/-- The Frobenius–Schur indicators of a pointed category, with any pivotal structure: for
`n ≥ 1`, `ν_n(x)` is the inverse of the pivotal scalar of `x` when `n` times the degree of `x`
is zero, and zero otherwise. -/
theorem indicator_succ_pointed [DecidableEq G] (x : Pointed b) (n : ℕ) :
    indicator k (n + 1) x =
      if (n + 1) • x.deg = 0 then (scalar (PivotalCategoryB.pivotalIso x).hom)⁻¹ else 0 := by
  rw [← genIndicator_unit_one, genIndicator_tensorUnit_pointed, zpow_one, natCast_zsmul]

end Field

end FrobeniusSchur
