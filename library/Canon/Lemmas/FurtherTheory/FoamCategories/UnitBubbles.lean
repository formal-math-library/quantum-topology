/-
The Kac–Moody 2-category with bubbles of degree zero equal to the identity and `Q`-cyclic
crossings.
-/
import Canon.Lemmas.KacMoody.BubbleRescale

/-!
# Bubbles of degree zero equal to the identity

Let `t` be units with `t i i = 1` and `c` bubble parameters with `c (μ + α j) i = t i j * c μ i`.
Lauda, Queffelec and Rose present the 2-category of Khovanov and Lauda with the second cups and
caps scaled so that every bubble of degree zero is the identity. The crossings are then
`Q`-cyclic and the mixed relations carry the scalars `t`; the quiver Hecke relations and the
first duality stay as they are.

* `FurtherTheory.UnitBubbles.unitRel`: these relations, the second duality onwards. The curls
  are listed for every weight.
* `FurtherTheory.UnitBubbles.rescaling_scale`, `rescaling_scale_inv`: multiplying each cup `η'`
  by `c` and each cap `ε'` by `c⁻¹` carries every relation for `c` to a unit multiple of one of
  these relations, and back.
* `FurtherTheory.UnitBubbles.bijective_homMap_scale`: so it is bijective on 2-morphisms.
-/

universe u v w

noncomputable section

open PresentedBicategory KacMoody

namespace FurtherTheory.UnitBubbles

variable {I : Type u} {X : Type v} [AddCommGroup X] (k : Type w) [CommRing k] (α : I → X)
  (h : I → X →+ ℤ) (t : I → I → kˣ)

/-- The relations between the units and counits of the two dualities when every bubble of degree
zero is the identity: second duality, cyclic dot, `Q`-cyclic crossing, bubbles, mixed relations
with the scalars `t`, curls, and the two decompositions, fake bubbles having constant term one. -/
def unitRel (lam : X) (x y : List (Letter I)) :
    Set (PreCell k (Letter I) (Gen I X (LeftGen I X))) :=
  {ρ |
    (∃ i, x = [(1, i)] ∧ y = x ∧
      ρ = gen k α lam [] (Gen.lunit i) [(1, i)] * gen k α lam [(1, i)] (Gen.lcounit i) [] - 1) ∨
    (∃ i, x = [(-1, i)] ∧ y = x ∧
      ρ = gen k α lam [(-1, i)] (Gen.lunit i) [] * gen k α lam [] (Gen.lcounit i) [(-1, i)] - 1) ∨
    (∃ i, x = [(-1, i)] ∧ y = x ∧
      ρ = gen k α lam [] (Gen.unit i) [(-1, i)] * gen k α lam [(-1, i)] (Gen.dot i) [(-1, i)] *
          gen k α lam [(-1, i)] (Gen.counit i) [] -
        gen k α lam [(-1, i)] (Gen.lunit i) [] * gen k α lam [(-1, i)] (Gen.dot i) [(-1, i)] *
          gen k α lam [] (Gen.lcounit i) [(-1, i)]) ∨
    (∃ i j, x = [(-1, i), (-1, j)] ∧ y = [(-1, j), (-1, i)] ∧
      ρ = (t j i : k) • (gen k α lam [] (Gen.unit j) [(-1, i), (-1, j)] *
          gen k α lam [(-1, j)] (Gen.unit i) [(1, j), (-1, i), (-1, j)] *
          gen k α lam [(-1, j), (-1, i)] (Gen.cross i j) [(-1, i), (-1, j)] *
          gen k α lam [(-1, j), (-1, i), (1, j)] (Gen.counit i) [(-1, j)] *
          gen k α lam [(-1, j), (-1, i)] (Gen.counit j) []) -
        (t i j : k) • (gen k α lam [(-1, i), (-1, j)] (Gen.lunit i) [] *
          gen k α lam [(-1, i), (-1, j), (1, i)] (Gen.lunit j) [(-1, i)] *
          gen k α lam [(-1, i), (-1, j)] (Gen.cross i j) [(-1, j), (-1, i)] *
          gen k α lam [(-1, i)] (Gen.lcounit j) [(1, i), (-1, j), (-1, i)] *
          gen k α lam [] (Gen.lcounit i) [(-1, j), (-1, i)])) ∨
    (∃ i, ∃ m : ℕ, (m : ℤ) < h i lam - 1 ∧ x = [] ∧ y = [] ∧ ρ = bubbleCW k α lam i m) ∨
    (∃ i, ∃ m : ℕ, (m : ℤ) = h i lam - 1 ∧ x = [] ∧ y = [] ∧
      ρ = bubbleCW k α lam i m - 1) ∨
    (∃ i, ∃ m : ℕ, (m : ℤ) < -h i lam - 1 ∧ x = [] ∧ y = [] ∧ ρ = bubbleCCW k α lam i m) ∨
    (∃ i, ∃ m : ℕ, (m : ℤ) = -h i lam - 1 ∧ x = [] ∧ y = [] ∧
      ρ = bubbleCCW k α lam i m - 1) ∨
    (∃ i j, i ≠ j ∧ x = [(1, i), (-1, j)] ∧ y = x ∧
      ρ = sigma k α lam i j * sigma' k α lam i j - algebraMap k _ (t j i : k)) ∨
    (∃ i j, i ≠ j ∧ x = [(-1, j), (1, i)] ∧ y = x ∧
      ρ = sigma' k α lam i j * sigma k α lam i j - algebraMap k _ (t j i : k)) ∨
    (∃ i, x = [(1, i)] ∧ y = x ∧
      ρ = gen k α lam [(1, i)] (Gen.lunit i) [] * gen k α lam [] (Gen.cross i i) [(-1, i)] *
          gen k α lam [(1, i)] (Gen.counit i) [] +
        ∑ f ∈ Finset.range (1 - h i lam).toNat,
          gen k α lam [] (Gen.dot i) [] ^ ((1 - h i lam).toNat - 1 - f) *
            whisk k [(1, i)] [] (cwBubble k α h (fun _ _ => 1) lam i f)) ∨
    (∃ i, x = [(1, i)] ∧ y = x ∧
      ρ = gen k α lam [] (Gen.unit i) [(1, i)] * gen k α lam [(-1, i)] (Gen.cross i i) [] *
          gen k α lam [] (Gen.lcounit i) [(1, i)] -
        ∑ g ∈ Finset.range (h i (act α (1, i) lam) + 1).toNat,
          whisk k [] [(1, i)] (ccwBubble k α h (fun _ _ => 1) (act α (1, i) lam) i g) *
            gen k α lam [] (Gen.dot i) [] ^ ((h i (act α (1, i) lam) + 1).toNat - 1 - g)) ∨
    (∃ i, x = [(1, i), (-1, i)] ∧ y = x ∧
      ρ = 1 + sigma k α lam i i * sigma' k α lam i i -
        ∑ f₁ ∈ Finset.range (h i lam).toNat, ∑ f₂ ∈ Finset.range ((h i lam).toNat - f₁),
          gen k α lam [] (Gen.dot i) [(-1, i)] ^ f₁ * gen k α lam [] (Gen.counit i) [] *
            ccwBubble k α h (fun _ _ => 1) lam i f₂ * gen k α lam [] (Gen.lunit i) [] *
            gen k α lam [] (Gen.dot i) [(-1, i)] ^ ((h i lam).toNat - 1 - f₁ - f₂)) ∨
    (∃ i, x = [(-1, i), (1, i)] ∧ y = x ∧
      ρ = 1 + sigma' k α lam i i * sigma k α lam i i -
        ∑ g₁ ∈ Finset.range (-h i lam).toNat, ∑ g₂ ∈ Finset.range ((-h i lam).toNat - g₁),
          gen k α lam [(-1, i)] (Gen.dot i) [] ^ g₁ * gen k α lam [] (Gen.lcounit i) [] *
            cwBubble k α h (fun _ _ => 1) lam i g₂ * gen k α lam [] (Gen.unit i) [] *
            gen k α lam [(-1, i)] (Gen.dot i) [] ^ ((-h i lam).toNat - 1 - g₁ - g₂))}

variable {k α h} (c : X → I → kˣ)

/-- The units of the rescaling: `c` on the cups `η'`, `c⁻¹` on the caps `ε'`, `1` on the other
generators. -/
def scale : Gen I X (LeftGen I X) → kˣ :=
  bubbleScale c fun _ _ => 1

variable {t c}

section Images

variable (lam : X) (i j : I)

/-- The image of a cup `η'`. -/
theorem rescale_lunit (u v : List (Letter I)) :
    rescale (scale c) (gen k α lam u (Gen.lunit i) v) =
      (c (wordAct (act α) v lam) i : k) • gen k α lam u (Gen.lunit i) v := by
  rw [scale, rescale_bubbleScale_lunit, inv_one, mul_one]

/-- The image of a cap `ε'`. -/
theorem rescale_lcounit (u v : List (Letter I)) :
    rescale (scale c) (gen k α lam u (Gen.lcounit i) v) =
      (((c (wordAct (act α) v lam) i)⁻¹ : kˣ) : k) • gen k α lam u (Gen.lcounit i) v := by
  rw [scale, rescale_bubbleScale_lcounit, mul_one]

/-- A clockwise bubble gains the factor `c`. -/
theorem rescale_bubbleCW (m : ℕ) :
    rescale (scale c) (bubbleCW k α lam i m) = (c lam i : k) • bubbleCW k α lam i m := by
  simp only [bubbleCW, map_mul, map_pow, rescale_lunit, wordAct_nil]
  simp [scale]

/-- A counterclockwise bubble gains the factor `c⁻¹`. -/
theorem rescale_bubbleCCW (m : ℕ) :
    rescale (scale c) (bubbleCCW k α lam i m) =
      (((c lam i)⁻¹ : kˣ) : k) • bubbleCCW k α lam i m := by
  simp only [bubbleCCW, map_mul, map_pow, rescale_lcounit, wordAct_nil]
  simp [scale]

/-- A clockwise bubble, real or fake, goes to `c` times the one with constant term one. -/
theorem rescale_cwBubble (a : ℕ) :
    rescale (scale c) (cwBubble k α h c lam i a) =
      (c lam i : k) • cwBubble k α h (fun _ _ => 1) lam i a := by
  unfold cwBubble
  split_ifs
  · exact rescale_bubbleCW lam i _
  · rw [map_invSeries, funext fun b : ℕ => rescale_bubbleCCW lam i (-h i lam - 1 + b).toNat]
    exact invSeries_smul _ (by simp) _ _ _

/-- A counterclockwise bubble, real or fake, goes to `c⁻¹` times the one with constant term
one. -/
theorem rescale_ccwBubble (a : ℕ) :
    rescale (scale c) (ccwBubble k α h c lam i a) =
      (((c lam i)⁻¹ : kˣ) : k) • ccwBubble k α h (fun _ _ => 1) lam i a := by
  unfold ccwBubble
  split_ifs
  · exact rescale_bubbleCCW lam i _
  · rw [map_invSeries]
    conv_lhs =>
      arg 3
      ext b
      rw [rescale_bubbleCW lam i, ← inv_inv (c lam i)]
    exact invSeries_smul _ (by simp) _ _ _

variable (ht₁ : ∀ a, t a a = 1) (hc : ∀ μ a b, c (μ + α b) a = t a b * c μ a)

include hc in
/-- Against a root the parameter loses the scalar. -/
theorem apply_sub_root (μ : X) : c (μ - α j) i = (t i j)⁻¹ * c μ i := by
  conv_rhs => rw [← sub_add_cancel μ (α j), hc]
  rw [inv_mul_cancel_left]

include ht₁ hc in
/-- The second sideways crossing loses the scalar `t j i`. -/
theorem rescale_sigma' :
    rescale (scale c) (sigma' k α lam i j) =
      (((t j i)⁻¹ : kˣ) : k) • sigma' k α lam i j := by
  have e : c lam j * (c (lam - α j + α i) j)⁻¹ = (t j i)⁻¹ := by
    rw [hc, apply_sub_root j j hc, ht₁, inv_one, one_mul, mul_inv_rev, mul_inv_cancel_left]
  simp only [sigma', map_mul, rescale_lunit, rescale_lcounit, wordAct_nil, wordAct_cons, act_one,
    act_neg_one]
  simp only [scale, rescale_bubbleScale_cross, smul_mul_assoc, mul_smul_comm, smul_smul,
    ← Units.val_mul]
  rw [mul_comm, e]

include ht₁ hc in
/-- The two mates of a crossing differ by `t i j / t j i` after rescaling. -/
theorem leftMate_factor :
    c lam i * (c (lam - α i) j * ((c (lam - α j) j)⁻¹ * (c (lam - α i - α j) i)⁻¹)) =
      t i j * (t j i)⁻¹ := by
  rw [apply_sub_root j i hc, apply_sub_root j j hc, apply_sub_root i j hc, apply_sub_root i i hc,
    ht₁, ht₁, inv_one, one_mul, one_mul]
  simp only [mul_inv_rev, inv_inv]
  calc c lam i * ((t j i)⁻¹ * c lam j * ((c lam j)⁻¹ * ((c lam i)⁻¹ * t i j)))
      = (t j i)⁻¹ * t i j * (c lam i * (c lam i)⁻¹) * (c lam j * (c lam j)⁻¹) := by
        simp only [mul_comm, mul_left_comm, mul_assoc]
    _ = t i j * (t j i)⁻¹ := by rw [mul_inv_cancel, mul_inv_cancel, mul_one, mul_one, mul_comm]

end Images

section Rescaling

variable {Q : I → I → MvPolynomial (Fin 2) k}
  (ht₁ : ∀ a, t a a = 1) (hc : ∀ μ a b, c (μ + α b) a = t a b * c μ a)

/-- A common relation is fixed. -/
theorem rescale_coreRel {lam : X} {x y : List (Letter I)}
    {ρ : PreCell k (Letter I) (Gen I X (LeftGen I X))} (hρ : ρ ∈ coreRel k α Q lam x y) :
    rescale (scale c) ρ = ρ := by
  rcases hρ with
    ⟨i, j, rfl, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl, rfl⟩ |
    ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ | ⟨i, j, l, hil, rfl, rfl, rfl⟩ |
    ⟨i, j, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ <;>
    simp [scale, KLRAlgebra.map_evalTwo, KLRAlgebra.map_divDiff]

variable (lam : X) (i j : I)

include ht₁ hc in
/-- Second duality on `E`. -/
theorem rescale_zigzagE :
    rescale (scale c)
        (gen k α lam [] (Gen.lunit i) [(1, i)] * gen k α lam [(1, i)] (Gen.lcounit i) [] - 1) =
      ((1 : kˣ) : k) •
        (gen k α lam [] (Gen.lunit i) [(1, i)] * gen k α lam [(1, i)] (Gen.lcounit i) [] - 1) := by
  simp [rescale_lunit, rescale_lcounit, wordAct_cons, smul_smul, hc, ht₁]

include ht₁ hc in
/-- Second duality on `F`. -/
theorem rescale_zigzagF :
    rescale (scale c)
        (gen k α lam [(-1, i)] (Gen.lunit i) [] * gen k α lam [] (Gen.lcounit i) [(-1, i)] - 1) =
      ((1 : kˣ) : k) •
        (gen k α lam [(-1, i)] (Gen.lunit i) [] * gen k α lam [] (Gen.lcounit i) [(-1, i)] - 1) := by
  simp [rescale_lunit, rescale_lcounit, wordAct_cons, smul_smul, apply_sub_root i i hc, ht₁]

include ht₁ hc in
/-- Cyclicity of the dot. -/
theorem rescale_cyclicDot :
    rescale (scale c)
        (gen k α lam [] (Gen.unit i) [(-1, i)] * gen k α lam [(-1, i)] (Gen.dot i) [(-1, i)] *
            gen k α lam [(-1, i)] (Gen.counit i) [] -
          gen k α lam [(-1, i)] (Gen.lunit i) [] * gen k α lam [(-1, i)] (Gen.dot i) [(-1, i)] *
            gen k α lam [] (Gen.lcounit i) [(-1, i)]) =
      ((1 : kˣ) : k) •
        (gen k α lam [] (Gen.unit i) [(-1, i)] * gen k α lam [(-1, i)] (Gen.dot i) [(-1, i)] *
            gen k α lam [(-1, i)] (Gen.counit i) [] -
          gen k α lam [(-1, i)] (Gen.lunit i) [] * gen k α lam [(-1, i)] (Gen.dot i) [(-1, i)] *
            gen k α lam [] (Gen.lcounit i) [(-1, i)]) := by
  simp only [map_sub, map_mul, rescale_lunit, rescale_lcounit, wordAct_nil, wordAct_cons,
    act_neg_one, apply_sub_root i i hc, ht₁, inv_one, one_mul]
  simp [scale, smul_smul]

include ht₁ hc in
/-- A cyclic crossing becomes a `Q`-cyclic one. -/
theorem rescale_cyclicCross :
    rescale (scale c)
        (gen k α lam [] (Gen.unit j) [(-1, i), (-1, j)] *
            gen k α lam [(-1, j)] (Gen.unit i) [(1, j), (-1, i), (-1, j)] *
            gen k α lam [(-1, j), (-1, i)] (Gen.cross i j) [(-1, i), (-1, j)] *
            gen k α lam [(-1, j), (-1, i), (1, j)] (Gen.counit i) [(-1, j)] *
            gen k α lam [(-1, j), (-1, i)] (Gen.counit j) [] -
          gen k α lam [(-1, i), (-1, j)] (Gen.lunit i) [] *
            gen k α lam [(-1, i), (-1, j), (1, i)] (Gen.lunit j) [(-1, i)] *
            gen k α lam [(-1, i), (-1, j)] (Gen.cross i j) [(-1, j), (-1, i)] *
            gen k α lam [(-1, i)] (Gen.lcounit j) [(1, i), (-1, j), (-1, i)] *
            gen k α lam [] (Gen.lcounit i) [(-1, j), (-1, i)]) =
      (((t j i)⁻¹ : kˣ) : k) •
        ((t j i : k) • (gen k α lam [] (Gen.unit j) [(-1, i), (-1, j)] *
            gen k α lam [(-1, j)] (Gen.unit i) [(1, j), (-1, i), (-1, j)] *
            gen k α lam [(-1, j), (-1, i)] (Gen.cross i j) [(-1, i), (-1, j)] *
            gen k α lam [(-1, j), (-1, i), (1, j)] (Gen.counit i) [(-1, j)] *
            gen k α lam [(-1, j), (-1, i)] (Gen.counit j) []) -
          (t i j : k) • (gen k α lam [(-1, i), (-1, j)] (Gen.lunit i) [] *
            gen k α lam [(-1, i), (-1, j), (1, i)] (Gen.lunit j) [(-1, i)] *
            gen k α lam [(-1, i), (-1, j)] (Gen.cross i j) [(-1, j), (-1, i)] *
            gen k α lam [(-1, i)] (Gen.lcounit j) [(1, i), (-1, j), (-1, i)] *
            gen k α lam [] (Gen.lcounit i) [(-1, j), (-1, i)])) := by
  have e : lam - α i - α j + α i = lam - α j := by abel
  simp only [map_sub, map_mul, rescale_lunit, rescale_lcounit, wordAct_nil, wordAct_cons, act_one,
    act_neg_one, e]
  simp only [scale, rescale_bubbleScale_cross, rescale_bubbleScale_unit,
    rescale_bubbleScale_counit, smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul,
    ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
  congr 2
  rw [mul_comm (t j i)⁻¹ (t i j), ← leftMate_factor lam i j ht₁ hc]
  push_cast
  ring

/-- A bubble of degree zero becomes the identity. -/
theorem rescale_bubbleCW_sub (m : ℕ) :
    rescale (scale c) (bubbleCW k α lam i m - algebraMap k _ (c lam i : k)) =
      (c lam i : k) • (bubbleCW k α lam i m - 1) := by
  rw [map_sub, rescale_bubbleCW, AlgHom.commutes, smul_sub, Algebra.algebraMap_eq_smul_one]

/-- A bubble of degree zero becomes the identity, counterclockwise. -/
theorem rescale_bubbleCCW_sub (m : ℕ) :
    rescale (scale c) (bubbleCCW k α lam i m - algebraMap k _ (((c lam i)⁻¹ : kˣ) : k)) =
      (((c lam i)⁻¹ : kˣ) : k) • (bubbleCCW k α lam i m - 1) := by
  rw [map_sub, rescale_bubbleCCW, AlgHom.commutes, smul_sub, Algebra.algebraMap_eq_smul_one]

include ht₁ hc in
/-- The mixed relation on `E F` gains its scalar. -/
theorem rescale_mixedEF :
    rescale (scale c) (sigma k α lam i j * sigma' k α lam i j - 1) =
      (((t j i)⁻¹ : kˣ) : k) •
        (sigma k α lam i j * sigma' k α lam i j - algebraMap k _ (t j i : k)) := by
  have e : rescale (scale c) (sigma k α lam i j) =
      (sigma k α lam i j : PreCell k (Letter I) (Gen I X (LeftGen I X))) :=
    rescale_sigma_eq (c := c) (c' := fun _ _ => 1) lam i j
  rw [map_sub, map_mul, map_one, e, rescale_sigma' lam i j ht₁ hc, smul_sub, mul_smul_comm,
    Algebra.algebraMap_eq_smul_one, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    one_smul]

include ht₁ hc in
/-- The mixed relation on `F E` gains its scalar. -/
theorem rescale_mixedFE :
    rescale (scale c) (sigma' k α lam i j * sigma k α lam i j - 1) =
      (((t j i)⁻¹ : kˣ) : k) •
        (sigma' k α lam i j * sigma k α lam i j - algebraMap k _ (t j i : k)) := by
  have e : rescale (scale c) (sigma k α lam i j) =
      (sigma k α lam i j : PreCell k (Letter I) (Gen I X (LeftGen I X))) :=
    rescale_sigma_eq (c := c) (c' := fun _ _ => 1) lam i j
  rw [map_sub, map_mul, map_one, e, rescale_sigma' lam i j ht₁ hc, smul_sub, smul_mul_assoc,
    Algebra.algebraMap_eq_smul_one, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    one_smul]

/-- The right curl. -/
theorem rescale_rightCurl :
    rescale (scale c)
        (gen k α lam [(1, i)] (Gen.lunit i) [] * gen k α lam [] (Gen.cross i i) [(-1, i)] *
            gen k α lam [(1, i)] (Gen.counit i) [] +
          ∑ f ∈ Finset.range (1 - h i lam).toNat,
            gen k α lam [] (Gen.dot i) [] ^ ((1 - h i lam).toNat - 1 - f) *
              whisk k [(1, i)] [] (cwBubble k α h c lam i f)) =
      (c lam i : k) •
        (gen k α lam [(1, i)] (Gen.lunit i) [] * gen k α lam [] (Gen.cross i i) [(-1, i)] *
            gen k α lam [(1, i)] (Gen.counit i) [] +
          ∑ f ∈ Finset.range (1 - h i lam).toNat,
            gen k α lam [] (Gen.dot i) [] ^ ((1 - h i lam).toNat - 1 - f) *
              whisk k [(1, i)] [] (cwBubble k α h (fun _ _ => 1) lam i f)) := by
  simp only [map_add, map_mul, map_sum, map_pow, rescale_lunit, wordAct_nil, rescale_whisk,
    rescale_cwBubble, map_smul]
  simp [scale, Finset.smul_sum, smul_add]

/-- The left curl. -/
theorem rescale_leftCurl :
    rescale (scale c)
        (gen k α lam [] (Gen.unit i) [(1, i)] * gen k α lam [(-1, i)] (Gen.cross i i) [] *
            gen k α lam [] (Gen.lcounit i) [(1, i)] -
          ∑ g ∈ Finset.range (h i (act α (1, i) lam) + 1).toNat,
            whisk k [] [(1, i)] (ccwBubble k α h c (act α (1, i) lam) i g) *
              gen k α lam [] (Gen.dot i) [] ^ ((h i (act α (1, i) lam) + 1).toNat - 1 - g)) =
      (((c (act α (1, i) lam) i)⁻¹ : kˣ) : k) •
        (gen k α lam [] (Gen.unit i) [(1, i)] * gen k α lam [(-1, i)] (Gen.cross i i) [] *
            gen k α lam [] (Gen.lcounit i) [(1, i)] -
          ∑ g ∈ Finset.range (h i (act α (1, i) lam) + 1).toNat,
            whisk k [] [(1, i)] (ccwBubble k α h (fun _ _ => 1) (act α (1, i) lam) i g) *
              gen k α lam [] (Gen.dot i) [] ^ ((h i (act α (1, i) lam) + 1).toNat - 1 - g)) := by
  simp only [map_sub, map_mul, map_sum, map_pow, rescale_lcounit, wordAct_nil, wordAct_cons,
    rescale_whisk, rescale_ccwBubble, map_smul]
  simp [scale, Finset.smul_sum, smul_sub]

include ht₁ hc in
/-- The decomposition of `E F`. -/
theorem rescale_decompEF :
    rescale (scale c)
        (1 + sigma k α lam i i * sigma' k α lam i i -
          ∑ f₁ ∈ Finset.range (h i lam).toNat, ∑ f₂ ∈ Finset.range ((h i lam).toNat - f₁),
            gen k α lam [] (Gen.dot i) [(-1, i)] ^ f₁ * gen k α lam [] (Gen.counit i) [] *
              ccwBubble k α h c lam i f₂ * gen k α lam [] (Gen.lunit i) [] *
              gen k α lam [] (Gen.dot i) [(-1, i)] ^ ((h i lam).toNat - 1 - f₁ - f₂)) =
      ((1 : kˣ) : k) •
        (1 + sigma k α lam i i * sigma' k α lam i i -
          ∑ f₁ ∈ Finset.range (h i lam).toNat, ∑ f₂ ∈ Finset.range ((h i lam).toNat - f₁),
            gen k α lam [] (Gen.dot i) [(-1, i)] ^ f₁ * gen k α lam [] (Gen.counit i) [] *
              ccwBubble k α h (fun _ _ => 1) lam i f₂ * gen k α lam [] (Gen.lunit i) [] *
              gen k α lam [] (Gen.dot i) [(-1, i)] ^ ((h i lam).toNat - 1 - f₁ - f₂)) := by
  have e : rescale (scale c) (sigma k α lam i i) =
      (sigma k α lam i i : PreCell k (Letter I) (Gen I X (LeftGen I X))) :=
    rescale_sigma_eq (c := c) (c' := fun _ _ => 1) lam i i
  simp only [map_add, map_sub, map_one, map_mul, map_sum, map_pow, e,
    rescale_sigma' lam i i ht₁ hc, rescale_lunit, wordAct_nil, rescale_ccwBubble, ht₁, inv_one,
    Units.val_one, one_smul]
  simp [scale, smul_smul]

include ht₁ hc in
/-- The decomposition of `F E`. -/
theorem rescale_decompFE :
    rescale (scale c)
        (1 + sigma' k α lam i i * sigma k α lam i i -
          ∑ g₁ ∈ Finset.range (-h i lam).toNat, ∑ g₂ ∈ Finset.range ((-h i lam).toNat - g₁),
            gen k α lam [(-1, i)] (Gen.dot i) [] ^ g₁ * gen k α lam [] (Gen.lcounit i) [] *
              cwBubble k α h c lam i g₂ * gen k α lam [] (Gen.unit i) [] *
              gen k α lam [(-1, i)] (Gen.dot i) [] ^ ((-h i lam).toNat - 1 - g₁ - g₂)) =
      ((1 : kˣ) : k) •
        (1 + sigma' k α lam i i * sigma k α lam i i -
          ∑ g₁ ∈ Finset.range (-h i lam).toNat, ∑ g₂ ∈ Finset.range ((-h i lam).toNat - g₁),
            gen k α lam [(-1, i)] (Gen.dot i) [] ^ g₁ * gen k α lam [] (Gen.lcounit i) [] *
              cwBubble k α h (fun _ _ => 1) lam i g₂ * gen k α lam [] (Gen.unit i) [] *
              gen k α lam [(-1, i)] (Gen.dot i) [] ^ ((-h i lam).toNat - 1 - g₁ - g₂)) := by
  have e : rescale (scale c) (sigma k α lam i i) =
      (sigma k α lam i i : PreCell k (Letter I) (Gen I X (LeftGen I X))) :=
    rescale_sigma_eq (c := c) (c' := fun _ _ => 1) lam i i
  simp only [map_add, map_sub, map_one, map_mul, map_sum, map_pow, e,
    rescale_sigma' lam i i ht₁ hc, rescale_lcounit, wordAct_nil, rescale_cwBubble, ht₁, inv_one,
    Units.val_one, one_smul]
  simp [scale, smul_smul]

omit lam i j in
include ht₁ hc in
/-- Every relation for `c` goes to a unit multiple of a relation with bubbles of degree zero
equal to one. -/
theorem rescaling_scale :
    Rescaling (scale c)
      (fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y)
      (fun lam x y => coreRel k α Q lam x y ∪ unitRel k α h t lam x y) := by
  intro lam x y ρ hρ
  rcases hρ with hρ | hρ
  · exact ⟨1, ρ, .inl hρ, by rw [rescale_coreRel hρ, Units.val_one, one_smul]⟩
  rcases hρ with
    ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ | ⟨i, j, rfl, rfl, rfl⟩ |
    ⟨i, m, hm, rfl, rfl, rfl⟩ | ⟨i, m, hm, rfl, rfl, rfl⟩ | ⟨i, m, hm, rfl, rfl, rfl⟩ |
    ⟨i, m, hm, rfl, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl, rfl⟩ |
    ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩
  · exact ⟨_, _, .inr (.inl ⟨i, rfl, rfl, rfl⟩), rescale_zigzagE ht₁ hc lam i⟩
  · exact ⟨_, _, .inr (.inr (.inl ⟨i, rfl, rfl, rfl⟩)), rescale_zigzagF ht₁ hc lam i⟩
  · exact ⟨_, _, .inr (.inr (.inr (.inl ⟨i, rfl, rfl, rfl⟩))), rescale_cyclicDot ht₁ hc lam i⟩
  · exact ⟨_, _, .inr (.inr (.inr (.inr (.inl ⟨i, j, rfl, rfl, rfl⟩)))),
      rescale_cyclicCross ht₁ hc lam i j⟩
  · exact ⟨_, _, .inr (.inr (.inr (.inr (.inr (.inl ⟨i, m, hm, rfl, rfl, rfl⟩))))),
      rescale_bubbleCW lam i m⟩
  · exact ⟨_, _, .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, m, hm, rfl, rfl, rfl⟩)))))),
      rescale_bubbleCW_sub lam i m⟩
  · exact ⟨_, _, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, m, hm, rfl, rfl, rfl⟩))))))),
      rescale_bubbleCCW lam i m⟩
  · exact ⟨_, _, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
      ⟨i, m, hm, rfl, rfl, rfl⟩)))))))), rescale_bubbleCCW_sub lam i m⟩
  · exact ⟨_, _, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
      ⟨i, j, hij, rfl, rfl, rfl⟩))))))))), rescale_mixedEF ht₁ hc lam i j⟩
  · exact ⟨_, _, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
      ⟨i, j, hij, rfl, rfl, rfl⟩)))))))))), rescale_mixedFE ht₁ hc lam i j⟩
  · exact ⟨_, _, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
      ⟨i, rfl, rfl, rfl⟩))))))))))), rescale_rightCurl lam i⟩
  · exact ⟨_, _, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
      ⟨i, rfl, rfl, rfl⟩)))))))))))), rescale_leftCurl lam i⟩
  · exact ⟨_, _, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
      ⟨i, rfl, rfl, rfl⟩))))))))))))), rescale_decompEF ht₁ hc lam i⟩
  · exact ⟨_, _, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      ⟨i, rfl, rfl, rfl⟩))))))))))))), rescale_decompFE ht₁ hc lam i⟩

omit lam i j in
/-- If a rescaling sends `ρ` to `u` times `ρ'`, the inverse units send `ρ'` to `u⁻¹` times
`ρ`. -/
theorem rescale_inv_of_eq {L G : Type*} (a : G → kˣ) {ρ ρ' : PreCell k L G} {u : kˣ}
    (e : rescale a ρ = (u : k) • ρ') :
    rescale (fun g => (a g)⁻¹) ρ' = ((u⁻¹ : kˣ) : k) • ρ := by
  have e' : ρ = (u : k) • rescale (fun g => (a g)⁻¹) ρ' := by
    rw [← map_smul, ← e, rescale_inv_rescale]
  rw [e', smul_smul, Units.inv_mul, one_smul]

omit lam i j in
include ht₁ hc in
/-- The inverse units send every relation with bubbles of degree zero equal to one to a unit
multiple of a relation for `c`. -/
theorem rescaling_scale_inv :
    Rescaling (fun g => (scale c g)⁻¹)
      (fun lam x y => coreRel k α Q lam x y ∪ unitRel k α h t lam x y)
      (fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y) := by
  intro lam x y ρ hρ
  rcases hρ with hρ | hρ
  · refine ⟨1⁻¹, ρ, .inl hρ, rescale_inv_of_eq (u := 1) _ ?_⟩
    rw [rescale_coreRel hρ, Units.val_one, one_smul]
  rcases hρ with
    ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ | ⟨i, j, rfl, rfl, rfl⟩ |
    ⟨i, m, hm, rfl, rfl, rfl⟩ | ⟨i, m, hm, rfl, rfl, rfl⟩ | ⟨i, m, hm, rfl, rfl, rfl⟩ |
    ⟨i, m, hm, rfl, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl, rfl⟩ |
    ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩
  · exact ⟨_, _, .inr (.inl ⟨i, rfl, rfl, rfl⟩),
      rescale_inv_of_eq _ (rescale_zigzagE ht₁ hc lam i)⟩
  · exact ⟨_, _, .inr (.inr (.inl ⟨i, rfl, rfl, rfl⟩)),
      rescale_inv_of_eq _ (rescale_zigzagF ht₁ hc lam i)⟩
  · exact ⟨_, _, .inr (.inr (.inr (.inl ⟨i, rfl, rfl, rfl⟩))),
      rescale_inv_of_eq _ (rescale_cyclicDot ht₁ hc lam i)⟩
  · exact ⟨_, _, .inr (.inr (.inr (.inr (.inl ⟨i, j, rfl, rfl, rfl⟩)))),
      rescale_inv_of_eq _ (rescale_cyclicCross ht₁ hc lam i j)⟩
  · exact ⟨_, _, .inr (.inr (.inr (.inr (.inr (.inl ⟨i, m, hm, rfl, rfl, rfl⟩))))),
      rescale_inv_of_eq _ (rescale_bubbleCW lam i m)⟩
  · exact ⟨_, _, .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, m, hm, rfl, rfl, rfl⟩)))))),
      rescale_inv_of_eq _ (rescale_bubbleCW_sub lam i m)⟩
  · exact ⟨_, _, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, m, hm, rfl, rfl, rfl⟩))))))),
      rescale_inv_of_eq _ (rescale_bubbleCCW lam i m)⟩
  · exact ⟨_, _, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
      ⟨i, m, hm, rfl, rfl, rfl⟩)))))))), rescale_inv_of_eq _ (rescale_bubbleCCW_sub lam i m)⟩
  · exact ⟨_, _, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
      ⟨i, j, hij, rfl, rfl, rfl⟩))))))))), rescale_inv_of_eq _ (rescale_mixedEF ht₁ hc lam i j)⟩
  · exact ⟨_, _, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
      ⟨i, j, hij, rfl, rfl, rfl⟩)))))))))), rescale_inv_of_eq _ (rescale_mixedFE ht₁ hc lam i j)⟩
  · exact ⟨_, _, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
      ⟨i, rfl, rfl, rfl⟩))))))))))), rescale_inv_of_eq _ (rescale_rightCurl lam i)⟩
  · exact ⟨_, _, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
      ⟨i, rfl, rfl, rfl⟩)))))))))))), rescale_inv_of_eq _ (rescale_leftCurl lam i)⟩
  · exact ⟨_, _, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
      ⟨i, rfl, rfl, rfl⟩))))))))))))), rescale_inv_of_eq _ (rescale_decompEF ht₁ hc lam i)⟩
  · exact ⟨_, _, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      ⟨i, rfl, rfl, rfl⟩))))))))))))), rescale_inv_of_eq _ (rescale_decompFE ht₁ hc lam i)⟩

omit lam i j in
include ht₁ hc in
/-- Rescaling is bijective on 2-morphisms between two words. -/
theorem bijective_homMap_scale (lam : X) (x y : List (Letter I)) :
    Function.Bijective ((rescaling_scale (Q := Q) (h := h) ht₁ hc).homMap (act := act α)
      (reg := Gen.reg leftReg) (dom := Gen.dom leftDom) (cod := Gen.cod leftCod) lam x y) := by
  refine Function.bijective_iff_has_inverse.2
    ⟨(rescaling_scale_inv (Q := Q) (h := h) ht₁ hc).homMap lam x y,
      fun φ => (rescaling_scale ht₁ hc).homMap_homMap (rescaling_scale_inv ht₁ hc) φ, fun φ => ?_⟩
  obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk φ
  refine Hom₂.mk_congr ?_
  show rescale (scale c) (rescale (fun g => (scale c g)⁻¹) m) = m
  simpa using rescale_inv_rescale (fun g => (scale c g)⁻¹) m

end Rescaling

end FurtherTheory.UnitBubbles

end
