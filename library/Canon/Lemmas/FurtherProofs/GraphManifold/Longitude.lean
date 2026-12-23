/-
Filling a tree of pairs of pants times the circle along its rational longitude.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.CodeSlopes
import Canon.Lemmas.FurtherProofs.GraphManifold.InfiniteHomology
import Canon.Lemmas.FurtherProofs.GraphManifold.PantsMaps

/-!
# The rational longitude

A space made of the pieces of a rooted tree has a map to the circle that is a non-trivial character
`(z, w) ↦ z ^ a * w ^ b` of the boundary torus, with the slope `a / b`, the rational longitude: such
maps are found on the pieces and fit together along the tori.  If a solid torus is attached along
this slope, the map extends, and the first homology is infinite.

## Main results

* `GraphManifold.Code.Realises.exists_circleMap`
* `GraphManifold.firstHomologyOrder_eq_zero_of_longitude`
-/

open Manifold3
open scoped OnePoint

noncomputable section

universe u

namespace FurtherProofs.GraphManifold

/-- The slope on which the integral functional `v` of the plane vanishes.  As in `IsCoherent`, the
number `t` stands for the line on which the functional with the values `t` and `1` at the basis
vanishes. -/
def slope (v : Fin 2 → ℤ) : OnePoint ℝ :=
  if v 1 = 0 then ∞ else ((v 0 / v 1 : ℝ) : OnePoint ℝ)

/-- The slope of `v` is the number `t` exactly if `v` vanishes on the same line as the functional
with the values `t` and `1` at the basis. -/
theorem slope_eq_coe_iff (v : Fin 2 → ℤ) (t : ℝ) :
    slope v = t ↔ ∀ x y : ℝ, x * v 0 + y * v 1 = 0 ↔ x * t + y = 0 := by
  rw [slope]
  split_ifs with h
  · refine ⟨fun h' => (OnePoint.infty_ne_coe _ h').elim, fun h' => ?_⟩
    have := (h' 0 1).1 (by simp [h])
    simp at this
  · have h₁ : (v 1 : ℝ) ≠ 0 := Int.cast_ne_zero.2 h
    rw [OnePoint.coe_eq_coe, div_eq_iff h₁]
    refine ⟨fun h₀ x y => ?_, fun h' => ?_⟩
    · rw [h₀, ← mul_assoc, ← add_mul, mul_eq_zero, or_iff_left h₁]
    · linear_combination (h' 1 (-t)).2 (by ring)

/-- The character of the torus with the exponents `v`. -/
def character (v : Fin 2 → ℤ) (x : Circle × Circle) : Circle :=
  x.1 ^ v 0 * x.2 ^ v 1

/-- The characters of the torus and the monomial maps. -/
theorem character_monomialMap (A : Matrix (Fin 2) (Fin 2) ℤ) (v : Fin 2 → ℤ)
    (x : Circle × Circle) :
    character v (Torus.monomialMap A x) = character (A.transpose.mulVec v) x := by
  simp only [character, Torus.monomialMap_apply, Matrix.mulVec_fin_two, Matrix.transpose_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, zpow_add, zpow_mul, mul_zpow]
  exact mul_mul_mul_comm _ _ _ _

/-- The powers of the characters of the torus. -/
theorem character_zsmul (k : ℤ) (v : Fin 2 → ℤ) (x : Circle × Circle) :
    character (k • v) x = character v x ^ k := by
  simp only [character, Pi.smul_apply, smul_eq_mul, mul_zpow, ← zpow_mul, mul_comm k]

/-- A functional that vanishes on the fibre does not vanish on the boundary circle. -/
theorem apply_zero_ne_zero {v : Fin 2 → ℤ} (hv : v ≠ 0) (h1 : v 1 = 0) : v 0 ≠ 0 := fun h0 =>
  hv <| by
    ext i
    fin_cases i
    exacts [h0, h1]

/-- A gluing carries the slope of a functional to that of the functional in the coordinates of the
other torus. -/
theorem Gluing.smul_slope (A : Gluing) {v : Fin 2 → ℤ} (hv : v ≠ 0) :
    A.toGL • slope v = slope (A.1.transpose.mulVec v) := by
  have h (i j : Fin 2) : A.toGL i j = A.1 j i := rfl
  simp only [slope, Matrix.mulVec_fin_two, Matrix.transpose_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  by_cases h1 : v 1 = 0
  · have h0 : (v 0 : ℝ) ≠ 0 := Int.cast_ne_zero.2 (apply_zero_ne_zero hv h1)
    rw [if_pos h1, OnePoint.smul_infty_eq_ite, h, h, h1, mul_zero, mul_zero, add_zero, add_zero]
    by_cases h2 : A.1 0 1 = 0
    · simp [h2]
    · rw [if_neg (Int.cast_ne_zero.2 h2), if_neg (mul_ne_zero h2 (apply_zero_ne_zero hv h1)),
        Int.cast_mul, Int.cast_mul, mul_div_mul_right _ _ h0]
  · have h0 : (v 1 : ℝ) ≠ 0 := Int.cast_ne_zero.2 h1
    have h2 (a b : ℤ) : (a : ℝ) * (v 0 / v 1) + b = ((a * v 0 + b * v 1 : ℤ) : ℝ) / v 1 := by
      push_cast
      field_simp
    rw [if_neg h1, OnePoint.smul_some_eq_ite, h, h, h, h, h2, h2, div_div_div_cancel_right₀ h0]
    simp only [div_eq_zero_iff, h0, or_false, Int.cast_eq_zero]

/-- Maps of the two pieces of a glued space that agree on the seam fit together. -/
theorem IsGluedAlong.exists_map {A B N Y Z : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace Y] [TopologicalSpace Z] {f : A → Y} {g : B → Y} {a : N → A} {b : N → B}
    (h : IsGluedAlong f g a b) (p : C(A, Z)) (q : C(B, Z)) (hpq : ∀ y, p (a y) = q (b y)) :
    ∃ r : C(Y, Z), (∀ x, r (f x) = p x) ∧ ∀ x, r (g x) = q x := by
  obtain ⟨e, h1, h2⟩ := h.exists_homeomorph_gluedSpace
  refine ⟨⟨GluedSpace.desc p q hpq ∘ e.symm,
    (GluedSpace.continuous_desc hpq p.continuous q.continuous).comp e.symm.continuous⟩,
    fun x => ?_, fun x => ?_⟩
  · change GluedSpace.desc p q hpq (e.symm (f x)) = p x
    rw [← h1, e.symm_apply_apply, GluedSpace.desc_inl]
  · change GluedSpace.desc p q hpq (e.symm (g x)) = q x
    rw [← h2, e.symm_apply_apply, GluedSpace.desc_inr]

/-- Two characters with the same exponent on the fibre extend from two boundary tori to the pair of
pants times the circle. -/
theorem exists_pantsTorusMap {v w : Fin 2 → ℤ} (h : v 1 = w 1) :
    ∃ F : C(holedAnnulus 1 × Circle, Circle), ∀ x,
      F (pantsTorus 0 x) = character ![-(v 0 + w 0), v 1] x ∧
        F (pantsTorus 1 x) = character v x ∧ F (pantsTorus 2 x) = character w x := by
  obtain ⟨F, hF⟩ := exists_pantsMap ![-(v 0 + w 0), v 0, w 0] (by simp [Fin.sum_univ_three])
  refine ⟨⟨fun x => F x.1 * x.2 ^ v 1, by fun_prop⟩, fun x => ⟨?_, ?_, ?_⟩⟩
  · exact congrArg (· * x.2 ^ v 1) (hF 0 x.1)
  · exact congrArg (· * x.2 ^ v 1) (hF 1 x.1)
  · exact (congrArg (· * x.2 ^ v 1) (hF 2 x.1)).trans (by rw [h]; rfl)

/-- The slopes add up round the pair of pants. -/
theorem exists_slope_eq_map₂ {v w : Fin 2 → ℤ} (hv : v ≠ 0) (hw : w ≠ 0) :
    ∃ k l : ℤ, (k • v) 1 = (l • w) 1 ∧ ![-((k • v) 0 + (l • w) 0), (k • v) 1] ≠ 0 ∧
      slope ![-((k • v) 0 + (l • w) 0), (k • v) 1] =
        Option.map₂ (fun x y : ℝ => -(x + y)) (slope v) (slope w) := by
  by_cases h1 : v 1 = 0
  · refine ⟨1, 0, by simp [h1], by simp [apply_zero_ne_zero hv h1], ?_⟩
    simp only [slope, h1, one_smul, if_true]
    rfl
  by_cases h2 : w 1 = 0
  · refine ⟨0, 1, by simp [h2], by simp [apply_zero_ne_zero hw h2], ?_⟩
    simp only [slope, h2, zero_smul, Pi.zero_apply, if_true]
    cases ite (v 1 = 0) _ _ <;> rfl
  · refine ⟨w 1, v 1, by simp [mul_comm], by simp [h1, h2], ?_⟩
    have e : ((-(w 1 * v 0 + v 1 * w 0) : ℤ) / (w 1 * v 1 : ℤ) : ℝ) =
        -(v 0 / v 1 + w 0 / w 1) := by
      have h1' : (v 1 : ℝ) ≠ 0 := Int.cast_ne_zero.2 h1
      have h2' : (w 1 : ℝ) ≠ 0 := Int.cast_ne_zero.2 h2
      push_cast
      field_simp
    change (if w 1 * v 1 = 0 then ∞ else (((-(w 1 * v 0 + v 1 * w 0) : ℤ) / (w 1 * v 1 : ℤ) : ℝ) :
      OnePoint ℝ)) = _
    rw [if_neg (mul_ne_zero h2 h1), e, slope, slope, if_neg h1, if_neg h2]
    rfl

/-- **The rational longitude and maps to the circle.**  A space made of the pieces of a rooted tree
has a map to the circle whose restriction to the boundary torus is a character that vanishes exactly
on the rational longitude. -/
theorem Code.Realises.exists_circleMap {c : Code} {M : Type u} [TopologicalSpace M]
    {φ : Circle × Circle → M} (hM : c.Realises M φ) :
    ∃ (v : Fin 2 → ℤ) (F : C(M, Circle)), v ≠ 0 ∧ slope v = c.longitude ∧
      ∀ x, F (φ x) = character v x := by
  induction c generalizing M with
  | solid =>
    obtain ⟨e, he⟩ := hM
    refine ⟨![0, 1], ⟨fun x => (e.symm x).2, by fun_prop⟩, by simp, ?_, ?_⟩
    · simp [slope, Code.longitude]
    · rintro ⟨z, w⟩
      simp [he, character]
  | node A s B t hs ht =>
    obtain ⟨j, K, L, f, g, hj, hK, hf, hL, hg, hKL, h, rfl⟩ := hM
    obtain ⟨v', F, hv, hvs, hF⟩ := hs hf
    obtain ⟨w', G, hw, hwt, hG⟩ := ht hg
    have hsurj (A : Gluing) : Function.Surjective A.1.transpose.mulVec :=
      Matrix.mulVec_surjective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 (by simp [A.2]))
    obtain ⟨v, rfl⟩ := hsurj A v'
    obtain ⟨w, rfl⟩ := hsurj B w'
    have hv0 : v ≠ 0 := fun h => hv (by rw [h, Matrix.mulVec_zero])
    have hw0 : w ≠ 0 := fun h => hw (by rw [h, Matrix.mulVec_zero])
    rw [← A.smul_slope hv0] at hvs
    rw [← B.smul_slope hw0] at hwt
    obtain ⟨k, l, hkl, hne, hs⟩ := exists_slope_eq_map₂ hv0 hw0
    obtain ⟨P, hP⟩ := exists_pantsTorusMap hkl
    obtain ⟨Q, hQ, -⟩ := (isGluedAlong_of_isAttached hj hK hL hKL h).exists_map P
      ⟨Sum.elim (fun x => F x ^ k) (fun x => G x ^ l), by fun_prop⟩ (by
        rintro (x | x)
        · refine (hP _).2.1.trans ?_
          rw [character_zsmul, Gluing.homeo_apply, character_monomialMap, ← hF]
          rfl
        · refine (hP _).2.2.trans ?_
          rw [character_zsmul, Gluing.homeo_apply, character_monomialMap, ← hG]
          rfl)
    refine ⟨_, Q, hne, ?_, fun x => (hQ _).trans (hP x).1⟩
    rw [hs, Code.longitude, ← hvs, ← hwt, inv_smul_smul, inv_smul_smul]

/-- **Filling along the rational longitude gives infinite homology.** -/
theorem firstHomologyOrder_eq_zero_of_longitude {c : Code} {B : Gluing} {Y : Type u}
    [TopologicalSpace Y] (hB : B.toGL • c.longitude = ((0 : ℝ) : OnePoint ℝ))
    (hY : (⟨c, B, .solid⟩ : ClosedCode).Realises Y) : Manifold3.firstHomologyOrder Y = 0 := by
  obtain ⟨K, L, f, g, hK, hL, hf, ⟨e, he⟩, h, hKL, hfg⟩ := hY
  obtain ⟨v, F, hv, hvc, hF⟩ := hf.exists_circleMap
  rw [← hvc, B.smul_slope hv] at hB
  obtain ⟨w, hw⟩ : ∃ w, B.1.transpose.mulVec v = w := ⟨_, rfl⟩
  rw [hw, slope] at hB
  by_cases h1 : w 1 = 0
  · rw [if_pos h1] at hB
    exact (OnePoint.infty_ne_coe _ hB).elim
  rw [if_neg h1, OnePoint.coe_eq_coe, div_eq_zero_iff, or_iff_left (Int.cast_ne_zero.2 h1),
    Int.cast_eq_zero] at hB
  obtain ⟨Q, -, hQ⟩ := (isGluedAlong_of_closedCode hK hL h hKL hfg).exists_map F
    ⟨fun x => (e.symm x).2 ^ w 1, by fun_prop⟩ fun x => by
      refine (hF _).trans ?_
      rw [Gluing.homeo_apply, character_monomialMap, hw, character, hB]
      simp [he]
  let γ : C(Circle, Y) := ⟨fun x => (e (⟨1, by simp⟩, x) : Y), by fun_prop⟩
  have hγ : Q.comp γ = ⟨fun z => z ^ w 1, continuous_zpow _⟩ := by
    ext1 x
    exact (hQ _).trans (by simp)
  refine firstHomologyOrder_eq_zero_of_degree_ne_zero (F := Q) (γ := γ) ?_
  rwa [hγ, Circle.degree_zpow]

end FurtherProofs.GraphManifold
