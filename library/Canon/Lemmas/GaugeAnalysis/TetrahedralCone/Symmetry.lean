/-
The symmetries of the quotient map of four-space.
-/
import Canon.Lemmas.GaugeAnalysis.TetrahedralCone.Fold

/-!
# Symmetries

The quotient map carries each permutation of the axes of four-space with signs to a linear isometry,
which permutes the levels and keeps or reflects the height.

## Main results

* `GaugeAnalysis.TetrahedralCone.fold_move`
-/

open Finset Function InstantonWeb InstantonWeb.FlatModel InstantonWeb.CylinderModel

noncomputable section

namespace GaugeAnalysis.TetrahedralCone

variable {a : Fin 4 → ℝ} {z : Coord 4}

/-- A permutation of the axes with signs. -/
def move (s : Fin 4 → ℤˣ) (σ : Equiv.Perm (Fin 4)) : Coord 4 ≃ₗᵢ[ℝ] Coord 4 where
  toFun v := WithLp.toLp 2 fun k => ((s k : ℤ) : ℝ) * v (σ k)
  map_add' v w := coord_ext fun k => mul_add _ _ _
  map_smul' r v := coord_ext fun k => mul_left_comm _ _ _
  invFun v := WithLp.toLp 2 fun k => ((s (σ.symm k) : ℤ) : ℝ) * v (σ.symm k)
  left_inv v := coord_ext fun k => by
    simp [← mul_assoc, ← Int.cast_mul, ← Units.val_mul]
  right_inv v := coord_ext fun k => by
    simp [← mul_assoc, ← Int.cast_mul, ← Units.val_mul]
  norm_map' v := by
    simp only [EuclideanSpace.norm_eq]
    congr 1
    rw [← Equiv.sum_comp σ fun k => ‖v k‖ ^ 2]
    refine sum_congr rfl fun k _ => ?_
    rcases Int.units_eq_one_or (s k) with h | h <;> simp [h]

@[simp] theorem move_apply (s : Fin 4 → ℤˣ) (σ : Equiv.Perm (Fin 4)) (v : Coord 4) (k : Fin 4) :
    move s σ v k = ((s k : ℤ) : ℝ) * v (σ k) := rfl

/-- The levels of a point, with sum zero. -/
def levels (z : Coord 4) : Fin 4 → ℝ :=
  ![(z 1 + z 2 + z 3) / 4, (z 1 - z 2 - z 3) / 4, (z 2 - z 1 - z 3) / 4, (z 3 - z 1 - z 2) / 4]

theorem place_levels (z : Coord 4) : place (z 0) (levels z) = z :=
  coord_ext fun k => by fin_cases k <;> simp [levels] <;> ring

theorem place_sub_const (t : ℝ) (c : Fin 4 → ℝ) (d : ℝ) : place t (fun k => c k - d) = place t c :=
  coord_ext fun k => by fin_cases k <;> simp <;> ring

theorem levels_place (t : ℝ) (c : Fin 4 → ℝ) (k : Fin 4) :
    levels (place t c) k = c k - (∑ l, c l) / 4 := by
  fin_cases k <;> simp [levels, Fin.sum_univ_four] <;> ring

theorem norm_place_sq (t : ℝ) (c : Fin 4 → ℝ) :
    ‖place t c‖ ^ 2 = t ^ 2 + 4 * ∑ k, c k ^ 2 - (∑ k, c k) ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  ring

theorem levels_add (z w : Coord 4) : levels (z + w) = levels z + levels w :=
  funext fun k => by fin_cases k <;> simp [levels] <;> ring

theorem levels_smul (r : ℝ) (z : Coord 4) : levels (r • z) = r • levels z :=
  funext fun k => by fin_cases k <;> simp [levels] <;> ring

theorem place_add (t t' : ℝ) (c c' : Fin 4 → ℝ) :
    place (t + t') (c + c') = place t c + place t' c' :=
  placeMap.map_add (t, c) (t', c')

theorem norm_place_comp (ε : ℤˣ) (t : ℝ) (c : Fin 4 → ℝ) (σ : Equiv.Perm (Fin 4)) :
    ‖place (((ε : ℤ) : ℝ) * t) (c ∘ σ)‖ = ‖place t c‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [norm_place_sq, norm_place_sq, ← Equiv.sum_comp σ c, ← Equiv.sum_comp σ fun k => c k ^ 2]
  rcases Int.units_eq_one_or ε with h | h <;> simp [h]

theorem place_levels_comp (ε : ℤˣ) (t : ℝ) (c : Fin 4 → ℝ) (σ : Equiv.Perm (Fin 4)) :
    place (((ε : ℤ) : ℝ) * place t c 0) (levels (place t c) ∘ σ) =
      place (((ε : ℤ) : ℝ) * t) (c ∘ σ) := by
  rw [show levels (place t c) ∘ σ = fun k => (c ∘ σ) k - (∑ l, c l) / 4 from
    funext fun k => levels_place t c (σ k), place_sub_const, place_zero]

/-- A permutation of the levels, with the height kept or reflected. -/
def turn (ε : ℤˣ) (σ : Equiv.Perm (Fin 4)) : Coord 4 ≃ₗᵢ[ℝ] Coord 4 where
  toFun z := place (((ε : ℤ) : ℝ) * z 0) (levels z ∘ σ)
  map_add' z w := by
    rw [levels_add, ← place_add, PiLp.add_apply, mul_add]
    rfl
  map_smul' r z := by
    rw [levels_smul, RingHom.id_apply, ← place_smul, PiLp.smul_apply, smul_eq_mul, mul_left_comm]
    rfl
  invFun z := place (((ε : ℤ) : ℝ) * z 0) (levels z ∘ σ.symm)
  left_inv z := by
    beta_reduce
    rw [place_levels_comp, ← mul_assoc, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self,
      comp_assoc, Equiv.self_comp_symm]
    simp [place_levels]
  right_inv z := by
    beta_reduce
    rw [place_levels_comp, ← mul_assoc, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self,
      comp_assoc, Equiv.symm_comp_self]
    simp [place_levels]
  norm_map' z := by
    conv_rhs => rw [← place_levels z]
    exact norm_place_comp ε _ _ σ

theorem turn_place (ε : ℤˣ) (σ : Equiv.Perm (Fin 4)) (t : ℝ) (c : Fin 4 → ℝ) :
    turn ε σ (place t c) = place (((ε : ℤ) : ℝ) * t) (c ∘ σ) := place_levels_comp ε t c σ

theorem coef_comp (a : Fin 4 → ℝ) (σ : Equiv.Perm (Fin 4)) : coef (a ∘ σ) = coef a ∘ σ := by
  have h (f : Fin 4 → ℝ) (k : Fin 4) :
      ∏ l ∈ univ.erase k, f (σ l) = ∏ l ∈ univ.erase (σ k), f l :=
    prod_equiv σ (fun l => by simp) fun _ _ => rfl
  have h' (f : Fin 4 → ℝ) (k : Fin 4) :
      ∑ l ∈ univ.erase k, f (σ l) = ∑ l ∈ univ.erase (σ k), f l :=
    sum_equiv σ (fun l => by simp) fun _ _ => rfl
  have hl : level (a ∘ σ) = level a ∘ σ := funext fun k => by
    simp only [level, share, comp_apply, h, pairSum_comp]
  have hr : rest (a ∘ σ) = rest a ∘ σ := funext fun k => by
    simp only [rest, comp_apply, Equiv.sum_comp σ a]
  funext k
  simp only [coef, near, hl, hr, comp_apply, Equiv.sum_comp σ a, h' (level a)]

/-- **Symmetries.**  The quotient map carries permutations of the axes with signs to permutations
of the levels. -/
theorem fold_move (s : Fin 4 → ℤˣ) (σ : Equiv.Perm (Fin 4)) (v : Coord 4) :
    fold (move s σ v) = turn (∏ k, s k) σ (fold v) := by
  have h1 : squares (move s σ v) = squares v ∘ σ := funext fun k => by
    rcases Int.units_eq_one_or (s k) with h | h <;> simp [squares, h]
  have h2 : blend (move s σ v) = turn (∏ k, s k) σ (blend v) := by
    rw [blend, blend, turn_place, h1, coef_comp, height, height, h1, pairSum_comp]
    congr 1
    have h3 : ((∏ k, s k : ℤˣ) : ℤ) = ∏ k, (s k : ℤ) := map_prod (Units.coeHom ℤ) s univ
    simp only [move_apply, prod_mul_distrib, Equiv.prod_comp σ fun k => v k, h3, Int.cast_prod]
    ring
  rw [fold, h2, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, fold, map_smul]

end GaugeAnalysis.TetrahedralCone
