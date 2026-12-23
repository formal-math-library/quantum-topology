/-
The isometries of closed paths in a regular gluing.
-/
import Canon.Lemmas.FurtherTheorems.FigureEightComplement.Group
import Canon.Lemmas.FurtherNotions.RegularGluing.Paths

/-!
# The group of a regular gluing

A path of crossings is an isometry of hyperbolic space.  The isometries of the closed paths form a
group that acts freely and properly discontinuously.

## Main definitions

* `FurtherNotions.RegularGluing.group`: the group of the closed paths at a tetrahedron.

## Main results

* `FurtherNotions.RegularGluing.IsPath.exists_isometry`: the isometry of a path.
* `FurtherNotions.RegularGluing.IsRegular.eq_one_of_isometry`: the group acts freely.
* `FurtherNotions.RegularGluing.IsRegular.finite_group`: it acts properly discontinuously.
-/

noncomputable section

open Hyperbolic Hyperbolic.UpperHalfSpace TuraevViro
open FurtherTheorems.FigureEight (form frame coord coord_injective form_coord frame_coord
  pairing_frame sum_coord_pos exists_coord_eq finite_future)
open _root_.UpperHalfSpace (minkowskiPairing)

namespace FurtherNotions.RegularGluing

variable {N : Type*} [TopologicalSpace N] {T : GluedTetrahedra N} {t t' : T.Tet}
  {L : Module.End ℝ (Fin 4 → ℝ)}

theorem form_reorder (π : Equiv.Perm (Fin 4)) (x : Fin 4 → ℝ) : form (reorder π x) = form x := by
  rw [form, form]
  exact congrArg₂ (· ^ 2 - ·) (Equiv.sum_comp π x) (Equiv.sum_comp π fun j => x j ^ 2)

theorem sum_reorder (π : Equiv.Perm (Fin 4)) (x : Fin 4 → ℝ) :
    ∑ j, reorder π x j = ∑ j, x j :=
  Equiv.sum_comp π x

namespace IsPath

/-- Paths keep the quadratic form. -/
theorem form_apply (h : IsPath T t L t') (x : Fin 4 → ℝ) : form (L x) = form x := by
  induction h generalizing x with
  | refl => rfl
  | step _ a ih =>
    rw [Module.End.mul_apply, ih, crossMap, Module.End.mul_apply, form_chamberMap, form_reorder]

/-- Paths keep the future. -/
theorem sum_apply_pos (h : IsPath T t L t') {x : Fin 4 → ℝ} (hs : 0 < ∑ j, x j)
    (hf : 0 < form x) : 0 < ∑ j, L x j := by
  induction h generalizing x with
  | refl => exact hs
  | @step L t' _ a ih =>
    show 0 < ∑ j, L (crossMap t' a x) j
    have h1 : crossMap t' a x = chamberMap (bonds.simple a) (reorder (T.gluingPerm t' a) x) := rfl
    rw [h1]
    refine ih (sum_chamberMap_pos _ ?_ ?_) ?_
    · rwa [sum_reorder]
    · rwa [form_reorder]
    · rwa [form_chamberMap, form_reorder]

/-- Paths are integral. -/
theorem exists_int (h : IsPath T t L t') (v : Fin 4 → ℤ) :
    ∃ v' : Fin 4 → ℤ, L (fun j => (v j : ℝ)) = fun j => (v' j : ℝ) := by
  induction h generalizing v with
  | refl => exact ⟨v, rfl⟩
  | @step L t' _ a ih =>
    obtain ⟨v', hv'⟩ := ih fun j => if j = a then -v (T.gluingPerm t' a a) else
      v (T.gluingPerm t' a j) + v (T.gluingPerm t' a a)
    refine ⟨v', hv' ▸ congrArg L (funext fun j => ?_)⟩
    rw [crossMap, Module.End.mul_apply, chamberMap_simple, reorder_apply]
    split_ifs <;> simp

/-- **The isometry of a path.** -/
theorem exists_isometry (h : IsPath T t L t') :
    ∃ g : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace,
      ∀ p, coord (g p) = L (coord p) := by
  have hp : ∀ x y : Fin 4 → ℝ, minkowskiPairing (frame x) (frame y) =
      3 / 4 * (form (x + y) - form x - form y) := fun x y => by
    rw [pairing_frame]
    simp only [form, Fin.sum_univ_four, Pi.add_apply]
    ring
  obtain ⟨q, hq⟩ := exists_coord_eq
    (h.sum_apply_pos (sum_coord_pos (Hyperbolic.UpperHalfSpace.mk 0 1 one_pos))
      (by rw [form_coord]; norm_num)) (by rw [h.form_apply, form_coord])
  obtain ⟨g, hg⟩ := exists_isometryEquiv_linearOf_eq
    (L := frame.toLinearMap ∘ₗ L ∘ₗ frame.symm.toLinearMap)
    (fun X Y => by
      show minkowskiPairing (frame (L (frame.symm X))) (frame (L (frame.symm Y))) = _
      rw [hp, ← map_add, h.form_apply, h.form_apply, h.form_apply, ← hp,
        LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply])
    (X₀ := Hyperbolic.UpperHalfSpace.mk 0 1 one_pos) (by
      show 0 < frame (L (coord _)) 0
      rw [← hq, frame_coord]
      exact sheetVector_zero_pos q)
  refine ⟨g, fun p => ?_⟩
  rw [coord, ← linearOf_sheetVector, hg]
  exact frame.symm_apply_apply _

end IsPath

/-- **The group of the closed paths** at a tetrahedron. -/
def group (t₀ : T.Tet) : Subgroup (Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) where
  carrier := {g | ∃ L, IsPath T t₀ L t₀ ∧ ∀ p, coord (g p) = L (coord p)}
  mul_mem' := by
    rintro g h ⟨L, hL, hg⟩ ⟨L', hL', hh⟩
    exact ⟨L * L', hL.trans hL', fun p => by
      rw [IsometryEquiv.mul_apply, hg, hh, Module.End.mul_apply]⟩
  one_mem' := ⟨1, .refl, fun p => rfl⟩
  inv_mem' := by
    rintro g ⟨L, hL, hg⟩
    obtain ⟨L', -, h, hL'⟩ := hL.symm
    refine ⟨L', hL', fun p => ?_⟩
    have h1 := congrArg L' (hg (g⁻¹ p))
    rwa [IsometryEquiv.apply_inv_self, ← Module.End.mul_apply, h, Module.End.one_apply,
      eq_comm] at h1

namespace IsRegular

variable (h : IsRegular T) {t₀ : T.Tet}
  {g : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace}
include h

/-- **The action is free.** -/
theorem eq_one_of_isometry (hg : g ∈ group t₀) {p : Hyperbolic.UpperHalfSpace} (hp : g p = p) :
    g = 1 := by
  obtain ⟨L, hL, hg⟩ := hg
  have hf : 0 < form (coord p) := by rw [form_coord]; norm_num
  obtain ⟨t, L', y, hL', hy, hyp⟩ := h.exists_path t₀ (sum_coord_pos p) hf
  obtain ⟨L'', h1, h2, hL''⟩ := hL'.symm
  have h3 : L'' * (L * L') = 1 := h.eq_one_of_apply_eq (hL''.trans (hL.trans hL')) hy
    (by rwa [← hL'.form_apply, hyp]) (by
      rw [Module.End.mul_apply, Module.End.mul_apply, hyp, ← hg, hp, ← hyp, ← Module.End.mul_apply,
        h2, Module.End.one_apply])
  have h4 : L = 1 := by
    have := congrArg (L' * · * L'') h3
    simpa only [← mul_assoc, h1, one_mul, mul_one, mul_assoc L L' L''] using this
  exact IsometryEquiv.ext fun q => coord_injective (by rw [hg, h4]; rfl)

/-- **The action is properly discontinuous.** -/
theorem finite_group (c : Hyperbolic.UpperHalfSpace) (r : ℝ) :
    {g : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace |
      g ∈ group t₀ ∧ (g '' Metric.closedBall c r ∩ Metric.closedBall c r).Nonempty}.Finite := by
  set κ : ℝ := √(1 / 18) with hκ
  have hκ0 : 0 < κ := Real.sqrt_pos.2 (by norm_num)
  have hκ2 : κ * κ = 1 / 18 := Real.mul_self_sqrt (by norm_num)
  obtain ⟨o, ho⟩ := exists_coord_eq (x := κ • 1)
    (by simp; positivity)
    (by simp only [form, Fin.sum_univ_four, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
        linear_combination 12 * hκ2)
  set R := 2 * (dist c o + r) with hR
  refine Set.Finite.of_finite_image (f := fun g => coord (g o))
    (((finite_future (4 * Real.cosh R)).image fun v => κ • fun j => (v j : ℝ)).subset ?_) ?_
  · rintro _ ⟨g, ⟨⟨L, hL, hg⟩, q, ⟨q', hq', rfl⟩, hq⟩, rfl⟩
    obtain ⟨v, hv⟩ := hL.exists_int fun _ => 1
    have h1 : coord (g o) = κ • fun j => (v j : ℝ) := by
      rw [hg, ho, map_smul, ← hv]
      exact congrArg (κ • L ·) (funext fun j => by simp)
    have hs := sum_coord_pos (g o)
    have hf := form_coord (g o)
    simp only [h1, form, Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul] at hs hf
    have hs' : (0 : ℝ) < (∑ j, v j : ℤ) := by
      refine pos_of_mul_pos_right (a := κ) ?_ hκ0.le
      rw [Fin.sum_univ_four]
      push_cast
      linarith
    have hf' : ((form v : ℤ) : ℝ) = 12 := by
      simp only [form, Fin.sum_univ_four]
      push_cast
      linear_combination 18 * hf - 18 * ((v 0 + v 1 + v 2 + v 3 : ℝ) ^ 2 -
        (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2)) * hκ2
    have hf' : form v = 12 := by exact_mod_cast hf'
    refine ⟨v, ⟨by exact_mod_cast hs', by rw [hf']; norm_num, ?_⟩, h1.symm⟩
    have h2 : dist (g o) o ≤ R := by
      have h3 := dist_triangle (g o) (g q') c
      have h4 := dist_triangle (g o) c o
      have h5 := dist_triangle o c q'
      rw [g.isometry.dist_eq] at h3
      rw [dist_comm o c, dist_comm c q'] at h5
      have := Metric.mem_closedBall.1 hq'
      have := Metric.mem_closedBall.1 hq
      linarith
    have h3 : Real.cosh (dist (g o) o) = (∑ j, v j : ℤ) / 4 := by
      rw [cosh_dist_eq_pairing, ← frame_coord, ← frame_coord, pairing_frame, h1, ho]
      simp only [Fin.sum_univ_four, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
      push_cast
      linear_combination (9 / 2) * (v 0 + v 1 + v 2 + v 3 : ℝ) * hκ2
    have h4 : Real.cosh (dist (g o) o) ≤ Real.cosh R := by
      rw [Real.cosh_le_cosh, abs_of_nonneg dist_nonneg]
      exact h2.trans (le_abs_self _)
    linarith
  · rintro g ⟨hg, -⟩ k ⟨hk, -⟩ heq
    have h1 := coord_injective heq
    have h2 : (k⁻¹ * g) o = o := by
      rw [IsometryEquiv.mul_apply, h1, IsometryEquiv.inv_apply_self]
    exact (inv_mul_eq_one.1
      (h.eq_one_of_isometry ((group t₀).mul_mem ((group t₀).inv_mem hk) hg) h2)).symm

end IsRegular

end FurtherNotions.RegularGluing

end
