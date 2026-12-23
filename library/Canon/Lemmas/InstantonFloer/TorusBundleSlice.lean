/-
The flat `SO(3)`-bundle over the flat three-torus with holonomy the Klein four-group has no
section over a coordinate two-torus.
-/
import Canon.Lemmas.InstantonFloer.KleinSection
import Canon.Lemmas.InstantonFloer.TorusBundleTriv

/-!
# The flat `SO(3)`-bundle over the flat three-torus has no section over a coordinate two-torus

* `InstantonFloer.TorusBundle.slicePoint`: the point of the flat three-torus with the coordinates
  `x`, `y`, `0` modulo one; these points make up the two-torus `{q | q 2 = 0}`.
* `InstantonFloer.TorusBundle.connectedSpace_slice`: the two-torus `{q | q 2 = 0}` of the flat
  three-torus is connected.
* `InstantonFloer.TorusBundle.not_exists_section_slice`: the projection of the total space has no
  continuous section over this two-torus.
-/

open MulOpposite
open Manifold (FlatTorus)

noncomputable section

namespace InstantonFloer.TorusBundle

/-- The point of the flat three-torus with the coordinates `x`, `y`, `0` modulo one. -/
def slicePoint (x y : ℝ) : FlatTorus 3 :=
  fun i => (![(x : AddCircle (1 : ℝ)), (y : AddCircle (1 : ℝ)), 0] : Fin 3 → AddCircle (1 : ℝ)) i

/-- The first coordinate of `slicePoint x y` is the class of `x`. -/
theorem slicePoint_apply_zero (x y : ℝ) : slicePoint x y 0 = (x : AddCircle (1 : ℝ)) :=
  rfl

/-- The second coordinate of `slicePoint x y` is the class of `y`. -/
theorem slicePoint_apply_one (x y : ℝ) : slicePoint x y 1 = (y : AddCircle (1 : ℝ)) :=
  rfl

/-- The third coordinate of `slicePoint x y` vanishes. -/
theorem slicePoint_apply_two (x y : ℝ) : slicePoint x y 2 = 0 :=
  rfl

/-- The point `slicePoint x y` depends continuously on `x` and `y`. -/
theorem continuous_slicePoint : Continuous fun z : ℝ × ℝ => slicePoint z.1 z.2 := by
  refine continuous_pi (A := fun _ : Fin 3 => AddCircle (1 : ℝ)) fun i => ?_
  fin_cases i
  · exact (AddCircle.continuous_mk' (1 : ℝ)).comp continuous_fst
  · exact (AddCircle.continuous_mk' (1 : ℝ)).comp continuous_snd
  · exact continuous_const

/-- Raising `x` by one does not change `slicePoint x y`. -/
theorem slicePoint_add_one_left (x y : ℝ) : slicePoint (x + 1) y = slicePoint x y := by
  funext i
  fin_cases i
  · exact AddCircle.coe_add_period (1 : ℝ) x
  · rfl
  · rfl

/-- Raising `y` by one does not change `slicePoint x y`. -/
theorem slicePoint_add_one_right (x y : ℝ) : slicePoint x (y + 1) = slicePoint x y := by
  funext i
  fin_cases i
  · rfl
  · exact AddCircle.coe_add_period (1 : ℝ) y
  · rfl

/-- The points `slicePoint x y` are the points of the two-torus `{q | q 2 = 0}`. -/
theorem range_slicePoint :
    Set.range (fun z : ℝ × ℝ => slicePoint z.1 z.2) = {q : FlatTorus 3 | q 2 = 0} := by
  ext q
  constructor
  · rintro ⟨z, rfl⟩
    exact slicePoint_apply_two z.1 z.2
  · intro hq
    obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective (q 0)
    obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (q 1)
    refine ⟨(x, y), funext fun i => ?_⟩
    fin_cases i
    · exact hx
    · exact hy
    · exact (show q 2 = 0 from hq).symm

/-- The coordinate two-torus `{q | q 2 = 0}` of the flat three-torus is connected. -/
theorem connectedSpace_slice : ConnectedSpace {q : FlatTorus 3 | q 2 = 0} := by
  rw [← isConnected_iff_connectedSpace, ← range_slicePoint]
  exact isConnected_range continuous_slicePoint

/-- The half-turn about the first axis is an involution. -/
theorem rotationPi_mul_rotationPi : rotationPi * rotationPi = 1 := by
  refine Subtype.ext ?_
  change (Matrix.diagonal ![1, -1, -1] : Matrix (Fin 3) (Fin 3) ℝ) *
    Matrix.diagonal ![1, -1, -1] = 1
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  fin_cases i <;> simp

/-- The half-turn about the second axis is an involution. -/
theorem halfTurn_mul_halfTurn : halfTurn * halfTurn = 1 := by
  refine Subtype.ext ?_
  change (Matrix.diagonal ![-1, 1, -1] : Matrix (Fin 3) (Fin 3) ℝ) *
    Matrix.diagonal ![-1, 1, -1] = 1
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  fin_cases i <;> simp

/-- A rotation is determined by its product with `Θ(x, y)`. -/
theorem eq_of_phase_mul_complexify_eq {x y : ℝ} {g h : SO3}
    (e : phase x y * complexify g = phase x y * complexify h) : g = h := by
  have key : ∀ k : SO3, complexify k = phase (-x) (-y) * (phase x y * complexify k) := fun k => by
    rw [← Matrix.mul_assoc, phase_neg_mul_phase, Matrix.one_mul]
  exact complexify_injective (by rw [key g, key h, e])

/-- The real matrix of a rotation `g` consists of the real parts of the entries of
`Θ(-x, -y) M` when `M = Θ(x, y) g`. -/
theorem coe_eq_map_re_of_eq_phase_mul {x y : ℝ} {g : SO3} {M : Matrix (Fin 3) (Fin 3) ℂ}
    (e : M = phase x y * complexify g) :
    (g : Matrix (Fin 3) (Fin 3) ℝ) = (phase (-x) (-y) * M).map Complex.re := by
  rw [e, ← Matrix.mul_assoc, phase_neg_mul_phase, Matrix.one_mul]
  ext i j
  simp [complexify]

/-- **No section over the two-torus.**  The projection of the total space of the flat
`SO(3)`-bundle has no continuous section over the coordinate two-torus `{q | q 2 = 0}`: the
frames of a section over the points `(x, y, 0)`, with respect to `Θ(x, y)`, would be a continuous
map of the plane into the rotation group that the two unit translations multiply by the two
half-turns (`InstantonFloer.not_exists_continuous_klein_equivariant`). -/
theorem not_exists_section_slice :
    ¬ ∃ σ : {q : FlatTorus 3 | q 2 = 0} → Total,
      Continuous σ ∧ ∀ x, proj (σ x) = (x : FlatTorus 3) := by
  rintro ⟨σ, hσ, hproj⟩
  -- the pair of the section over the point `(x, y, 0)`
  set P : ℝ × ℝ → Total := fun z => σ ⟨slicePoint z.1 z.2, slicePoint_apply_two z.1 z.2⟩ with hP
  have hPproj : ∀ z : ℝ × ℝ, proj (P z) = slicePoint z.1 z.2 := fun z => hproj _
  have hx : ∀ z : ℝ × ℝ, (z.1 : AddCircle (1 : ℝ)) = proj (P z) 0 := fun z => by
    rw [hPproj]; rfl
  have hy : ∀ z : ℝ × ℝ, (z.2 : AddCircle (1 : ℝ)) = proj (P z) 1 := fun z => by
    rw [hPproj]; rfl
  -- its frame with respect to `Θ(x, y)`
  choose s hs using fun z : ℝ × ℝ => (existsUnique_eq_phase_mul (P z) (hx z) (hy z)).exists
  have hcont : Continuous s := by
    refine Topology.IsInducing.subtypeVal.continuous_iff.2 ?_
    have hM : Continuous fun z : ℝ × ℝ => (P z : FlatTorus 3 × Matrix (Fin 3) (Fin 3) ℂ).2 :=
      continuous_snd.comp (continuous_subtype_val.comp
        (hσ.comp (continuous_slicePoint.subtype_mk fun z => slicePoint_apply_two z.1 z.2)))
    have hΘ : Continuous fun z : ℝ × ℝ => phase (-z.1) (-z.2) :=
      continuous_phase.comp ((continuous_fst.neg).prodMk (continuous_snd.neg))
    have key : (Subtype.val ∘ s : ℝ × ℝ → Matrix (Fin 3) (Fin 3) ℝ) = fun z =>
        (phase (-z.1) (-z.2) * (P z : FlatTorus 3 × Matrix (Fin 3) (Fin 3) ℂ).2).map Complex.re :=
      funext fun z => coe_eq_map_re_of_eq_phase_mul (hs z)
    exact (congrArg Continuous key).mpr ((hΘ.matrix_mul hM).matrix_map Complex.continuous_re)
  have hleft : ∀ x y, s (x + 1, y) = rotationPi * s (x, y) := by
    intro x y
    have e : P (x + 1, y) = P (x, y) :=
      congrArg σ (Subtype.ext (slicePoint_add_one_left x y))
    have h1 := hs (x + 1, y)
    rw [e, hs (x, y)] at h1
    change phase x y * complexify (s (x, y)) = phase (x + 1) y * complexify (s (x + 1, y)) at h1
    rw [phase_add_one_left, Matrix.mul_assoc, ← complexify_mul] at h1
    rw [eq_of_phase_mul_complexify_eq h1, ← mul_assoc, rotationPi_mul_rotationPi, one_mul]
  have hright : ∀ x y, s (x, y + 1) = halfTurn * s (x, y) := by
    intro x y
    have e : P (x, y + 1) = P (x, y) :=
      congrArg σ (Subtype.ext (slicePoint_add_one_right x y))
    have h1 := hs (x, y + 1)
    rw [e, hs (x, y)] at h1
    change phase x y * complexify (s (x, y)) = phase x (y + 1) * complexify (s (x, y + 1)) at h1
    rw [phase_add_one_right, Matrix.mul_assoc, ← complexify_mul] at h1
    rw [eq_of_phase_mul_complexify_eq h1, ← mul_assoc, halfTurn_mul_halfTurn, one_mul]
  exact not_exists_continuous_klein_equivariant rotationPi halfTurn coe_rotationPi coe_halfTurn
    ⟨s, hcont, hleft, hright⟩

end InstantonFloer.TorusBundle
