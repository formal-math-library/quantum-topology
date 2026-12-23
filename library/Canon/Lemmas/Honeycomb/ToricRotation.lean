import Canon.Honeycomb.EffectiveModel
import Canon.Honeycomb.LinkEquiv
import Canon.Honeycomb.LinkRotation
import Canon.Lemmas.Quantum.Relabel
import Canon.ToricCode
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# From the hexagons of the honeycomb model to the toric code

Three steps carry the hexagon operators `σʸ σʸ σᶻ σᶻ` of the effective spin model of the honeycomb
model, and their sum, to the operators of the toric code and its Hamiltonian.

* Geometry: under `Honeycomb.linkEquiv` the four effective spins of a hexagon in an even row are the
  four links at a vertex of the square lattice `Λ′`, and those of a hexagon in an odd row are the
  four links bounding a face.
* Rotation: conjugation by the product `Honeycomb.linkRotation` of a rotation on every horizontal
  link and a rotation on every vertical link, such as the quarter turn about the `z` axis and the
  third of a turn about the diagonal axis, carries the star of `σʸ σʸ σᶻ σᶻ` at a vertex to the
  vertex operator of the toric code, and the one around a face to the face operator.
* Hamiltonian: summing over the hexagons, the effective Hamiltonian of the honeycomb model, carried
  to the links of `Λ′`, is conjugated into the toric code Hamiltonian with both couplings equal.
-/

/-!
## The effective spins around a hexagon, in terms of the links of the square lattice

Under `Honeycomb.linkEquiv` the four effective spins of a hexagon in an even row are the four links
at a vertex of the square lattice `Λ′`, and the four effective spins of a hexagon in an odd row are
the four links bounding a face of `Λ′`.
-/

namespace Honeycomb

variable (L : ℕ) [NeZero L]

omit [NeZero L] in
/-- Doubling is well defined from the integers modulo `L` to the integers modulo `2 L`. -/
theorem natCast_two_mul_mod (k : ℕ) :
    ((2 * (k % L) : ℕ) : ZMod (2 * L)) = ((2 * k : ℕ) : ZMod (2 * L)) := by
  rw [ZMod.natCast_eq_natCast_iff]
  exact Nat.ModEq.mul_left' 2 (Nat.mod_modEq k L)

/-- The double of `y + 1` is the double of `y` plus `2`. -/
theorem natCast_two_mul_val_add_one (y : ZMod L) :
    ((2 * (y + 1).val : ℕ) : ZMod (2 * L)) = ((2 * y.val : ℕ) : ZMod (2 * L)) + 2 := by
  rw [ZMod.val_add, natCast_two_mul_mod, Nat.mul_add, Nat.cast_add, ZMod.val_one_eq_one_mod,
    natCast_two_mul_mod]
  norm_num

/-- The double of `y - 1` is the double of `y` minus `2`. -/
theorem natCast_two_mul_val_sub_one (y : ZMod L) :
    ((2 * (y - 1).val : ℕ) : ZMod (2 * L)) = ((2 * y.val : ℕ) : ZMod (2 * L)) - 2 := by
  have h := natCast_two_mul_val_add_one L (y - 1)
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

/-- The effective spin on the horizontal link `(x, y, 0)`. -/
theorem linkEquiv_symm_horizontal (x y : ZMod L) :
    (linkEquiv L).symm (x, y, 0) = (x + y, ((2 * y.val : ℕ) : ZMod (2 * L))) := by
  change (x + y, ((2 * (y.cast : ℤ) + ((0 : Fin 2).val : ℤ) : ℤ) : ZMod (2 * L))) = _
  rw [ZMod.cast_eq_val]
  ext <;> simp

/-- The effective spin on the vertical link `(x, y, 1)`. -/
theorem linkEquiv_symm_vertical (x y : ZMod L) :
    (linkEquiv L).symm (x, y, 1) = (x + y, ((2 * y.val : ℕ) : ZMod (2 * L)) + 1) := by
  change (x + y, ((2 * (y.cast : ℤ) + ((1 : Fin 2).val : ℤ) : ℤ) : ZMod (2 * L))) = _
  rw [ZMod.cast_eq_val]
  ext <;> simp

/-- The right `z`-link of the hexagon whose left `z`-link sits on the horizontal link `(x, y, 0)`
sits on the horizontal link `(x + 1, y, 0)`. -/
theorem linkEquiv_right_of_horizontal (x y : ZMod L) :
    linkEquiv L ((linkEquiv L).symm (x, y, 0) + (1, 0)) = (x + 1, y, 0) := by
  rw [← Equiv.eq_symm_apply, linkEquiv_symm_horizontal, linkEquiv_symm_horizontal]
  ext <;> simp [add_right_comm]

/-- The upper `z`-link of the hexagon whose left `z`-link sits on the horizontal link `(x, y, 0)`
sits on the vertical link `(x + 1, y, 1)`. -/
theorem linkEquiv_up_of_horizontal (x y : ZMod L) :
    linkEquiv L ((linkEquiv L).symm (x, y, 0) + (1, 1)) = (x + 1, y, 1) := by
  rw [← Equiv.eq_symm_apply, linkEquiv_symm_horizontal, linkEquiv_symm_vertical]
  ext <;> simp [add_right_comm]

/-- The lower `z`-link of the hexagon whose left `z`-link sits on the horizontal link `(x, y, 0)`
sits on the vertical link `(x + 1, y - 1, 1)`. -/
theorem linkEquiv_down_of_horizontal (x y : ZMod L) :
    linkEquiv L ((linkEquiv L).symm (x, y, 0) - (0, 1)) = (x + 1, y - 1, 1) := by
  rw [← Equiv.eq_symm_apply, linkEquiv_symm_horizontal, linkEquiv_symm_vertical,
    natCast_two_mul_val_sub_one]
  ext
  · simp
  · simp only [Prod.snd_sub]
    ring

/-- The right `z`-link of the hexagon whose left `z`-link sits on the vertical link `(x, y, 1)`
sits on the vertical link `(x + 1, y, 1)`. -/
theorem linkEquiv_right_of_vertical (x y : ZMod L) :
    linkEquiv L ((linkEquiv L).symm (x, y, 1) + (1, 0)) = (x + 1, y, 1) := by
  rw [← Equiv.eq_symm_apply, linkEquiv_symm_vertical, linkEquiv_symm_vertical]
  ext <;> simp [add_right_comm]

/-- The upper `z`-link of the hexagon whose left `z`-link sits on the vertical link `(x, y, 1)`
sits on the horizontal link `(x, y + 1, 0)`. -/
theorem linkEquiv_up_of_vertical (x y : ZMod L) :
    linkEquiv L ((linkEquiv L).symm (x, y, 1) + (1, 1)) = (x, y + 1, 0) := by
  rw [← Equiv.eq_symm_apply, linkEquiv_symm_vertical, linkEquiv_symm_horizontal,
    natCast_two_mul_val_add_one]
  ext
  · simp only [Prod.fst_add]
    ring
  · simp only [Prod.snd_add]
    ring

/-- The lower `z`-link of the hexagon whose left `z`-link sits on the vertical link `(x, y, 1)`
sits on the horizontal link `(x, y, 0)`. -/
theorem linkEquiv_down_of_vertical (x y : ZMod L) :
    linkEquiv L ((linkEquiv L).symm (x, y, 1) - (0, 1)) = (x, y, 0) := by
  rw [← Equiv.eq_symm_apply, linkEquiv_symm_vertical, linkEquiv_symm_horizontal]
  ext <;> simp

end Honeycomb

/-!
## Products of spin rotations that turn stars of `σʸ σʸ σᶻ σᶻ` into the toric code

Let `U = Honeycomb.linkRotation L X Y` be the product of the rotation `X` on every horizontal link
and the rotation `Y` on every vertical link of the `L × L` square lattice on the torus. Conjugation
by `U` conjugates a one-spin operator on a horizontal link by `X` and one on a vertical link by
`Y`. If `X` carries `σʸ` to `σˣ` and `Y` carries `σᶻ` to `σˣ`, then `U` carries the product of
`σʸ` on the two horizontal links and `σᶻ` on the two vertical links at a vertex to the vertex
operator of the toric code; if `X` fixes `σᶻ` and `Y` carries `σʸ` to `σᶻ`, then `U` carries the
product of `σʸ` on the two vertical links and `σᶻ` on the two horizontal links around a face to the
face operator. The quarter turn about the `z` axis and the third of a turn about the diagonal axis
are such rotations.
-/

namespace Honeycomb

open Quantum

variable (L : ℕ) [NeZero L] (X Y : Matrix.specialUnitaryGroup (ZMod 2) ℂ)

omit [NeZero L] in
/-- The rotation of each link is a unitary matrix. -/
private theorem ite_mul_star (e : ZMod L × ZMod L × Fin 2) :
    (if e.2.2 = 0 then (X : Matrix (ZMod 2) (ZMod 2) ℂ) else Y) *
      star (if e.2.2 = 0 then (X : Matrix (ZMod 2) (ZMod 2) ℂ) else Y) = 1 := by
  split_ifs
  · exact Unitary.mul_star_self_of_mem (Matrix.mem_specialUnitaryGroup_iff.mp X.2).1
  · exact Unitary.mul_star_self_of_mem (Matrix.mem_specialUnitaryGroup_iff.mp Y.2).1

/-- A product of one-spin rotations is a unitary operator. -/
theorem linkRotation_mem_unitary :
    linkRotation L X Y ∈ unitary (EuclideanSpace ℂ (ZMod L × ZMod L × Fin 2 → ZMod 2) →L[ℂ]
      EuclideanSpace ℂ (ZMod L × ZMod L × Fin 2 → ZMod 2)) := by
  refine tensorOp_mem_unitary fun e => ?_
  split_ifs
  · exact (Matrix.mem_specialUnitaryGroup_iff.mp X.2).1
  · exact (Matrix.mem_specialUnitaryGroup_iff.mp Y.2).1

/-- Conjugation by a product of one-spin rotations is multiplicative. -/
theorem conj_linkRotation_mul (A B : EuclideanSpace ℂ (ZMod L × ZMod L × Fin 2 → ZMod 2) →L[ℂ]
    EuclideanSpace ℂ (ZMod L × ZMod L × Fin 2 → ZMod 2)) :
    linkRotation L X Y * (A * B) * star (linkRotation L X Y) =
      (linkRotation L X Y * A * star (linkRotation L X Y)) *
        (linkRotation L X Y * B * star (linkRotation L X Y)) := by
  have h := Unitary.star_mul_self_of_mem (linkRotation_mem_unitary L X Y)
  calc linkRotation L X Y * (A * B) * star (linkRotation L X Y)
      = linkRotation L X Y * A * 1 * B * star (linkRotation L X Y) := by
        simp [mul_assoc]
    _ = _ := by rw [← h]; simp only [mul_assoc]

/-- Conjugation by the product of rotations conjugates an operator on a horizontal link by the
rotation `X`. -/
theorem conj_linkRotation_siteOp_horizontal (x y : ZMod L) (m : Matrix (ZMod 2) (ZMod 2) ℂ) :
    linkRotation L X Y * siteOp (x, y, 0) m * star (linkRotation L X Y) =
      siteOp (x, y, 0)
        ((X : Matrix (ZMod 2) (ZMod 2) ℂ) * m * star (X : Matrix (ZMod 2) (ZMod 2) ℂ)) := by
  unfold linkRotation
  rw [tensorOp_mul_siteOp_mul_star (ite_mul_star L X Y)]
  simp

/-- Conjugation by the product of rotations conjugates an operator on a vertical link by the
rotation `Y`. -/
theorem conj_linkRotation_siteOp_vertical (x y : ZMod L) (m : Matrix (ZMod 2) (ZMod 2) ℂ) :
    linkRotation L X Y * siteOp (x, y, 1) m * star (linkRotation L X Y) =
      siteOp (x, y, 1)
        ((Y : Matrix (ZMod 2) (ZMod 2) ℂ) * m * star (Y : Matrix (ZMod 2) (ZMod 2) ℂ)) := by
  unfold linkRotation
  rw [tensorOp_mul_siteOp_mul_star (ite_mul_star L X Y)]
  simp

omit [NeZero L] in
/-- Four pairwise commuting elements of a monoid can be multiplied in another order. -/
private theorem four_comm {M : Type*} [Monoid M] {a b c d : M} (hac : a * c = c * a)
    (had : a * d = d * a) (hbc : b * c = c * b) (hbd : b * d = d * b) (hcd : c * d = d * c) :
    a * b * c * d = d * c * a * b := by
  have h : Commute (a * b) (d * c) :=
    Commute.mul_right (Commute.mul_left had hbd) (Commute.mul_left hac hbc)
  calc a * b * c * d = a * b * (d * c) := by rw [mul_assoc, hcd]
    _ = d * c * (a * b) := h.eq
    _ = d * c * a * b := by rw [mul_assoc (d * c)]

/-- If `X` carries `σʸ` to `σˣ` and `Y` carries `σᶻ` to `σˣ`, the product of rotations carries the
product of `σʸ` on the two horizontal links and `σᶻ` on the two vertical links at the vertex
`(x + 1, y)` to the vertex operator of the toric code. -/
theorem conj_linkRotation_star
    (hXy : (X : Matrix (ZMod 2) (ZMod 2) ℂ) * sigmaY * star (X : Matrix (ZMod 2) (ZMod 2) ℂ) =
      sigmaX)
    (hYz : (Y : Matrix (ZMod 2) (ZMod 2) ℂ) * sigmaZ * star (Y : Matrix (ZMod 2) (ZMod 2) ℂ) =
      sigmaX) (x y : ZMod L) :
    linkRotation L X Y *
        (pauliY (x, y, 0) * pauliY (x + 1, y, 0) * pauliZ (x + 1, y, 1) *
          pauliZ (x + 1, y - 1, 1)) * star (linkRotation L X Y) =
      ToricCode.vertexOp L (x + 1, y) := by
  unfold ToricCode.vertexOp
  simp only [conj_linkRotation_mul, pauliY_eq_siteOp, pauliZ_eq_siteOp,
    conj_linkRotation_siteOp_horizontal, conj_linkRotation_siteOp_vertical, hXy, hYz,
    add_sub_cancel_right]
  rw [pauliX_eq_siteOp, pauliX_eq_siteOp, pauliX_eq_siteOp, pauliX_eq_siteOp,
    siteOp_comm_of_commute (x, y, (0 : Fin 2)) (x + 1, y, (0 : Fin 2)) rfl]

/-- If `X` fixes `σᶻ` and `Y` carries `σʸ` to `σᶻ`, the product of rotations carries the product
of `σʸ` on the two vertical links and `σᶻ` on the two horizontal links around the face `(x, y)` to
the face operator of the toric code. -/
theorem conj_linkRotation_boundary
    (hXz : (X : Matrix (ZMod 2) (ZMod 2) ℂ) * sigmaZ * star (X : Matrix (ZMod 2) (ZMod 2) ℂ) =
      sigmaZ)
    (hYy : (Y : Matrix (ZMod 2) (ZMod 2) ℂ) * sigmaY * star (Y : Matrix (ZMod 2) (ZMod 2) ℂ) =
      sigmaZ) (x y : ZMod L) :
    linkRotation L X Y *
        (pauliY (x, y, 1) * pauliY (x + 1, y, 1) * pauliZ (x, y + 1, 0) * pauliZ (x, y, 0)) *
          star (linkRotation L X Y) =
      ToricCode.plaquetteOp L (x, y) := by
  unfold ToricCode.plaquetteOp
  simp only [conj_linkRotation_mul, pauliY_eq_siteOp, pauliZ_eq_siteOp,
    conj_linkRotation_siteOp_horizontal, conj_linkRotation_siteOp_vertical, hXz, hYy]
  have hz : ∀ e f : ZMod L × ZMod L × Fin 2,
      siteOp e sigmaZ * siteOp f sigmaZ = siteOp f sigmaZ * siteOp e sigmaZ :=
    fun e f => siteOp_comm_of_commute e f rfl
  exact four_comm (hz _ _) (hz _ _) (hz _ _) (hz _ _) (hz _ _)

/-! ## The effective Hamiltonian becomes the toric code Hamiltonian -/

/-- If `X` carries `σʸ` to `σˣ` and `Y` carries `σᶻ` to `σˣ`, a hexagon whose left `z`-link sits
on a horizontal link is carried to a vertex operator. -/
private theorem conj_relabel_hexagonOp_horizontal (X Y : Matrix.specialUnitaryGroup (ZMod 2) ℂ)
    (hXy : (X : Matrix (ZMod 2) (ZMod 2) ℂ) * sigmaY * star (X : Matrix (ZMod 2) (ZMod 2) ℂ) =
      sigmaX)
    (hYz : (Y : Matrix (ZMod 2) (ZMod 2) ℂ) * sigmaZ * star (Y : Matrix (ZMod 2) (ZMod 2) ℂ) =
      sigmaX) (x y : ZMod L) :
    linkRotation L X Y * relabel (linkEquiv L) (hexagonOp L ((linkEquiv L).symm (x, y, 0))) *
        star (linkRotation L X Y) = ToricCode.vertexOp L (x + 1, y) := by
  unfold hexagonOp
  simp only [relabel_mul, relabel_pauliY, relabel_pauliZ, Equiv.apply_symm_apply,
    linkEquiv_right_of_horizontal, linkEquiv_up_of_horizontal, linkEquiv_down_of_horizontal]
  exact conj_linkRotation_star L X Y hXy hYz x y

/-- If `X` fixes `σᶻ` and `Y` carries `σʸ` to `σᶻ`, a hexagon whose left `z`-link sits on a
vertical link is carried to a face operator. -/
private theorem conj_relabel_hexagonOp_vertical (X Y : Matrix.specialUnitaryGroup (ZMod 2) ℂ)
    (hXz : (X : Matrix (ZMod 2) (ZMod 2) ℂ) * sigmaZ * star (X : Matrix (ZMod 2) (ZMod 2) ℂ) =
      sigmaZ)
    (hYy : (Y : Matrix (ZMod 2) (ZMod 2) ℂ) * sigmaY * star (Y : Matrix (ZMod 2) (ZMod 2) ℂ) =
      sigmaZ) (x y : ZMod L) :
    linkRotation L X Y * relabel (linkEquiv L) (hexagonOp L ((linkEquiv L).symm (x, y, 1))) *
        star (linkRotation L X Y) = ToricCode.plaquetteOp L (x, y) := by
  unfold hexagonOp
  simp only [relabel_mul, relabel_pauliY, relabel_pauliZ, Equiv.apply_symm_apply,
    linkEquiv_right_of_vertical, linkEquiv_up_of_vertical, linkEquiv_down_of_vertical]
  exact conj_linkRotation_boundary L X Y hXz hYy x y

/-- The effective Hamiltonian of the honeycomb model, carried to the links of the square lattice
`Λ′`, is conjugated into the toric code Hamiltonian by the product of a rotation `X` on the
horizontal links and a rotation `Y` on the vertical links, whenever `X` carries `σʸ` to `σˣ` and
fixes `σᶻ`, and `Y` carries `σᶻ` to `σˣ` and `σʸ` to `σᶻ`. -/
theorem conj_linkRotation_relabel_effectiveHamiltonian
    (X Y : Matrix.specialUnitaryGroup (ZMod 2) ℂ)
    (hXy : (X : Matrix (ZMod 2) (ZMod 2) ℂ) * sigmaY * star (X : Matrix (ZMod 2) (ZMod 2) ℂ) =
      sigmaX)
    (hXz : (X : Matrix (ZMod 2) (ZMod 2) ℂ) * sigmaZ * star (X : Matrix (ZMod 2) (ZMod 2) ℂ) =
      sigmaZ)
    (hYz : (Y : Matrix (ZMod 2) (ZMod 2) ℂ) * sigmaZ * star (Y : Matrix (ZMod 2) (ZMod 2) ℂ) =
      sigmaX)
    (hYy : (Y : Matrix (ZMod 2) (ZMod 2) ℂ) * sigmaY * star (Y : Matrix (ZMod 2) (ZMod 2) ℂ) =
      sigmaZ) (Jx Jy Jz : ℝ) :
    linkRotation L X Y * relabel (linkEquiv L) (effectiveHamiltonian L Jx Jy Jz) *
        star (linkRotation L X Y) =
      ToricCode.hamiltonian L (Jx ^ 2 * Jy ^ 2 / (16 * |Jz| ^ 3))
        (Jx ^ 2 * Jy ^ 2 / (16 * |Jz| ^ 3)) := by
  let V : unitary (EuclideanSpace ℂ (ZMod L × ZMod L × Fin 2 → ZMod 2) →L[ℂ]
      EuclideanSpace ℂ (ZMod L × ZMod L × Fin 2 → ZMod 2)) :=
    ⟨linkRotation L X Y, linkRotation_mem_unitary L X Y⟩
  change Unitary.conjStarAlgAut ℂ _ V
    (relabel (linkEquiv L) (effectiveHamiltonian L Jx Jy Jz)) = _
  unfold effectiveHamiltonian ToricCode.hamiltonian
  generalize Jx ^ 2 * Jy ^ 2 / (16 * |Jz| ^ 3) = c
  have hsmul' : ∀ A : EuclideanSpace ℂ (ZMod L × ZMod L × Fin 2 → ZMod 2) →L[ℂ]
      EuclideanSpace ℂ (ZMod L × ZMod L × Fin 2 → ZMod 2),
      Unitary.conjStarAlgAut ℂ _ V (c • A) = c • Unitary.conjStarAlgAut ℂ _ V A := fun A => by
    rw [← Complex.coe_smul c A, map_smul]
    exact Complex.coe_smul c (Unitary.conjStarAlgAut ℂ _ V A)
  rw [relabel_neg, relabel_real_smul, relabel_sum, map_neg, hsmul', map_sum,
    ← (linkEquiv L).symm.sum_comp]
  have hterm : ∀ e : ZMod L × ZMod L × Fin 2,
      Unitary.conjStarAlgAut ℂ _ V (relabel (linkEquiv L) (hexagonOp L ((linkEquiv L).symm e))) =
        if e.2.2 = 0 then ToricCode.vertexOp L (e.1 + 1, e.2.1)
        else ToricCode.plaquetteOp L (e.1, e.2.1) := by
    rintro ⟨x, y, t⟩
    fin_cases t
    · exact conj_relabel_hexagonOp_horizontal L X Y hXy hYz x y
    · exact conj_relabel_hexagonOp_vertical L X Y hXz hYy x y
  simp only [hterm, Fintype.sum_prod_type, Fin.sum_univ_two, Finset.sum_add_distrib]
  simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
  have hshift : ∑ x : ZMod L, ∑ y : ZMod L, ToricCode.vertexOp L (x + 1, y) =
      ∑ x : ZMod L, ∑ y : ZMod L, ToricCode.vertexOp L (x, y) :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod L))
      (fun x => ∑ y : ZMod L, ToricCode.vertexOp L (x, y))
  rw [smul_add, hshift]
  exact neg_add' _ _

end Honeycomb
