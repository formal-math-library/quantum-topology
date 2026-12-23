/-
The total space of a flat `SO(3)`-bundle over the flat three-torus whose holonomy is the Klein
four-group.
-/
import Canon.AlgebraicTopology.InstantonFloer.Singular.Configuration
import Canon.Lemmas.Manifold.FlatTorus

/-!
# A flat `SO(3)`-bundle over the flat three-torus: the total space

For real numbers `x` and `y` let `Θ(x, y)` be the diagonal unitary matrix with the entries
`e^{iπy}`, `e^{iπx}`, `e^{iπ(x+y)}`.  Raising `x` by one multiplies `Θ(x, y)` by the rotation
`diag(1, -1, -1)`, and raising `y` by one multiplies it by the rotation `diag(-1, 1, -1)`.  So
the set `Θ(x, y) · SO(3)` of complex matrices depends only on the classes of `x` and `y` modulo
one, and the pairs `(q, M)` of a point `q` of the torus `ℝ³ / ℤ³` and a matrix `M` of the set
`Θ(x, y) · SO(3)`, for `x` and `y` representing the first two coordinates of `q`, form a space
over the torus on which `SO(3)` acts from the right.  It is the flat `SO(3)`-bundle whose
holonomy along the first two coordinate circles consists of the two rotations above, and is
trivial along the third.

* `InstantonFloer.TorusBundle.phase`: the matrix `Θ(x, y)`.
* `InstantonFloer.TorusBundle.halfTurn`: the rotation `diag(-1, 1, -1)`.
* `InstantonFloer.TorusBundle.complexify`: a rotation as a complex matrix.
* `InstantonFloer.TorusBundle.Total`: the space of the pairs `(q, M)`, with the action of
  `SO(3)` by multiplication on the right.
* `InstantonFloer.TorusBundle.proj`: the projection `(q, M) ↦ q`.
-/

open MulOpposite
open Manifold (FlatTorus)

noncomputable section

namespace InstantonFloer.TorusBundle

/-- The diagonal unitary matrix `Θ(x, y)` with the entries `e^{iπy}`, `e^{iπx}`,
`e^{iπ(x+y)}`. -/
def phase (x y : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal ![Complex.exp (Real.pi * y * Complex.I), Complex.exp (Real.pi * x * Complex.I),
    Complex.exp (Real.pi * (x + y) * Complex.I)]

/-- The half-turn `diag(-1, 1, -1)` of three-space about the second coordinate axis.  The
half-turn `diag(1, -1, -1)` about the first axis is `InstantonFloer.rotationPi`. -/
def halfTurn : SO3 :=
  ⟨Matrix.diagonal ![-1, 1, -1], Matrix.mem_specialUnitaryGroup_iff.2
    ⟨Matrix.mem_unitaryGroup_iff.2 (by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq,
          Matrix.mul_apply, Matrix.star_apply, star_trivial, Fin.sum_univ_three,
          Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, mul_one, mul_zero, mul_neg, neg_zero, neg_neg,
          zero_add, add_zero, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true,
          Matrix.one_apply_eq, Matrix.one_apply_ne]),
      by simp only [Matrix.det_diagonal, Fin.prod_univ_three, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_neg, mul_one, Matrix.cons_val, neg_neg]⟩⟩

/-- The matrix of the half-turn about the second axis. -/
theorem coe_halfTurn : (halfTurn : Matrix (Fin 3) (Fin 3) ℝ) = Matrix.diagonal ![-1, 1, -1] :=
  rfl

/-- The matrix of the half-turn about the first axis. -/
theorem coe_rotationPi : (rotationPi : Matrix (Fin 3) (Fin 3) ℝ) = Matrix.diagonal ![1, -1, -1] :=
  rfl

/-- A rotation of three-space as a complex matrix. -/
def complexify (g : SO3) : Matrix (Fin 3) (Fin 3) ℂ :=
  Complex.ofRealHom.mapMatrix (g : Matrix (Fin 3) (Fin 3) ℝ)

/-- The complex matrix of the identity rotation is the identity matrix. -/
theorem complexify_one : complexify 1 = 1 :=
  map_one _

/-- The complex matrix of a product of rotations is the product of their complex matrices. -/
theorem complexify_mul (g h : SO3) : complexify (g * h) = complexify g * complexify h :=
  map_mul _ _ _

/-- The pairs `(q, M)` of a point `q` of the flat three-torus and a complex matrix `M` of the
form `Θ(x, y) g`, where `x` and `y` represent the first two coordinates of `q` and `g` is a
rotation. -/
def totalSet : Set (FlatTorus 3 × Matrix (Fin 3) (Fin 3) ℂ) :=
  {p | ∃ (x y : ℝ) (g : SO3), (x : AddCircle (1 : ℝ)) = p.1 0 ∧ (y : AddCircle (1 : ℝ)) = p.1 1 ∧
    p.2 = phase x y * complexify g}

/-- The total space of the flat `SO(3)`-bundle over the flat three-torus: the pairs `(q, M)` of
a point `q` of the torus and a matrix `M` of the set `Θ(x, y) · SO(3)`, where `x` and `y`
represent the first two coordinates of `q`. -/
abbrev Total : Type :=
  totalSet

/-- Multiplying the matrix of a pair on the right by a rotation gives a pair over the same
point. -/
theorem mul_complexify_mem (p : Total) (g : SO3) :
    ((p : FlatTorus 3 × Matrix (Fin 3) (Fin 3) ℂ).1,
      (p : FlatTorus 3 × Matrix (Fin 3) (Fin 3) ℂ).2 * complexify g) ∈ totalSet := by
  obtain ⟨x, y, h, hx, hy, hM⟩ := p.2
  exact ⟨x, y, h * g, hx, hy, by rw [hM, complexify_mul, Matrix.mul_assoc]⟩

/-- The right action of the rotation group on the total space: `(q, M) · g = (q, M g)`. -/
instance : MulAction SO3ᵐᵒᵖ Total where
  smul g p := ⟨_, mul_complexify_mem p (unop g)⟩
  one_smul p := Subtype.ext (Prod.ext rfl (by
    change (p : FlatTorus 3 × Matrix (Fin 3) (Fin 3) ℂ).2 * complexify 1 = _
    rw [complexify_one, Matrix.mul_one]))
  mul_smul g h p := Subtype.ext (Prod.ext rfl (by
    change (p : FlatTorus 3 × Matrix (Fin 3) (Fin 3) ℂ).2 * complexify (unop h * unop g) =
      (p : FlatTorus 3 × Matrix (Fin 3) (Fin 3) ℂ).2 * complexify (unop h) * complexify (unop g)
    rw [complexify_mul, Matrix.mul_assoc]))

/-- The projection of the total space onto the torus. -/
def proj (p : Total) : FlatTorus 3 :=
  (p : FlatTorus 3 × Matrix (Fin 3) (Fin 3) ℂ).1

/-- The point of the torus under the pair `p · g` is the point under `p`. -/
@[simp]
theorem proj_smul (g : SO3ᵐᵒᵖ) (p : Total) : proj (g • p) = proj p :=
  rfl

/-- The matrix of the pair `p · g` is the matrix of `p` times the complex matrix of `g`. -/
theorem snd_smul (g : SO3) (p : Total) :
    ((op g • p : Total) : FlatTorus 3 × Matrix (Fin 3) (Fin 3) ℂ).2 =
      (p : FlatTorus 3 × Matrix (Fin 3) (Fin 3) ℂ).2 * complexify g :=
  rfl

/-- The projection of the total space onto the torus is continuous. -/
theorem continuous_proj : Continuous proj :=
  continuous_fst.comp continuous_subtype_val

end InstantonFloer.TorusBundle
