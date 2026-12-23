/-
The matrices over two lines of different degrees.
-/
import Canon.CategoryTheory.Monoidal.BimoduleStructure
import Canon.CategoryTheory.Monoidal.Frobenius
import Canon.Lemmas.FurtherTheory.Orbifold.Listed

/-!
# The matrices over two lines

Over `ℤ/7`, with `b(x, y) = 2 ^ (x y)` on `ℤ/3`, the sum `X` of a line of degree `0` and one of
degree `1` has a noncommutative algebra `A = X ⊗ X*` with entries of all degrees, which braid in a
non-trivial way.  It acts on `T = X ⊗ X* ⊗ X*` from the left and twice from the right: first on
the last factor and second, passing over it, on the middle one.
-/

noncomputable section

namespace FurtherTheory.MatrixModel

open CategoryTheory MonoidalCategory MonObj ComonObj TensorCat TensorCat.Pointed DegreeMat

/-- The degree of a line. -/
abbrev lineDeg (i : Fin 2) : ZMod 3 := if i = 0 then 0 else 1

/-- The matrices over the two lines. -/
abbrev matAlg : DegreeMat bicharThree := ⟨Fin 2 × Fin 2, fun p => lineDeg p.1 - lineDeg p.2⟩

/-- The bimodule `X ⊗ X* ⊗ X*`. -/
abbrev matLine : DegreeMat bicharThree :=
  ⟨Fin 2 × Fin 2 × Fin 2, fun p => lineDeg p.1 - lineDeg p.2.1 - lineDeg p.2.2⟩

/-- The unit matrix. -/
def matOne : 𝟙_ (DegreeMat bicharThree) ⟶ matAlg :=
  ofList (fun _ => [((0, 0), 1), ((1, 1), 1)]) (by decide +kernel)

/-- The product of matrices. -/
def matMul : matAlg ⊗ matAlg ⟶ matAlg :=
  ofList (fun p : (Fin 2 × Fin 2) × Fin 2 × Fin 2 =>
    if p.1.2 = p.2.1 then [((p.1.1, p.2.2), 1)] else []) (by decide +kernel)

/-- Twice the trace. -/
def matCounit : matAlg ⟶ 𝟙_ (DegreeMat bicharThree) :=
  ofList (fun p : Fin 2 × Fin 2 => if p.1 = p.2 then [(PUnit.unit, 2)] else []) (by decide +kernel)

/-- The sum of the factorisations of a matrix unit, divided by `2`. -/
def matComul : matAlg ⟶ matAlg ⊗ matAlg :=
  ofList (fun p : Fin 2 × Fin 2 => [(((p.1, 0), (0, p.2)), 4), (((p.1, 1), (1, p.2)), 4)])
    (by decide +kernel)

set_option maxHeartbeats 1000000 in
instance matFrobenius : FrobeniusObj matAlg := by
  refine
    { one := matOne
      mul := matMul
      one_mul := ?_
      mul_one := ?_
      mul_assoc := ?_
      counit := matCounit
      comul := matComul
      counit_comul := ?_
      comul_counit := ?_
      comul_assoc := ?_
      mul_comul := ?_
      mul_comul' := ?_ }
  all_goals simp only [matOne, matMul, matCounit, matComul]
  all_goals apply eq_of_isListed 7
  all_goals repeat' with_reducible (first
    | apply IsListed.comp
    | apply IsListed.whiskerLeft
    | apply IsListed.whiskerRight
    | exact isListed_ofList _ _
    | exact isListed_id _
    | exact isListed_associator_hom _ _ _
    | exact isListed_associator_inv _ _ _
    | exact isListed_leftUnitor_hom _
    | exact isListed_leftUnitor_inv _
    | exact isListed_rightUnitor_hom _
    | exact isListed_rightUnitor_inv _)
  all_goals decide +kernel

/-- The degree of a matrix unit as a number. -/
abbrev algCharge (p : Fin 2 × Fin 2) : ℕ := (p.1.val + 2 * p.2.val) % 3

/-- The degree of a basis vector of `T` as a number. -/
abbrev lineCharge (p : Fin 2 × Fin 2 × Fin 2) : ℕ := (p.1.val + 2 * p.2.1.val + 2 * p.2.2.val) % 3

/-- The action of a matrix on the first factor of `T`. -/
def matLeft : matAlg ⊗ matLine ⟶ matLine :=
  ofList (fun p : (Fin 2 × Fin 2) × Fin 2 × Fin 2 × Fin 2 =>
    if p.1.2 = p.2.1 then [((p.1.1, p.2.2), 1)] else []) (by decide +kernel)

/-- The action of two matrices from the right: the first acts on the last factor of `T`, then the
second passes over this factor and acts on the middle one. -/
def matRight : matLine ⊗ (matAlg ⊗ matAlg) ⟶ matLine :=
  ofList (fun p : (Fin 2 × Fin 2 × Fin 2) × (Fin 2 × Fin 2) × Fin 2 × Fin 2 =>
    if p.1.2.2 = p.2.1.1 ∧ p.1.2.1 = p.2.2.1 then
      [((p.1.1, p.2.2.2, p.2.1.2), 2 ^ (algCharge p.2.2 * p.2.1.2.val))] else [])
    (by decide +kernel)

theorem isListed_braiding_alg : IsListed (β_ matAlg matAlg).hom
    fun p : matAlg.ι × matAlg.ι => [((p.2, p.1), 2 ^ (algCharge p.1 * algCharge p.2))] :=
  isListed_braiding_hom matAlg matAlg (fun p q => 2 ^ (algCharge p * algCharge q))
    (by decide +kernel)

theorem one_matAlg : η[matAlg] = matOne := rfl

theorem mul_matAlg : μ[matAlg] = matMul := rfl

theorem comul_matAlg : Δ[matAlg] = matComul := rfl

theorem counit_matAlg : ε[matAlg] = matCounit := rfl

/-- `X ⊗ X* ⊗ X*` as a bimodule. -/
def matBimodule : BimoduleStructure matAlg (matAlg ⊗ matAlg) matLine := by
  refine
    { actLeft := matLeft
      actRight := matRight
      one_actLeft := ?_
      mul_actLeft := ?_
      actRight_one := ?_
      actRight_mul := ?_
      actLeft_actRight := ?_ }
  all_goals simp only [MonObj.tensorObj.one_def, MonObj.tensorObj.mul_def, one_matAlg, mul_matAlg,
    tensorμ, tensorHom_def, matLeft, matRight, matOne, matMul]
  all_goals apply eq_of_isListed 7
  all_goals repeat' with_reducible (first
    | apply IsListed.comp
    | apply IsListed.whiskerLeft
    | apply IsListed.whiskerRight
    | exact isListed_ofList _ _
    | exact isListed_id _
    | exact isListed_associator_hom _ _ _
    | exact isListed_associator_inv _ _ _
    | exact isListed_leftUnitor_hom _
    | exact isListed_leftUnitor_inv _
    | exact isListed_rightUnitor_hom _
    | exact isListed_rightUnitor_inv _
    | exact isListed_braiding_alg)
  all_goals decide +kernel

/-- The map `α` from `T ⊗₂ T` to `T ⊗₁ T`: the middle factor of the first `T` cancels the first
factor of the second one, which passes over the last factor of the first `T`; this last factor then
passes under the rest to the right. -/
def matAlpha : matLine ⊗ matLine ⟶ matLine ⊗ matLine :=
  ofList (fun p : (Fin 2 × Fin 2 × Fin 2) × Fin 2 × Fin 2 × Fin 2 =>
    if p.1.2.1 = p.2.1 then
      let e := 4 * 2 ^ (p.1.2.2.val * (p.2.1.val + 2 * p.2.2.1.val + 2 * p.2.2.2.val))
      [(((p.1.1, p.2.2.1, 0), (0, p.2.2.2, p.1.2.2)), e),
        (((p.1.1, p.2.2.1, 1), (1, p.2.2.2, p.1.2.2)), e)] else []) (by decide +kernel)

/-- The map `ᾱ` from `T ⊗₁ T` to `T ⊗₂ T`. -/
def matAlphaBar : matLine ⊗ matLine ⟶ matLine ⊗ matLine :=
  ofList (fun p : (Fin 2 × Fin 2 × Fin 2) × Fin 2 × Fin 2 × Fin 2 =>
    if p.1.2.2 = p.2.1 then
      let e := fun j : Fin 2 =>
        4 * 2 ^ (p.2.2.2.val * (2 * j.val + p.1.2.1.val + p.2.2.1.val))
      [(((p.1.1, 0, p.2.2.2), (0, p.1.2.1, p.2.2.1)), e 0),
        (((p.1.1, 1, p.2.2.2), (1, p.1.2.1, p.2.2.1)), e 1)] else []) (by decide +kernel)

/-- The basis of `T`. -/
def basis : List (Fin 2 × Fin 2 × Fin 2) :=
  [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1)]

theorem isListed_coevaluation_line : IsListed (η_ matLine (matLineᘁ : DegreeMat bicharThree))
    fun _ => basis.map fun i => ((i, i), 1) :=
  isListed_coevaluation matLine basis (by decide +kernel)

theorem isListed_coevaluation_alg : IsListed (η_ matAlg (matAlgᘁ : DegreeMat bicharThree))
    fun _ => [(0, 0), (0, 1), (1, 0), (1, 1)].map fun i => ((i, i), 1) :=
  isListed_coevaluation matAlg _ (by decide +kernel)

theorem isListed_twist_line : IsListed ((DegreeMat.twist bicharThree).hom.app matLine)
    fun i => [(i, 2 ^ (lineCharge i * lineCharge i))] :=
  isListed_twist matLine (fun i => 2 ^ (lineCharge i * lineCharge i)) (by decide +kernel)

theorem isListed_twist_alg : IsListed ((DegreeMat.twist bicharThree).hom.app matAlg)
    fun i => [(i, 2 ^ (algCharge i * algCharge i))] :=
  isListed_twist matAlg (fun i => 2 ^ (algCharge i * algCharge i)) (by decide +kernel)

theorem isListed_braiding_line_inv : IsListed (β_ matLine matLine).inv
    fun p : matLine.ι × matLine.ι => [((p.2, p.1), 4 ^ (lineCharge p.2 * lineCharge p.1))] :=
  isListed_braiding_inv matLine matLine (fun p q => 4 ^ (lineCharge p * lineCharge q))
    (by decide +kernel)

theorem isListed_braiding_line_alg : IsListed (β_ matLine matAlg).hom
    fun p : matLine.ι × matAlg.ι => [((p.2, p.1), 2 ^ (lineCharge p.1 * algCharge p.2))] :=
  isListed_braiding_hom matLine matAlg (fun p q => 2 ^ (lineCharge p * algCharge q))
    (by decide +kernel)

theorem isListed_braiding_alg_line_inv : IsListed (β_ matAlg matLine).inv
    fun p : matLine.ι × matAlg.ι => [((p.2, p.1), 4 ^ (algCharge p.2 * lineCharge p.1))] :=
  isListed_braiding_inv matAlg matLine (fun p q => 4 ^ (algCharge p * lineCharge q))
    (by decide +kernel)

theorem isListed_braiding_line_dual : IsListed (β_ matLine (matLineᘁ : DegreeMat bicharThree)).hom
    fun p : matLine.ι × matLine.ι => [((p.2, p.1), 4 ^ (lineCharge p.1 * lineCharge p.2))] :=
  isListed_braiding_hom matLine matLineᘁ (fun p q : matLine.ι => 4 ^ (lineCharge p * lineCharge q))
    (by decide +kernel)

theorem isListed_braiding_dual_line_inv :
    IsListed (β_ (matLineᘁ : DegreeMat bicharThree) matLine).inv
      fun p : matLine.ι × matLine.ι => [((p.2, p.1), 2 ^ (lineCharge p.2 * lineCharge p.1))] :=
  isListed_braiding_inv matLineᘁ matLine (fun p q : matLine.ι => 2 ^ (lineCharge p * lineCharge q))
    (by decide +kernel)

theorem isListed_braiding_dual_inv :
    IsListed (β_ (matLineᘁ : DegreeMat bicharThree) (matLineᘁ : DegreeMat bicharThree)).inv
      fun p : matLine.ι × matLine.ι => [((p.2, p.1), 4 ^ (lineCharge p.2 * lineCharge p.1))] :=
  isListed_braiding_inv matLineᘁ matLineᘁ (fun p q : matLine.ι => 4 ^ (lineCharge p * lineCharge q))
    (by decide +kernel)

theorem isListed_braiding_alg_dual : IsListed (β_ matAlg (matAlgᘁ : DegreeMat bicharThree)).hom
    fun p : matAlg.ι × matAlg.ι => [((p.2, p.1), 4 ^ (algCharge p.1 * algCharge p.2))] :=
  isListed_braiding_hom matAlg matAlgᘁ (fun p q : matAlg.ι => 4 ^ (algCharge p * algCharge q))
    (by decide +kernel)

/-- The matrices over two lines do not commute. -/
theorem braiding_mul_ne : (β_ matAlg matAlg).hom ≫ μ[matAlg] ≠ μ[matAlg] := by
  rw [mul_matAlg, matMul]
  exact ne_of_isListed 7 (isListed_braiding_alg.comp (isListed_ofList _ _)) (isListed_ofList _ _)
    ((0, 1), (1, 0)) (0, 0) (by decide +kernel)

/-- The matrices over two lines do not braid with themselves in a symmetric way. -/
theorem braiding_ne_inv : (β_ matAlg matAlg).hom ≠ (β_ matAlg matAlg).inv :=
  ne_of_isListed 7 isListed_braiding_alg (isListed_braiding_inv matAlg matAlg
    (fun p q => 4 ^ (algCharge p * algCharge q)) (by decide +kernel)) ((0, 1), (0, 1))
    ((0, 1), (0, 1)) (by decide +kernel)

end FurtherTheory.MatrixModel

end
