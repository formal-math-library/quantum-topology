/-
The algebra and the bimodule of the Fibonacci category.
-/
import Canon.CategoryTheory.Monoidal.BimoduleStructure
import Canon.CategoryTheory.Monoidal.Frobenius
import Canon.Lemmas.FurtherTheory.Orbifold.Listed

/-!
# The Fibonacci category in matrices

Over `ℤ/19` the golden ratio is `d = 5 = 9 ^ 2`.  The Fibonacci category has the simple objects
`0 = 𝟙` and `1 = τ`, with `τ ⊗ τ = 𝟙 ⊕ τ` and `dim τ = d`, and five spaces of morphisms `i ⊗ j ⟶ k`
of dimension one.  The functions `A` on the simple objects act on the sum `T` of these spaces
through `k` from the left and through `i` and `j` from the right.
-/

noncomputable section

namespace FurtherTheory.FibonacciModel

open CategoryTheory MonoidalCategory MonObj ComonObj TensorCat DegreeMat

/-- The trivial bicharacter of the trivial group. -/
def bicharUnit : Bicharacter PUnit.{1} (ZMod 19) where
  toFun _ _ := 1
  map_add_left _ _ _ := (mul_one 1).symm
  map_add_right _ _ _ := (mul_one 1).symm

/-- The functions on the simple objects. -/
abbrev fibAlg : DegreeMat bicharUnit := ⟨Fin 2, fun _ => 0⟩

/-- The sum of the spaces of morphisms `i ⊗ j ⟶ k`, in the order of `(i, j)` and `k`. -/
abbrev fibLine : DegreeMat bicharUnit := ⟨Fin 5, fun _ => 0⟩

/-- The object `i` of `i ⊗ j ⟶ k`. -/
def fst : Fin 5 → Fin 2 := ![0, 0, 1, 1, 1]

/-- The object `j` of `i ⊗ j ⟶ k`. -/
def snd : Fin 5 → Fin 2 := ![0, 1, 0, 1, 1]

/-- The object `k` of `i ⊗ j ⟶ k`. -/
def out : Fin 5 → Fin 2 := ![0, 1, 1, 0, 1]

/-- The morphisms `i ⊗ j ⟶ k`. -/
def vertices (i j k : Fin 2) : List (Fin 5) :=
  (List.finRange 5).filter fun t => fst t = i ∧ snd t = j ∧ out t = k

/-- The unit of the functions. -/
def fibOne : 𝟙_ (DegreeMat bicharUnit) ⟶ fibAlg :=
  ofList (fun _ => [(0, 1), (1, 1)]) (by decide +kernel)

/-- The product of functions. -/
def fibMul : fibAlg ⊗ fibAlg ⟶ fibAlg :=
  ofList (fun p : Fin 2 × Fin 2 => if p.1 = p.2 then [(p.1, 1)] else []) (by decide +kernel)

/-- The sum of a function. -/
def fibCounit : fibAlg ⟶ 𝟙_ (DegreeMat bicharUnit) :=
  ofList (fun _ : Fin 2 => [(PUnit.unit, 1)]) (by decide +kernel)

/-- The comultiplication of functions. -/
def fibComul : fibAlg ⟶ fibAlg ⊗ fibAlg :=
  ofList (fun i : Fin 2 => [((i, i), 1)]) (by decide +kernel)

instance fibFrobenius : FrobeniusObj fibAlg := by
  refine
    { one := fibOne
      mul := fibMul
      one_mul := ?_
      mul_one := ?_
      mul_assoc := ?_
      counit := fibCounit
      comul := fibComul
      counit_comul := ?_
      comul_counit := ?_
      comul_assoc := ?_
      mul_comul := ?_
      mul_comul' := ?_ }
  all_goals simp only [fibOne, fibMul, fibCounit, fibComul]
  all_goals apply eq_of_isListed 19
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

/-- The action from the left through `k`. -/
def fibLeft : fibAlg ⊗ fibLine ⟶ fibLine :=
  ofList (fun p : Fin 2 × Fin 5 => if p.1 = out p.2 then [(p.2, 1)] else []) (by decide +kernel)

/-- The action of two functions from the right through `i` and `j`. -/
def fibRight : fibLine ⊗ (fibAlg ⊗ fibAlg) ⟶ fibLine :=
  ofList (fun p : Fin 5 × Fin 2 × Fin 2 =>
    if fst p.1 = p.2.1 ∧ snd p.1 = p.2.2 then [(p.1, 1)] else []) (by decide +kernel)

theorem isListed_braiding (X Y : DegreeMat bicharUnit) : IsListed (β_ X Y).hom
    fun p : X.ι × Y.ι => [((p.2, p.1), 1)] :=
  isListed_braiding_hom X Y (fun _ _ => 1) fun _ _ => Nat.cast_one.symm

theorem isListed_braiding_symm (X Y : DegreeMat bicharUnit) : IsListed (β_ X Y).inv
    fun p : Y.ι × X.ι => [((p.2, p.1), 1)] :=
  isListed_braiding_inv X Y (fun _ _ => 1) fun _ _ => by
    show (((1 : (ZMod 19)ˣ)⁻¹ : (ZMod 19)ˣ) : ZMod 19) = _
    simp

theorem isListed_twist_one (X : DegreeMat bicharUnit) :
    IsListed ((DegreeMat.twist bicharUnit).hom.app X) fun i => [(i, 1)] :=
  isListed_twist X (fun _ => 1) fun _ => Nat.cast_one.symm

theorem one_fibAlg : η[fibAlg] = fibOne := rfl

theorem mul_fibAlg : μ[fibAlg] = fibMul := rfl

theorem comul_fibAlg : Δ[fibAlg] = fibComul := rfl

theorem counit_fibAlg : ε[fibAlg] = fibCounit := rfl

/-- The sum of the spaces of morphisms as a bimodule. -/
def fibBimodule : BimoduleStructure fibAlg (fibAlg ⊗ fibAlg) fibLine := by
  refine
    { actLeft := fibLeft
      actRight := fibRight
      one_actLeft := ?_
      mul_actLeft := ?_
      actRight_one := ?_
      actRight_mul := ?_
      actLeft_actRight := ?_ }
  all_goals simp only [MonObj.tensorObj.one_def, MonObj.tensorObj.mul_def, one_fibAlg, mul_fibAlg,
    tensorμ, tensorHom_def, fibLeft, fibRight, fibOne, fibMul]
  all_goals apply eq_of_isListed 19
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
    | exact isListed_braiding _ _)
  all_goals decide +kernel

/-- The value of a tetrahedron with `n` edges `τ`: `d ^ (-1 / 2)` for a triangle, `-d ^ (-2)` for
all six edges and `d ^ (-1)` for four or five. -/
def tetrahedron : ℕ → ℕ
  | 3 => 17
  | 4 => 4
  | 5 => 4
  | 6 => 3
  | _ => 1

/-- The map `α` that replaces `i ⊗ (j ⊗ k ⟶ m) ⟶ l` by the sum of all `(i ⊗ j ⟶ n) ⊗ k ⟶ l`, each
with the value of its tetrahedron. -/
def fibAlpha : fibLine ⊗ fibLine ⟶ fibLine ⊗ fibLine :=
  ofList (fun p : Fin 5 × Fin 5 => if snd p.1 = out p.2 then
    (List.finRange 2).flatMap fun n =>
      (vertices n (snd p.2) (out p.1)).flatMap fun s =>
        (vertices (fst p.1) (fst p.2) n).map fun t => ((s, t), tetrahedron
          ((fst p.1).val + (fst p.2).val + (snd p.2).val + (out p.1).val + (out p.2).val + n.val))
    else []) (by decide +kernel)

/-- The map `ᾱ` in the other direction. -/
def fibAlphaBar : fibLine ⊗ fibLine ⟶ fibLine ⊗ fibLine :=
  ofList (fun p : Fin 5 × Fin 5 => if fst p.1 = out p.2 then
    (List.finRange 2).flatMap fun m =>
      (vertices (fst p.2) m (out p.1)).flatMap fun s =>
        (vertices (snd p.2) (snd p.1) m).map fun t => ((s, t), tetrahedron
          ((fst p.2).val + (snd p.2).val + (snd p.1).val + (out p.1).val + (out p.2).val + m.val))
    else []) (by decide +kernel)

/-- The weight `1` on `𝟙` and `d ^ (1 / 2)` on `τ`. -/
def fibPsi : fibAlg ≅ fibAlg where
  hom := ofList (fun i : Fin 2 => [(i, 9 ^ i.val)]) (by decide +kernel)
  inv := ofList (fun i : Fin 2 => [(i, 17 ^ i.val)]) (by decide +kernel)
  hom_inv_id := eq_of_isListed 19 ((isListed_ofList _ _).comp (isListed_ofList _ _))
    (isListed_id _) (by decide +kernel)
  inv_hom_id := eq_of_isListed 19 ((isListed_ofList _ _).comp (isListed_ofList _ _))
    (isListed_id _) (by decide +kernel)

/-- The volume weight `φ`, whose inverse square is the dimension `1 + d ^ 2` of the category. -/
def fibPhi : (ZMod 19)ˣ := ⟨12, 8, by decide, by decide⟩

theorem isListed_coevaluation_line : IsListed (η_ fibLine (fibLineᘁ : DegreeMat bicharUnit))
    fun _ => (List.finRange 5).map fun i => ((i, i), 1) :=
  isListed_coevaluation fibLine (List.finRange 5) (by decide +kernel)

theorem isListed_coevaluation_alg : IsListed (η_ fibAlg (fibAlgᘁ : DegreeMat bicharUnit))
    fun _ => (List.finRange 2).map fun i => ((i, i), 1) :=
  isListed_coevaluation fibAlg (List.finRange 2) (by decide +kernel)

end FurtherTheory.FibonacciModel

end
