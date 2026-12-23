/-
The three-parameter family of Lie superalgebras that contains `D(2,1;α)`.
-/
import Canon.Lemmas.LieSuper.DTwoOne
import Canon.Lemmas.LieSuper.DTwoOneSymmetry

/-!
# The family `D(2,1;α)` with three parameters

The proofs use a Lie superalgebra `dTwoOne σ₁ σ₂ σ₃` for every three parameters with sum zero.  It
is the official `D(2,1;α)` with `α = σ₃ / σ₂` when `σ₂` is invertible, and with `α = -1` when `σ₂`
is zero and `σ₁` invertible.  Over a field only the member is left out whose three parameters are
all zero, and it is not of the form `D(2,1;α)`.

## Main results

* `Published2.Links.LieSuper.isDTwoOneAlpha_dTwoOne`,
  `Published2.Links.LieSuper.isDTwoOneAlpha_dTwoOne_neg_one`: the parameter `α`.
* `Published2.Links.LieSuper.exists_isDTwoOneAlpha_dTwoOne_iff`: the general case over a field.
-/

open LieSuperalgebraB

namespace Published2.Links.LieSuper

variable {R : Type*} [CommRing R]

/-- For `c * d = 1` the conjugation of the first matrix, and the multiplication of the first index
of the tensor, by the diagonal matrix with entries `c` and `1`. -/
def rescale {c d : R} (h : c * d = 1) : DTwoOneSpace R ≃ₗ[R] DTwoOneSpace R where
  toFun X := ((!![X.1.1 0 0, c * X.1.1 0 1; d * X.1.1 1 0, X.1.1 1 1], X.1.2),
    ![fun j k => c * X.2 0 j k, X.2 1])
  invFun X := ((!![X.1.1 0 0, d * X.1.1 0 1; c * X.1.1 1 0, X.1.1 1 1], X.1.2),
    ![fun j k => d * X.2 0 j k, X.2 1])
  map_add' X Y := by
    refine Prod.ext (Prod.ext ?_ rfl) ?_
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [mul_add]
    · funext i j k
      fin_cases i <;> simp [mul_add]
  map_smul' r X := by
    refine Prod.ext (Prod.ext ?_ rfl) ?_
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [mul_left_comm]
    · funext i j k
      fin_cases i <;> simp [mul_left_comm]
  left_inv X := by
    refine Prod.ext (Prod.ext ?_ rfl) ?_
    · ext i j
      fin_cases i <;> fin_cases j <;> simp <;> grind
    · funext i j k
      fin_cases i <;> simp
      grind
  right_inv X := by
    refine Prod.ext (Prod.ext ?_ rfl) ?_
    · ext i j
      fin_cases i <;> fin_cases j <;> simp <;> grind
    · funext i j k
      fin_cases i <;> simp
      grind

/-- The exchange of the first and the second place. -/
def swapFirst (R : Type*) [CommRing R] : DTwoOneSpace R ≃ₗ[R] DTwoOneSpace R where
  toFun X := ((X.1.2.1, X.1.1, X.1.2.2), swapLeft X.2)
  invFun X := ((X.1.2.1, X.1.1, X.1.2.2), swapLeft X.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

set_option maxHeartbeats 4000000 in
/-- The change of scale multiplies the three parameters of the bracket by `c`. -/
theorem rescale_dTwoOneBracket {c d : R} (h : c * d = 1) (σ₁ σ₂ σ₃ : R) (X Y : DTwoOneSpace R) :
    rescale h (dTwoOneBracket (c * σ₁) (c * σ₂) (c * σ₃) X Y) =
      dTwoOneBracket σ₁ σ₂ σ₃ (rescale h X) (rescale h Y) := by
  obtain ⟨⟨A₁, A₂, A₃⟩, T⟩ := X
  obtain ⟨⟨B₁, B₂, B₃⟩, U⟩ := Y
  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) ?_
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rescale, dTwoOneBracket, pairFirst_apply_zero, pairFirst_apply_one, contractFirst_apply,
        Matrix.mul_apply, Fin.sum_univ_two] <;> grind
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rescale, dTwoOneBracket, pairFirst_apply_zero, pairFirst_apply_one, contractFirst_apply,
        swapLeft, Matrix.mul_apply, Fin.sum_univ_two] <;> grind
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rescale, dTwoOneBracket, pairFirst_apply_zero, pairFirst_apply_one, contractFirst_apply,
        swapOuter, Matrix.mul_apply, Fin.sum_univ_two] <;> grind
  · funext i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [rescale, dTwoOneBracket, actFirst_apply, swapLeft, swapOuter] <;> grind

/-- The exchange sends `((A, B, C), T)` to `((B, A, C), swapLeft T)`. -/
theorem swapFirst_apply (X : DTwoOneSpace R) :
    swapFirst R X = ((X.1.2.1, X.1.1, X.1.2.2), swapLeft X.2) :=
  rfl

/-- The exchange of the first and the second place exchanges the first two parameters. -/
theorem swapFirst_dTwoOneBracket (σ₁ σ₂ σ₃ : R) (X Y : DTwoOneSpace R) :
    swapFirst R (dTwoOneBracket σ₂ σ₁ σ₃ X Y) =
      dTwoOneBracket σ₁ σ₂ σ₃ (swapFirst R X) (swapFirst R Y) := by
  obtain ⟨⟨A₁, A₂, A₃⟩, T⟩ := X
  obtain ⟨⟨B₁, B₂, B₃⟩, U⟩ := Y
  rw [swapFirst_apply, swapFirst_apply, swapFirst_apply]
  unfold dTwoOneBracket
  dsimp only
  refine Prod.ext (Prod.ext rfl (Prod.ext rfl ?_)) ?_
  · dsimp only
    congr 2
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pairFirst_apply_zero, pairFirst_apply_one, contractFirst_apply, swapLeft,
        swapOuter] <;> ring
  · funext i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [actFirst_apply, swapLeft, swapOuter] <;> ring

variable {L : Type*} [AddCommGroup L] [Module R L] {g : LieSuperalgebraB R L} {σ₁ σ₂ σ₃ : R}

/-- A linear automorphism of the space that keeps the traces of the matrices and the degrees carries
the Lie superalgebras of one bracket to those of the other. -/
theorem isSubquotientOf_of_equiv {b b' : DTwoOneSpace R → DTwoOneSpace R → DTwoOneSpace R}
    (h : g.IsSubquotientOf (dTwoOnePart R) b (dTwoOneSubmodule R) ⊥)
    (τ : DTwoOneSpace R ≃ₗ[R] DTwoOneSpace R)
    (hS : ∀ x, τ x ∈ dTwoOneSubmodule R ↔ x ∈ dTwoOneSubmodule R)
    (h₀ : ∀ x, x.2 = 0 → (τ x).2 = 0 ∧ (τ.symm x).2 = 0)
    (h₁ : ∀ x, x.1 = 0 → (τ x).1 = 0 ∧ (τ.symm x).1 = 0)
    (hb : ∀ x y, τ (b' x y) = b (τ x) (τ y)) :
    g.IsSubquotientOf (dTwoOnePart R) b' (dTwoOneSubmodule R) ⊥ := by
  have hp : ∀ i x, x ∈ dTwoOnePart R i → τ x ∈ dTwoOnePart R i ∧ τ.symm x ∈ dTwoOnePart R i := by
    intro i x
    rcases ZMod.two_eq_zero_or_one i with rfl | rfl
    · simpa only [mem_dTwoOnePart_zero] using h₀ x
    · simpa only [mem_dTwoOnePart_one] using h₁ x
  refine h.of_linearEquiv τ (fun x hx => (hS x).2 hx)
    (fun x hx => (hS _).1 (by rwa [τ.apply_symm_apply])) (fun x => ?_) (fun i x hx => (hp i x hx).1)
    (fun i x hx => (hp i x hx).2) hb
  rw [Submodule.mem_bot, Submodule.mem_bot, LinearEquiv.map_eq_zero_iff]

/-- The three parameters can be multiplied by an invertible element. -/
theorem isSubquotientOf_mul {c d : R} (hc : c * d = 1)
    (h : g.IsSubquotientOf (dTwoOnePart R) (dTwoOneBracket σ₁ σ₂ σ₃) (dTwoOneSubmodule R) ⊥) :
    g.IsSubquotientOf (dTwoOnePart R) (dTwoOneBracket (c * σ₁) (c * σ₂) (c * σ₃))
      (dTwoOneSubmodule R) ⊥ := by
  refine isSubquotientOf_of_equiv h (rescale hc) (fun x => ?_) (fun x hx => ?_) (fun x hx => ?_)
    (rescale_dTwoOneBracket hc σ₁ σ₂ σ₃)
  · rw [mem_dTwoOneSubmodule, mem_dTwoOneSubmodule]
    exact Iff.rfl
  · constructor <;> funext i j k <;> fin_cases i <;> simp [rescale, hx]
  · constructor <;> refine Prod.ext ?_ (show x.1.2 = 0 by rw [hx]; rfl) <;> ext i j <;>
      fin_cases i <;> fin_cases j <;> simp [rescale, hx]

/-- The first two parameters can be exchanged. -/
theorem isSubquotientOf_swap
    (h : g.IsSubquotientOf (dTwoOnePart R) (dTwoOneBracket σ₁ σ₂ σ₃) (dTwoOneSubmodule R) ⊥) :
    g.IsSubquotientOf (dTwoOnePart R) (dTwoOneBracket σ₂ σ₁ σ₃) (dTwoOneSubmodule R) ⊥ := by
  refine isSubquotientOf_of_equiv h (swapFirst R) (fun x => ?_) (fun x hx => ?_) (fun x hx => ?_)
    (swapFirst_dTwoOneBracket σ₁ σ₂ σ₃)
  · rw [mem_dTwoOneSubmodule, mem_dTwoOneSubmodule]
    exact and_left_comm
  · have h' : swapLeft x.2 = 0 := by rw [hx]; rfl
    exact ⟨h', h'⟩
  · have h' : (x.1.2.1, x.1.1, x.1.2.2) = 0 := by rw [hx]; rfl
    exact ⟨h', h'⟩

/-- With the second parameter invertible the Lie superalgebra of the proofs is the official
`D(2,1;α)` whose `α` is the quotient of the third parameter by the second. -/
theorem isDTwoOneAlpha_dTwoOne (hσ : σ₁ + σ₂ + σ₃ = 0) {d : R} (h : σ₂ * d = 1) :
    (dTwoOne σ₁ σ₂ σ₃ hσ).IsDTwoOneAlpha (σ₃ * d) := by
  have h' := isSubquotientOf_mul (c := -d) (d := -σ₂) (by linear_combination h)
    (dTwoOne_isSubquotientOf σ₁ σ₂ σ₃ hσ)
  have e₁ : -d * σ₁ = 1 + σ₃ * d := by linear_combination h - d * hσ
  have e₂ : -d * σ₂ = -1 := by linear_combination -h
  have e₃ : -d * σ₃ = -(σ₃ * d) := by ring
  rwa [e₁, e₂, e₃] at h'

/-- With the second parameter zero and the first one invertible the Lie superalgebra of the proofs
is the official `D(2,1;-1)`. -/
theorem isDTwoOneAlpha_dTwoOne_neg_one (hσ : σ₁ + 0 + σ₃ = 0) {d : R} (h : σ₁ * d = 1) :
    (dTwoOne σ₁ 0 σ₃ hσ).IsDTwoOneAlpha (-1) := by
  have h' := isSubquotientOf_mul (c := -d) (d := -σ₁) (by linear_combination h)
    (isSubquotientOf_swap (dTwoOne_isSubquotientOf σ₁ 0 σ₃ hσ))
  have e₁ : -d * 0 = 1 + (-1 : R) := by ring
  have e₂ : -d * σ₁ = -1 := by linear_combination -h
  have e₃ : -d * σ₃ = -(-1) := by linear_combination h - d * hσ
  rwa [e₁, e₂, e₃] at h'

/-- With all three parameters zero the bracket of odd elements is zero, so the Lie superalgebra is
not of the form `D(2,1;α)`. -/
theorem not_isDTwoOneAlpha_dTwoOne_zero [Nontrivial R] (hσ : (0 : R) + 0 + 0 = 0) (α : R) :
    ¬(dTwoOne 0 0 0 hσ).IsDTwoOneAlpha α := by
  rintro ⟨hcl, -, φ, -, hφ, hp, hb⟩
  let T : dTwoOneSubmodule R := ⟨((0, 0, 0), tensorUnit R 0 0 0), tensor_mem_dTwoOneSubmodule _⟩
  let U : dTwoOneSubmodule R := ⟨((0, 0, 0), tensorUnit R 1 1 1), tensor_mem_dTwoOneSubmodule _⟩
  have hT : (φ T : DTwoOneSpace R).1 = 0 :=
    mem_dTwoOnePart_one.1 (hp 1 T (mem_dTwoOnePart_one.2 rfl))
  have hU : (φ U : DTwoOneSpace R).1 = 0 :=
    mem_dTwoOnePart_one.1 (hp 1 U (mem_dTwoOnePart_one.2 rfl))
  have h₀ : (dTwoOne 0 0 0 hσ).bracket (φ T) (φ U) = 0 := by
    refine Subtype.ext ?_
    change dTwoOneBracket 0 0 0 (φ T : DTwoOneSpace R) (φ U) = 0
    rw [show (φ T : DTwoOneSpace R) = ((0, 0, 0), (φ T : DTwoOneSpace R).2) from Prod.ext hT rfl,
      show (φ U : DTwoOneSpace R) = ((0, 0, 0), (φ U : DTwoOneSpace R).2) from Prod.ext hU rfl,
      dTwoOneBracket_tensor_tensor]
    simp
  have h : dTwoOneBracket (1 + α) (-1) (-α) (T : DTwoOneSpace R) U = 0 :=
    (hφ _).1 ((hb T U ⟨_, hcl _ T.2 _ U.2⟩ rfl).trans h₀)
  rw [dTwoOneBracket_tensor_tensor, swapLeft_tensorUnit, swapLeft_tensorUnit] at h
  have h' := congrArg (fun X : DTwoOneSpace R => X.1.2.1 0 0) h
  simp [pairFirst_apply_zero, contractFirst_apply, tensorUnit] at h'

/-- Over a field the Lie superalgebra of the proofs is of the form `D(2,1;α)` exactly when its three
parameters are not all zero. -/
theorem exists_isDTwoOneAlpha_dTwoOne_iff {K : Type*} [Field K] {σ₁ σ₂ σ₃ : K}
    (hσ : σ₁ + σ₂ + σ₃ = 0) :
    (∃ α, (dTwoOne σ₁ σ₂ σ₃ hσ).IsDTwoOneAlpha α) ↔ ¬(σ₁ = 0 ∧ σ₂ = 0 ∧ σ₃ = 0) := by
  constructor
  · rintro ⟨α, h⟩ ⟨rfl, rfl, rfl⟩
    exact not_isDTwoOneAlpha_dTwoOne_zero hσ α h
  · intro h
    by_cases h₂ : σ₂ = 0
    · subst h₂
      have h₁ : σ₁ ≠ 0 := fun h₁ => h ⟨h₁, rfl, by simpa [h₁] using hσ⟩
      exact ⟨-1, isDTwoOneAlpha_dTwoOne_neg_one hσ (mul_inv_cancel₀ h₁)⟩
    · exact ⟨_, isDTwoOneAlpha_dTwoOne hσ (mul_inv_cancel₀ h₂)⟩

end Published2.Links.LieSuper
