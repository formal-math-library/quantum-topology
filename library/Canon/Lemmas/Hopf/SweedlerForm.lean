import Canon.Lemmas.Hopf.Sweedler
import Mathlib.RingTheory.Coalgebra.Convolution
import Mathlib.RingTheory.Coalgebra.TensorProduct

/-!
# A Hopf 2-cocycle of Sweedler's Hopf algebra

Sweedler's four-dimensional Hopf algebra `H₄` is not cocommutative, so the order of the two
tensor legs in the cocycle identity of a linear form `σ` on `H₄ ⊗ H₄` matters. This file works
out one form and its convolution inverse, by their values on the basis `1`, `g`, `x`, `g * x`.

The form is `σ(a ⊗ b) = f(a₁ b₁) f⁻¹(a₂) f⁻¹(b₂)` for the linear form `f` on `H₄` with
`f 1 = f g = f x = 1` and `f (g * x) = 0`, whose convolution inverse `f⁻¹` has the values
`1`, `1`, `-1`, `0`. The file does not depend on the definition of a Hopf 2-cocycle.

## Main results

* `Hopf.Sweedler.coboundaryForm_eq`: the formula `σ(a ⊗ b) = f(a₁ b₁) f⁻¹(a₂) f⁻¹(b₂)`.
* `Hopf.Sweedler.coboundaryForm_cocycle`: `σ(a₁ b₁ ⊗ c) σ(a₂ ⊗ b₂) = σ(a ⊗ b₁ c₁) σ(b₂ ⊗ c₂)`
  for all `a`, `b`, `c`.
* `Hopf.Sweedler.coboundaryForm_convMul_inv`, `Hopf.Sweedler.coboundaryFormInv_convMul`: the
  second form is the inverse of `σ` for the convolution product.
* `Hopf.Sweedler.coboundaryForm_exchanged_g_x_x`: with the legs exchanged the identity fails for
  `σ` at `(g, x, x)`, where the two sides are `0` and `-1`.
* `Hopf.Sweedler.coboundaryFormInv_cocycle_g_x_x`: the inverse fails the identity at
  `(g, x, x)`, where the two sides are `2` and `3`.
-/

open TensorProduct

namespace Hopf.Sweedler

variable {R : Type*} [CommRing R]

/-- A property of the elements of Sweedler's algebra holds for all of them as soon as it holds
for `1`, `g`, `x` and `g * x` and is preserved by sums and by scalar multiples. -/
theorem induction_linear {p : Sweedler R → Prop} (h1 : p 1) (hg : p g) (hx : p x) (hgx : p gx)
    (hadd : ∀ a b, p a → p b → p (a + b)) (hsmul : ∀ (r : R) a, p a → p (r • a))
    (a : Sweedler R) : p a := by
  rw [eq_sum a]
  exact hadd _ _ (hadd _ _ (hadd _ _ (hsmul _ _ h1) (hsmul _ _ hg)) (hsmul _ _ hx))
    (hsmul _ _ hgx)

variable (R)

/-- The linear form `f` on `H₄` with `f 1 = f g = f x = 1` and `f (g * x) = 0`. -/
def gaugeForm : Sweedler R →ₗ[R] R := coeffOneLin + coeffGLin + coeffXLin

/-- The linear form on `H₄` with the values `1`, `1`, `-1`, `0` on `1`, `g`, `x`, `g * x`,
the convolution inverse of `gaugeForm`. -/
def gaugeFormInv : Sweedler R →ₗ[R] R := coeffOneLin + coeffGLin - coeffXLin

/-- The linear form `σ` on `H₄ ⊗ H₄` with `σ(a ⊗ b) = ε(a) ε(b)` for `a`, `b` among `1`, `g`,
with `σ(g ⊗ x) = σ(x ⊗ g) = σ(x ⊗ x) = σ(g x ⊗ g) = -1` and `σ(g ⊗ g x) = 1`, and with the
value `0` on the other pairs of basis vectors. -/
def coboundaryForm : Sweedler R ⊗[R] Sweedler R →ₗ[R] R :=
  tensorCoeff (coeffOneLin + coeffGLin) (coeffOneLin + coeffGLin)
    - tensorCoeff coeffGLin coeffXLin + tensorCoeff coeffGLin coeffGXLin
    - tensorCoeff coeffXLin coeffGLin - tensorCoeff coeffXLin coeffXLin
    - tensorCoeff coeffGXLin coeffGLin

/-- The linear form `τ` on `H₄ ⊗ H₄` with `τ(a ⊗ b) = ε(a) ε(b)` for `a`, `b` among `1`, `g`,
with `τ(g ⊗ x) = τ(x ⊗ g) = τ(x ⊗ x) = τ(g x ⊗ g) = τ(g x ⊗ x) = 1` and
`τ(g ⊗ g x) = τ(x ⊗ g x) = -1`, and with the value `0` on the other pairs of basis vectors. -/
def coboundaryFormInv : Sweedler R ⊗[R] Sweedler R →ₗ[R] R :=
  tensorCoeff (coeffOneLin + coeffGLin) (coeffOneLin + coeffGLin)
    + tensorCoeff coeffGLin coeffXLin - tensorCoeff coeffGLin coeffGXLin
    + tensorCoeff coeffXLin coeffGLin + tensorCoeff coeffXLin coeffXLin
    - tensorCoeff coeffXLin coeffGXLin
    + tensorCoeff coeffGXLin coeffGLin + tensorCoeff coeffGXLin coeffXLin

variable {R}

/-- The form `σ` in coordinates. -/
theorem coboundaryForm_tmul (a b : Sweedler R) :
    coboundaryForm R (a ⊗ₜ[R] b) = (a.coeffOne + a.coeffG) * (b.coeffOne + b.coeffG)
      - a.coeffG * b.coeffX + a.coeffG * b.coeffGX - a.coeffX * b.coeffG - a.coeffX * b.coeffX
      - a.coeffGX * b.coeffG := by
  simp [coboundaryForm]

/-- The form `τ` in coordinates. -/
theorem coboundaryFormInv_tmul (a b : Sweedler R) :
    coboundaryFormInv R (a ⊗ₜ[R] b) = (a.coeffOne + a.coeffG) * (b.coeffOne + b.coeffG)
      + a.coeffG * b.coeffX - a.coeffG * b.coeffGX + a.coeffX * b.coeffG + a.coeffX * b.coeffX
      - a.coeffX * b.coeffGX + a.coeffGX * b.coeffG + a.coeffGX * b.coeffX := by
  simp [coboundaryFormInv]

/-- The convolution product of `gaugeForm` and `gaugeFormInv` is the unit `ε`. -/
theorem gaugeForm_convMul_inv :
    WithConv.toConv (gaugeForm R) * WithConv.toConv (gaugeFormInv R) = 1 := by
  ext <;> simp [LinearMap.convMul_apply, gaugeForm, gaugeFormInv,
    Algebra.TensorProduct.one_def]

/-- The convolution product of `gaugeFormInv` and `gaugeForm` is the unit `ε`. -/
theorem gaugeFormInv_convMul :
    WithConv.toConv (gaugeFormInv R) * WithConv.toConv (gaugeForm R) = 1 := by
  ext <;> simp [LinearMap.convMul_apply, gaugeForm, gaugeFormInv,
    Algebra.TensorProduct.one_def]

/-- The form `σ` is `a ⊗ b ↦ f(a₁ b₁) f⁻¹(a₂) f⁻¹(b₂)` for `f = gaugeForm`. -/
theorem coboundaryForm_eq :
    coboundaryForm R = LinearMap.mul' R R ∘ₗ
      TensorProduct.map (gaugeForm R ∘ₗ LinearMap.mul' R (Sweedler R))
        (tensorCoeff (gaugeFormInv R) (gaugeFormInv R)) ∘ₗ
      (tensorTensorTensorComm R (Sweedler R) (Sweedler R) (Sweedler R)
        (Sweedler R)).toLinearMap ∘ₗ
      TensorProduct.map Coalgebra.comul Coalgebra.comul := by
  ext <;> simp [coboundaryForm_tmul, gaugeForm, gaugeFormInv, Algebra.TensorProduct.one_def,
    add_tmul, tmul_add]

/-- The form `σ` is normalized on the left: `σ(1 ⊗ a) = ε(a)`. -/
theorem coboundaryForm_one_tmul (a : Sweedler R) :
    coboundaryForm R (1 ⊗ₜ[R] a) = Coalgebra.counit (R := R) a := by
  simp [coboundaryForm_tmul]

/-- The form `σ` is normalized on the right: `σ(a ⊗ 1) = ε(a)`. -/
theorem coboundaryForm_tmul_one (a : Sweedler R) :
    coboundaryForm R (a ⊗ₜ[R] 1) = Coalgebra.counit (R := R) a := by
  simp [coboundaryForm_tmul]

/-- The form `τ` is normalized on the left: `τ(1 ⊗ a) = ε(a)`. -/
theorem coboundaryFormInv_one_tmul (a : Sweedler R) :
    coboundaryFormInv R (1 ⊗ₜ[R] a) = Coalgebra.counit (R := R) a := by
  simp [coboundaryFormInv_tmul]

/-- The form `τ` is normalized on the right: `τ(a ⊗ 1) = ε(a)`. -/
theorem coboundaryFormInv_tmul_one (a : Sweedler R) :
    coboundaryFormInv R (a ⊗ₜ[R] 1) = Coalgebra.counit (R := R) a := by
  simp [coboundaryFormInv_tmul]

/-- The convolution product `σ ∗ τ` is the unit `ε ⊗ ε`. -/
theorem coboundaryForm_convMul_inv :
    WithConv.toConv (coboundaryForm R) * WithConv.toConv (coboundaryFormInv R) = 1 := by
  ext <;> simp [LinearMap.convMul_apply, coboundaryForm_tmul, coboundaryFormInv_tmul,
    Algebra.TensorProduct.one_def, add_tmul, tmul_add]

/-- The convolution product `τ ∗ σ` is the unit `ε ⊗ ε`. -/
theorem coboundaryFormInv_convMul :
    WithConv.toConv (coboundaryFormInv R) * WithConv.toConv (coboundaryForm R) = 1 := by
  ext <;> simp [LinearMap.convMul_apply, coboundaryForm_tmul, coboundaryFormInv_tmul,
    Algebra.TensorProduct.one_def, add_tmul, tmul_add]

/-- The identity `σ(a₁ b₁ ⊗ c) σ(a₂ ⊗ b₂) = σ(a ⊗ b₁ c₁) σ(b₂ ⊗ c₂)` for a form `σ` on
`H₄ ⊗ H₄` at three elements. -/
def CocycleAt (σ : Sweedler R ⊗[R] Sweedler R →ₗ[R] R) (a b c : Sweedler R) : Prop :=
  LinearMap.mul' R R
      (TensorProduct.map (σ ∘ₗ (TensorProduct.mk R _ _).flip c ∘ₗ LinearMap.mul' R _) σ
        (tensorTensorTensorComm R _ _ _ _
          (Coalgebra.comul (R := R) a ⊗ₜ[R] Coalgebra.comul (R := R) b))) =
    LinearMap.mul' R R
      (TensorProduct.map (σ ∘ₗ TensorProduct.mk R _ _ a ∘ₗ LinearMap.mul' R _) σ
        (tensorTensorTensorComm R _ _ _ _
          (Coalgebra.comul (R := R) b ⊗ₜ[R] Coalgebra.comul (R := R) c)))

/-- The cocycle identity is additive in the first element. -/
theorem CocycleAt.add_left {σ : Sweedler R ⊗[R] Sweedler R →ₗ[R] R} {a a' b c : Sweedler R}
    (h : CocycleAt σ a b c) (h' : CocycleAt σ a' b c) : CocycleAt σ (a + a') b c := by
  simp only [CocycleAt] at h h' ⊢
  simp only [map_add, add_tmul, LinearMap.add_comp, LinearMap.comp_add,
    TensorProduct.map_add_left, LinearMap.add_apply, h, h']

/-- The cocycle identity is homogeneous in the first element. -/
theorem CocycleAt.smul_left {σ : Sweedler R ⊗[R] Sweedler R →ₗ[R] R} {a b c : Sweedler R}
    (r : R) (h : CocycleAt σ a b c) : CocycleAt σ (r • a) b c := by
  simp only [CocycleAt] at h ⊢
  simp only [map_smul, ← smul_tmul', LinearMap.smul_comp, LinearMap.comp_smul,
    TensorProduct.map_smul_left, LinearMap.smul_apply, h]

/-- The cocycle identity is additive in the second element. -/
theorem CocycleAt.add_middle {σ : Sweedler R ⊗[R] Sweedler R →ₗ[R] R} {a b b' c : Sweedler R}
    (h : CocycleAt σ a b c) (h' : CocycleAt σ a b' c) : CocycleAt σ a (b + b') c := by
  simp only [CocycleAt] at h h' ⊢
  simp only [map_add, tmul_add, add_tmul, h, h']

/-- The cocycle identity is homogeneous in the second element. -/
theorem CocycleAt.smul_middle {σ : Sweedler R ⊗[R] Sweedler R →ₗ[R] R} {a b c : Sweedler R}
    (r : R) (h : CocycleAt σ a b c) : CocycleAt σ a (r • b) c := by
  simp only [CocycleAt] at h ⊢
  simp only [map_smul, tmul_smul, ← smul_tmul', h]

/-- The cocycle identity is additive in the third element. -/
theorem CocycleAt.add_right {σ : Sweedler R ⊗[R] Sweedler R →ₗ[R] R} {a b c c' : Sweedler R}
    (h : CocycleAt σ a b c) (h' : CocycleAt σ a b c') : CocycleAt σ a b (c + c') := by
  simp only [CocycleAt] at h h' ⊢
  simp only [map_add, tmul_add, LinearMap.add_comp, LinearMap.comp_add,
    TensorProduct.map_add_left, LinearMap.add_apply, h, h']

/-- The cocycle identity is homogeneous in the third element. -/
theorem CocycleAt.smul_right {σ : Sweedler R ⊗[R] Sweedler R →ₗ[R] R} {a b c : Sweedler R}
    (r : R) (h : CocycleAt σ a b c) : CocycleAt σ a b (r • c) := by
  simp only [CocycleAt] at h ⊢
  simp only [map_smul, tmul_smul, LinearMap.smul_comp, LinearMap.comp_smul,
    TensorProduct.map_smul_left, LinearMap.smul_apply, h]

/-- A form on `H₄ ⊗ H₄` satisfies the cocycle identity at all elements as soon as it does at
the triples of basis vectors. -/
theorem cocycleAt_of_basis {σ : Sweedler R ⊗[R] Sweedler R →ₗ[R] R}
    (h : ∀ a ∈ ({1, g, x, gx} : Set (Sweedler R)), ∀ b ∈ ({1, g, x, gx} : Set (Sweedler R)),
      ∀ c ∈ ({1, g, x, gx} : Set (Sweedler R)), CocycleAt σ a b c)
    (a b c : Sweedler R) : CocycleAt σ a b c := by
  have hc : ∀ a ∈ ({1, g, x, gx} : Set (Sweedler R)),
      ∀ b ∈ ({1, g, x, gx} : Set (Sweedler R)), ∀ c, CocycleAt σ a b c := fun a ha b hb c =>
    induction_linear (h a ha b hb 1 (by simp)) (h a ha b hb g (by simp)) (h a ha b hb x (by simp))
      (h a ha b hb gx (by simp)) (fun _ _ => CocycleAt.add_right)
      (fun r _ => CocycleAt.smul_right r) c
  have hb : ∀ a ∈ ({1, g, x, gx} : Set (Sweedler R)), ∀ b c, CocycleAt σ a b c := fun a ha b c =>
    induction_linear (p := fun b => CocycleAt σ a b c) (hc a ha 1 (by simp) c)
      (hc a ha g (by simp) c) (hc a ha x (by simp) c) (hc a ha gx (by simp) c)
      (fun _ _ => CocycleAt.add_middle) (fun r _ => CocycleAt.smul_middle r) b
  exact induction_linear (p := fun a => CocycleAt σ a b c) (hb 1 (by simp) b c)
    (hb g (by simp) b c) (hb x (by simp) b c) (hb gx (by simp) b c)
    (fun _ _ => CocycleAt.add_left) (fun r _ => CocycleAt.smul_left r) a

/-- The form `σ` satisfies `σ(a₁ b₁ ⊗ c) σ(a₂ ⊗ b₂) = σ(a ⊗ b₁ c₁) σ(b₂ ⊗ c₂)` for all
elements of Sweedler's algebra. -/
theorem coboundaryForm_cocycle (a b c : Sweedler R) :
    LinearMap.mul' R R
      (TensorProduct.map (coboundaryForm R ∘ₗ (TensorProduct.mk R _ _).flip c ∘ₗ
          LinearMap.mul' R _) (coboundaryForm R)
        (tensorTensorTensorComm R _ _ _ _
          (Coalgebra.comul (R := R) a ⊗ₜ[R] Coalgebra.comul (R := R) b))) =
    LinearMap.mul' R R
      (TensorProduct.map (coboundaryForm R ∘ₗ TensorProduct.mk R _ _ a ∘ₗ LinearMap.mul' R _)
        (coboundaryForm R)
        (tensorTensorTensorComm R _ _ _ _
          (Coalgebra.comul (R := R) b ⊗ₜ[R] Coalgebra.comul (R := R) c))) := by
  refine cocycleAt_of_basis (σ := coboundaryForm R) ?_ a b c
  intro a ha b hb c hc
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb hc
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl | rfl <;>
    simp [CocycleAt, coboundaryForm_tmul, Algebra.TensorProduct.one_def, add_tmul, tmul_add]

/-- With the two tensor legs exchanged the identity fails for `σ` at `(g, x, x)`: there
`σ(a₁ ⊗ b₁) σ(a₂ b₂ ⊗ c)` is `0` and `σ(b₁ ⊗ c₁) σ(a ⊗ b₂ c₂)` is `-1`. -/
theorem coboundaryForm_exchanged_g_x_x :
    LinearMap.mul' R R
      (TensorProduct.map (coboundaryForm R)
        (coboundaryForm R ∘ₗ (TensorProduct.mk R _ _).flip (x : Sweedler R) ∘ₗ
          LinearMap.mul' R _)
        (tensorTensorTensorComm R _ _ _ _
          (Coalgebra.comul (R := R) (g : Sweedler R) ⊗ₜ[R]
            Coalgebra.comul (R := R) (x : Sweedler R)))) = 0 ∧
    LinearMap.mul' R R
      (TensorProduct.map (coboundaryForm R)
        (coboundaryForm R ∘ₗ TensorProduct.mk R _ _ (g : Sweedler R) ∘ₗ LinearMap.mul' R _)
        (tensorTensorTensorComm R _ _ _ _
          (Coalgebra.comul (R := R) (x : Sweedler R) ⊗ₜ[R]
            Coalgebra.comul (R := R) (x : Sweedler R)))) = -1 := by
  constructor <;> simp [coboundaryForm_tmul, add_tmul, tmul_add]

/-- The inverse `τ` fails the cocycle identity at `(g, x, x)`: there
`τ(a₁ b₁ ⊗ c) τ(a₂ ⊗ b₂)` is `2` and `τ(a ⊗ b₁ c₁) τ(b₂ ⊗ c₂)` is `3`. -/
theorem coboundaryFormInv_cocycle_g_x_x :
    LinearMap.mul' R R
      (TensorProduct.map (coboundaryFormInv R ∘ₗ (TensorProduct.mk R _ _).flip (x : Sweedler R) ∘ₗ
          LinearMap.mul' R _) (coboundaryFormInv R)
        (tensorTensorTensorComm R _ _ _ _
          (Coalgebra.comul (R := R) (g : Sweedler R) ⊗ₜ[R]
            Coalgebra.comul (R := R) (x : Sweedler R)))) = 2 ∧
    LinearMap.mul' R R
      (TensorProduct.map (coboundaryFormInv R ∘ₗ TensorProduct.mk R _ _ (g : Sweedler R) ∘ₗ
          LinearMap.mul' R _) (coboundaryFormInv R)
        (tensorTensorTensorComm R _ _ _ _
          (Coalgebra.comul (R := R) (x : Sweedler R) ⊗ₜ[R]
            Coalgebra.comul (R := R) (x : Sweedler R)))) = 3 := by
  constructor <;> simp [coboundaryFormInv_tmul, add_tmul, tmul_add] <;> norm_num

end Hopf.Sweedler
