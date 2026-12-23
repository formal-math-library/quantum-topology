/-
The tensor product of 2-cocycles with values in hermitian lines.
-/
import Canon.Lemmas.GroupCohomology.HermitianLineIso
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The tensor product of 2-cocycles with values in hermitian lines

A frame of a family of hermitian lines and a 3-cocycle with values in the circle group give a
2-cocycle with values in these lines.  The tensor product of two 2-cocycles with values in
hermitian lines has the tensor products of their lines, and on pure tensors its isometries are the
products of the isometries of the factors; on the tensor product of two frames its values are the
products of the values of the factors, so that the passage to the class of the 3-cocycle of a
frame is multiplicative.

## Main statements

* `groupCohomology.HermitianLineCocycle.ofFrame`: the 2-cocycle of a frame of given lines and a
  3-cocycle with values in the circle group, with `frameValue_ofFrame`.
* `groupCohomology.HermitianLineCocycle.tensor`: the tensor product, with `tensor_θ_tmul` and
  `frameValue_tensor`.
-/

open scoped ComplexConjugate TensorProduct

namespace groupCohomology

namespace HermitianLineCocycle

variable {G : Type*} [Group G]

section CoordForm

variable {L₁ L₂ L₃ L₄ : Type*} [NormedAddCommGroup L₁] [InnerProductSpace ℂ L₁]
  [NormedAddCommGroup L₂] [InnerProductSpace ℂ L₂] [NormedAddCommGroup L₃]
  [InnerProductSpace ℂ L₃] [NormedAddCommGroup L₄] [InnerProductSpace ℂ L₄]

/-- The map `(a, b, c, d) ↦ s * ⟪e₁, a⟫ * conj ⟪e₂, b⟫ * ⟪e₃, c⟫ * conj ⟪e₄, d⟫` of four vectors,
linear in `a` and `c` and conjugate-linear in `b` and `d`. -/
noncomputable def coordForm (s : ℂ) (e₁ : L₁) (e₂ : L₂) (e₃ : L₃) (e₄ : L₄) :
    L₁ →ₗ[ℂ] L₂ →ₗ⋆[ℂ] L₃ →ₗ[ℂ] L₄ →ₗ⋆[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (RingHom.id ℂ) (starRingEnd ℂ)
    (fun a b => LinearMap.mk₂'ₛₗ (RingHom.id ℂ) (starRingEnd ℂ)
      (fun c d => s * inner ℂ e₁ a * conj (inner ℂ e₂ b) * inner ℂ e₃ c * conj (inner ℂ e₄ d))
      (by intros; simp only [inner_add_right]; ring)
      (by intros; simp only [inner_smul_right, RingHom.id_apply, smul_eq_mul]; ring)
      (by intros; simp only [inner_add_right, map_add]; ring)
      (by intros; simp only [inner_smul_right, map_mul, smul_eq_mul]; ring))
    (by intros; ext; simp [inner_add_right]; ring)
    (by intros; ext; simp [inner_smul_right]; ring)
    (by intros; ext; simp [inner_add_right]; ring)
    (by intros; ext; simp [inner_smul_right]; ring)

/-- The value of `coordForm s e₁ e₂ e₃ e₄` at `(a, b, c, d)` is `s * ⟪e₁, a⟫ * conj ⟪e₂, b⟫ * ⟪e₃,
c⟫ * conj ⟪e₄, d⟫`. -/
@[simp] theorem coordForm_apply (s : ℂ) (e₁ : L₁) (e₂ : L₂) (e₃ : L₃) (e₄ : L₄) (a : L₁) (b : L₂)
    (c : L₃) (d : L₄) :
    coordForm s e₁ e₂ e₃ e₄ a b c d =
      s * inner ℂ e₁ a * conj (inner ℂ e₂ b) * inner ℂ e₃ c * conj (inner ℂ e₄ d) :=
  rfl

end CoordForm

section Line

variable {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℂ L]

/-- In a hermitian line, the inner product of a unit vector with a vector has the norm of that
vector. -/
theorem norm_inner_of_finrank_eq_one (hL : Module.finrank ℂ L = 1) {e : L} (he : ‖e‖ = 1)
    (v : L) : ‖inner ℂ e v‖ = ‖v‖ := by
  conv_rhs => rw [← inner_smul_of_finrank_eq_one hL he v]
  rw [norm_smul, he, mul_one]

end Line

/-- The 2-cocycle with values in given hermitian lines `L x y` of a frame `e` of these lines and
a 3-cocycle `ω` with values in the circle group: in the coordinates of the frame, the map
`θ x y z` is the multiplication by `ω x y z`. -/
noncomputable def ofFrame (L : G → G → Type) [∀ x y, NormedAddCommGroup (L x y)]
    [∀ x y, InnerProductSpace ℂ (L x y)] (hL : ∀ x y, Module.finrank ℂ (L x y) = 1)
    (e : ∀ x y, L x y) (he : ∀ x y, ‖e x y‖ = 1) (ω : G → G → G → Circle)
    (hω : IsMulCocycle₃B ω) : HermitianLineCocycle G where
  K := L
  finrank_eq_one := hL
  θ x y z := coordForm (ω x y z) (e y z) (e (x * y) z) (e x (y * z)) (e x y)
  norm_θ x y z a b c d := by
    simp only [coordForm_apply, norm_mul, RCLike.norm_conj, Circle.norm_coe, one_mul,
      norm_inner_of_finrank_eq_one (hL _ _) (he _ _)]
  cocycle u hu x y z w := by
    have hc : ∀ a b, ‖inner ℂ (e a b) (u a b)‖ = 1 := fun a b => by
      rw [norm_inner_of_finrank_eq_one (hL a b) (he a b), hu]
    exact (ofMulCocycle₃ ω hω).cocycle (fun a b => inner ℂ (e a b) (u a b)) hc x y z w

/-- The frame `e` of the 2-cocycle `ofFrame L hL e he ω hω`. -/
def ofFrameFrame (L : G → G → Type) [∀ x y, NormedAddCommGroup (L x y)]
    [∀ x y, InnerProductSpace ℂ (L x y)] (hL : ∀ x y, Module.finrank ℂ (L x y) = 1)
    (e : ∀ x y, L x y) (he : ∀ x y, ‖e x y‖ = 1) (ω : G → G → G → Circle)
    (hω : IsMulCocycle₃B ω) : (ofFrame L hL e he ω hω).Frame :=
  ⟨e, he⟩

/-- On its frame `e`, the 2-cocycle `ofFrame L hL e he ω hω` takes the values of `ω`. -/
theorem frameValue_ofFrame (L : G → G → Type) [∀ x y, NormedAddCommGroup (L x y)]
    [∀ x y, InnerProductSpace ℂ (L x y)] (hL : ∀ x y, Module.finrank ℂ (L x y) = 1)
    (e : ∀ x y, L x y) (he : ∀ x y, ‖e x y‖ = 1) (ω : G → G → G → Circle)
    (hω : IsMulCocycle₃B ω) (x y z : G) :
    (ofFrame L hL e he ω hω).frameValue (ofFrameFrame L hL e he ω hω) x y z =
      Circle.toUnits (ω x y z) := by
  apply Units.ext
  show coordForm (ω x y z : ℂ) (e y z) (e (x * y) z) (e x (y * z)) (e x y) (e y z)
    (e (x * y) z) (e x (y * z)) (e x y) = ω x y z
  simp [inner_self_eq_norm_sq_to_K, he]

/-- The values of a 2-cocycle with values in hermitian lines on a frame, as elements of the
circle group. -/
noncomputable def circleValue (τ : HermitianLineCocycle G) (k : τ.Frame) (x y z : G) : Circle :=
  ⟨τ.frameValue k x y z, mem_sphere_zero_iff_norm.2 (τ.norm_frameValue k x y z)⟩

/-- The complex number underlying `circleValue` is the value `frameValue` of the cocycle on the
frame. -/
theorem coe_circleValue (τ : HermitianLineCocycle G) (k : τ.Frame) (x y z : G) :
    (τ.circleValue k x y z : ℂ) = τ.frameValue k x y z :=
  rfl

/-- The values of a 2-cocycle with values in hermitian lines on a frame form a 3-cocycle with values
in the circle group. -/
theorem isMulCocycle₃_circleValue (τ : HermitianLineCocycle G) (k : τ.Frame) :
    IsMulCocycle₃B (τ.circleValue k) := fun x y z w =>
  Circle.ext (congrArg (fun u : ℂˣ => (u : ℂ)) (τ.isMulCocycle₃_frameValue k x y z w))

/-- The tensor product of two 2-cocycles with values in hermitian lines: its lines are the tensor
products `K x y ⊗ K' x y` of the lines, and its maps `θ` are on pure tensors the products of the
maps `θ` of the factors (`tensor_θ_tmul`). -/
noncomputable def tensor (τ τ' : HermitianLineCocycle G) : HermitianLineCocycle G :=
  ofFrame (fun x y => τ.K x y ⊗[ℂ] τ'.K x y)
    (fun x y => by rw [Module.finrank_tensorProduct, τ.finrank_eq_one, τ'.finrank_eq_one])
    (fun x y => (Classical.choice τ.nonempty_frame).1 x y ⊗ₜ[ℂ]
      (Classical.choice τ'.nonempty_frame).1 x y)
    (fun x y => by
      rw [TensorProduct.norm_tmul, (Classical.choice τ.nonempty_frame).2,
        (Classical.choice τ'.nonempty_frame).2, mul_one])
    (τ.circleValue (Classical.choice τ.nonempty_frame) *
      τ'.circleValue (Classical.choice τ'.nonempty_frame))
    ((τ.isMulCocycle₃_circleValue _).mul (τ'.isMulCocycle₃_circleValue _))

/-- On pure tensors the maps `θ` of the tensor product of two 2-cocycles with values in hermitian
lines are the products of the maps `θ` of the factors. -/
theorem tensor_θ_tmul (τ τ' : HermitianLineCocycle G) (x y z : G) (a : τ.K y z)
    (a' : τ'.K y z) (b : τ.K (x * y) z) (b' : τ'.K (x * y) z) (c : τ.K x (y * z))
    (c' : τ'.K x (y * z)) (d : τ.K x y) (d' : τ'.K x y) :
    (τ.tensor τ').θ x y z (a ⊗ₜ[ℂ] a') (b ⊗ₜ[ℂ] b') (c ⊗ₜ[ℂ] c') (d ⊗ₜ[ℂ] d') =
      τ.θ x y z a b c d * τ'.θ x y z a' b' c' d' := by
  rw [τ.θ_eq_frameValue_mul (Classical.choice τ.nonempty_frame),
    τ'.θ_eq_frameValue_mul (Classical.choice τ'.nonempty_frame)]
  show ((τ.circleValue _ x y z * τ'.circleValue _ x y z : Circle) : ℂ) *
      inner ℂ (_ ⊗ₜ[ℂ] _) (a ⊗ₜ[ℂ] a') * conj (inner ℂ (_ ⊗ₜ[ℂ] _) (b ⊗ₜ[ℂ] b')) *
      inner ℂ (_ ⊗ₜ[ℂ] _) (c ⊗ₜ[ℂ] c') * conj (inner ℂ (_ ⊗ₜ[ℂ] _) (d ⊗ₜ[ℂ] d')) = _
  simp only [TensorProduct.inner_tmul, Circle.coe_mul, coe_circleValue, map_mul]
  ring

/-- The frame of the tensor product of two 2-cocycles with values in hermitian lines whose
vectors are the tensor products of the vectors of a frame of each. -/
def tensorFrame {τ τ' : HermitianLineCocycle G} (k : τ.Frame) (k' : τ'.Frame) :
    (τ.tensor τ').Frame :=
  ⟨fun x y => k.1 x y ⊗ₜ[ℂ] k'.1 x y, fun x y => by
    show ‖k.1 x y ⊗ₜ[ℂ] k'.1 x y‖ = 1
    rw [TensorProduct.norm_tmul, k.2, k'.2, mul_one]⟩

/-- The values of the tensor product of two 2-cocycles with values in hermitian lines on the
tensor product of two frames are the products of the values of the factors. -/
theorem frameValue_tensor {τ τ' : HermitianLineCocycle G} (k : τ.Frame) (k' : τ'.Frame)
    (x y z : G) :
    (τ.tensor τ').frameValue (tensorFrame k k') x y z =
      τ.frameValue k x y z * τ'.frameValue k' x y z :=
  Units.ext (tensor_θ_tmul τ τ' x y z _ _ _ _ _ _ _ _)

end HermitianLineCocycle

end groupCohomology
