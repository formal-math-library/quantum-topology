/-
Lemmas on pivotal elements of a Hopf algebra and on the quantum trace and the quantum dimension
of its representations.
-/
import Canon.Hopf.QuantumTrace
import Canon.Lemmas.Hopf.Adjoint
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.HopfAlgebra.Convolution

/-!
# Quantum trace and quantum dimension: first properties

`Hopf.quantumTraceB ρ g f = Tr (ρ g ∘ f)` and `Hopf.quantumDim ρ g = Tr (ρ g)`.

* linearity in `f`; at `g = 1` the quantum trace is the trace and the quantum dimension is the rank;
* cyclicity against maps commuting with `ρ g`;
* for a pivotal `g`: the twisted cyclicity `tr_q (ρ a ∘ f) = tr_q (f ∘ ρ (S (S a)))` and the
  invariance of the quantum character `x ↦ tr_q (ρ x)` under the adjoint action;
* invariance under isomorphisms of representations;
* the matrix form.
-/

open HopfAlgebra

namespace Hopf

/-!
### Pivotal elements

For a Hopf algebra `A` over `R` with antipode `S` and a pivotal element `g` (group-like, with
`S (S x) = g * x * S g`):

* `g` is a unit with inverse `S g`, and `S (S x) * g = g * x`;
* the antipode is bijective;
* `1` is pivotal exactly when the antipode is an involution;
* the product of a pivotal element with a central group-like element is pivotal, and the quotient
  `g * S h` of two pivotal elements is central and group-like.
-/

section Pivotal

variable {R A : Type*} [CommSemiring R] [Semiring A] [HopfAlgebra R A]

namespace IsPivotalElem

variable {g h : A}

/-- The antipode of a pivotal element is a left inverse of it. -/
theorem antipode_mul_cancel (hg : IsPivotalElem R g) : antipode R g * g = 1 :=
  hg.isGroupLikeElem.antipode_mul_cancel

/-- The antipode of a pivotal element is a right inverse of it. -/
theorem mul_antipode_cancel (hg : IsPivotalElem R g) : g * antipode R g = 1 :=
  hg.isGroupLikeElem.mul_antipode_cancel

/-- A pivotal element is a unit. -/
theorem isUnit (hg : IsPivotalElem R g) : IsUnit g :=
  hg.isGroupLikeElem.isUnit

/-- The counit of a pivotal element is `1`. -/
theorem counit_eq_one (hg : IsPivotalElem R g) : Coalgebra.counit (R := R) g = 1 :=
  hg.isGroupLikeElem.counit_eq_one

/-- The coproduct of a pivotal element `g` is `g ⊗ g`. -/
theorem comul_eq_tmul_self (hg : IsPivotalElem R g) : Coalgebra.comul (R := R) g = g ⊗ₜ g :=
  hg.isGroupLikeElem.comul_eq_tmul_self

/-- Inverse-free form of the pivotal law: `S (S x) * g = g * x`. -/
theorem antipode_antipode_mul (hg : IsPivotalElem R g) (x : A) :
    antipode R (antipode R x) * g = g * x := by
  rw [hg.antipode_antipode x, mul_assoc, hg.antipode_mul_cancel, mul_one]

/-- Conjugating back by the inverse: `S g * S (S x) * g = x`. -/
theorem antipode_mul_antipode_antipode_mul (hg : IsPivotalElem R g) (x : A) :
    antipode R g * antipode R (antipode R x) * g = x := by
  rw [mul_assoc, hg.antipode_antipode_mul, ← mul_assoc, hg.antipode_mul_cancel, one_mul]

/-- The square of the antipode fixes a pivotal element. -/
theorem antipode_antipode_self (hg : IsPivotalElem R g) : antipode R (antipode R g) = g :=
  hg.isGroupLikeElem.antipode_antipode

/-- In the presence of a pivotal element the square of the antipode is injective. -/
theorem antipode_antipode_injective (hg : IsPivotalElem R g) :
    Function.Injective fun x : A => antipode R (antipode R x) := by
  intro x y hxy
  have := congrArg (fun z => antipode R g * z * g) hxy
  simpa [hg.antipode_mul_antipode_antipode_mul] using this

/-- In the presence of a pivotal element the square of the antipode is surjective. -/
theorem antipode_antipode_surjective (hg : IsPivotalElem R g) :
    Function.Surjective fun x : A => antipode R (antipode R x) := by
  intro y
  refine ⟨antipode R g * y * g, ?_⟩
  simp only [hg.antipode_antipode]
  rw [← mul_assoc, ← mul_assoc, hg.mul_antipode_cancel, one_mul, mul_assoc,
    hg.mul_antipode_cancel, mul_one]

/-- A Hopf algebra with a pivotal element has a bijective antipode. -/
theorem antipode_bijective (hg : IsPivotalElem R g) : Function.Bijective (antipode R (A := A)) :=
  ⟨Function.Injective.of_comp hg.antipode_antipode_injective,
    Function.Surjective.of_comp hg.antipode_antipode_surjective⟩

/-- The product of a pivotal element with a central group-like element is pivotal. -/
theorem mul_of_central (hg : IsPivotalElem R g) (hh : IsGroupLikeElem R h)
    (hc : ∀ x : A, h * x = x * h) : IsPivotalElem R (g * h) where
  isGroupLikeElem := hg.isGroupLikeElem.mul hh
  antipode_antipode x := by
    rw [antipode_mul_antidistrib, hg.antipode_antipode x]
    calc g * x * antipode R g
        = g * (x * (h * antipode R h)) * antipode R g := by
          rw [hh.mul_antipode_cancel, mul_one]
      _ = g * (h * x * antipode R h) * antipode R g := by
          rw [← mul_assoc x h, ← hc x]
      _ = g * h * x * (antipode R h * antipode R g) := by simp only [mul_assoc]

end IsPivotalElem

/-- The unit is pivotal exactly when the antipode is an involution. -/
theorem isPivotalElem_one_iff :
    IsPivotalElem R (1 : A) ↔ ∀ x : A, antipode R (antipode R x) = x := by
  constructor
  · intro h x
    simpa using h.antipode_antipode x
  · intro h
    exact ⟨.one, fun x => by simp [h x]⟩

/-- A group-like element of a Hopf algebra with involutive antipode is pivotal exactly when it is
central. -/
theorem isPivotalElem_iff_central_of_involutive
    (hS : ∀ x : A, antipode R (antipode R x) = x) {g : A} (hg : IsGroupLikeElem R g) :
    IsPivotalElem R g ↔ ∀ x : A, g * x = x * g := by
  constructor
  · intro h x
    rw [← h.antipode_antipode_mul x, hS]
  · intro h
    refine ⟨hg, fun x => ?_⟩
    rw [hS, h x, mul_assoc, hg.mul_antipode_cancel, mul_one]

/-- For a unit `g`, being pivotal reads: `g` is group-like and `S (S x) = g * x * g⁻¹`. -/
theorem isPivotalElem_units_iff (g : Aˣ) :
    IsPivotalElem R (g : A) ↔
      IsGroupLikeElem R (g : A) ∧ ∀ x : A, antipode R (antipode R x) = g * x * ↑g⁻¹ := by
  have key : IsGroupLikeElem R (g : A) → antipode R (g : A) = ↑g⁻¹ := fun hg =>
    Units.eq_inv_of_mul_eq_one_left hg.mul_antipode_cancel
  constructor
  · intro h
    exact ⟨h.isGroupLikeElem, fun x => by rw [h.antipode_antipode x, key h.isGroupLikeElem]⟩
  · rintro ⟨hg, h⟩
    exact ⟨hg, fun x => by rw [h x, key hg]⟩

end Pivotal

/-! ### Quantum trace and quantum dimension -/

section Basic

variable {R A V : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [AddCommMonoid V]
  [Module R V] [Module.Free R V] [Module.Finite R V]

/-- The quantum trace unfolded. -/
theorem quantumTrace_def (ρ : A →ₐ[R] Module.End R V) (g : A) (f : Module.End R V) :
    quantumTraceB ρ g f = LinearMap.trace R V (ρ g ∘ₗ f) := rfl

/-- The quantum dimension is the trace of the action of `g`. -/
theorem quantumDim_eq_trace (ρ : A →ₐ[R] Module.End R V) (g : A) :
    quantumDim ρ g = LinearMap.trace R V (ρ g) := by
  simp [quantumDim, quantumTraceB]

/-- The quantum trace is additive in the endomorphism. -/
theorem quantumTrace_add (ρ : A →ₐ[R] Module.End R V) (g : A) (f f' : Module.End R V) :
    quantumTraceB ρ g (f + f') = quantumTraceB ρ g f + quantumTraceB ρ g f' := by
  simp [quantumTraceB, LinearMap.comp_add]

/-- The quantum trace is homogeneous in the endomorphism. -/
theorem quantumTrace_smul (ρ : A →ₐ[R] Module.End R V) (g : A) (c : R) (f : Module.End R V) :
    quantumTraceB ρ g (c • f) = c * quantumTraceB ρ g f := by
  simp [quantumTraceB, LinearMap.comp_smul]

/-- At `g = 1` the quantum trace is the ordinary trace. -/
theorem quantumTrace_one_left (ρ : A →ₐ[R] Module.End R V) (f : Module.End R V) :
    quantumTraceB ρ 1 f = LinearMap.trace R V f := by
  simp [quantumTraceB, Module.End.one_eq_id]

/-- Cyclicity: the quantum trace of a composite does not depend on the order of the factors when
one of them commutes with the action of `g`. -/
theorem quantumTrace_comp_comm (ρ : A →ₐ[R] Module.End R V) (g : A) (f h : Module.End R V)
    (hh : h ∘ₗ ρ g = ρ g ∘ₗ h) :
    quantumTraceB ρ g (f ∘ₗ h) = quantumTraceB ρ g (h ∘ₗ f) := by
  unfold quantumTraceB
  calc LinearMap.trace R V (ρ g ∘ₗ f ∘ₗ h)
      = LinearMap.trace R V ((ρ g ∘ₗ f) * h) := by rw [Module.End.mul_eq_comp, LinearMap.comp_assoc]
    _ = LinearMap.trace R V (h * (ρ g ∘ₗ f)) := LinearMap.trace_mul_comm R _ _
    _ = LinearMap.trace R V (ρ g ∘ₗ h ∘ₗ f) := by
        rw [Module.End.mul_eq_comp, ← LinearMap.comp_assoc, hh, LinearMap.comp_assoc]

end Basic

section Pivotal

variable {R A V : Type*} [CommSemiring R] [Semiring A] [HopfAlgebra R A] [AddCommMonoid V]
  [Module R V] [Module.Free R V] [Module.Finite R V]

/-- Twisted cyclicity of the quantum trace at a pivotal element: moving `ρ a` from the left of
`f` to its right applies the square of the antipode to `a`. -/
theorem IsPivotalElem.quantumTrace_rep_comp {g : A} (hg : IsPivotalElem R g)
    (ρ : A →ₐ[R] Module.End R V) (a : A) (f : Module.End R V) :
    quantumTraceB ρ g (ρ a ∘ₗ f) = quantumTraceB ρ g (f ∘ₗ ρ (antipode R (antipode R a))) := by
  simp only [quantumTrace_def, ← Module.End.mul_eq_comp]
  calc LinearMap.trace R V (ρ g * (ρ a * f))
      = LinearMap.trace R V (ρ (antipode R (antipode R a)) * (ρ g * f)) := by
        rw [← mul_assoc, ← map_mul ρ, ← hg.antipode_antipode_mul a, map_mul ρ, mul_assoc]
    _ = LinearMap.trace R V ((ρ g * f) * ρ (antipode R (antipode R a))) :=
        LinearMap.trace_mul_comm R _ _
    _ = LinearMap.trace R V (ρ g * (f * ρ (antipode R (antipode R a)))) := by rw [mul_assoc]

/-- The quantum trace at a pivotal element kills `x * y - y * S (S x)`. -/
theorem IsPivotalElem.quantumTrace_rep_mul {g : A} (hg : IsPivotalElem R g)
    (ρ : A →ₐ[R] Module.End R V) (x y : A) :
    quantumTraceB ρ g (ρ (x * y)) = quantumTraceB ρ g (ρ (y * antipode R (antipode R x))) := by
  rw [map_mul, Module.End.mul_eq_comp, hg.quantumTrace_rep_comp, ← Module.End.mul_eq_comp,
    ← map_mul]

/-- The quantum character at `x` is the quantum trace of the action of `x`. -/
theorem quantumCharacter_apply (ρ : A →ₐ[R] Module.End R V) (g x : A) :
    quantumCharacter ρ g x = quantumTraceB ρ g (ρ x) := by
  simp [quantumCharacter, quantumTrace_def, Module.End.mul_eq_comp]

/-- The quantum character at `x` is the trace of the action of `g * x`. -/
theorem quantumCharacter_apply' (ρ : A →ₐ[R] Module.End R V) (g x : A) :
    quantumCharacter ρ g x = LinearMap.trace R V (ρ (g * x)) := rfl

/-- The value of the quantum character at `1` is the quantum dimension. -/
theorem quantumCharacter_one (ρ : A →ₐ[R] Module.End R V) (g : A) :
    quantumCharacter ρ g 1 = quantumDim ρ g := by
  rw [quantumCharacter_apply, map_one, quantumDim, Module.End.one_eq_id]

/-- The quantum character at a pivotal element kills `x * y - y * S (S x)`. -/
theorem IsPivotalElem.quantumCharacter_mul {g : A} (hg : IsPivotalElem R g)
    (ρ : A →ₐ[R] Module.End R V) (x y : A) :
    quantumCharacter ρ g (x * y) = quantumCharacter ρ g (y * antipode R (antipode R x)) := by
  rw [quantumCharacter_apply, quantumCharacter_apply, hg.quantumTrace_rep_mul]

/-- Invariance of the quantum trace at a pivotal element under the adjoint action:
`tr_q (x ▷ y) = ε x * tr_q y`, where `x ▷ y = ∑ x₁ * y * S x₂`. -/
theorem IsPivotalElem.isAdInvariant_quantumCharacter {g : A} (hg : IsPivotalElem R g)
    (ρ : A →ₐ[R] Module.End R V) : IsAdInvariant R (quantumCharacter ρ g) := by
  intro x y
  -- `tr_q (a * y * S b) = tr_q (y * S (S a * b))` on pure tensors
  have h1 : quantumCharacter ρ g ∘ₗ adjointAux R y =
      (quantumCharacter ρ g ∘ₗ LinearMap.mulLeft R y ∘ₗ antipode R) ∘ₗ
        (LinearMap.mul' R A ∘ₗ (antipode R).rTensor A) := by
    ext a b
    simp only [TensorProduct.AlgebraTensorModule.curry_apply, TensorProduct.curry_apply,
      LinearMap.coe_restrictScalars, LinearMap.coe_comp, Function.comp_apply, adjointAux_tmul,
      LinearMap.rTensor_tmul, LinearMap.mul'_apply, LinearMap.mulLeft_apply]
    rw [mul_assoc, hg.quantumCharacter_mul, antipode_mul_antidistrib, mul_assoc]
  rw [adjoint_apply, ← LinearMap.comp_apply, h1]
  simp only [LinearMap.coe_comp, Function.comp_apply, mul_antipode_rTensor_comul_apply,
    LinearMap.mulLeft_apply]
  simp [Algebra.algebraMap_eq_smul_one]

end Pivotal

section Iso

variable {R A V W : Type*} [CommRing R] [Semiring A] [Algebra R A] [AddCommGroup V]
  [Module R V] [Module.Free R V] [Module.Finite R V] [AddCommGroup W]
  [Module R W] [Module.Free R W] [Module.Finite R W]

/-- Isomorphic representations have the same quantum traces: if `e` intertwines `ρ` and `σ`, the
quantum trace of the conjugate `e ∘ f ∘ e⁻¹` in `σ` is that of `f` in `ρ`. -/
theorem quantumTrace_conj (ρ : A →ₐ[R] Module.End R V) (σ : A →ₐ[R] Module.End R W)
    (e : V ≃ₗ[R] W) (he : ∀ a, e.toLinearMap ∘ₗ ρ a = σ a ∘ₗ e.toLinearMap) (g : A)
    (f : Module.End R V) :
    quantumTraceB σ g (e.conj f) = quantumTraceB ρ g f := by
  have h : σ g ∘ₗ e.conj f = e.conj (ρ g ∘ₗ f) := by
    ext w
    have := LinearMap.congr_fun (he g) (f (e.symm w))
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply] at this
    simp [LinearEquiv.conj_apply, this]
  rw [quantumTraceB, h, LinearMap.trace_conj', quantumTraceB]

/-- Isomorphic representations have the same quantum dimension. -/
theorem quantumDim_congr (ρ : A →ₐ[R] Module.End R V) (σ : A →ₐ[R] Module.End R W)
    (e : V ≃ₗ[R] W) (he : ∀ a, e.toLinearMap ∘ₗ ρ a = σ a ∘ₗ e.toLinearMap) (g : A) :
    quantumDim σ g = quantumDim ρ g := by
  have := quantumTrace_conj ρ σ e he g LinearMap.id
  simpa [quantumDim, LinearEquiv.conj_apply] using this

/-- At `g = 1` the quantum dimension is the rank of the module. -/
theorem quantumDim_one (ρ : A →ₐ[R] Module.End R V) :
    quantumDim ρ 1 = (Module.finrank R V : R) := by
  simp [quantumDim_eq_trace]

end Iso

section Matrix

variable {R A n : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [Fintype n] [DecidableEq n]

/-- A representation by matrices, as a representation on the module of column vectors. -/
noncomputable def matrixRep (ρ : A →ₐ[R] Matrix n n R) : A →ₐ[R] Module.End R (n → R) :=
  (Matrix.toLinAlgEquiv' : Matrix n n R ≃ₐ[R] _).toAlgHom.comp ρ

/-- The action of `matrixRep ρ a` is multiplication by the matrix `ρ a`. -/
theorem matrixRep_apply (ρ : A →ₐ[R] Matrix n n R) (a : A) :
    matrixRep ρ a = Matrix.toLin' (ρ a) := rfl

end Matrix

end Hopf
