/-
Lemmas on representations of bialgebras and Hopf algebras: homomorphisms, direct sums, tensor
products, the trivial representation and duals, and the behaviour of the quantum trace under
these constructions.
-/
import Canon.Hopf.Representation
import Canon.Lemmas.Hopf.QuantumTrace
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.LinearAlgebra.Prod
import Mathlib.RepresentationTheory.Intertwining

/-!
# Representations of bialgebras and Hopf algebras: first properties

A representation of `A` on `V` is an algebra homomorphism `ρ : A →ₐ[R] Module.End R V`.

* `Hopf.prodRep ρ σ`: the direct sum of two representations, on `V × W`;
* `Hopf.IsRepHom`: identity, composition, inverses, the inclusions and projections of a direct
  sum;
* `Hopf.tensorRep`: the action on pure tensors, functoriality, and the associativity and unit
  isomorphisms as homomorphisms of representations (the trivial representation is the unit);
* `Hopf.dualRep`: the evaluation `V* ⊗ V → R` is a homomorphism, and for a pivotal element `g`
  the map `v ↦ (φ ↦ φ (g • v))` is a homomorphism from `V` to its double dual;
* the quantum trace and the quantum dimension: the trivial representation has dimension `ε g`;
  they are additive over direct sums, multiplicative over tensor products at a group-like
  element, and the dual has the dimension at `S g`;
* the quantum character of a tensor product at a group-like element is the convolution product
  of the quantum characters; the quantum trace of an endomorphism that is decomposed into
  blocks `S c ⊗ M c` is the sum of the quantum dimensions of the `S c` weighted by the traces
  on the multiplicity modules `M c`;
* an element with `Δ x = x ⊗ g + 1 ⊗ x` acts on a tensor product as `x ⊗ g + 1 ⊗ x` and, for a
  group-like `g`, on a dual by the negative of the transpose of `x * S g`;
* for a monoid or group algebra these notions are Mathlib's operations on representations of
  the monoid or group (`Representation.prod`, `Representation.tprod`, `Representation.trivial`,
  `Representation.dual`, `Representation.IsIntertwiningMap`).
-/

open HopfAlgebra
open scoped TensorProduct Coalgebra

namespace Hopf

section Algebra

variable {R A V W X : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
  [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W] [AddCommMonoid X] [Module R X]

/-- The direct sum of two representations of an algebra: `a` acts on `V × W` by `ρ a` on the
first summand and `σ a` on the second. -/
def prodRep (ρ : A →ₐ[R] Module.End R V) (σ : A →ₐ[R] Module.End R W) :
    A →ₐ[R] Module.End R (V × W) :=
  (LinearMap.prodMapAlgHom R V W).comp (ρ.prod σ)

/-- The direct sum of representations acts componentwise. -/
@[simp]
theorem prodRep_apply (ρ : A →ₐ[R] Module.End R V) (σ : A →ₐ[R] Module.End R W) (a : A) :
    prodRep ρ σ a = (ρ a).prodMap (σ a) := rfl

/-- The identity is a homomorphism of representations. -/
theorem IsRepHom.id (ρ : A →ₐ[R] Module.End R V) : IsRepHom ρ ρ LinearMap.id := fun _ => rfl

/-- Homomorphisms of representations compose. -/
theorem IsRepHom.comp {ρ : A →ₐ[R] Module.End R V} {σ : A →ₐ[R] Module.End R W}
    {τ : A →ₐ[R] Module.End R X} {f : V →ₗ[R] W} {h : W →ₗ[R] X}
    (hh : IsRepHom σ τ h) (hf : IsRepHom ρ σ f) : IsRepHom ρ τ (h ∘ₗ f) := fun a => by
  rw [LinearMap.comp_assoc, hf a, ← LinearMap.comp_assoc, hh a, LinearMap.comp_assoc]

/-- A homomorphism of representations commutes with the action, elementwise. -/
theorem IsRepHom.apply {ρ : A →ₐ[R] Module.End R V} {σ : A →ₐ[R] Module.End R W}
    {f : V →ₗ[R] W} (hf : IsRepHom ρ σ f) (a : A) (v : V) : f (ρ a v) = σ a (f v) :=
  LinearMap.congr_fun (hf a) v

/-- The inverse of a bijective homomorphism of representations is a homomorphism. -/
theorem IsRepHom.symm {ρ : A →ₐ[R] Module.End R V} {σ : A →ₐ[R] Module.End R W}
    {e : V ≃ₗ[R] W} (he : IsRepHom ρ σ e.toLinearMap) : IsRepHom σ ρ e.symm.toLinearMap := by
  intro a
  ext w
  apply e.injective
  have := he.apply a (e.symm w)
  simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at this
  simp [this]

/-- A linear map is a homomorphism of representations as soon as it commutes with the action
of a set of generators of the algebra. -/
theorem isRepHom_of_adjoin_eq_top {ρ : A →ₐ[R] Module.End R V} {σ : A →ₐ[R] Module.End R W}
    {f : V →ₗ[R] W} {s : Set A} (hs : Algebra.adjoin R s = ⊤)
    (h : ∀ a ∈ s, f ∘ₗ ρ a = σ a ∘ₗ f) : IsRepHom ρ σ f := by
  intro a
  have ha : a ∈ Algebra.adjoin R s := hs ▸ Algebra.mem_top
  induction ha using Algebra.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap r =>
    ext v
    simp [Algebra.algebraMap_eq_smul_one]
  | add x y _ _ hx hy => rw [map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, hx, hy]
  | mul x y _ _ hx hy =>
    rw [map_mul, map_mul, Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← LinearMap.comp_assoc,
      hx, LinearMap.comp_assoc, hy, LinearMap.comp_assoc]

/-- Over a polynomial algebra, with `X` acting by `N` on `V` and by `M` on `W`, the
homomorphisms of representations are the linear maps `f` with `f ∘ N = M ∘ f`. -/
theorem isRepHom_aeval_iff (N : Module.End R V) (M : Module.End R W) (f : V →ₗ[R] W) :
    IsRepHom (Polynomial.aeval N) (Polynomial.aeval M) f ↔ f ∘ₗ N = M ∘ₗ f := by
  refine ⟨fun h => by simpa using h Polynomial.X, fun h => ?_⟩
  refine isRepHom_of_adjoin_eq_top Polynomial.adjoin_X fun a ha => ?_
  rw [Set.mem_singleton_iff.1 ha, Polynomial.aeval_X, Polynomial.aeval_X]
  exact h

/-- The first inclusion into a direct sum is a homomorphism of representations. -/
theorem isRepHom_inl (ρ : A →ₐ[R] Module.End R V) (σ : A →ₐ[R] Module.End R W) :
    IsRepHom ρ (prodRep ρ σ) (LinearMap.inl R V W) := fun a => by
  ext v <;> simp

/-- The second inclusion into a direct sum is a homomorphism of representations. -/
theorem isRepHom_inr (ρ : A →ₐ[R] Module.End R V) (σ : A →ₐ[R] Module.End R W) :
    IsRepHom σ (prodRep ρ σ) (LinearMap.inr R V W) := fun a => by
  ext v <;> simp

/-- The first projection of a direct sum is a homomorphism of representations. -/
theorem isRepHom_fst (ρ : A →ₐ[R] Module.End R V) (σ : A →ₐ[R] Module.End R W) :
    IsRepHom (prodRep ρ σ) ρ (LinearMap.fst R V W) := fun a => by
  ext v <;> simp

/-- The second projection of a direct sum is a homomorphism of representations. -/
theorem isRepHom_snd (ρ : A →ₐ[R] Module.End R V) (σ : A →ₐ[R] Module.End R W) :
    IsRepHom (prodRep ρ σ) σ (LinearMap.snd R V W) := fun a => by
  ext v <;> simp

end Algebra

section Bialgebra

variable {R A V W X : Type*} [CommSemiring R] [Semiring A] [Bialgebra R A]
  [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W] [AddCommMonoid X] [Module R X]

/-- In the trivial representation `a` acts as multiplication by `ε a`. -/
@[simp]
theorem trivialRep_apply (a : A) (r : R) :
    trivialRep R A a r = Coalgebra.counit (R := R) a * r := rfl

/-- The action on a tensor product is the image of the coproduct. -/
theorem tensorRep_apply (ρ : A →ₐ[R] Module.End R V) (σ : A →ₐ[R] Module.End R W) (a : A) :
    tensorRep ρ σ a = Module.endTensorEndAlgHom (R := R) (S := R) (A := R)
      (Algebra.TensorProduct.map ρ σ (Coalgebra.comul a)) := rfl

/-- The action on a tensor product as a sum over a representation `∑ a₁ ⊗ a₂` of the
coproduct. -/
theorem tensorRep_eq_sum (ρ : A →ₐ[R] Module.End R V) (σ : A →ₐ[R] Module.End R W) (a : A) :
    tensorRep ρ σ a =
      ∑ i ∈ (ℛ R a).index, TensorProduct.map (ρ ((ℛ R a).left i)) (σ ((ℛ R a).right i)) := by
  rw [tensorRep_apply]
  conv_lhs => rw [← (ℛ R a).eq]
  simp only [map_sum, Algebra.TensorProduct.map_tmul, Module.endTensorEndAlgHom_apply]
  rfl

/-- A group-like element acts on a tensor product diagonally. -/
theorem tensorRep_of_isGroupLikeElem (ρ : A →ₐ[R] Module.End R V)
    (σ : A →ₐ[R] Module.End R W) {g : A} (hg : IsGroupLikeElem R g) :
    tensorRep ρ σ g = TensorProduct.map (ρ g) (σ g) := by
  rw [tensorRep_apply, hg.comul_eq_tmul_self, Algebra.TensorProduct.map_tmul,
    Module.endTensorEndAlgHom_apply]
  rfl

/-- On a tensor product, an element with `Δ x = x ⊗ g + 1 ⊗ x` acts as `x ⊗ g + 1 ⊗ x`. -/
theorem tensorRep_of_comul_eq (ρ : A →ₐ[R] Module.End R V) (σ : A →ₐ[R] Module.End R W)
    {g x : A} (hx : Coalgebra.comul (R := R) x = x ⊗ₜ[R] g + 1 ⊗ₜ[R] x) :
    tensorRep ρ σ x = TensorProduct.map (ρ x) (σ g) + TensorProduct.map LinearMap.id (σ x) := by
  rw [tensorRep_apply, hx, map_add, Algebra.TensorProduct.map_tmul,
    Algebra.TensorProduct.map_tmul, map_add, Module.endTensorEndAlgHom_apply,
    Module.endTensorEndAlgHom_apply, map_one]
  rfl

end Bialgebra

section ExtTensor

variable {R B C V W : Type*} [CommSemiring R] [Semiring B] [Algebra R B] [Semiring C] [Algebra R C]
  [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]

/-- The external tensor product of representations: the action of a tensor product `B ⊗ C` of
algebras on `V ⊗ W` built from actions of `B` on `V` and of `C` on `W`, with `b ⊗ c` acting as
`β b ⊗ γ c`. -/
noncomputable def extTensorRep (β : B →ₐ[R] Module.End R V) (γ : C →ₐ[R] Module.End R W) :
    B ⊗[R] C →ₐ[R] Module.End R (V ⊗[R] W) :=
  (Module.endTensorEndAlgHom (R := R) (S := R) (A := R) (M := V) (N := W)).comp
    (Algebra.TensorProduct.map β γ)

/-- The external tensor product of representations on pure tensors. -/
@[simp]
theorem extTensorRep_tmul (β : B →ₐ[R] Module.End R V) (γ : C →ₐ[R] Module.End R W) (b : B)
    (c : C) :
    extTensorRep β γ (b ⊗ₜ[R] c) = TensorProduct.map (β b) (γ c) := rfl

end ExtTensor

section Bialgebra

variable {R A V W X V' W' : Type*} [CommSemiring R] [Semiring A] [Bialgebra R A]
  [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W] [AddCommMonoid X] [Module R X]
  [AddCommMonoid V'] [Module R V'] [AddCommMonoid W'] [Module R W']

/-- The tensor product representation is the external tensor product evaluated at the
coproduct. -/
theorem tensorRep_eq_extTensorRep (ρ : A →ₐ[R] Module.End R V) (σ : A →ₐ[R] Module.End R W)
    (a : A) :
    tensorRep ρ σ a = extTensorRep ρ σ (Coalgebra.comul a) := rfl

/-- The tensor product of two homomorphisms of representations is a homomorphism of the tensor
product representations. -/
theorem IsRepHom.tensor {ρ : A →ₐ[R] Module.End R V} {σ : A →ₐ[R] Module.End R W}
    {ρ' : A →ₐ[R] Module.End R V'} {σ' : A →ₐ[R] Module.End R W'}
    {f : V →ₗ[R] V'} {h : W →ₗ[R] W'} (hf : IsRepHom ρ ρ' f) (hh : IsRepHom σ σ' h) :
    IsRepHom (tensorRep ρ σ) (tensorRep ρ' σ') (TensorProduct.map f h) := by
  have key : ∀ t : A ⊗[R] A,
      TensorProduct.map f h ∘ₗ extTensorRep ρ σ t =
        extTensorRep ρ' σ' t ∘ₗ TensorProduct.map f h := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      rw [extTensorRep_tmul, extTensorRep_tmul, ← TensorProduct.map_comp, ← TensorProduct.map_comp,
        hf a, hh b]
    | add s t hs ht => rw [map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, hs, ht]
  intro a
  exact key _

/-- The associativity isomorphism `(V ⊗ W) ⊗ X ≃ V ⊗ (W ⊗ X)` is a homomorphism of
representations: the tensor product of representations is associative, by coassociativity. -/
theorem isRepHom_assoc (ρ : A →ₐ[R] Module.End R V) (σ : A →ₐ[R] Module.End R W)
    (τ : A →ₐ[R] Module.End R X) :
    IsRepHom (tensorRep (tensorRep ρ σ) τ) (tensorRep ρ (tensorRep σ τ))
      (TensorProduct.assoc R V W X).toLinearMap := by
  -- the two threefold actions agree up to reassociation
  have key : ∀ t : (A ⊗[R] A) ⊗[R] A,
      (TensorProduct.assoc R V W X).toLinearMap ∘ₗ extTensorRep (extTensorRep ρ σ) τ t =
        extTensorRep ρ (extTensorRep σ τ) (TensorProduct.assoc R A A A t) ∘ₗ
          (TensorProduct.assoc R V W X).toLinearMap := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul u c =>
      induction u using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        ext v w x
        simp
      | add u u' hu hu' =>
        rw [TensorProduct.add_tmul, map_add, map_add, map_add, LinearMap.comp_add,
          LinearMap.add_comp, hu, hu']
    | add s t hs ht =>
      rw [map_add, map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, hs, ht]
  have h1 : ∀ s : A ⊗[R] A, extTensorRep (tensorRep ρ σ) τ s =
      extTensorRep (extTensorRep ρ σ) τ ((Coalgebra.comul (R := R) (A := A)).rTensor A s) := by
    intro s
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [tensorRep_eq_extTensorRep]
    | add s t hs ht => rw [map_add, map_add, map_add, hs, ht]
  have h2 : ∀ s : A ⊗[R] A, extTensorRep ρ (tensorRep σ τ) s =
      extTensorRep ρ (extTensorRep σ τ) ((Coalgebra.comul (R := R) (A := A)).lTensor A s) := by
    intro s
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [tensorRep_eq_extTensorRep]
    | add s t hs ht => rw [map_add, map_add, map_add, hs, ht]
  intro a
  rw [tensorRep_eq_extTensorRep, tensorRep_eq_extTensorRep, h1, h2, key, Coalgebra.coassoc_apply]

/-- The left unit isomorphism `R ⊗ V ≃ V` is a homomorphism of representations: the trivial
representation is a left unit for the tensor product. -/
theorem isRepHom_lid (ρ : A →ₐ[R] Module.End R V) :
    IsRepHom (tensorRep (trivialRep R A) ρ) ρ (TensorProduct.lid R V).toLinearMap := by
  have key : ∀ s : A ⊗[R] A,
      (TensorProduct.lid R V).toLinearMap ∘ₗ extTensorRep (trivialRep R A) ρ s =
        ρ (TensorProduct.lid R A ((Coalgebra.counit (R := R) (A := A)).rTensor A s)) ∘ₗ
          (TensorProduct.lid R V).toLinearMap := by
    intro s
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      ext v
      simp
    | add s t hs ht =>
      rw [map_add, map_add, map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, hs, ht]
  intro a
  rw [tensorRep_eq_extTensorRep, key, Coalgebra.rTensor_counit_comul]
  simp

/-- The right unit isomorphism `V ⊗ R ≃ V` is a homomorphism of representations: the trivial
representation is a right unit for the tensor product. -/
theorem isRepHom_rid (ρ : A →ₐ[R] Module.End R V) :
    IsRepHom (tensorRep ρ (trivialRep R A)) ρ (TensorProduct.rid R V).toLinearMap := by
  have key : ∀ s : A ⊗[R] A,
      (TensorProduct.rid R V).toLinearMap ∘ₗ extTensorRep ρ (trivialRep R A) s =
        ρ (TensorProduct.rid R A ((Coalgebra.counit (R := R) (A := A)).lTensor A s)) ∘ₗ
          (TensorProduct.rid R V).toLinearMap := by
    intro s
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      ext v
      simp
    | add s t hs ht =>
      rw [map_add, map_add, map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, hs, ht]
  intro a
  rw [tensorRep_eq_extTensorRep, key, Coalgebra.lTensor_counit_comul]
  simp

end Bialgebra

section Dual

variable {R A V : Type*} [CommSemiring R] [Semiring A] [HopfAlgebra R A]
  [AddCommMonoid V] [Module R V]

/-- In the dual representation `a` sends a functional `φ` to `φ ∘ ρ (S a)`. -/
@[simp]
theorem dualRep_apply (ρ : A →ₐ[R] Module.End R V) (a : A) (φ : Module.Dual R V) :
    dualRep ρ a φ = φ ∘ₗ ρ (antipode R a) := rfl

/-- In the dual representation, `(a • φ) v = φ (S a • v)`. -/
theorem dualRep_apply_apply (ρ : A →ₐ[R] Module.End R V) (a : A) (φ : Module.Dual R V) (v : V) :
    dualRep ρ a φ v = φ (ρ (antipode R a) v) := rfl

/-- The evaluation `V* ⊗ V → R`, `φ ⊗ v ↦ φ v`, is a homomorphism from the tensor product of the
dual representation with the representation to the trivial representation. -/
theorem isRepHom_contractLeft (ρ : A →ₐ[R] Module.End R V) :
    IsRepHom (tensorRep (dualRep ρ) ρ) (trivialRep R A) (contractLeft R V) := by
  have key : ∀ s : A ⊗[R] A,
      contractLeft R V ∘ₗ extTensorRep (dualRep ρ) ρ s =
        contractLeft R V ∘ₗ
          (ρ (LinearMap.mul' R A ((antipode R).rTensor A s))).lTensor (Module.Dual R V) := by
    intro s
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      ext φ v
      simp
    | add s t hs ht =>
      rw [map_add, map_add, map_add, map_add, LinearMap.comp_add, LinearMap.lTensor_add,
        LinearMap.comp_add, hs, ht]
  intro a
  rw [tensorRep_eq_extTensorRep, key, mul_antipode_rTensor_comul_apply]
  ext φ v
  simp [Algebra.algebraMap_eq_smul_one]

/-- For a pivotal element `g`, the map `V → V**` sending `v` to the evaluation at `g • v` is a
homomorphism from a representation to its double dual. -/
theorem IsPivotalElem.isRepHom_dualEval {g : A} (hg : IsPivotalElem R g)
    (ρ : A →ₐ[R] Module.End R V) :
    IsRepHom ρ (dualRep (dualRep ρ)) (Module.Dual.eval R V ∘ₗ ρ g) := by
  intro a
  ext v φ
  simp only [LinearMap.coe_comp, Function.comp_apply, Module.Dual.eval_apply, dualRep_apply]
  rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul,
    hg.antipode_antipode_mul]

end Dual

section DualRing

variable {R A V : Type*} [CommRing R] [Ring A] [HopfAlgebra R A] [AddCommGroup V] [Module R V]

/-- On the dual, an element with `Δ x = x ⊗ g + 1 ⊗ x`, for a group-like `g`, acts by the
negative of the transpose of the action of `x * S g`. -/
theorem dualRep_of_skewPrimitive (ρ : A →ₐ[R] Module.End R V) {g x : A}
    (hg : IsGroupLikeElem R g)
    (hx : Coalgebra.comul (R := R) x = x ⊗ₜ[R] g + 1 ⊗ₜ[R] x) (φ : Module.Dual R V) :
    dualRep ρ x φ = -(φ ∘ₗ ρ (x * antipode R g)) := by
  rw [dualRep_apply, antipode_of_comul_eq hg hx, map_neg, LinearMap.comp_neg]

end DualRing

section Dim

variable {R A V W : Type*} [CommRing R] [Ring A] [Bialgebra R A]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  [Module.Free R V] [Module.Finite R V] [Module.Free R W] [Module.Finite R W]

/-- The quantum trace at `g` of an endomorphism of the trivial representation is `ε g` times its
value at `1`. -/
theorem quantumTrace_trivialRep (g : A) (f : Module.End R R) :
    quantumTraceB (trivialRep R A) g f = Coalgebra.counit (R := R) g * f 1 := by
  rw [quantumTrace_def]
  have : trivialRep R A g ∘ₗ f =
      (LinearMap.id : R →ₗ[R] R).smulRight (Coalgebra.counit (R := R) g * f 1) := by
    ext
    simp
  rw [this, LinearMap.trace_smulRight]
  simp

/-- The quantum dimension at `g` of the trivial representation is `ε g`. -/
theorem quantumDim_trivialRep (g : A) :
    quantumDim (trivialRep R A) g = Coalgebra.counit (R := R) g := by
  rw [quantumDim, quantumTrace_trivialRep]
  simp

/-- The quantum trace is additive over direct sums. -/
theorem quantumTrace_prodRep (ρ : A →ₐ[R] Module.End R V) (σ : A →ₐ[R] Module.End R W) (g : A)
    (f : Module.End R V) (h : Module.End R W) :
    quantumTraceB (prodRep ρ σ) g (f.prodMap h) = quantumTraceB ρ g f + quantumTraceB σ g h := by
  rw [quantumTrace_def, quantumTrace_def, quantumTrace_def, prodRep_apply,
    LinearMap.prodMap_comp, LinearMap.trace_prodMap']

/-- The quantum dimension is additive over direct sums. -/
theorem quantumDim_prodRep (ρ : A →ₐ[R] Module.End R V) (σ : A →ₐ[R] Module.End R W) (g : A) :
    quantumDim (prodRep ρ σ) g = quantumDim ρ g + quantumDim σ g := by
  rw [quantumDim, quantumDim, quantumDim, ← quantumTrace_prodRep, LinearMap.prodMap_id]

/-- The quantum trace at a group-like element is multiplicative over tensor products. -/
theorem quantumTrace_tensorRep (ρ : A →ₐ[R] Module.End R V) (σ : A →ₐ[R] Module.End R W) {g : A}
    (hg : IsGroupLikeElem R g) (f : Module.End R V) (h : Module.End R W) :
    quantumTraceB (tensorRep ρ σ) g (TensorProduct.map f h) =
      quantumTraceB ρ g f * quantumTraceB σ g h := by
  rw [quantumTrace_def, quantumTrace_def, quantumTrace_def, tensorRep_of_isGroupLikeElem ρ σ hg,
    ← TensorProduct.map_comp, LinearMap.trace_tensorProduct']

/-- The quantum dimension at a group-like element is multiplicative over tensor products. -/
theorem quantumDim_tensorRep (ρ : A →ₐ[R] Module.End R V) (σ : A →ₐ[R] Module.End R W) {g : A}
    (hg : IsGroupLikeElem R g) :
    quantumDim (tensorRep ρ σ) g = quantumDim ρ g * quantumDim σ g := by
  rw [quantumDim, quantumDim, quantumDim, ← quantumTrace_tensorRep ρ σ hg, TensorProduct.map_id]

end Dim

section DimDual

variable {R A V : Type*} [CommRing R] [Ring A] [HopfAlgebra R A]
  [AddCommGroup V] [Module R V] [Module.Free R V] [Module.Finite R V]

/-- The quantum trace on the dual representation: the transpose of `f` has quantum trace at `g`
the trace of `f ∘ ρ (S g)`. -/
theorem quantumTrace_dualRep (ρ : A →ₐ[R] Module.End R V) (g : A) (f : Module.End R V) :
    quantumTraceB (dualRep ρ) g (Module.Dual.transpose (R := R) f) =
      quantumTraceB ρ (antipode R g) f := by
  rw [quantumTrace_def, quantumTrace_def]
  have : dualRep ρ g ∘ₗ Module.Dual.transpose (R := R) f =
      Module.Dual.transpose (R := R) (f ∘ₗ ρ (antipode R g)) := by
    ext φ v
    simp [Module.Dual.transpose_apply]
  rw [this, LinearMap.trace_transpose', LinearMap.trace_comp_comm']

/-- The quantum dimension of the dual representation at `g` is the quantum dimension of the
representation at `S g`; for a pivotal `g` this is its inverse. -/
theorem quantumDim_dualRep (ρ : A →ₐ[R] Module.End R V) (g : A) :
    quantumDim (dualRep ρ) g = quantumDim ρ (antipode R g) := by
  rw [quantumDim, quantumDim, ← quantumTrace_dualRep]
  congr 1

end DimDual

section CharTensor

variable {R A V W : Type*} [CommRing R] [Ring A] [Bialgebra R A]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  [Module.Free R V] [Module.Finite R V] [Module.Free R W] [Module.Finite R W]

/-- The trace of the action of a two-tensor on a tensor product of representations, as a linear
functional: on `a ⊗ b` it is the product of the traces of `ρ a` and `σ b`. -/
theorem trace_endTensorEnd_map (ρ : A →ₐ[R] Module.End R V) (σ : A →ₐ[R] Module.End R W)
    (t : A ⊗[R] A) :
    LinearMap.trace R (V ⊗[R] W)
        (Module.endTensorEndAlgHom (R := R) (S := R) (A := R) (M := V) (N := W)
          (Algebra.TensorProduct.map ρ σ t)) =
      LinearMap.mul' R R (TensorProduct.map (LinearMap.trace R V ∘ₗ ρ.toLinearMap)
        (LinearMap.trace R W ∘ₗ σ.toLinearMap) t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [Algebra.TensorProduct.map_tmul, Module.endTensorEndAlgHom_apply]
    exact LinearMap.trace_tensorProduct' (ρ a) (σ b)
  | add s t hs ht => rw [map_add, map_add, map_add, hs, ht, map_add, map_add]

end CharTensor

section Decomposition

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {N : ι → Type*} [∀ c, AddCommGroup (N c)] [∀ c, Module R (N c)]
  [∀ c, Module.Free R (N c)] [∀ c, Module.Finite R (N c)]

/-- The trace of an endomorphism of a finite product of finite free modules that acts on each
factor by an endomorphism `φ c` is the sum of the traces of the `φ c`. -/
theorem trace_pi_of_apply (F : Module.End R (∀ c, N c)) (φ : ∀ c, Module.End R (N c))
    (h : ∀ v c, F v c = φ c (v c)) :
    LinearMap.trace R (∀ c, N c) F = ∑ c, LinearMap.trace R (N c) (φ c) := by
  have hF : F = ∑ c, LinearMap.single R N c ∘ₗ φ c ∘ₗ LinearMap.proj c := by
    apply LinearMap.ext
    intro v
    funext c
    rw [h, LinearMap.sum_apply, Finset.sum_apply, Finset.sum_eq_single c]
    · simp
    · intro b _ hb
      simp [hb.symm]
    · intro hc
      exact absurd (Finset.mem_univ c) hc
  rw [hF, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [LinearMap.trace_comp_comm']
  congr 1
  apply LinearMap.ext
  intro v
  simp

end Decomposition

section WeightedSum

variable {R A V : Type*} [CommRing R] [Ring A] [Algebra R A]
  [AddCommGroup V] [Module R V] [Module.Free R V] [Module.Finite R V]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  {S M : ι → Type*} [∀ c, AddCommGroup (S c)] [∀ c, Module R (S c)]
  [∀ c, Module.Free R (S c)] [∀ c, Module.Finite R (S c)]
  [∀ c, AddCommGroup (M c)] [∀ c, Module R (M c)]
  [∀ c, Module.Free R (M c)] [∀ c, Module.Finite R (M c)]

/-- The quantum trace of an endomorphism of a representation that is decomposed into isotypic
blocks: if `V` is identified with the product of the `S c ⊗ M c`, where `g` acts on the block `c`
through the representation `σ c` on `S c`, and `f` acts on it through an endomorphism `φ c` of the
multiplicity module `M c`, then the quantum trace of `f` is the sum over `c` of the quantum
dimension of `σ c` times the trace of `φ c`. -/
theorem quantumTrace_eq_sum_of_decomposition (ρ : A →ₐ[R] Module.End R V)
    (σ : ∀ c, A →ₐ[R] Module.End R (S c)) (g : A) (e : V ≃ₗ[R] ∀ c, S c ⊗[R] M c)
    (hg : ∀ v c, e (ρ g v) c = (σ c g).rTensor (M c) (e v c))
    (f : Module.End R V) (φ : ∀ c, Module.End R (M c))
    (hf : ∀ v c, e (f v) c = (φ c).lTensor (S c) (e v c)) :
    quantumTraceB ρ g f = ∑ c, quantumDim (σ c) g * LinearMap.trace R (M c) (φ c) := by
  have h1 : quantumTraceB ρ g f =
      LinearMap.trace R (∀ c, S c ⊗[R] M c) (e.conj (ρ g ∘ₗ f)) := by
    rw [LinearMap.trace_conj']
    rfl
  rw [h1, trace_pi_of_apply (e.conj (ρ g ∘ₗ f)) (fun c => TensorProduct.map (σ c g) (φ c))]
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [LinearMap.trace_tensorProduct']
    rfl
  · intro v c
    rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearMap.comp_apply, hg, hf, LinearEquiv.apply_symm_apply]
    rw [← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor]

end WeightedSum

section MonoidAlgebra

variable {k G V W : Type*} [CommSemiring k] [Monoid G]
  [AddCommMonoid V] [Module k V] [AddCommMonoid W] [Module k W]

/-- For the monoid algebra, homomorphisms of representations are the linear maps commuting with
the action of every element of the monoid. -/
theorem isRepHom_asAlgebraHom_iff (ρ : Representation k G V) (σ : Representation k G W)
    (f : V →ₗ[k] W) :
    IsRepHom ρ.asAlgebraHom σ.asAlgebraHom f ↔ ∀ g : G, f ∘ₗ ρ g = σ g ∘ₗ f := by
  constructor
  · intro h g
    have := h (MonoidAlgebra.of k G g)
    rwa [Representation.asAlgebraHom_of, Representation.asAlgebraHom_of] at this
  · intro h a
    induction a using MonoidAlgebra.induction_on with
    | of g => rw [Representation.asAlgebraHom_of, Representation.asAlgebraHom_of, h g]
    | add x y hx hy => rw [map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, hx, hy]
    | smul r x hx => rw [map_smul, map_smul, LinearMap.comp_smul, LinearMap.smul_comp, hx]

/-- For the monoid algebra, homomorphisms of representations are the intertwining maps of the
representations of the monoid. -/
theorem isRepHom_asAlgebraHom_iff_isIntertwiningMap (ρ : Representation k G V)
    (σ : Representation k G W) (f : V →ₗ[k] W) :
    IsRepHom ρ.asAlgebraHom σ.asAlgebraHom f ↔ Representation.IsIntertwiningMap ρ σ f := by
  rw [isRepHom_asAlgebraHom_iff, Representation.isIntertwiningMap_iff]
  exact ⟨fun h g v => LinearMap.congr_fun (h g) v, fun h g => LinearMap.ext (h g)⟩

/-- For the monoid algebra, the tensor product of representations is the tensor product of the
representations of the monoid, on which an element `g` acts as `ρ g ⊗ σ g`. -/
theorem tensorRep_asAlgebraHom (ρ : Representation k G V) (σ : Representation k G W) :
    tensorRep ρ.asAlgebraHom σ.asAlgebraHom = (ρ.tprod σ).asAlgebraHom := by
  refine MonoidAlgebra.algHom_ext (fun g => ?_) (Subsingleton.elim _ _)
  rw [← MonoidAlgebra.of_apply,
    tensorRep_of_isGroupLikeElem _ _ (MonoidAlgebra.isGroupLikeElem_of g),
    Representation.asAlgebraHom_of, Representation.asAlgebraHom_of, Representation.asAlgebraHom_of]
  rfl

/-- For the monoid algebra, the trivial representation is the trivial representation of the
monoid, on which every element of the monoid acts as the identity. -/
theorem trivialRep_monoidAlgebra :
    trivialRep k (MonoidAlgebra k G) = (Representation.trivial k G k).asAlgebraHom := by
  refine MonoidAlgebra.algHom_ext (fun g => ?_) (Subsingleton.elim _ _)
  rw [← MonoidAlgebra.of_apply, Representation.asAlgebraHom_of]
  ext
  simp

end MonoidAlgebra

section GroupAlgebra

variable {k G V : Type*} [CommSemiring k] [Group G] [AddCommMonoid V] [Module k V]

/-- For the group algebra, the dual representation is the dual of the representation of the
group, on which `g` acts by the transpose of the action of `g⁻¹`. -/
theorem dualRep_asAlgebraHom (ρ : Representation k G V) :
    dualRep ρ.asAlgebraHom = ρ.dual.asAlgebraHom := by
  refine MonoidAlgebra.algHom_ext (fun g => ?_) (Subsingleton.elim _ _)
  rw [← MonoidAlgebra.of_apply, Representation.asAlgebraHom_of]
  ext φ v
  simp [MonoidAlgebra.of_apply, Module.Dual.transpose_apply]

end GroupAlgebra

/-!
### Spherical elements

`Hopf.IsSphericalElem R w`: `w` is pivotal and `tr (ρ w ∘ θ) = tr (ρ (S w) ∘ θ)` for every
endomorphism `θ` of a representation `ρ` on `Rⁿ`.

* a pivotal element equal to its inverse is spherical, and `1` is spherical exactly when the
  antipode is an involution (Barrett–Westbury, Example 6.2 (1) and Remark 6.3);
* the trace identity holds on every finite free module;
* at a spherical element a representation, its dual, and the representation read at the inverse
  element all have the same quantum dimension;
* a character of the algebra sends a spherical element to a square root of `1`;
* the product of a spherical element with a central group-like element of square `1` is spherical
  (Barrett–Westbury, Remark 6.4);
* in a group algebra the pivotal group elements are the central ones, the central ones of
  square `1` are spherical, and a spherical one is sent to a square root of `1` by every
  character of the group.
-/

section Spherical

section Semiring

variable {R A : Type*} [CommSemiring R] [Semiring A] [HopfAlgebra R A]

/-- A pivotal element equal to its own inverse is spherical (Barrett–Westbury, Remark 6.3). -/
theorem IsPivotalElem.isSphericalElem_of_antipode_eq {w : A} (hw : IsPivotalElem R w)
    (h : antipode R w = w) : IsSphericalElem R w :=
  { hw with quantumTrace_eq := fun _ _ _ _ => by rw [h] }

/-- A pivotal element with `w * w = 1` is spherical (Barrett–Westbury, Remark 6.3). -/
theorem IsPivotalElem.isSphericalElem_of_mul_self {w : A} (hw : IsPivotalElem R w)
    (h : w * w = 1) : IsSphericalElem R w := by
  refine hw.isSphericalElem_of_antipode_eq ?_
  calc antipode R w = antipode R w * (w * w) := by rw [h, mul_one]
    _ = w := by rw [← mul_assoc, hw.antipode_mul_cancel, one_mul]

/-- The unit is a spherical element exactly when the antipode is an involution: an involutory
Hopf algebra is spherical with `w = 1` (Barrett–Westbury, Example 6.2 (1)). -/
theorem isSphericalElem_one_iff :
    IsSphericalElem R (1 : A) ↔ ∀ x : A, antipode R (antipode R x) = x :=
  ⟨fun h => isPivotalElem_one_iff.1 h.toIsPivotalElem, fun h =>
    (isPivotalElem_one_iff.2 h).isSphericalElem_of_mul_self (one_mul 1)⟩

end Semiring

section Ring

variable {R A V : Type*} [CommRing R] [Ring A] [HopfAlgebra R A]
  [AddCommGroup V] [Module R V] [Module.Free R V] [Module.Finite R V]

/-- The defining trace identity of a spherical element holds on every finite free module, not
only on the modules `Rⁿ`. -/
theorem IsSphericalElem.quantumTrace_eq' {w : A} (hw : IsSphericalElem R w)
    (ρ : A →ₐ[R] Module.End R V) (θ : Module.End R V) (hθ : IsRepHom ρ ρ θ) :
    quantumTraceB ρ w θ = quantumTraceB ρ (antipode R w) θ := by
  cases subsingleton_or_nontrivial R
  · exact Subsingleton.elim _ _
  let e : V ≃ₗ[R] (Fin (Module.finrank R V) → R) := (Module.finBasis R V).equivFun
  let σ : A →ₐ[R] Module.End R (Fin (Module.finrank R V) → R) :=
    (e.conjAlgEquiv R).toAlgHom.comp ρ
  have hσ : ∀ a, σ a = e.conj (ρ a) := fun a => rfl
  have he : ∀ a, e.toLinearMap ∘ₗ ρ a = σ a ∘ₗ e.toLinearMap := by
    intro a
    ext v
    simp [hσ, LinearEquiv.conj_apply]
  have hc : ∀ a, e.conj θ ∘ₗ σ a = σ a ∘ₗ e.conj θ := by
    intro a
    rw [hσ, ← LinearEquiv.conj_comp, ← LinearEquiv.conj_comp, hθ a]
  have h := hw.quantumTrace_eq _ σ (e.conj θ) hc
  rwa [quantumTrace_conj ρ σ e he, quantumTrace_conj ρ σ e he] at h

/-- A spherical element and its inverse give the same quantum dimension. -/
theorem IsSphericalElem.quantumDim_antipode {w : A} (hw : IsSphericalElem R w)
    (ρ : A →ₐ[R] Module.End R V) : quantumDim ρ (antipode R w) = quantumDim ρ w :=
  (hw.quantumTrace_eq' ρ LinearMap.id (IsRepHom.id ρ)).symm

/-- At a spherical element a representation and its dual have the same quantum dimension. -/
theorem IsSphericalElem.quantumDim_dualRep {w : A} (hw : IsSphericalElem R w)
    (ρ : A →ₐ[R] Module.End R V) : quantumDim (dualRep ρ) w = quantumDim ρ w := by
  rw [Hopf.quantumDim_dualRep, hw.quantumDim_antipode]

/-- A character of the algebra takes the same value on a spherical element and on its
inverse. -/
theorem IsSphericalElem.map_antipode_eq {w : A} (hw : IsSphericalElem R w) (χ : A →ₐ[R] R) :
    χ (antipode R w) = χ w := by
  have h := hw.quantumTrace_eq' ((Algebra.lmul R R).comp χ) LinearMap.id (IsRepHom.id _)
  have key : ∀ a : A, quantumTraceB ((Algebra.lmul R R).comp χ) a LinearMap.id = χ a := by
    intro a
    have : ((Algebra.lmul R R).comp χ) a ∘ₗ LinearMap.id =
        (LinearMap.id : R →ₗ[R] R).smulRight (χ a) := by
      ext
      simp
    rw [quantumTrace_def, this, LinearMap.trace_smulRight]
    simp
  rw [key, key] at h
  exact h.symm

/-- A character of the algebra takes a square root of `1` as value on a spherical element. This
is an obstruction to sphericity: a central group-like element of an involutory Hopf algebra is
pivotal, but it is not spherical as soon as some character sends it to an element whose square
is not `1`. -/
theorem IsSphericalElem.map_mul_self {w : A} (hw : IsSphericalElem R w) (χ : A →ₐ[R] R) :
    χ w * χ w = 1 := by
  calc χ w * χ w = χ (antipode R w) * χ w := by rw [hw.map_antipode_eq χ]
    _ = 1 := by rw [← map_mul, hw.antipode_mul_cancel, map_one]

/-- The product of a spherical element with a central group-like element of square `1` is
spherical (Barrett–Westbury, Remark 6.4). -/
theorem IsSphericalElem.mul_of_central {w g : A} (hw : IsSphericalElem R w)
    (hg : IsGroupLikeElem R g) (hc : ∀ x : A, g * x = x * g) (h : g * g = 1) :
    IsSphericalElem R (w * g) := by
  have hS : antipode R g = g := by
    calc antipode R g = antipode R g * (g * g) := by rw [h, mul_one]
      _ = g := by rw [← mul_assoc, hg.antipode_mul_cancel, one_mul]
  refine { hw.toIsPivotalElem.mul_of_central hg hc with quantumTrace_eq := ?_ }
  intro n ρ θ hθ
  have hθ' : IsRepHom ρ ρ (θ ∘ₗ ρ g) := by
    intro a
    rw [LinearMap.comp_assoc, ← Module.End.mul_eq_comp (ρ g), ← map_mul, hc a, map_mul,
      Module.End.mul_eq_comp, ← LinearMap.comp_assoc, hθ a, LinearMap.comp_assoc]
  have key : ∀ a : A, quantumTraceB ρ (a * g) θ = quantumTraceB ρ a (θ ∘ₗ ρ g) := by
    intro a
    rw [quantumTrace_def, quantumTrace_def, ← hc a, map_mul, Module.End.mul_eq_comp,
      LinearMap.comp_assoc, LinearMap.trace_comp_comm', LinearMap.comp_assoc]
  rw [antipode_mul_antidistrib, hS, hc, key, key]
  exact hw.quantumTrace_eq n ρ _ hθ'

end Ring

section GroupAlgebra

variable {R G : Type*} [CommSemiring R] [Group G]

/-- The unit of a group algebra is a spherical element. -/
theorem isSphericalElem_one_monoidAlgebra : IsSphericalElem R (1 : MonoidAlgebra R G) :=
  isSphericalElem_one_iff.2 monoidAlgebra_antipode_antipode

/-- A central group element is a pivotal element of the group algebra. -/
theorem isPivotalElem_of_of_central {g : G} (h : ∀ k : G, g * k = k * g) :
    IsPivotalElem R (MonoidAlgebra.of R G g) := by
  rw [isPivotalElem_iff_central_of_involutive monoidAlgebra_antipode_antipode
    (MonoidAlgebra.isGroupLikeElem_of g)]
  intro x
  induction x using MonoidAlgebra.induction_on with
  | of k => rw [← map_mul, ← map_mul, h k]
  | add x y hx hy => rw [mul_add, add_mul, hx, hy]
  | smul r x hx => rw [mul_smul_comm, smul_mul_assoc, hx]

/-- A group element is a pivotal element of the group algebra exactly when it is central. -/
theorem isPivotalElem_of_iff [Nontrivial R] (g : G) :
    IsPivotalElem R (MonoidAlgebra.of R G g) ↔ ∀ k : G, g * k = k * g := by
  refine ⟨fun h k => ?_, isPivotalElem_of_of_central⟩
  have := (isPivotalElem_iff_central_of_involutive monoidAlgebra_antipode_antipode
    (MonoidAlgebra.isGroupLikeElem_of g)).1 h (MonoidAlgebra.of R G k)
  rw [← map_mul, ← map_mul] at this
  exact MonoidAlgebra.of_injective this

/-- A central group element of square `1` is a spherical element of the group algebra. -/
theorem isSphericalElem_of_of_mul_self {g : G} (hc : ∀ k : G, g * k = k * g) (h : g * g = 1) :
    IsSphericalElem R (MonoidAlgebra.of R G g) :=
  (isPivotalElem_of_of_central hc).isSphericalElem_of_mul_self (by rw [← map_mul, h, map_one])

end GroupAlgebra

section GroupAlgebraRing

variable {R G : Type*} [CommRing R] [Group G]

/-- If a group element is a spherical element of the group algebra, every character of the group
with values in the base ring sends it to a square root of `1`. -/
theorem IsSphericalElem.monoidHom_mul_self {g : G}
    (hg : IsSphericalElem R (MonoidAlgebra.of R G g)) (χ : G →* R) : χ g * χ g = 1 := by
  have := hg.map_mul_self (MonoidAlgebra.lift R R G χ)
  simpa using this

end GroupAlgebraRing

end Spherical

end Hopf
