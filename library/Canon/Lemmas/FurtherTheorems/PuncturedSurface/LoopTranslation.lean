/-
Ideals of the moduli algebra and the translations of the entries of a loop.
-/
import Canon.Lemmas.FurtherTheorems.PuncturedSurface.BraidedAction
import Mathlib.RingTheory.Flat.Equalizer

/-!
# Translations of the entries of a loop

Let `J` be a two-sided ideal of the moduli algebra, stable under the small quantum group `u_q`, and
`∑ b ξ(X_W)` an element of `J`, with entries `ξ(X_W)` of the matrices of one loop and elements `b`
of the algebra of the earlier loops.  Then `∑ b ξ(X_W u)` lies in `J` for the elements `u` of `u_q`
which are coefficients of the double braiding with an object `V`.

* `FurtherTheorems.PuncturedSurface.translate`: the map `u ↦ b ξ(X_W u)`.
* `FurtherTheorems.PuncturedSurface.IsTranslating.lTensor_doubleLeg_eq_zero`: the translations preserve
  `J`.
-/

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup ChainFactorization

noncomputable section

namespace FurtherTheorems.PuncturedSurface

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} (V : FreeLusztigRep G ℂ q)

/-- The action of `End V ⊗ u_q` preserves the kernel of a map whose kernel is stable. -/
theorem lTensor_smallLeg_eq_zero {N B : Type*} [AddCommGroup N] [Module ℂ N] [AddCommGroup B]
    [Module ℂ B] {σ : RestrictedUq G.latticeDatum ℂ q →ₐ[ℂ] Module.End ℂ N} {π : N →ₗ[ℂ] B}
    (hπ : ∀ u ∈ G.smallSubalgebra q, ∀ a, π a = 0 → π (σ u a) = 0)
    (Ω : Module.End ℂ V.obj.V ⊗[ℂ] G.smallSubalgebra q) {x : V.obj.V ⊗[ℂ] N}
    (hx : π.lTensor V.obj.V x = 0) : π.lTensor V.obj.V (smallLeg V σ Ω x) = 0 := by
  have h : x ∈ LinearMap.ker (AlgebraTensorModule.lTensor ℂ V.obj.V π) := hx
  rw [Module.Flat.ker_lTensor_eq] at h
  obtain ⟨y, hy⟩ := h
  have hy' : (LinearMap.ker π).subtype.lTensor V.obj.V y = x := hy
  rw [← hy']
  clear hx hy hy'
  induction Ω using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => rw [map_add, LinearMap.add_apply, map_add, hs, ht, add_zero]
  | tmul e u =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz => rw [map_add, map_add, map_add, hy, hz, add_zero]
    | tmul v a =>
      rw [LinearMap.lTensor_tmul, smallLeg_tmul, LinearMap.lTensor_tmul, Submodule.subtype_apply,
        hπ u u.2 a a.2, TensorProduct.tmul_zero]

/-- The value at a vector of a matrix with mapped entries. -/
theorem applyMatrix_lTensor {U A B : Type*} [AddCommGroup U] [Module ℂ U] [Ring A] [Algebra ℂ A]
    [Ring B] [Algebra ℂ B] (π : A →ₗ[ℂ] B) (X : Module.End ℂ U ⊗[ℂ] A) (u : U) :
    applyMatrix (π.lTensor _ X) u = π.lTensor U (applyMatrix X u) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
  | tmul e a => simp

/-- The contraction of the second factor after a constant operator `e ⊗ f`. -/
theorem contractRight_mul_map {U W A : Type*} [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U]
    [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W] [Ring A] [Algebra ℂ A]
    (ξ : Module.Dual ℂ (Module.End ℂ W)) (P : Module.End ℂ (U ⊗[ℂ] W) ⊗[ℂ] A)
    (e : Module.End ℂ U) (f : Module.End ℂ W) :
    contractRight U A ξ (P * TensorProduct.map e f ⊗ₜ[ℂ] 1) =
      contractRight U A (ξ ∘ₗ LinearMap.mulRight ℂ f) P * e ⊗ₜ[ℂ] 1 := by
  induction P using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [add_mul, map_add, hs, ht]
  | tmul S a =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, ChainFactorization.contractRight,
      ChainFactorization.contractRight, LinearMap.rTensor_tmul,
      LinearMap.rTensor_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    congr 1
    obtain ⟨x, rfl⟩ := (homTensorHomEquiv ℂ U W U W).surjective S
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [add_mul, map_add, hs, ht]
    | tmul e' f' =>
      rw [homTensorHomEquiv_apply, homTensorHomMap_apply, contractSecond_map,
        ← TensorProduct.map_mul, contractSecond_map, smul_mul_assoc]
      rfl

variable {D : RibbonDatum G ℂ q} {g : ℕ}

/-- The map `u ↦ b ξ(X_W u)`, for the matrix `X_W` of a loop. -/
def translate (b : moduliAlgebra D g) (l : SurfaceLoop g) (W : FreeLusztigRep G ℂ q)
    (ξ : Module.Dual ℂ (Module.End ℂ W.obj.V)) : G.smallSubalgebra q →ₗ[ℂ] moduliAlgebra D g :=
  LinearMap.mulLeft ℂ b ∘ₗ entriesOf (loopMatrix D g l W) ∘ₗ
    (LinearMap.mul ℂ (Module.End ℂ W.obj.V)).flip.compr₂ ξ ∘ₗ W.obj.ρ.toLinearMap ∘ₗ
      (G.smallSubalgebra q).val.toLinearMap

/-- The translate of an entry of a loop by `u`. -/
theorem translate_apply (b : moduliAlgebra D g) (l : SurfaceLoop g) (W : FreeLusztigRep G ℂ q)
    (ξ : Module.Dual ℂ (Module.End ℂ W.obj.V)) (u : G.smallSubalgebra q) :
    translate b l W ξ u =
      b * entriesOf (loopMatrix D g l W) (ξ ∘ₗ LinearMap.mulRight ℂ (W.obj.ρ u)) :=
  rfl

variable (D) (hq : G.IsFrobeniusOrder q) (hD : D.qRoot ^ orderOf q = 1)

/-- The element of `End V ⊗ u_q` of the double braidings with `V`. -/
def doubleLeg : Module.End ℂ V.obj.V ⊗[ℂ] G.smallSubalgebra q :=
  legElement V D hq hD true * legInverse V D hq hD false

/-- The element of the double braiding acts as the double braiding. -/
theorem smallLeg_doubleLeg (Z : FreeLusztigRep G ℂ q) :
    smallLeg V Z.obj.ρ (doubleLeg V D hq hD) = rMatrix D V Z * rMatrixOp D V Z := by
  rw [doubleLeg, smallLeg_mul, ← crossing_eq_smallLeg V D hq hD true,
    ← crossing_inv_eq_smallLeg V D hq hD false]
  refine congrArg (rMatrix D V Z * ·) (TensorProduct.ext' fun v z => ?_)
  rfl

/-- The map `∑ e ⊗ a ↦ ∑ 𝓡(a) (e ⊗ 1)`, for the braiding `𝓡` of the moduli algebra with `V`. -/
def braidMul : Module.End ℂ V.obj.V ⊗[ℂ] moduliAlgebra D g →ₗ[ℂ]
    Module.End ℂ V.obj.V ⊗[ℂ] moduliAlgebra D g :=
  TensorProduct.lift ((LinearMap.mul ℂ (Module.End ℂ V.obj.V ⊗[ℂ] moduliAlgebra D g)).flip.compl₁₂
    ((TensorProduct.mk ℂ (Module.End ℂ V.obj.V) (moduliAlgebra D g)).flip 1)
    (braidHom V D hq hD true g).toLinearMap)

/-- The value on a pure tensor. -/
@[simp]
theorem braidMul_tmul (e : Module.End ℂ V.obj.V) (a : moduliAlgebra D g) :
    braidMul V D hq hD (e ⊗ₜ[ℂ] a) = braidHom V D hq hD true g a * e ⊗ₜ[ℂ] 1 :=
  rfl

/-- Applied to a vector, the product is the action of the element of the inverse crossing. -/
theorem applyMatrix_braidMul (S : Module.End ℂ V.obj.V ⊗[ℂ] moduliAlgebra D g) (v : V.obj.V) :
    applyMatrix (braidMul V D hq hD S) v =
      smallLeg V (moduliAlgebra.action D g).act (legInverse V D hq hD true) (applyMatrix S v) := by
  induction S using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
  | tmul e a => rw [braidMul_tmul, applyMatrix_mul_const, applyMatrix_braidHom, applyMatrix_tmul]

/-- The map is multiplicative on the left. -/
theorem braidHom_mul_braidMul (b : moduliAlgebra D g)
    (S : Module.End ℂ V.obj.V ⊗[ℂ] moduliAlgebra D g) :
    braidHom V D hq hD true g b * braidMul V D hq hD S =
      braidMul V D hq hD ((LinearMap.mulLeft ℂ b).lTensor _ S) := by
  induction S using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, mul_add, hs, ht]
  | tmul e a =>
    rw [braidMul_tmul, LinearMap.lTensor_tmul, braidMul_tmul, LinearMap.mulLeft_apply, map_mul,
      mul_assoc]

/-- The contraction of `R X_W R⁻¹` after an element of `End V ⊗ u_q`. -/
theorem contractRight_pushed_mul_smallLeg (l : SurfaceLoop g) (W : FreeLusztigRep G ℂ q)
    (ξ : Module.Dual ℂ (Module.End ℂ W.obj.V))
    (Ω : Module.End ℂ V.obj.V ⊗[ℂ] G.smallSubalgebra q) :
    contractRight V.obj.V (moduliAlgebra D g) ξ
        (pushed D V W l * smallLeg V W.obj.ρ Ω ⊗ₜ[ℂ] 1) =
      braidMul V D hq hD ((translate 1 l W ξ).lTensor _ Ω) := by
  induction Ω using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, TensorProduct.add_tmul, mul_add, hs, ht]
  | tmul e u =>
    rw [LinearMap.lTensor_tmul, braidMul_tmul, translate_apply, one_mul, braidHom_entriesOf]
    exact contractRight_mul_map ξ _ e (W.obj.ρ u)

/-- A matrix `w` **translates** the entries of the loop `l`, for a space `E` of elements of the
moduli algebra, when it commutes with the braidings of the elements of `E` and moves `R X_W R⁻¹` to
`R X_W R₂₁` for the matrices `X_W` of the loop. -/
structure IsTranslating (E : Submodule ℂ (moduliAlgebra D g)) (l : SurfaceLoop g)
    (w : Module.End ℂ V.obj.V ⊗[ℂ] moduliAlgebra D g) : Prop where
  /-- It commutes with the braidings of the elements of `E`. -/
  commute : ∀ b ∈ E, Commute w (braidHom V D hq hD true g b)
  /-- It moves `R X_W R⁻¹` to `R X_W R₂₁`. -/
  semiconjBy : ∀ W : FreeLusztigRep G ℂ q,
    SemiconjBy (leftFactor W.obj.V w) (pushed D V W l) (crossed D V W l)

variable (g) in
/-- The combinations of the maps `u ↦ b ξ(X_W u)` with `b` in `E`. -/
def translates (E : Submodule ℂ (moduliAlgebra D g)) (l : SurfaceLoop g) :
    Submodule ℂ (G.smallSubalgebra q →ₗ[ℂ] moduliAlgebra D g) :=
  Submodule.span ℂ {T | ∃ b ∈ E, ∃ W ξ, T = translate b l W ξ}

variable {V D hq hD}

/-- The braiding of the value at `1` is conjugate to the values at the double braidings. -/
theorem IsTranslating.semiconjBy_braidHom {E : Submodule ℂ (moduliAlgebra D g)}
    {l : SurfaceLoop g} {w : Module.End ℂ V.obj.V ⊗[ℂ] moduliAlgebra D g}
    (hw : IsTranslating V D hq hD E l w) {T : G.smallSubalgebra q →ₗ[ℂ] moduliAlgebra D g}
    (hT : T ∈ translates D g E l) :
    SemiconjBy w (braidHom V D hq hD true g (T 1))
      (braidMul V D hq hD (T.lTensor _ (doubleLeg V D hq hD))) := by
  induction hT using Submodule.span_induction with
  | zero => simp
  | add S T _ _ hS hT =>
    rw [LinearMap.add_apply, map_add, LinearMap.lTensor_add, LinearMap.add_apply, map_add]
    exact hS.add_right hT
  | smul c T _ hT =>
    rw [LinearMap.smul_apply, map_smul, LinearMap.lTensor_smul, LinearMap.smul_apply, map_smul]
    rw [SemiconjBy, mul_smul_comm, smul_mul_assoc, hT.eq]
  | mem T h =>
    obtain ⟨b, hb, W, ξ, rfl⟩ := h
    have h1 : translate b l W ξ 1 = b * entriesOf (loopMatrix D g l W) ξ := by
      rw [translate_apply, OneMemClass.coe_one, map_one]
      rfl
    have h2 : translate (D := D) (g := g) b l W ξ = LinearMap.mulLeft ℂ b ∘ₗ translate 1 l W ξ :=
      LinearMap.ext fun u => by simp [translate_apply]
    have h3 : crossed D V W l =
        pushed D V W l * smallLeg V W.obj.ρ (doubleLeg V D hq hD) ⊗ₜ[ℂ] 1 := by
      have h : (rMatrix D V W * rMatrixOp D V W) ⊗ₜ[ℂ] (1 : moduliAlgebra D g) =
          (rUnit D V W).val * (rOpUnit D V W).val := by
        simp [rUnit, rOpUnit]
      rw [smallLeg_doubleLeg, h, crossed, pushed, mul_assoc, mul_assoc, mul_assoc,
        Units.inv_mul_cancel_left]
    rw [h1, map_mul, h2, LinearMap.lTensor_comp, LinearMap.comp_apply, ← braidHom_mul_braidMul,
      ← contractRight_pushed_mul_smallLeg, ← h3, braidHom_entriesOf]
    refine (hw.commute b hb).semiconjBy.mul_right ?_
    have h4 := congrArg (contractRight V.obj.V (moduliAlgebra D g) ξ) (hw.semiconjBy W).eq
    rw [(contractRight_leftFactor_mul ξ _ _).1, (contractRight_leftFactor_mul ξ _ _).2] at h4
    exact h4

/-- **The translations preserve the ideals that are stable under the small quantum group**, given
as the kernels of algebra maps: if `∑ b ξ(X_W)` is in such an ideal, so is `∑ b ξ(X_W u)` for the
coefficients `u` of the double braidings with `V`. -/
theorem IsTranslating.lTensor_doubleLeg_eq_zero {E : Submodule ℂ (moduliAlgebra D g)}
    {l : SurfaceLoop g} {w : Module.End ℂ V.obj.V ⊗[ℂ] moduliAlgebra D g} (hu : IsUnit w)
    (hw : IsTranslating V D hq hD E l w) {T : G.smallSubalgebra q →ₗ[ℂ] moduliAlgebra D g}
    (hT : T ∈ translates D g E l) {B : Type*} [Ring B] [Algebra ℂ B]
    {π : moduliAlgebra D g →ₐ[ℂ] B}
    (hπ : ∀ u ∈ G.smallSubalgebra q, ∀ a, π a = 0 → π ((moduliAlgebra.action D g).act u a) = 0)
    (h0 : π (T 1) = 0) :
    (π.toLinearMap ∘ₗ T).lTensor (Module.End ℂ V.obj.V) (doubleLeg V D hq hD) = 0 := by
  let ψ : Module.End ℂ V.obj.V ⊗[ℂ] moduliAlgebra D g →ₐ[ℂ] Module.End ℂ V.obj.V ⊗[ℂ] B :=
    Algebra.TensorProduct.map (AlgHom.id ℂ _) π
  have hψ : ∀ X v, applyMatrix (ψ X) v = π.toLinearMap.lTensor V.obj.V (applyMatrix X v) :=
    fun X v => applyMatrix_lTensor π.toLinearMap X v
  set S := T.lTensor (Module.End ℂ V.obj.V) (doubleLeg V D hq hD) with hS
  have h1 : ψ (braidHom V D hq hD true g (T 1)) = 0 := matrix_ext_apply fun v => by
    rw [hψ, applyMatrix_braidHom, map_zero, LinearMap.zero_apply]
    refine lTensor_smallLeg_eq_zero V hπ _ ?_
    rw [LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, h0, TensorProduct.tmul_zero]
  have h2 : ψ (braidMul V D hq hD S) = 0 := by
    have h := congrArg ψ (hw.semiconjBy_braidHom hT).eq
    rw [map_mul, map_mul, h1, mul_zero] at h
    obtain ⟨w', hw'⟩ := hu.exists_right_inv
    have h5 : ψ w * ψ w' = 1 := by
      rw [← map_mul, hw']
      exact ψ.toRingHom.map_one
    rw [← mul_one (ψ _), ← h5, ← mul_assoc, ← h, zero_mul]
  rw [LinearMap.lTensor_comp, LinearMap.comp_apply, ← hS]
  refine matrix_ext_apply fun v => ?_
  have h3 := hψ (braidMul V D hq hD S) v
  rw [h2, map_zero, LinearMap.zero_apply, applyMatrix_braidMul] at h3
  have h4 := lTensor_smallLeg_eq_zero V hπ (legElement V D hq hD true) h3.symm
  rw [(smallLeg_legElement_legInverse V D hq hD true _).1] at h4
  rw [map_zero, LinearMap.zero_apply]
  exact (applyMatrix_lTensor π.toLinearMap S v).trans h4

end FurtherTheorems.PuncturedSurface

end
