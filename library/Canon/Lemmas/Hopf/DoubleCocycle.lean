import Canon.Lemmas.Hopf.CocycleTwist
import Canon.Lemmas.Hopf.Cop
import Canon.Lemmas.Hopf.RMatrix

/-!
# The R-matrix as a 2-cocycle of two copies of a Hopf algebra

Let `U` be a Hopf algebra with a universal R-matrix `R`, and `U^e` the product of `U` with the
opposite coproduct and `U`.  Numbering the four copies of `U` in `U^e ⊗ U^e`, the element
`R₁₃ R₂₃` is a 2-cocycle of `U^e`, and the twist of `U^e` by it is the algebra `U ⊗ U` with the
coproduct `x ⊗ y ↦ R₂₃⁻¹ (Δ(x)₁₃ Δ(y)₂₄) R₂₃`.

## Main definitions

* `Hopf.placed`: an element of `U ⊗ U` at two places of an algebra.
* `Hopf.Enveloping`: the bialgebra `U^e`.
* `Hopf.Enveloping.cocycle`: the element `R₁₃ R₂₃`.

## Main results

* `Hopf.Enveloping.isTwoCocycle`: it is a 2-cocycle.
* `Hopf.Enveloping.twistComul_cocycle`: the twisted coproduct.
-/

open TensorProduct

noncomputable section

namespace Hopf

variable {k U X Y : Type*} [CommRing k] [Ring U] [HopfAlgebra k U] [Ring X] [Algebra k X] [Ring Y]
  [Algebra k Y]

/-- The element `∑ f(pᵢ) g(qᵢ)` for `r = ∑ pᵢ ⊗ qᵢ`. -/
def placed (f g : U →ₐ[k] X) : U ⊗[k] U →ₗ[k] X :=
  LinearMap.mul' k X ∘ₗ TensorProduct.map f.toLinearMap g.toLinearMap

@[simp] theorem placed_tmul (f g : U →ₐ[k] X) (x y : U) : placed f g (x ⊗ₜ[k] y) = f x * g y := rfl

theorem map_placed (φ : X →ₐ[k] Y) (f g : U →ₐ[k] X) (r : U ⊗[k] U) :
    φ (placed f g r) = placed (φ.comp f) (φ.comp g) r := by
  induction r using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b => simp

/-- For `e x = ∑ f(x₁) g(x₂)` the first law of a universal R-matrix. -/
theorem IsUniversalRMatrix.placed_comul_left {R : U ⊗[k] U} (hR : IsUniversalRMatrix k R)
    {e f g h : U →ₐ[k] X} (he : ∀ x, e x = placed f g (Coalgebra.comul x))
    (hgh : ∀ x y, Commute (g x) (h y)) : placed e h R = placed f h R * placed g h R := by
  let φ : (U ⊗[k] U) ⊗[k] U →ₗ[k] X :=
    LinearMap.mul' k X ∘ₗ TensorProduct.map (placed f g) h.toLinearMap
  have h₁ : ∀ r, placed e h r = φ ((Coalgebra.comul (R := k) (A := U)).rTensor U r) := fun r => by
    induction r using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b => simp [φ, he]
  have h₂ : ∀ r s, φ (leg13 k r * leg23 k s) = placed f h r * placed g h s := fun r s => by
    induction r using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, add_mul, hx, hy]
    | tmul a b =>
      induction s using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, mul_add, hx, hy]
      | tmul c d =>
        simp only [leg13_tmul, leg23_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, φ,
          LinearMap.comp_apply, TensorProduct.map_tmul, placed_tmul, LinearMap.mul'_apply,
          AlgHom.toLinearMap_apply, map_mul]
        rw [mul_assoc, mul_assoc, ← mul_assoc (g c), (hgh c b).eq, mul_assoc]
  rw [h₁, hR.comul_fst, h₂]

/-- For `e x = ∑ f(x₁) g(x₂)` the second law of a universal R-matrix. -/
theorem IsUniversalRMatrix.placed_comul_right {R : U ⊗[k] U} (hR : IsUniversalRMatrix k R)
    {e f g h : U →ₐ[k] X} (he : ∀ x, e x = placed f g (Coalgebra.comul x))
    (hgh : ∀ x y, Commute (g x) (h y)) (hgf : ∀ x y, Commute (g x) (f y)) :
    placed h e R = placed h g R * placed h f R := by
  let φ : (U ⊗[k] U) ⊗[k] U →ₗ[k] X := LinearMap.mul' k X ∘ₗ
    TensorProduct.map h.toLinearMap (placed f g) ∘ₗ (TensorProduct.assoc k U U U).toLinearMap
  have h₁ : ∀ r, placed h e r = φ ((TensorProduct.assoc k U U U).symm
      ((Coalgebra.comul (R := k) (A := U)).lTensor U r)) := fun r => by
    induction r using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b => simp [φ, he]
  have h₂ : ∀ r s, φ (leg13 k r * leg12 k s) = placed h g r * placed h f s := fun r s => by
    induction r using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, add_mul, hx, hy]
    | tmul a b =>
      induction s using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, mul_add, hx, hy]
      | tmul c d =>
        simp only [leg13_tmul, leg12_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, φ,
          LinearMap.comp_apply, TensorProduct.map_tmul, placed_tmul, LinearMap.mul'_apply,
          AlgHom.toLinearMap_apply, map_mul, LinearEquiv.coe_coe, TensorProduct.assoc_tmul]
        rw [mul_assoc, mul_assoc, ← mul_assoc (g b), (hgh b c).eq, mul_assoc, (hgf b d).eq]
  rw [h₁, hR.comul_snd, h₂]

/-- The Yang–Baxter equation at three commuting places. -/
theorem IsUniversalRMatrix.placed_yangBaxter {R : U ⊗[k] U} (hR : IsUniversalRMatrix k R)
    {f g h : U →ₐ[k] X} (hfg : ∀ x y, Commute (f x) (g y)) (hfh : ∀ x y, Commute (f x) (h y))
    (hgh : ∀ x y, Commute (g x) (h y)) :
    placed f g R * placed f h R * placed g h R = placed g h R * placed f h R * placed f g R := by
  let φ : (U ⊗[k] U) ⊗[k] U →ₐ[k] X := Algebra.TensorProduct.lift
    (Algebra.TensorProduct.lift f g hfg) h fun x y => by
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => rw [map_add]; exact hx.add_left hy
      | tmul a b => exact (hfh a y).mul_left (hgh b y)
  have h₁ : ∀ r, φ (leg12 k r) = placed f g r := fun r => by
    induction r using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b => simp [φ]
  have h₂ : ∀ r, φ (leg13 k r) = placed f h r := fun r => by
    induction r using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b => simp [φ]
  have h₃ : ∀ r, φ (leg23 k r) = placed g h r := fun r => by
    induction r using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b => simp [φ]
  rw [← h₁, ← h₂, ← h₃, ← map_mul, ← map_mul, ← map_mul, ← map_mul, hR.yangBaxter]

/-- Commuting places give a homomorphism. -/
theorem placed_mul {f g : U →ₐ[k] X} (hfg : ∀ x y, Commute (f x) (g y)) (r s : U ⊗[k] U) :
    placed f g (r * s) = placed f g r * placed f g s := by
  have h : ∀ r, Algebra.TensorProduct.lift f g hfg r = placed f g r := fun r => by
    induction r using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b => simp
  rw [← h, ← h, ← h, map_mul]

theorem placed_one (f g : U →ₐ[k] X) : placed f g 1 = 1 := by
  rw [Algebra.TensorProduct.one_def, placed_tmul, map_one, map_one, one_mul]

/-- Elements at commuting places commute. -/
theorem commute_placed {f g f' g' : U →ₐ[k] X} (h₁ : ∀ x y, Commute (f x) (f' y))
    (h₂ : ∀ x y, Commute (f x) (g' y)) (h₃ : ∀ x y, Commute (g x) (f' y))
    (h₄ : ∀ x y, Commute (g x) (g' y)) (r s : U ⊗[k] U) :
    Commute (placed f g r) (placed f' g' s) := by
  induction r using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add]; exact hx.add_left hy
  | tmul a b =>
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add]; exact hx.add_right hy
    | tmul c d =>
      exact ((h₁ a c).mul_right (h₂ a d)).mul_left ((h₃ b c).mul_right (h₄ b d))

/-- The R-matrix at two commuting places, as an invertible element. -/
def IsUniversalRMatrix.placedUnit {R : U ⊗[k] U} (hR : IsUniversalRMatrix k R) {f g : U →ₐ[k] X}
    (hfg : ∀ x y, Commute (f x) (g y)) : Xˣ where
  val := placed f g R
  inv := placed f g ((HopfAlgebra.antipode k).rTensor U R)
  val_inv := by rw [← placed_mul hfg, hR.mul_antipode_rTensor, placed_one]
  inv_val := by rw [← placed_mul hfg, hR.antipode_rTensor_mul, placed_one]

/-- Rearranging a product by two Yang–Baxter equations and three commutations. -/
theorem mul_eq_mul_of_yangBaxter {M : Type*} [Monoid M] {a b c d e f : M}
    (h₁ : a * b * c = c * b * a) (h₂ : d * e * c = c * e * d) (h₃ : Commute f a)
    (h₄ : Commute f d) (h₅ : Commute e a) :
    c * b * (e * f) * (a * d) = a * b * (d * e) * (c * f) := by
  calc c * b * (e * f) * (a * d) = c * b * e * (f * a) * d := by simp only [mul_assoc]
    _ = c * b * (e * a) * (f * d) := by rw [h₃.eq]; simp only [mul_assoc]
    _ = c * b * a * e * d * f := by rw [h₄.eq, h₅.eq]; simp only [mul_assoc]
    _ = a * b * (c * e * d) * f := by rw [← h₁]; simp only [mul_assoc]
    _ = a * b * (d * e) * (c * f) := by rw [← h₂]; simp only [mul_assoc]

variable (k U) in
/-- The bialgebra `U^e`: the product of `U` with the opposite coproduct and `U`. -/
abbrev Enveloping : Type _ := Cop k U ⊗[k] U

namespace Enveloping

variable (k U) in
/-- The first factor of `U^e`. -/
def fst : U →ₐ[k] Enveloping k U :=
  (Algebra.TensorProduct.includeLeft : Cop k U →ₐ[k] Cop k U ⊗[k] U)

variable (k U) in
/-- The second factor of `U^e`. -/
def snd : U →ₐ[k] Enveloping k U := Algebra.TensorProduct.includeRight

/-- An element of the left factor of a tensor product commutes with one of the right factor. -/
theorem commute_includeLeft_includeRight {A B : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
    (x : A) (y : B) : Commute ((Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] B) x)
      ((Algebra.TensorProduct.includeRight : B →ₐ[k] A ⊗[k] B) y) := by
  simp [commute_iff_eq]

/-- The factors commute. -/
theorem commute_fst_snd (x y : U) : Commute (fst k U x) (snd k U y) :=
  commute_includeLeft_includeRight (A := Cop k U) (B := U) x y

/-- `Δ (x ⊗ 1) = ∑ (x₂ ⊗ 1) ⊗ (x₁ ⊗ 1)`. -/
theorem comul_fst (x : U) : Coalgebra.comul (R := k) (fst k U x) =
    placed (Algebra.TensorProduct.includeRight.comp (fst k U))
      (Algebra.TensorProduct.includeLeft.comp (fst k U)) (Coalgebra.comul (R := k) x) := by
  have h : (TensorProduct.AlgebraTensorModule.tensorTensorTensorComm k k k k
      (Cop k U) (Cop k U) U U).toLinearMap ∘ₗ
        (TensorProduct.mk k (Cop k U ⊗[k] Cop k U) (U ⊗[k] U)).flip 1 ∘ₗ
          (TensorProduct.comm k U U).toLinearMap =
      placed (X := Enveloping k U ⊗[k] Enveloping k U)
        (Algebra.TensorProduct.includeRight.comp (fst k U))
        (Algebra.TensorProduct.includeLeft.comp (fst k U)) := TensorProduct.ext' fun a b => by
    refine Eq.trans ?_ (Algebra.TensorProduct.tmul_mul_tmul (1 : Enveloping k U) (fst k U b)
      (fst k U a) 1).symm
    rw [one_mul, mul_one]
    rfl
  refine Eq.trans ?_ (LinearMap.congr_fun h _)
  exact congrArg (fun t => TensorProduct.AlgebraTensorModule.tensorTensorTensorComm k k k k
    (Cop k U) (Cop k U) U U (_ ⊗ₜ[k] t)) (Bialgebra.comul_one (R := k) (A := U))

/-- `Δ (1 ⊗ y) = ∑ (1 ⊗ y₁) ⊗ (1 ⊗ y₂)`. -/
theorem comul_snd (y : U) : Coalgebra.comul (R := k) (snd k U y) =
    placed (Algebra.TensorProduct.includeLeft.comp (snd k U))
      (Algebra.TensorProduct.includeRight.comp (snd k U)) (Coalgebra.comul (R := k) y) := by
  have h : (TensorProduct.AlgebraTensorModule.tensorTensorTensorComm k k k k
      (Cop k U) (Cop k U) U U).toLinearMap ∘ₗ
        TensorProduct.mk k (Cop k U ⊗[k] Cop k U) (U ⊗[k] U) 1 =
      placed (X := Enveloping k U ⊗[k] Enveloping k U)
        (Algebra.TensorProduct.includeLeft.comp (snd k U))
        (Algebra.TensorProduct.includeRight.comp (snd k U)) := TensorProduct.ext' fun a b => by
    refine Eq.trans ?_ (Algebra.TensorProduct.tmul_mul_tmul (snd k U a) (1 : Enveloping k U) 1
      (snd k U b)).symm
    rw [one_mul, mul_one]
    rfl
  refine Eq.trans ?_ (LinearMap.congr_fun h _)
  exact congrArg (fun t => TensorProduct.AlgebraTensorModule.tensorTensorTensorComm k k k k
    (Cop k U) (Cop k U) U U (t ⊗ₜ[k] _)) (Bialgebra.comul_one (R := k) (A := Cop k U))

/-- The counit of the first factor. -/
theorem counit_fst (x : U) :
    Coalgebra.counit (R := k) (fst k U x) = Coalgebra.counit (R := k) x := by
  refine (congrArg (· • Coalgebra.counit (R := k) x)
    (Bialgebra.counit_one (R := k) (A := U))).trans ?_
  rw [one_smul]

/-- The counit of the second factor. -/
theorem counit_snd (y : U) :
    Coalgebra.counit (R := k) (snd k U y) = Coalgebra.counit (R := k) y := by
  refine (congrArg (Coalgebra.counit (R := k) y • ·)
    (Bialgebra.counit_one (R := k) (A := Cop k U))).trans ?_
  rw [smul_eq_mul, mul_one]

/-- `R₁₃ R₂₃` as an invertible element of `U^e ⊗ U^e`. -/
def cocycle {R : U ⊗[k] U} (hR : IsUniversalRMatrix k R) :
    (Enveloping k U ⊗[k] Enveloping k U)ˣ :=
  hR.placedUnit (f := Algebra.TensorProduct.includeLeft.comp (fst k U))
      (g := Algebra.TensorProduct.includeRight.comp (fst k U))
      (fun _ _ => commute_includeLeft_includeRight _ _) *
    hR.placedUnit (f := Algebra.TensorProduct.includeLeft.comp (snd k U))
      (g := Algebra.TensorProduct.includeRight.comp (fst k U))
      fun _ _ => commute_includeLeft_includeRight _ _

/-- `R₁₃ R₂₃` is a 2-cocycle of `U^e`. -/
theorem isTwoCocycle {R : U ⊗[k] U} (hR : IsUniversalRMatrix k R) : IsTwoCocycle (cocycle hR) where
  counit_left := by
    let φ : Enveloping k U ⊗[k] Enveloping k U →ₐ[k] Enveloping k U :=
      (Algebra.TensorProduct.lid k (Enveloping k U)).toAlgHom.comp (Algebra.TensorProduct.map
        (Bialgebra.counitAlgHom k (Enveloping k U)) (AlgHom.id k (Enveloping k U)))
    have h : ∀ f : U →ₐ[k] Enveloping k U, (∀ x, Coalgebra.counit (R := k) (f x) =
        Coalgebra.counit (R := k) x) → φ (placed (Algebra.TensorProduct.includeLeft.comp f)
          (Algebra.TensorProduct.includeRight.comp (fst k U)) R) = 1 := fun f hf => by
      have e : ∀ r, φ (placed (Algebra.TensorProduct.includeLeft.comp f)
          (Algebra.TensorProduct.includeRight.comp (fst k U)) r) =
            fst k U (counitLeft k U r) := fun r => by
        induction r using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => simp only [map_add, hx, hy]
        | tmul a b => simp [φ, hf]
      rw [e, hR.counitLeft_eq_one, map_one]
    change φ (placed _ _ R * placed _ _ R) = 1
    rw [map_mul, h _ counit_fst, h _ counit_snd, one_mul]
  counit_right := by
    let φ : Enveloping k U ⊗[k] Enveloping k U →ₐ[k] Enveloping k U :=
      (Algebra.TensorProduct.rid k k (Enveloping k U)).toAlgHom.comp (Algebra.TensorProduct.map
        (AlgHom.id k (Enveloping k U)) (Bialgebra.counitAlgHom k (Enveloping k U)))
    have h : ∀ f : U →ₐ[k] Enveloping k U, φ (placed (Algebra.TensorProduct.includeLeft.comp f)
          (Algebra.TensorProduct.includeRight.comp (fst k U)) R) = 1 := fun f => by
      have e : ∀ r, φ (placed (Algebra.TensorProduct.includeLeft.comp f)
          (Algebra.TensorProduct.includeRight.comp (fst k U)) r) =
            f (counitRight k U r) := fun r => by
        induction r using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => simp only [map_add, hx, hy]
        | tmul a b => simp [φ, counit_fst]
      rw [e, hR.counitRight_eq_one, map_one]
    change φ (placed _ _ R * placed _ _ R) = 1
    rw [map_mul, h, h, one_mul]
  cocycle := by
    set E := Enveloping k U
    let α : E ⊗[k] E →ₐ[k] E ⊗[k] (E ⊗[k] E) :=
      (Algebra.TensorProduct.assoc k k k E E E).toAlgHom.comp Algebra.TensorProduct.includeLeft
    let β : E ⊗[k] E →ₐ[k] E ⊗[k] (E ⊗[k] E) := Algebra.TensorProduct.includeRight
    let κ₁ := (Algebra.TensorProduct.includeLeft : E →ₐ[k] E ⊗[k] (E ⊗[k] E)).comp (fst k U)
    let κ₂ := (Algebra.TensorProduct.includeLeft : E →ₐ[k] E ⊗[k] (E ⊗[k] E)).comp (snd k U)
    let κ₃ := β.comp (Algebra.TensorProduct.includeLeft.comp (fst k U))
    let κ₄ := β.comp (Algebra.TensorProduct.includeLeft.comp (snd k U))
    let κ₅ := β.comp (Algebra.TensorProduct.includeRight.comp (fst k U))
    let Φ : E ⊗[k] E →ₐ[k] E ⊗[k] (E ⊗[k] E) :=
      (Algebra.TensorProduct.assoc k k k E E E).toAlgHom.comp
        (Algebra.TensorProduct.map (Bialgebra.comulAlgHom k E) (AlgHom.id k E))
    let Ψ : E ⊗[k] E →ₐ[k] E ⊗[k] (E ⊗[k] E) :=
      Algebra.TensorProduct.map (AlgHom.id k E) (Bialgebra.comulAlgHom k E)
    have c₁₃ : ∀ x y, Commute (κ₁ x) (κ₃ y) := fun _ _ => commute_includeLeft_includeRight _ _
    have c₁₅ : ∀ x y, Commute (κ₁ x) (κ₅ y) := fun _ _ => commute_includeLeft_includeRight _ _
    have c₂₃ : ∀ x y, Commute (κ₂ x) (κ₃ y) := fun _ _ => commute_includeLeft_includeRight _ _
    have c₂₅ : ∀ x y, Commute (κ₂ x) (κ₅ y) := fun _ _ => commute_includeLeft_includeRight _ _
    have c₁₄ : ∀ x y, Commute (κ₁ x) (κ₄ y) := fun _ _ => commute_includeLeft_includeRight _ _
    have c₂₄ : ∀ x y, Commute (κ₂ x) (κ₄ y) := fun _ _ => commute_includeLeft_includeRight _ _
    have c₃₅ : ∀ x y, Commute (κ₃ x) (κ₅ y) := fun x y =>
      (commute_includeLeft_includeRight (fst k U x) (fst k U y)).map β
    have c₄₅ : ∀ x y, Commute (κ₄ x) (κ₅ y) := fun x y =>
      (commute_includeLeft_includeRight (snd k U x) (fst k U y)).map β
    have e₅ : Φ.comp (Algebra.TensorProduct.includeRight.comp (fst k U)) = κ₅ :=
      AlgHom.ext fun x => by
        simp [Φ, κ₅, β, Algebra.TensorProduct.one_def]
    have e₁ : Φ (cocycle hR).val =
        placed κ₃ κ₅ R * placed κ₁ κ₅ R * (placed κ₂ κ₅ R * placed κ₄ κ₅ R) := by
      change Φ (placed _ _ R * placed _ _ R) = _
      rw [map_mul, map_placed, map_placed, e₅]
      congr 1
      · refine hR.placed_comul_left (fun x => ?_) c₁₅
        change α (Coalgebra.comul (R := k) (fst k U x)) = _
        rw [comul_fst, map_placed]
        rfl
      · refine hR.placed_comul_left (fun x => ?_) c₄₅
        change α (Coalgebra.comul (R := k) (snd k U x)) = _
        rw [comul_snd, map_placed]
        rfl
    have e₂ : α (cocycle hR).val = placed κ₁ κ₃ R * placed κ₂ κ₃ R := by
      change α (placed _ _ R * placed _ _ R) = _
      rw [map_mul, map_placed, map_placed]
      rfl
    have e₃ : Ψ (cocycle hR).val =
        placed κ₁ κ₃ R * placed κ₁ κ₅ R * (placed κ₂ κ₃ R * placed κ₂ κ₅ R) := by
      change Ψ (placed _ _ R * placed _ _ R) = _
      have h : ∀ x, Ψ.comp (Algebra.TensorProduct.includeRight.comp (fst k U)) x =
          placed κ₅ κ₃ (Coalgebra.comul (R := k) x) := fun x => by
        change β (Coalgebra.comul (R := k) (fst k U x)) = _
        rw [comul_fst, map_placed]
      have h₁ : Ψ.comp (Algebra.TensorProduct.includeLeft.comp (fst k U)) = κ₁ :=
        AlgHom.ext fun x => by simp [Ψ, κ₁, Algebra.TensorProduct.one_def]
      have h₂ : Ψ.comp (Algebra.TensorProduct.includeLeft.comp (snd k U)) = κ₂ :=
        AlgHom.ext fun x => by simp [Ψ, κ₂, Algebra.TensorProduct.one_def]
      rw [map_mul, map_placed, map_placed, h₁, h₂,
        hR.placed_comul_right h (fun x y => (c₁₃ y x).symm) c₃₅,
        hR.placed_comul_right h (fun x y => (c₂₃ y x).symm) c₃₅]
    have e₄ : β (cocycle hR).val = placed κ₃ κ₅ R * placed κ₄ κ₅ R := by
      change β (placed _ _ R * placed _ _ R) = _
      rw [map_mul, map_placed, map_placed]
    have y₁ := hR.placed_yangBaxter c₁₃ c₁₅ c₃₅
    have y₂ := hR.placed_yangBaxter c₂₃ c₂₅ c₃₅
    have c₁₂ : ∀ x y, Commute (κ₁ x) (κ₂ y) := fun x y =>
      (commute_fst_snd x y).map (Algebra.TensorProduct.includeLeft : E →ₐ[k] E ⊗[k] (E ⊗[k] E))
    have c₃₄ : ∀ x y, Commute (κ₃ x) (κ₄ y) := fun x y =>
      ((commute_fst_snd x y).map (Algebra.TensorProduct.includeLeft : E →ₐ[k] E ⊗[k] E)).map β
    have z₁ := commute_placed (fun x y => (c₁₄ y x).symm) (fun x y => (c₃₄ y x).symm)
      (fun x y => (c₁₅ y x).symm) (fun x y => (c₃₅ y x).symm) R R
    have z₂ := commute_placed (fun x y => (c₂₄ y x).symm) (fun x y => (c₃₄ y x).symm)
      (fun x y => (c₂₅ y x).symm) (fun x y => (c₃₅ y x).symm) R R
    have z₃ := commute_placed (fun x y => (c₁₂ y x).symm) c₂₃
      (fun x y => (c₁₅ y x).symm) (fun x y => (c₃₅ y x).symm) R R
    refine (map_mul _ _ _).trans ?_
    change Φ _ * α _ = Ψ _ * β _
    rw [e₁, e₂, e₃, e₄]
    exact mul_eq_mul_of_yangBaxter y₁ y₂ z₁ z₂ z₃

/-- `Δ (x ⊗ y) = ∑ (x₂ ⊗ y₁) ⊗ (x₁ ⊗ y₂)`. -/
theorem comul_fst_mul_snd (x y : U) :
    Coalgebra.comul (R := k) (fst k U x * snd k U y) =
      placed (Algebra.TensorProduct.includeLeft.comp (fst k U))
        (Algebra.TensorProduct.includeRight.comp (fst k U))
        (TensorProduct.comm k U U (Coalgebra.comul (R := k) x)) *
      placed (Algebra.TensorProduct.includeLeft.comp (snd k U))
        (Algebra.TensorProduct.includeRight.comp (snd k U)) (Coalgebra.comul (R := k) y) := by
  rw [Bialgebra.comul_mul, comul_fst, comul_snd]
  congr 1
  generalize Coalgebra.comul (R := k) x = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b => exact (commute_includeLeft_includeRight (fst k U b) (fst k U a)).eq.symm

/-- The twist of `U^e` by `R₁₃ R₂₃` has the coproduct `x ⊗ y ↦ R₂₃⁻¹ τ₂₃(Δ(x) ⊗ Δ(y)) R₂₃`. -/
theorem twistComul_cocycle {R : U ⊗[k] U} (hR : IsUniversalRMatrix k R) (x y : U) :
    let r₂₃ := hR.placedUnit (f := Algebra.TensorProduct.includeLeft.comp (snd k U))
      (g := Algebra.TensorProduct.includeRight.comp (fst k U))
      fun _ _ => commute_includeLeft_includeRight _ _
    twistComul (cocycle hR) (fst k U x * snd k U y) = (r₂₃⁻¹).val *
      (placed (Algebra.TensorProduct.includeLeft.comp (fst k U))
        (Algebra.TensorProduct.includeRight.comp (fst k U)) (Coalgebra.comul (R := k) x) *
      placed (Algebra.TensorProduct.includeLeft.comp (snd k U))
        (Algebra.TensorProduct.includeRight.comp (snd k U)) (Coalgebra.comul (R := k) y)) *
      r₂₃.val := by
  intro r₂₃
  set E := Enveloping k U
  let κ₁ : U →ₐ[k] E ⊗[k] E := Algebra.TensorProduct.includeLeft.comp (fst k U)
  let κ₂ : U →ₐ[k] E ⊗[k] E := Algebra.TensorProduct.includeLeft.comp (snd k U)
  let κ₃ : U →ₐ[k] E ⊗[k] E := Algebra.TensorProduct.includeRight.comp (fst k U)
  let κ₄ : U →ₐ[k] E ⊗[k] E := Algebra.TensorProduct.includeRight.comp (snd k U)
  have c₁₃ : ∀ x y, Commute (κ₁ x) (κ₃ y) := fun _ _ => commute_includeLeft_includeRight _ _
  have c₁₄ : ∀ x y, Commute (κ₁ x) (κ₄ y) := fun _ _ => commute_includeLeft_includeRight _ _
  have c₂₃ : ∀ x y, Commute (κ₂ x) (κ₃ y) := fun _ _ => commute_includeLeft_includeRight _ _
  have c₁₂ : ∀ x y, Commute (κ₁ x) (κ₂ y) := fun x y =>
    (commute_fst_snd x y).map (Algebra.TensorProduct.includeLeft : E →ₐ[k] E ⊗[k] E)
  have c₃₄ : ∀ x y, Commute (κ₃ x) (κ₄ y) := fun x y =>
    (commute_fst_snd x y).map (Algebra.TensorProduct.includeRight : E →ₐ[k] E ⊗[k] E)
  let r₁₃ := hR.placedUnit c₁₃
  have h₂ : placed κ₁ κ₃ (TensorProduct.comm k U U (Coalgebra.comul (R := k) x)) * r₁₃.val =
      r₁₃.val * placed κ₁ κ₃ (Coalgebra.comul (R := k) x) := by
    change _ * placed κ₁ κ₃ R = placed κ₁ κ₃ R * _
    rw [← placed_mul c₁₃, ← placed_mul c₁₃, hR.mul_comul]
  have h₅ : Commute (placed κ₂ κ₄ (Coalgebra.comul (R := k) y)) r₁₃.val :=
    commute_placed (fun x y => (c₁₂ y x).symm) c₂₃ (fun x y => (c₁₄ y x).symm)
      (fun x y => (c₃₄ y x).symm) (Coalgebra.comul (R := k) y) R
  rw [twistComul_apply, comul_fst_mul_snd]
  change ((r₁₃ * r₂₃)⁻¹).val * (placed κ₁ κ₃ _ * placed κ₂ κ₄ _) * (r₁₃.val * r₂₃.val) =
    (r₂₃⁻¹).val * (placed κ₁ κ₃ _ * placed κ₂ κ₄ _) * r₂₃.val
  calc ((r₁₃ * r₂₃)⁻¹).val * (placed κ₁ κ₃ (TensorProduct.comm k U U (Coalgebra.comul (R := k) x)) *
        placed κ₂ κ₄ (Coalgebra.comul (R := k) y)) * (r₁₃.val * r₂₃.val)
      = (r₂₃⁻¹).val * ((r₁₃⁻¹).val *
          (placed κ₁ κ₃ (TensorProduct.comm k U U (Coalgebra.comul (R := k) x)) *
          (placed κ₂ κ₄ (Coalgebra.comul (R := k) y) * r₁₃.val))) * r₂₃.val := by
        rw [mul_inv_rev, Units.val_mul]; simp only [mul_assoc]
    _ = (r₂₃⁻¹).val * ((r₁₃⁻¹).val *
          (placed κ₁ κ₃ (TensorProduct.comm k U U (Coalgebra.comul (R := k) x)) * r₁₃.val *
          placed κ₂ κ₄ (Coalgebra.comul (R := k) y))) * r₂₃.val := by
        rw [h₅.eq]; simp only [mul_assoc]
    _ = _ := by
        rw [h₂, mul_assoc r₁₃.val, Units.inv_mul_cancel_left]

end Enveloping

end Hopf
