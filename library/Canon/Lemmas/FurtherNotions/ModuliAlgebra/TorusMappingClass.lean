/-
The action of the mapping class group of the punctured torus on its moduli algebra.
-/
import Canon.Lemmas.FurtherNotions.ModuliAlgebra.HandleLaws
import Canon.Lemmas.ShortProofs.CharacterVariety.Vacuum.Spanning
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# The mapping class group of the punctured torus

Let `L`, `D` be the matrices of the loops `a 0`, `b 0` of the punctured torus times the twist.  The
words `w` in `L`, `D` with a fusion are loop families, and a pair of words with an exchange is the
image of `L`, `D` under an endomorphism of the moduli algebra.

* `FurtherNotions.ModuliAlgebra.exists_algHom_words`: the endomorphism of a pair of words.
* `FurtherNotions.ModuliAlgebra.exists_mappingClassAction`: the action of the universal central
  extension of `SL₂(ℤ)`.
-/

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup ChainFactorization
open ChainFactorization.ModuliGenerators FurtherTheory.CharacterVariety
open ShortProofs.CharacterVariety.Model ShortProofs.CharacterVariety.Vacuum

noncomputable section

namespace FurtherNotions.ModuliAlgebra

section Words

/-- The value of a word in two letters. -/
def value {H : Type*} [Group H] (a b : H) : FreeGroup Bool →* H :=
  FreeGroup.lift fun i => cond i b a

/-- Homomorphisms carry values of words to values of words. -/
theorem map_value {H K : Type*} [Group H] [Group K] (f : H →* K) (a b : H) (w : FreeGroup Bool) :
    f (value a b w) = value (f a) (f b) w :=
  DFunLike.congr_fun (FreeGroup.ext_hom (f.comp (value a b)) (value (f a) (f b)) fun i => by
    cases i <;> simp [value]) w

/-- Every word has the value one if both letters are one. -/
theorem value_one {H : Type*} [Group H] (w : FreeGroup Bool) : value (1 : H) 1 w = 1 :=
  DFunLike.congr_fun (FreeGroup.ext_hom (value (1 : H) 1) 1 fun i => by cases i <;> simp [value]) w

/-- The word has a fusion under the laws of a handle. -/
def HasFusion (w : FreeGroup Bool) : Prop :=
  ∀ {H : Type 1} [Group H] {Q a b x y : H}, HandleLaws Q a b x y →
    value (Q * (a * x)) (Q * (b * y)) w = Q * (value a b w * value x y w)

/-- The two words have the exchange of the two loops of a handle. -/
def HasExchange (v w : FreeGroup Bool) : Prop :=
  ∀ {H : Type 1} [Group H] {Q a b x y : H}, HandleLaws Q a b x y →
    SemiconjBy (value a b v) (value x y w) (value x y w * Q)

section Handle

variable {H : Type*} [Group H] (a b : H)

/-- The first letter. -/
abbrev wordA : FreeGroup Bool := .of false

/-- The second letter. -/
abbrev wordB : FreeGroup Bool := .of true

/-- The word of the first letter has the value `a`. -/
@[simp]
theorem value_wordA : value a b wordA = a := by simp [value]

/-- The word of the second letter has the value `b`. -/
@[simp]
theorem value_wordB : value a b wordB = b := by simp [value]

end Handle

/-- The first letter has a fusion. -/
theorem hasFusion_wordA : HasFusion wordA := fun _ => by simp only [value_wordA]

/-- The second letter has a fusion. -/
theorem hasFusion_wordB : HasFusion wordB := fun _ => by simp only [value_wordB]

/-- The word `b a` has a fusion. -/
theorem hasFusion_mul : HasFusion (wordB * wordA) := fun {H _ Q a b x y} h => by
  simp only [map_mul, value_wordA, value_wordB, ← h.fusion_mul]
  calc _ = Q * (b * y * Q * (a * x)) := by group
    _ = _ := by rw [← h.commute_by.eq]; group

/-- The word `b a⁻¹` has a fusion. -/
theorem hasFusion_div : HasFusion (wordB * wordA⁻¹) := fun {H _ Q a b x y} h => by
  simp only [map_mul, map_inv, value_wordA, value_wordB, ← h.fusion_div]
  calc _ = Q * (b * y) * ((a * x)⁻¹ * Q⁻¹) := by group
    _ = b * y * (a * x)⁻¹ := by
      rw [← h.commute_ax.inv_inv.eq, h.commute_by.eq]; group
    _ = _ := by group

/-- The word `b a⁻¹ b⁻¹` has a fusion. -/
theorem hasFusion_conj' : HasFusion (wordB * wordA⁻¹ * wordB⁻¹) := fun {H _ Q a b x y} h => by
  simp only [map_mul, map_inv, value_wordA, value_wordB, ← h.fusion_conj']
  have h1 : Commute Q (b * y * (a * x)⁻¹) := h.commute_by.mul_right h.commute_ax.inv_right
  calc _ = Q * (b * y * (a * x)⁻¹) * (Q⁻¹ * (b * y)⁻¹ * Q⁻¹) := by group
    _ = b * y * (a * x)⁻¹ * (b * y)⁻¹ * Q⁻¹ := by rw [h1.eq]; group
    _ = Q⁻¹ * (b * y * (a * x)⁻¹ * (b * y)⁻¹) :=
      (h1.mul_right h.commute_by.inv_right).inv_left.eq.symm
    _ = _ := by group

/-- The word `a⁻¹ b⁻¹ a` has a fusion. -/
theorem hasFusion_conj : HasFusion (wordA⁻¹ * wordB⁻¹ * wordA) := fun {H _ Q a b x y} h => by
  simp only [map_mul, map_inv, value_wordA, value_wordB, ← h.fusion_conj]
  calc _ = (a * x)⁻¹ * Q⁻¹ * (b * y)⁻¹ * (a * x) := by group
    _ = _ := by rw [← h.commute_ax.inv_inv.eq]; group

end Words

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} (D : RibbonDatum G ℂ q)

/-- The twist on an object, as a matrix with values in the moduli algebra. -/
def thetaUnit (V : FreeLusztigRep G ℂ q) : (Module.End ℂ V.obj.V ⊗[ℂ] moduliAlgebra D 1)ˣ :=
  Units.map (Algebra.TensorProduct.includeLeft (R := ℂ) (S := ℂ)).toMonoidHom
    ⟨((braidTwist D).hom.app V).hom.1, ((braidTwist D).inv.app V).hom.1,
      congrArg (fun f : V ⟶ V => f.hom.1) ((braidTwist D).inv_hom_id_app V),
      congrArg (fun f : V ⟶ V => f.hom.1) ((braidTwist D).hom_inv_id_app V)⟩

/-- The matrix of a loop times the twist. -/
def framed (l : SurfaceLoop 1) (V : FreeLusztigRep G ℂ q) :
    (Module.End ℂ V.obj.V ⊗[ℂ] moduliAlgebra D 1)ˣ :=
  thetaUnit D V * matrixUnit D l V

/-- The word in the two framed loops, without the twist. -/
def loopWord (w : FreeGroup Bool) (V : FreeLusztigRep G ℂ q) :
    (Module.End ℂ V.obj.V ⊗[ℂ] moduliAlgebra D 1)ˣ :=
  (thetaUnit D V)⁻¹ * value (framed D (.a 0) V) (framed D (.b 0) V) w

section Natural

/-- The inverses of intertwined units are intertwined. -/
theorem intertwines_inv {U U' B : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup U']
    [Module ℂ U'] [Ring B] [Algebra ℂ B] {F : U →ₗ[ℂ] U'} {m : (Module.End ℂ U ⊗[ℂ] B)ˣ}
    {m' : (Module.End ℂ U' ⊗[ℂ] B)ˣ} (h : EndIntertwines F m.val m'.val) :
    EndIntertwines F m⁻¹.val m'⁻¹.val :=
  h.of_inverse m.mul_inv m'.inv_mul

variable {D} {V W : FreeLusztigRep G ℂ q} (f : V ⟶ W)

/-- Morphisms intertwine the twists. -/
theorem intertwines_thetaUnit :
    EndIntertwines f.hom.1 (thetaUnit D V).val (thetaUnit D W).val :=
  intertwines_sc (congrArg (fun g : V ⟶ W => g.hom.1) ((braidTwist D).hom.naturality f)).symm

/-- Morphisms intertwine the framed matrices of a loop. -/
theorem intertwines_framed (l : SurfaceLoop 1) :
    EndIntertwines f.hom.1 (framed D l V).val (framed D l W).val :=
  (intertwines_thetaUnit f).mul (intertwines_loopMatrix l f)

/-- Morphisms intertwine the values of a word in the two framed loops. -/
theorem intertwines_value (w : FreeGroup Bool) :
    EndIntertwines f.hom.1 (value (framed D (.a 0) V) (framed D (.b 0) V) w).val
      (value (framed D (.a 0) W) (framed D (.b 0) W) w).val := by
  induction w using FreeGroup.induction_on with
  | C1 =>
    rw [map_one, map_one]
    exact intertwines_sc (a := 1) (a' := 1) rfl
  | of i =>
    cases i
    · simpa [value] using intertwines_framed (D := D) f (.a 0)
    · simpa [value] using intertwines_framed (D := D) f (.b 0)
  | inv_of i h =>
    rw [map_inv, map_inv]
    exact intertwines_inv h
  | mul x y hx hy =>
    rw [map_mul, map_mul]
    exact hx.mul hy

/-- Morphisms intertwine the matrices of a word. -/
theorem intertwines_loopWord (w : FreeGroup Bool) :
    EndIntertwines f.hom.1 (loopWord D w V).val (loopWord D w W).val :=
  (intertwines_inv (intertwines_thetaUnit f)).mul (intertwines_value f w)

end Natural

section Factors

variable (V W : FreeLusztigRep G ℂ q)

/-- A constant on one factor commutes with the matrices on the other. -/
theorem commute_const (e : Module.End ℂ V.obj.V) (f : Module.End ℂ W.obj.V)
    (m : Module.End ℂ V.obj.V ⊗[ℂ] moduliAlgebra D 1)
    (n : Module.End ℂ W.obj.V ⊗[ℂ] moduliAlgebra D 1) :
    Commute (rightFactor V.obj.V (f ⊗ₜ[ℂ] (1 : moduliAlgebra D 1))) (leftFactor W.obj.V m) ∧
      Commute (leftFactor W.obj.V (e ⊗ₜ[ℂ] (1 : moduliAlgebra D 1))) (rightFactor V.obj.V n) := by
  constructor
  · induction m using TensorProduct.induction_on with
    | zero => simp
    | tmul e a =>
      simp only [Commute, SemiconjBy, leftFactor, rightFactor, Algebra.TensorProduct.map_tmul,
        AlgHom.id_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
      exact congrArg (· ⊗ₜ[ℂ] a) (TensorProduct.ext' fun v w => rfl)
    | add x y hx hy => simpa using hx.add_right hy
  · induction n using TensorProduct.induction_on with
    | zero => simp
    | tmul e a =>
      simp only [Commute, SemiconjBy, leftFactor, rightFactor, Algebra.TensorProduct.map_tmul,
        AlgHom.id_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
      exact congrArg (· ⊗ₜ[ℂ] a) (TensorProduct.ext' fun v w => rfl)
    | add x y hx hy => simpa using hx.add_right hy

/-- The twist of a factor commutes with the matrices on the other. -/
theorem commute_thetaUnit (m : (Module.End ℂ V.obj.V ⊗[ℂ] moduliAlgebra D 1)ˣ)
    (n : (Module.End ℂ W.obj.V ⊗[ℂ] moduliAlgebra D 1)ˣ) :
    Commute (rightUnit D V W (thetaUnit D W)) (leftUnit D V W m) ∧
      Commute (leftUnit D V W (thetaUnit D V)) (rightUnit D V W n) :=
  ⟨Commute.units_of_val (commute_const D V W 0 _ m.val 0).1,
    Commute.units_of_val (commute_const D V W _ 0 0 n.val).2⟩

/-- The twists of the factors commute with `R` and `R₂₁`. -/
theorem commute_thetaUnit_r :
    (Commute (leftUnit D V W (thetaUnit D V)) (rUnit D V W) ∧
      Commute (leftUnit D V W (thetaUnit D V)) (rOpUnit D V W)) ∧
    Commute (rightUnit D V W (thetaUnit D W)) (rUnit D V W) ∧
      Commute (rightUnit D V W (thetaUnit D W)) (rOpUnit D V W) := by
  have h : ∀ {a b c d : Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V)}, a * b = c * d →
      (a ⊗ₜ[ℂ] (1 : moduliAlgebra D 1)) * (b ⊗ₜ[ℂ] 1) = c ⊗ₜ[ℂ] 1 * d ⊗ₜ[ℂ] 1 := fun h =>
    (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).trans ((congrArg (· ⊗ₜ[ℂ] _) h).trans
      (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).symm)
  exact ⟨⟨Commute.units_of_val (h (rMatrix_natural ((braidTwist D).hom.app V) (𝟙 W))),
      Commute.units_of_val (h (rMatrixOp_natural ((braidTwist D).hom.app V) (𝟙 W)))⟩,
    Commute.units_of_val (h (rMatrix_natural (𝟙 V) ((braidTwist D).hom.app W))),
    Commute.units_of_val (h (rMatrixOp_natural (𝟙 V) ((braidTwist D).hom.app W)))⟩

/-- The twist of a product. -/
theorem productUnit_thetaUnit : productUnit D V W (thetaUnit D (V ⊗ W)) =
    leftUnit D V W (thetaUnit D V) * rightUnit D V W (thetaUnit D W) *
      (rOpUnit D V W * rUnit D V W) := by
  let ι : Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V) →ₐ[ℂ]
    Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V) ⊗[ℂ] moduliAlgebra D 1 :=
    Algebra.TensorProduct.includeLeft
  let f : Module.End ℂ V.obj.V := ((braidTwist D).hom.app V).hom.1
  let g : Module.End ℂ W.obj.V := ((braidTwist D).hom.app W).hom.1
  refine Units.ext ?_
  change ι (show Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V) from
      ((braidTwist D).hom.app (V ⊗ W)).hom.1) =
    ι (f.rTensor W.obj.V) * ι (g.lTensor V.obj.V) * (ι (rMatrixOp D V W) * ι (rMatrix D V W))
  rw [← map_mul, ← map_mul, ← map_mul, braidTwist_tensor]
  exact congrArg ι (congrArg (· * (rMatrixOp D V W * rMatrix D V W))
    (LinearMap.rTensor_comp_lTensor _ _ _).symm)

/-- The two framed loops have the laws of a handle. -/
theorem handleLaws_framed :
    HandleLaws (rUnit D V W * rOpUnit D V W) (leftUnit D V W (framed D (.a 0) V))
      (leftUnit D V W (framed D (.b 0) V))
      (rUnit D V W * rightUnit D V W (framed D (.a 0) W) * (rUnit D V W)⁻¹)
      (rUnit D V W * rightUnit D V W (framed D (.b 0) W) * (rUnit D V W)⁻¹) := by
  have ha : SurfaceLoop.a (0 : Fin 1) ∈ positiveLoops 1 := ⟨0, Or.inl rfl⟩
  have hb : SurfaceLoop.b (0 : Fin 1) ∈ positiveLoops 1 := ⟨0, Or.inr rfl⟩
  obtain ⟨⟨hur, hus⟩, hvr, hvs⟩ := commute_thetaUnit_r D V W
  have hu := fun n => (commute_thetaUnit D V W 1 n).2
  have hv := fun m => (commute_thetaUnit D V W m 1).1
  generalize hr : rUnit (g := 1) D V W = r at *
  generalize hs : rOpUnit (g := 1) D V W = s at *
  have e1 : ∀ x, (r * s)⁻¹ * (r * x * r⁻¹) * (r * s) = s⁻¹ * x * s := fun x => by group
  have e2 : ∀ x, r * x * r⁻¹ * (r * s) = r * x * s := fun x => by group
  have base : HandleLaws (r * s) (leftUnit D V W (matrixUnit D (.a 0) V))
      (leftUnit D V W (matrixUnit D (.b 0) V))
      (r * rightUnit D V W (matrixUnit D (.a 0) W) * r⁻¹)
      (r * rightUnit D V W (matrixUnit D (.b 0) W) * r⁻¹) := by
    constructor <;> simp only [e1, e2] <;> subst hr hs
    · exact SemiconjBy.units_of_val (loopMatrix_reflection_left D V W _ ha)
    · exact Commute.units_of_val (commute_loopMatrix_left D V W _ ha)
    · exact SemiconjBy.units_of_val (loopMatrix_reflection_left D V W _ hb)
    · exact Commute.units_of_val (commute_loopMatrix_left D V W _ hb)
    · exact SemiconjBy.units_of_val (handle_semiconjBy D V W 0).1
    · exact SemiconjBy.units_of_val (handle_semiconjBy D V W 0).2
  have e3 : ∀ x, r * rightUnit D V W (thetaUnit D W * x) * r⁻¹ =
      rightUnit D V W (thetaUnit D W) * (r * rightUnit D V W x * r⁻¹) := fun x => by
    rw [map_mul, ← mul_assoc, ← hvr.eq]; group
  have hux : ∀ x, Commute (leftUnit D V W (thetaUnit D V)) (r * rightUnit D V W x * r⁻¹) :=
    fun x => (hur.mul_right (hu x)).mul_right hur.inv_right
  simp only [framed, e3, map_mul (leftUnit D V W)]
  exact base.scale (hux _) (hux _) (hur.mul_right hus) (hv _) (hv _) (hvr.mul_right hvs) (hu _)

/-- The framed loops of a product. -/
theorem productUnit_framed {l : SurfaceLoop 1} (hl : l ∈ positiveLoops 1) :
    productUnit D V W (framed D l (V ⊗ W)) = (rUnit D V W)⁻¹ * (rUnit D V W * rOpUnit D V W *
      (leftUnit D V W (framed D l V) *
        (rUnit D V W * rightUnit D V W (framed D l W) * (rUnit D V W)⁻¹))) * rUnit D V W := by
  have key : ∀ {H : Type 1} [Group H] {r s t u a a' : H}, Commute t s → Commute u s →
      Commute u r → Commute u a → t * u * (s * r) * (r⁻¹ * a * r * a') =
        r⁻¹ * (r * s * (t * a * (r * (u * a') * r⁻¹))) * r := fun {H} _ {r s t u a a'} h h₁ h₂ h₃ =>
    calc t * u * (s * r) * (r⁻¹ * a * r * a') = t * u * s * (a * r) * a' := by group
      _ = s * t * (u * (a * r)) * a' := by rw [(h.mul_left h₁).eq]; group
      _ = s * t * (a * r * u) * a' := by rw [(h₃.mul_right h₂).eq]
      _ = _ := by group
  refine (congrArg₂ (· * ·) (productUnit_thetaUnit D V W) (productUnit_matrixUnit D V W hl)).trans
    ((key (commute_thetaUnit_r D V W).1.2 (commute_thetaUnit_r D V W).2.2
      (commute_thetaUnit_r D V W).2.1 (commute_thetaUnit D V W _ 1).1).trans ?_)
  rw [framed, framed, map_mul, map_mul]

/-- The passage to matrices on the product of the vector spaces carries values of words to values of
words. -/
theorem productUnit_value (w : FreeGroup Bool)
    (a b : (Module.End ℂ (V ⊗ W).obj.V ⊗[ℂ] moduliAlgebra D 1)ˣ) :
    productUnit D V W (value a b w) = value (productUnit D V W a) (productUnit D V W b) w :=
  rfl

/-- A word with a fusion in the framed loops of a product. -/
theorem productUnit_value_framed {w : FreeGroup Bool} (hw : HasFusion w) :
    productUnit D V W (value (framed D (.a 0) (V ⊗ W)) (framed D (.b 0) (V ⊗ W)) w) =
      (rUnit D V W)⁻¹ * (rUnit D V W * rOpUnit D V W *
        (leftUnit D V W (value (framed D (.a 0) V) (framed D (.b 0) V) w) *
          (rUnit D V W * rightUnit D V W (value (framed D (.a 0) W) (framed D (.b 0) W) w) *
            (rUnit D V W)⁻¹))) * rUnit D V W := by
  have key : ∀ {H : Type 1} [Group H] (r : H) (a b : H), r⁻¹ * value a b w * r =
      value (r⁻¹ * a * r) (r⁻¹ * b * r) w := fun {H} _ r a b => by
    have h := map_value (MulAut.conj r⁻¹).toMonoidHom a b w
    have e : ∀ z, (MulAut.conj r⁻¹).toMonoidHom z = r⁻¹ * z * r := fun z =>
      congrArg (r⁻¹ * z * ·) (inv_inv r)
    rwa [e, e, e] at h
  have key' : ∀ {H : Type 1} [Group H] (r : H) (a b : H), r * value a b w * r⁻¹ =
      value (r * a * r⁻¹) (r * b * r⁻¹) w := fun r a b => by
    simpa using key r⁻¹ a b
  rw [productUnit_value, productUnit_framed D V W ⟨0, Or.inl rfl⟩,
    productUnit_framed D V W ⟨0, Or.inr rfl⟩, ← key, hw (handleLaws_framed D V W), map_value,
    map_value, key']

end Factors

/-- **A word with a fusion is a loop family.** -/
theorem isLoopFamily_loopWord {w : FreeGroup Bool} (hw : HasFusion w) :
    IsLoopFamily (rFamily D) fun V => (loopWord D w V).val where
  natural f := intertwines_loopWord f w
  unit := by
    let _ := FurtherTheory.CharacterVariety.braided (isRMatrixFamily_rFamily D)
    have hθ : (braidTwist D).hom.app (𝟙_ (FreeLusztigRep G ℂ q)) = 𝟙 _ :=
      (FreeLusztigRep.isTwist_twist (k := ℂ) (q := q) (0 : Λ →+ ZMod 2) fun _ => rfl).app_unit
    have h0 : thetaUnit D (𝟙_ (FreeLusztigRep G ℂ q)) = 1 := Units.ext (by
      change (((braidTwist D).hom.app (𝟙_ (FreeLusztigRep G ℂ q))).hom.1 ⊗ₜ[ℂ]
        (1 : moduliAlgebra D 1)) = _
      rw [hθ]
      rfl)
    have h : ∀ l : SurfaceLoop 1, framed D l (𝟙_ (FreeLusztigRep G ℂ q)) = 1 := fun l => by
      rw [framed, h0, one_mul]
      exact Units.ext (loopMatrix_trivialFree l)
    rw [loopWord, h0, h, h, inv_one, one_mul, value_one, Units.val_one]
  fusion V W := by
    have key : ∀ {H : Type 1} [Group H] {r s t u a a' : H}, Commute t s → Commute u s →
        Commute u r → Commute u a → Commute u t → r * ((t * u * (s * r))⁻¹ *
          (r⁻¹ * (r * s * (a * (r * a' * r⁻¹))) * r)) = t⁻¹ * a * r * (u⁻¹ * a') :=
      fun {H} _ {r s t u a a'} h h₁ h₂ h₃ h₄ => calc
        _ = s⁻¹ * ((t * u)⁻¹ * s) * (a * r) * a' := by group
        _ = t⁻¹ * (u⁻¹ * (a * r)) * a' := by
          rw [(h.mul_left h₁).inv_left.eq, inv_mul_cancel_left, mul_inv_rev, h₄.inv_inv.eq,
            mul_assoc t⁻¹]
        _ = _ := by rw [(h₃.mul_right h₂).inv_left.eq]; group
    obtain ⟨⟨-, hts⟩, hur, hus⟩ := commute_thetaUnit_r D V W
    have h : rUnit D V W * productUnit D V W (loopWord D w (V ⊗ W)) =
        leftUnit D V W (loopWord D w V) * rUnit D V W * rightUnit D V W (loopWord D w W) := by
      refine (congrArg (rUnit D V W * ·) (congrArg₂ (· * ·)
        (congrArg (·⁻¹) (productUnit_thetaUnit D V W)) (productUnit_value_framed D V W hw))).trans
          ((key hts hus hur (commute_thetaUnit D V W _ 1).1 (commute_thetaUnit D V W _ 1).1).trans
            ?_)
      rw [loopWord, loopWord, map_mul, map_mul, map_inv, map_inv]
    exact congrArg Units.val h

/-- Words with an exchange have the exchange of the loops of a handle. -/
theorem exchange_loopWord {v w : FreeGroup Bool} (h : HasExchange v w) :
    Exchange (rFamily D) false (fun V => (loopWord D w V).val) fun V => (loopWord D v V).val := by
  intro V W
  have key : ∀ {H : Type 1} [Group H] {r s t u m n : H}, Commute t (r * n * s) → Commute t u →
      Commute u (m * r) → Commute u r → SemiconjBy m (r * n * r⁻¹) (r * n * r⁻¹ * (r * s)) →
        t⁻¹ * m * r * (u⁻¹ * n) = r * (u⁻¹ * n) * s * (t⁻¹ * m) * r :=
    fun {H} _ {r s t u m n} h₁ h₂ h₃ h₄ h => calc
      _ = t⁻¹ * (m * r * u⁻¹) * n := by group
      _ = t⁻¹ * u⁻¹ * (m * (r * n * r⁻¹)) * r := by rw [← h₃.inv_left.eq]; group
      _ = u⁻¹ * (t⁻¹ * (r * n * s)) * m * r := by rw [h.eq, h₂.inv_inv.eq]; group
      _ = u⁻¹ * r * n * s * (t⁻¹ * m) * r := by rw [h₁.inv_left.eq]; group
      _ = _ := by rw [h₄.inv_left.eq]; group
  have hn : ∀ n : (Module.End ℂ W.obj.V ⊗[ℂ] moduliAlgebra D 1)ˣ,
      rUnit D V W * rightUnit D V W n * (rUnit D V W)⁻¹ =
        (MulAut.conj (rUnit D V W)).toMonoidHom.comp (rightUnit D V W) n := fun n => rfl
  have hh := h (handleLaws_framed D V W)
  rw [← map_value, hn, hn, ← map_value, ← hn] at hh
  obtain ⟨⟨htr, hts⟩, hur, -⟩ := commute_thetaUnit_r D V W
  have hc := commute_thetaUnit D V W
  have h' := key (((htr.mul_right (hc 1 _).2).mul_right hts)) (hc 1 _).2
    ((hc _ 1).1.mul_right hur) hur hh
  rw [← map_inv, ← map_inv, ← map_mul, ← map_mul] at h'
  exact congrArg Units.val h'

variable {D} in
/-- A homomorphism on the matrices with values in the moduli algebra. -/
abbrev onMatrices (φ : moduliAlgebra D 1 →ₐ[ℂ] moduliAlgebra D 1) (V : FreeLusztigRep G ℂ q) :
    (Module.End ℂ V.obj.V ⊗[ℂ] moduliAlgebra D 1)ˣ →*
      (Module.End ℂ V.obj.V ⊗[ℂ] moduliAlgebra D 1)ˣ :=
  Units.map (Algebra.TensorProduct.map (AlgHom.id ℂ (Module.End ℂ V.obj.V)) φ).toMonoidHom

/-- **The endomorphism of a pair of words.** -/
theorem exists_algHom_words {v w : FreeGroup Bool} (hv : HasFusion v) (hw : HasFusion w)
    (h : HasExchange v w) :
    ∃ φ : moduliAlgebra D 1 →ₐ[ℂ] moduliAlgebra D 1, ∀ V,
      onMatrices φ V (framed D (.a 0) V) = value (framed D (.a 0) V) (framed D (.b 0) V) v ∧
        onMatrices φ V (framed D (.b 0) V) = value (framed D (.a 0) V) (framed D (.b 0) V) w := by
  let X : Fin (2 * 1) → ∀ V : FreeLusztigRep G ℂ q,
      Module.End ℂ V.obj.V ⊗[ℂ] moduliAlgebra D 1 :=
    ![fun V => (loopWord D w V).val, fun V => (loopWord D v V).val]
  obtain ⟨φ, hφ⟩ := exists_algHom_moduliAlgebra D (g := 1) (X := X)
    (fun p => by
      fin_cases p
      exacts [isLoopFamily_loopWord D hw, isLoopFamily_loopWord D hv])
    fun i j hij => by
      fin_cases i <;> fin_cases j
      exacts [absurd hij (lt_irrefl _), exchange_loopWord D h, absurd hij (by decide),
        absurd hij (lt_irrefl _)]
  have key : ∀ (l : SurfaceLoop 1) (u : FreeGroup Bool) (V : FreeLusztigRep G ℂ q),
      loopValue X l V = (loopWord D u V).val → onMatrices φ V (framed D l V) =
        value (framed D (.a 0) V) (framed D (.b 0) V) u := fun l u V h => by
    have h1 : onMatrices φ V (thetaUnit D V) = thetaUnit D V := Units.ext
      (congrArg (_ ⊗ₜ[ℂ] ·) (map_one φ))
    have h2 : onMatrices φ V (matrixUnit D l V) = loopWord D u V := Units.ext ((hφ l V).trans h)
    rw [framed, map_mul, h1, h2, loopWord, mul_inv_cancel_left]
  exact ⟨φ, fun V => ⟨key _ _ V rfl, key _ _ V rfl⟩⟩

/-- Two homomorphisms that agree on the loops `a i`, `b i` agree. -/
theorem algHom_ext_loopMatrix {g : ℕ} {B : Type*} [Ring B] [Algebra ℂ B]
    {φ ψ : moduliAlgebra D g →ₐ[ℂ] B} (h : ∀ l ∈ positiveLoops g, ∀ V : FreeLusztigRep G ℂ q,
      Algebra.TensorProduct.map (AlgHom.id ℂ _) φ (loopMatrix D g l V) =
        Algebra.TensorProduct.map (AlgHom.id ℂ _) ψ (loopMatrix D g l V)) : φ = ψ := by
  have hle : ⊤ ≤ Subalgebra.toSubmodule (AlgHom.equalizer φ ψ) := by
    rw [← prod_loopEntries_eq_top (D := D) (g := g)]
    refine List.prod_induction (· ≤ Subalgebra.toSubmodule (AlgHom.equalizer φ ψ))
      (fun M N hM hN => (mul_le_mul' hM hN).trans (Subalgebra.isIdempotentElem_toSubmodule _).le)
      (Submodule.one_le.2 (one_mem (AlgHom.equalizer φ ψ))) fun N hN => ?_
    obtain ⟨p, rfl⟩ := List.mem_ofFn.1 hN
    refine iSup_le fun V x hx => ?_
    obtain ⟨ξ, rfl⟩ := hx
    change φ (entriesOf _ ξ) = ψ (entriesOf _ ξ)
    rw [← entriesOf_map, ← entriesOf_map, h _ (orderedLoop_mem_positiveLoops p)]
  exact AlgHom.ext fun a => hle (Submodule.mem_top (x := a))

variable {D} in
/-- The homomorphism carries the two framed loops to the values of two words. -/
def ActsBy (φ : moduliAlgebra D 1 →ₐ[ℂ] moduliAlgebra D 1) (v w : FreeGroup Bool) : Prop :=
  ∀ V, onMatrices φ V (framed D (.a 0) V) = value (framed D (.a 0) V) (framed D (.b 0) V) v ∧
    onMatrices φ V (framed D (.b 0) V) = value (framed D (.a 0) V) (framed D (.b 0) V) w

section ActsBy

variable {D} {φ ψ : moduliAlgebra D 1 →ₐ[ℂ] moduliAlgebra D 1} {v w v' w' : FreeGroup Bool}

/-- Homomorphisms keep the twist, which has constant entries. -/
theorem onMatrices_thetaUnit (V : FreeLusztigRep G ℂ q) :
    onMatrices φ V (thetaUnit D V) = thetaUnit D V :=
  Units.ext (congrArg (_ ⊗ₜ[ℂ] ·) (map_one φ))

/-- If `φ` and `ψ` act by pairs of words, then their composition acts by the words of `ψ` with the
words of `φ` put in for the letters. -/
theorem ActsBy.comp (h : ActsBy φ v w) (h' : ActsBy ψ v' w') :
    ActsBy (φ.comp ψ) (value v w v') (value v w w') := fun V => by
  have e : ∀ m, onMatrices (φ.comp ψ) V m = onMatrices φ V (onMatrices ψ V m) := fun m =>
    Units.ext (DFunLike.congr_fun (Algebra.TensorProduct.map_comp (AlgHom.id ℂ _) (AlgHom.id ℂ _)
      φ ψ) m.val)
  simp only [e, h' V, map_value, h V, and_self]

/-- Two homomorphisms that act by the same pair of words are equal. -/
theorem ActsBy.eq (h : ActsBy φ v w) (h' : ActsBy ψ v' w') (hv : v = v') (hw : w = w') : φ = ψ := by
  subst hv hw
  have key : ∀ (l : SurfaceLoop 1) (V : FreeLusztigRep G ℂ q),
      onMatrices φ V (framed D l V) = onMatrices ψ V (framed D l V) →
      onMatrices φ V (matrixUnit D l V) = onMatrices ψ V (matrixUnit D l V) := fun l V h => by
    rw [framed, map_mul, map_mul, onMatrices_thetaUnit, onMatrices_thetaUnit] at h
    exact mul_left_cancel h
  refine algHom_ext_loopMatrix D ?_
  rintro _ ⟨i, rfl | rfl⟩ V <;> obtain rfl := Subsingleton.elim 0 i
  · exact congrArg Units.val (key _ V ((h V).1.trans (h' V).1.symm))
  · exact congrArg Units.val (key _ V ((h V).2.trans (h' V).2.symm))

/-- The identity acts by the two letters. -/
theorem actsBy_id : ActsBy (AlgHom.id ℂ (moduliAlgebra D 1)) wordA wordB := fun _ =>
  ⟨(Units.ext (DFunLike.congr_fun Algebra.TensorProduct.map_id _)).trans (value_wordA _ _).symm,
    (Units.ext (DFunLike.congr_fun Algebra.TensorProduct.map_id _)).trans (value_wordB _ _).symm⟩

/-- A matrix that a constant intertwines with itself commutes with it. -/
theorem commute_of_intertwines {U B : Type*} [AddCommGroup U] [Module ℂ U] [Ring B] [Algebra ℂ B]
    {F : Module.End ℂ U} {m : Module.End ℂ U ⊗[ℂ] B} (h : EndIntertwines F m m) :
    Commute (F ⊗ₜ[ℂ] (1 : B)) m := by
  have h1 : ∀ n, (F ⊗ₜ[ℂ] (1 : B)) * n = afterMap B F n := fun n => by
    induction n using TensorProduct.induction_on with
    | zero => simp
    | tmul e b => simp [Module.End.mul_eq_comp]
    | add x y hx hy => rw [mul_add, hx, hy, map_add]
  have h2 : ∀ n, n * (F ⊗ₜ[ℂ] (1 : B)) = beforeMap B F n := fun n => by
    induction n using TensorProduct.induction_on with
    | zero => simp
    | tmul e b => simp [Module.End.mul_eq_comp]
    | add x y hx hy => rw [add_mul, hx, hy, map_add]
  exact (h1 m).trans (h.trans (h2 m).symm)

/-- The boundary matrix as a word in the framed loops. -/
theorem momentMatrix_eq (V : FreeLusztigRep G ℂ q) :
    momentMatrix D 1 V = twistSqInv D V ⊗ₜ[ℂ] 1 * (value (framed D (.a 0) V) (framed D (.b 0) V)
      (wordB * wordA⁻¹ * wordB⁻¹ * wordA)).val := by
  have hθ : ∀ l, Commute (thetaUnit D V) (framed D l V) := fun l =>
    Commute.units_of_val (commute_of_intertwines
      (intertwines_framed (D := D) ((braidTwist D).hom.app V) l))
  have h : ∀ l, matrixUnit D l V = (thetaUnit D V)⁻¹ * framed D l V := fun l =>
    (inv_mul_cancel_left _ _).symm
  have key : ∀ {H : Type 1} [Group H] {t a b : H}, Commute t a → Commute t b →
      b * a⁻¹ * b⁻¹ * a = t⁻¹ * b * (t⁻¹ * a)⁻¹ * (t⁻¹ * b)⁻¹ * (t⁻¹ * a) :=
    fun {H} _ {t a b} ha hb => calc
      _ = t⁻¹ * (t * (b * a⁻¹)) * b⁻¹ * a := by group
      _ = _ := by rw [(hb.mul_right ha.inv_right).eq]; group
  have h : value (framed D (.a 0) V) (framed D (.b 0) V) (wordB * wordA⁻¹ * wordB⁻¹ * wordA) =
      matrixUnit D (.b 0) V * (matrixUnit D (.a 0) V)⁻¹ * (matrixUnit D (.b 0) V)⁻¹ *
        matrixUnit D (.a 0) V := by
    simp only [map_mul, map_inv, value_wordA, value_wordB]
    refine (key (hθ (.a 0)) (hθ (.b 0))).trans ?_
    simp only [framed, inv_mul_cancel_left]
  rw [h]
  simp only [momentMatrix, handleMatrix, List.ofFn_succ, List.ofFn_zero, List.prod_singleton,
    mul_assoc]
  rfl

/-- The boundary matrix is fixed if the word of the boundary is. -/
theorem ActsBy.map_momentMatrix (h : ActsBy φ v w)
    (hvw : w * v⁻¹ * w⁻¹ * v = wordB * wordA⁻¹ * wordB⁻¹ * wordA) (V : FreeLusztigRep G ℂ q) :
    Algebra.TensorProduct.map (AlgHom.id ℂ _) φ (momentMatrix D 1 V) = momentMatrix D 1 V := by
  have e : onMatrices φ V (value (framed D (.a 0) V) (framed D (.b 0) V)
      (wordB * wordA⁻¹ * wordB⁻¹ * wordA)) = value (framed D (.a 0) V) (framed D (.b 0) V)
        (wordB * wordA⁻¹ * wordB⁻¹ * wordA) := by
    rw [map_value, (h V).1, (h V).2]
    conv_rhs => rw [← hvw]
    simp only [map_mul, map_inv, value_wordA, value_wordB]
  rw [momentMatrix_eq, map_mul]
  exact congrArg₂ (· * ·) (congrArg (_ ⊗ₜ[ℂ] ·) (map_one φ)) (congrArg Units.val e)

end ActsBy

/-- **The action of the mapping class group of the punctured torus**: it has the values of the
standard generators and fixes the boundary. -/
theorem exists_mappingClassAction :
    ∃ X Y : moduliAlgebra D 1 ≃ₐ[ℂ] moduliAlgebra D 1,
      ActsBy X.toAlgHom wordB (wordB * wordA⁻¹ * wordB⁻¹) ∧
        ActsBy Y.toAlgHom wordA (wordB * wordA⁻¹) ∧
        (∀ V, Algebra.TensorProduct.map (AlgHom.id ℂ _) X.toAlgHom (momentMatrix D 1 V) =
            momentMatrix D 1 V ∧
          Algebra.TensorProduct.map (AlgHom.id ℂ _) Y.toAlgHom (momentMatrix D 1 V) =
            momentMatrix D 1 V) ∧
        X ^ 4 = (X * Y) ^ 3 ∧ Commute (X ^ 2) Y := by
  obtain ⟨x, hx : ActsBy x _ _⟩ := exists_algHom_words D hasFusion_wordB hasFusion_conj' fun h => by
    simpa using h.exchange_conj'
  obtain ⟨x', hx' : ActsBy x' _ _⟩ := exists_algHom_words D hasFusion_conj hasFusion_wordA
    fun h => by simpa using h.exchange_conj
  obtain ⟨y, hy : ActsBy y _ _⟩ := exists_algHom_words D hasFusion_wordA hasFusion_div fun h => by
    simpa using h.exchange_div
  obtain ⟨y', hy' : ActsBy y' _ _⟩ := exists_algHom_words D hasFusion_wordA hasFusion_mul
    fun h => by simpa using h.exchange_mul
  let X := AlgEquiv.ofAlgHom x x'
    ((hx.comp hx').eq actsBy_id (by simp [mul_assoc]) (by simp))
    ((hx'.comp hx).eq actsBy_id (by simp) (by simp [mul_assoc]))
  let Y := AlgEquiv.ofAlgHom y y' ((hy.comp hy').eq actsBy_id (by simp) (by simp))
    ((hy'.comp hy).eq actsBy_id (by simp) (by simp))
  refine ⟨X, Y, hx, hy, fun V => ⟨hx.map_momentMatrix (by simp [mul_assoc]) V,
    hy.map_momentMatrix (by simp) V⟩, ?_, ?_⟩
  · have h := ((hx.comp hx).comp (hx.comp hx)).eq
      (((hx.comp hy).comp (hx.comp hy)).comp (hx.comp hy)) (by simp [mul_assoc])
      (by simp [mul_assoc])
    exact AlgEquiv.ext fun a => DFunLike.congr_fun h a
  · have h := ((hx.comp hx).comp hy).eq (hy.comp (hx.comp hx)) (by simp [mul_assoc])
      (by simp [mul_assoc])
    exact AlgEquiv.ext fun a => DFunLike.congr_fun h a

end FurtherNotions.ModuliAlgebra

end
