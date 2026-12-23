/-
A module of a box with strands beside it.
-/
import Canon.GradedModule.GradedBimodule
import Canon.Lemmas.FloerLinks.Webster.TorAcyclicBimodule
import Canon.Lemmas.GradedModule.Restriction
import Mathlib.Algebra.Algebra.NonUnitalHom

/-!
# A box with strands beside it

A multiplicative degree-preserving map `ι : P → R` places the diagrams of a box among strands.
The elements `y` of `R` with `ι 1 * y = y` form a `P`-`R`-bimodule. An `A`-`R`-bimodule `X` is the
box `L` with strands beside it when it is `L ⊗_P` that bimodule, and an `R`-`R'`-bimodule is a
crossing inside the box when below the box it is the `P`-`P'`-crossing followed by such strands.
A diagram beside the box is an element commuting with the image of `ι`.

## Main definitions

* `FloerLinks.Webster.BesideStrip`, `FloerLinks.Webster.besideBimodule`: the strands beside.
* `FloerLinks.Webster.BoxBeside`: a box with strands beside it.
* `FloerLinks.Webster.CrossBeside`: a crossing inside the box.
* `FloerLinks.Webster.IsRestPair`: an element above as diagrams beside the two boxes.
-/

noncomputable section

universe u v

open MulOpposite BalancedTensorProduct RightGradedModuleCat

namespace FloerLinks.Webster

variable {k : Type v} [Field k] {A P P' R R' : Type u} [Ring A] [Algebra k A] [Ring P] [Algebra k P]
  [Ring P'] [Algebra k P'] [Ring R] [Algebra k R] [Ring R'] [Algebra k R']
  {𝒜 : ℤ → Submodule k A} {𝒟 : ℤ → Submodule k P} {𝒟' : ℤ → Submodule k P'}
  {ℛ : ℤ → Submodule k R} {ℛ' : ℤ → Submodule k R'}

/-- The elements below the unit of the box. -/
def besideSubgroup (ι : P →ₙₐ[k] R) : AddSubgroup R where
  carrier := {y | ι 1 * y = y}
  add_mem' {a b} ha hb := by
    show ι 1 * (a + b) = a + b
    rw [mul_add, show ι 1 * a = a from ha, show ι 1 * b = b from hb]
  zero_mem' := mul_zero _
  neg_mem' {a} ha := by
    show ι 1 * -a = -a
    rw [mul_neg, show ι 1 * a = a from ha]

/-- The strands beside the box. -/
def BesideStrip (ι : P →ₙₐ[k] R) : Type u := besideSubgroup ι

namespace BesideStrip

variable {ι : P →ₙₐ[k] R}

instance : AddCommGroup (BesideStrip ι) := inferInstanceAs (AddCommGroup (besideSubgroup ι))

/-- The element of `R`. -/
def val (y : BesideStrip ι) : R := Subtype.val y

/-- An element below the unit of the box. -/
def mk (r : R) (h : ι 1 * r = r) : BesideStrip ι := ⟨r, h⟩

@[simp] theorem val_mk (r : R) (h : ι 1 * r = r) : (mk r h).val = r := rfl

@[ext] theorem ext {x y : BesideStrip ι} (h : x.val = y.val) : x = y := Subtype.ext h

@[simp] theorem val_add (x y : BesideStrip ι) : (x + y).val = x.val + y.val := rfl

@[simp] theorem val_zero : (0 : BesideStrip ι).val = 0 := rfl

/-- The unit of the box fixes the strands beside it. -/
theorem one_mul_val (y : BesideStrip ι) : ι 1 * y.val = y.val := y.2

instance : SMul P (BesideStrip ι) :=
  ⟨fun a y => mk (ι a * y.val) (by rw [← mul_assoc, ← map_mul, one_mul])⟩

instance : SMul Rᵐᵒᵖ (BesideStrip ι) :=
  ⟨fun b y => mk (y.val * b.unop) (by rw [← mul_assoc, y.one_mul_val])⟩

@[simp] theorem val_smul (a : P) (y : BesideStrip ι) : (a • y).val = ι a * y.val := rfl

@[simp] theorem val_op_smul (b : Rᵐᵒᵖ) (y : BesideStrip ι) : (b • y).val = y.val * b.unop := rfl

instance : Module P (BesideStrip ι) where
  one_smul y := ext (by simp [y.one_mul_val])
  mul_smul a b y := ext (by simp [mul_assoc])
  smul_zero a := ext (by simp)
  smul_add a x y := ext (by simp [mul_add])
  add_smul a b y := ext (by simp [add_mul])
  zero_smul y := ext (by simp)

instance : Module Rᵐᵒᵖ (BesideStrip ι) where
  one_smul y := ext (by simp)
  mul_smul a b y := ext (by simp [mul_assoc])
  smul_zero a := ext (by simp)
  smul_add a x y := ext (by simp [add_mul])
  add_smul a b y := ext (by simp [mul_add])
  zero_smul y := ext (by simp)

instance : SMulCommClass P Rᵐᵒᵖ (BesideStrip ι) :=
  ⟨fun a b y => ext (by simp [mul_assoc])⟩

/-- The strands beside the box are a summand of the right regular module. -/
instance : Module.Projective Rᵐᵒᵖ (BesideStrip ι) := by
  let s : BesideStrip ι →ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ :=
    { toFun := fun y => op y.val, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact Module.Projective.of_split s
    (LinearMap.toSpanSingleton Rᵐᵒᵖ _ (mk (ι 1) (by rw [← map_mul, one_mul])))
    (LinearMap.ext fun y => ext y.one_mul_val)

end BesideStrip

variable [GradedAlgebra 𝒟] [GradedAlgebra ℛ]

/-- The strands beside the box as a graded bimodule. -/
def besideBimodule (ι : P →ₙₐ[k] R) (hι : ∀ n, ∀ a ∈ 𝒟 n, ι a ∈ ℛ n) :
    GradedBimodule 𝒟 ℛ ℤ where
  carrier := BesideStrip ι
  central r y := BesideStrip.ext <| by
    show ι (algebraMap k P r) * y.val = y.val * algebraMap k R r
    rw [Algebra.algebraMap_eq_smul_one, map_smul, smul_mul_assoc, y.one_mul_val,
      Algebra.smul_def, Algebra.commutes]
  deg n := ((ℛ n).toAddSubgroup).comap (besideSubgroup ι).subtype
  isInternal := by
    refine GradedModule.isInternal_comap_fixed
      (𝒳 := fun n => (ℛ n).toAddSubgroup) (DirectSum.Decomposition.isInternal ℛ)
      (AddMonoidHom.mulLeft (ι 1)) (fun n x hx => ?_) (besideSubgroup ι) fun _ => Iff.rfl
    have h1 : ι 1 ∈ ℛ 0 := hι 0 1 SetLike.GradedOne.one_mem
    have := SetLike.mul_mem_graded h1 hx
    rwa [zero_add] at this
  smul_mem {n z a y} ha hy := by
    rw [Int.cast_id]
    exact SetLike.mul_mem_graded (hι n a ha) hy
  op_smul_mem {n z b y} hb hy := by
    rw [Int.cast_id]
    show y.val * b ∈ ℛ (z + n)
    exact SetLike.mul_mem_graded (A := ℛ) hy hb
  algebraMap_smul_mem r {z y} hy := by
    show ι (algebraMap k P r) * y.val ∈ ℛ z
    have := SetLike.mul_mem_graded (hι 0 _ (SetLike.algebraMap_mem_graded 𝒟 r)) hy
    rwa [zero_add] at this

/-- The map `l ⊗ y ↦ y` below the place of `l`. -/
def boxTensor {ι : P →ₙₐ[k] R} {L : Type u} [AddCommGroup L] [Module Pᵐᵒᵖ L] {X : Type u}
    [AddCommGroup X] [Module Rᵐᵒᵖ X] (pr : L →+ X) (h : ∀ a l, pr (op a • l) = op (ι a) • pr l) :
    BalancedTensorProduct P L (BesideStrip ι) →+ X :=
  lift (AddMonoidHom.mk' (fun l => AddMonoidHom.mk' (fun y => op y.val • pr l)
      fun y y' => add_smul (op y.val) (op y'.val) (pr l))
    fun l l' => AddMonoidHom.ext fun y => by
      show op y.val • pr (l + l') = op y.val • pr l + op y.val • pr l'
      rw [map_add, smul_add])
    fun l a y => by
      show op y.val • pr (op a • l) = op (ι a * y.val) • pr l
      rw [h, op_mul, mul_smul]

/-- The value on a tensor. -/
@[simp] theorem boxTensor_tmul {ι : P →ₙₐ[k] R} {L : Type u} [AddCommGroup L] [Module Pᵐᵒᵖ L]
    {X : Type u} [AddCommGroup X] [Module Rᵐᵒᵖ X] (pr : L →+ X)
    (h : ∀ a l, pr (op a • l) = op (ι a) • pr l) (l : L) (y : BesideStrip ι) :
    boxTensor pr h (tmulHom P L (BesideStrip ι) l y) = op y.val • pr l :=
  rfl

/-- `X` is the box `L` with strands beside it, placed by `ι`. -/
structure BoxBeside (ι : P →ₙₐ[k] R) (L : RightGradedModuleCat 𝒟 ℤ)
    (X : GradedBimodule 𝒜 ℛ ℤ) where
  /-- The box in its place. -/
  pr : L →+ X.carrier
  /-- It respects the placement. -/
  pr_smul : ∀ a l, pr (op a • l) = op (ι a) • pr l
  /-- It keeps degrees. -/
  pr_mem : ∀ z, ∀ l ∈ L.deg z, pr l ∈ X.deg z
  /-- Nothing else is in `X`. -/
  bijective : Function.Bijective (boxTensor pr pr_smul)

/-- `Y` below the box is the crossing `B` of the box followed by strands beside it. -/
structure CrossBeside (ι : P →ₙₐ[k] R) (ι' : P' →ₙₐ[k] R') (B : GradedBimodule 𝒟 𝒟' ℤ)
    (Y : GradedBimodule ℛ ℛ' ℤ) where
  /-- The crossing in its place. -/
  κ : B.carrier →+ Y.carrier
  /-- It respects the placement above. -/
  κ_smul : ∀ a b, κ (a • b) = ι a • κ b
  /-- It respects the placement below. -/
  κ_op_smul : ∀ a b, κ (op a • b) = op (ι' a) • κ b
  /-- It keeps degrees. -/
  κ_mem : ∀ z, ∀ b ∈ B.deg z, κ b ∈ Y.deg z
  /-- Strands beside lose nothing. -/
  injective : Function.Injective (boxTensor κ κ_op_smul)
  /-- All below the box comes from the crossing. -/
  exists_eq : ∀ y, ι 1 • y = y → ∃ z, boxTensor κ κ_op_smul z = y

/-- The element `a` above acts as `c` beside the first box and as `c'` beside the second, and
these pass through the crossing. -/
structure IsRestPair {ι : P →ₙₐ[k] R} {ι' : P' →ₙₐ[k] R'} {L : RightGradedModuleCat 𝒟 ℤ}
    {L' : RightGradedModuleCat 𝒟' ℤ} {X : GradedBimodule 𝒜 ℛ ℤ} {W : GradedBimodule 𝒜 ℛ' ℤ}
    {B : GradedBimodule 𝒟 𝒟' ℤ} {Y : GradedBimodule ℛ ℛ' ℤ} (hX : BoxBeside ι L X)
    (hW : BoxBeside ι' L' W) (hY : CrossBeside ι ι' B Y) (a : A) (c : R) (c' : R') : Prop where
  /-- The first diagram commutes with the box. -/
  comm : ∀ x, c * ι x = ι x * c
  /-- The second diagram commutes with the box. -/
  comm' : ∀ x, c' * ι' x = ι' x * c'
  /-- The element above acts as the first diagram. -/
  smul_pr : ∀ l, a • hX.pr l = op c • hX.pr l
  /-- The element above acts as the second diagram. -/
  smul_pr' : ∀ l, a • hW.pr l = op c' • hW.pr l
  /-- The diagrams pass through the crossing. -/
  smul_κ : ∀ b, c • hY.κ b = op c' • hY.κ b

end FloerLinks.Webster

end
