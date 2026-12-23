/-
The columns fixed by the idempotent of an amplified endomorphism.
-/
import Canon.Published2.Sector.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The columns of an amplified endomorphism

Let `ρ` be an amplified endomorphism of an algebra `A`. The columns `x` over `A` with `ρ(1) x = x`
are a module over `A ⊗ Aᵐᵒᵖ`: the element `a ⊗ b` sends `x` to `ρ(a) x b`.
-/

open TensorProduct MulOpposite

universe w u

namespace Published2.AmplifiedEnd

variable {k : Type w} [CommRing k] {A : Type u} [Ring A] [Algebra k A]

/-- The columns `x` over `A`, with one entry for each index of `ρ`, that satisfy `ρ(1) x = x`. -/
def columns (ρ : AmplifiedEnd k A) : Submodule k (ρ.index → A) where
  carrier := {x | (ρ 1).mulVec x = x}
  add_mem' hx hy := (Matrix.mulVec_add _ _ _).trans (congrArg₂ _ hx hy)
  zero_mem' := Matrix.mulVec_zero _
  smul_mem' _ _ hx := (Matrix.mulVec_smul _ _ _).trans (congrArg _ hx)

variable (ρ : AmplifiedEnd k A)

/-- The left action of `A` on the columns: `a` sends `x` to `ρ(a) x`. -/
def columnsLeft : A →ₐ[k] Module.End k ρ.columns where
  toFun a :=
    { toFun := fun x => ⟨(ρ a).mulVec x, show (ρ 1).mulVec ((ρ a).mulVec x) = _ by
        rw [Matrix.mulVec_mulVec, ← map_mul, one_mul]⟩
      map_add' := fun _ _ => Subtype.ext (Matrix.mulVec_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (Matrix.mulVec_smul _ _ _) }
  map_one' := LinearMap.ext fun x => Subtype.ext x.2
  map_mul' a b := LinearMap.ext fun x => Subtype.ext <| by
    show (ρ (a * b)).mulVec x = (ρ a).mulVec ((ρ b).mulVec x)
    rw [Matrix.mulVec_mulVec, map_mul]
  map_zero' := LinearMap.ext fun x => Subtype.ext <| by
    show (ρ 0).mulVec x = 0
    rw [map_zero, Matrix.zero_mulVec]
  map_add' a b := LinearMap.ext fun x => Subtype.ext <| by
    show (ρ (a + b)).mulVec x = (ρ a).mulVec x + (ρ b).mulVec x
    rw [map_add, Matrix.add_mulVec]
  commutes' c := LinearMap.ext fun x => Subtype.ext <| by
    show (ρ (algebraMap k A c)).mulVec x = c • x.1
    rw [Algebra.algebraMap_eq_smul_one, map_smul, Matrix.smul_mulVec, x.2]

/-- The right action of `A` on the columns: `b` multiplies each entry by `b` on the right. -/
def columnsRight : Aᵐᵒᵖ →ₐ[k] Module.End k ρ.columns where
  toFun b :=
    { toFun := fun x => ⟨b • x.1, show (ρ 1).mulVec (b • x.1) = _ by
        rw [Matrix.mulVec_smul, x.2]⟩
      map_add' := fun _ _ => Subtype.ext (smul_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (smul_comm _ _ _) }
  map_one' := LinearMap.ext fun _ => Subtype.ext (one_smul _ _)
  map_mul' _ _ := LinearMap.ext fun _ => Subtype.ext (mul_smul _ _ _)
  map_zero' := LinearMap.ext fun _ => Subtype.ext (zero_smul _ _)
  map_add' _ _ := LinearMap.ext fun _ => Subtype.ext (add_smul _ _ _)
  commutes' c := LinearMap.ext fun x => Subtype.ext (algebraMap_smul Aᵐᵒᵖ c x.1)

/-- The action of `A ⊗ Aᵐᵒᵖ` on the columns. -/
def columnsAct : A ⊗[k] Aᵐᵒᵖ →ₐ[k] Module.End k ρ.columns :=
  Algebra.TensorProduct.lift ρ.columnsLeft ρ.columnsRight fun a b =>
    LinearMap.ext fun x => Subtype.ext (Matrix.mulVec_smul (ρ a) b x.1)

/-- The columns as a bimodule over `A`: the element `a ⊗ b` sends `x` to `ρ(a) x b`. -/
instance : Module (A ⊗[k] Aᵐᵒᵖ) ρ.columns :=
  Module.compHom _ ρ.columnsAct.toRingHom

theorem coe_smul_columns (a : A) (b : Aᵐᵒᵖ) (x : ρ.columns) :
    ((a ⊗ₜ[k] b) • x : ρ.columns).1 = (ρ a).mulVec (b • x.1) :=
  congrArg (fun f : Module.End k ρ.columns => (f x).1)
    (show ρ.columnsAct (a ⊗ₜ b) = _ from Algebra.TensorProduct.lift_tmul ..)

/-- The column `j` of the idempotent `ρ(1)`. -/
def oneColumn (j : ρ.index) : ρ.columns :=
  ⟨fun i => ρ 1 i j, by
    show (fun i => ∑ l, ρ 1 i l * ρ 1 l j) = fun i => ρ 1 i j
    simp only [← Matrix.mul_apply, ← map_mul, one_mul]⟩

/-- The columns of `ρ(1)` generate the right module of all columns: `x = ∑ ρ(1)ⱼ xⱼ`. -/
theorem sum_oneColumn (x : ρ.columns) :
    ∑ j, ((1 : A) ⊗ₜ[k] op (x.1 j)) • ρ.oneColumn j = x := by
  apply Subtype.ext
  rw [Submodule.coe_sum]
  refine Eq.trans ?_ x.2
  ext i
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coe_smul_columns, Matrix.mulVec_smul, (ρ.oneColumn j).2]
  rfl

/-- If `ρ(1)` is selfadjoint, the inner products with the columns of `ρ(1)` are the entries. -/
theorem star_oneColumn_dotProduct [StarRing A] (h : (ρ 1).conjTranspose = ρ 1) (x : ρ.columns)
    (j : ρ.index) : dotProduct (star (ρ.oneColumn j).1) x.1 = x.1 j :=
  (Finset.sum_congr rfl fun i _ => congrArg (· * x.1 i) (congrFun (congrFun h j) i)).trans
    (congrFun x.2 j)

variable {ρ}

/-- Multiplication of columns by an intertwiner `t` is a map of bimodules. -/
def mulColumns {σ : AmplifiedEnd k A} (t : ρ.intertwiners σ) :
    ρ.columns →ₗ[A ⊗[k] Aᵐᵒᵖ] σ.columns where
  toFun x := ⟨t.1.mulVec x.1, show (σ 1).mulVec (t.1.mulVec x.1) = _ by
    rw [Matrix.mulVec_mulVec, t.2.2]⟩
  map_add' _ _ := Subtype.ext (Matrix.mulVec_add _ _ _)
  map_smul' r x := by
    induction r with
    | zero =>
      exact Subtype.ext (Matrix.mulVec_zero _)
    | tmul a b =>
      refine Subtype.ext ?_
      rw [RingHom.id_apply, coe_smul_columns, coe_smul_columns]
      show t.1.mulVec ((ρ a).mulVec (b • x.1)) = (σ a).mulVec (b • t.1.mulVec x.1)
      rw [← Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, t.2.1]
    | add r s hr hs =>
      rw [RingHom.id_apply] at hr hs ⊢
      rw [add_smul, add_smul, ← hr, ← hs]
      exact Subtype.ext (Matrix.mulVec_add _ _ _)

end Published2.AmplifiedEnd
