/-
The forms that give the fusion of a representation with two weights of a level.
-/
import Canon.Lemmas.FurtherProofs.AffineModules.Module

/-!
# Fusion forms

For a finite-dimensional representation `V` of a simple Lie algebra and two weights `x`, `y` of
level `K` the fusion forms are the linear forms on `V` of weight `x - y` which are killed by
`e i ^ (y i + 1)` and by `E ^ (x 0 + 1)`, where `x 0` is the value of `x` at the affine coroot.
They are the invariant forms on `V` and the integrable modules of highest weight `x` and of lowest
weight `-y` at three points of the projective line.

## Main definitions

* `LieAlgebra.AffineDatum.symm`: the datum with raising and lowering generators exchanged.
* `LieAlgebra.AffineDatum.Label.coord`: the values of a weight at the affine coroots.
* `LieAlgebra.AffineDatum.fusionForms`: the fusion forms.
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra.AffineDatum

variable {ι : Type*} [Fintype ι] {g : Type*} [LieRing g] [LieAlgebra ℂ g]

/-- The datum with raising and lowering generators exchanged. -/
abbrev symm (D : AffineDatum ι g) : AffineDatum ι g where
  cartan := D.cartan
  gen := D.gen.symm
  form := D.form
  form_inv := D.form_inv
  form_symm := D.form_symm
  E := D.F
  F := D.E
  form_E_F := by rw [← D.form_symm.eq]; exact D.form_E_F
  e_lie_E := D.f_lie_F
  f_lie_F := D.e_lie_E
  comark := D.comark
  E_lie_F := by
    rw [← lie_skew, D.E_lie_F]
    simp
  mark := D.mark
  h_lie_E i := by simp [D.h_lie_F]
  h_lie_F i := by simp [D.h_lie_E]
  sum_comark_mul_mark := D.sum_comark_mul_mark
  ratio := D.ratio
  ratio_pos := D.ratio_pos
  form_e_f i := by rw [← D.form_symm.eq]; exact D.form_e_f i

variable {D : AffineDatum ι g} {K : ℕ}

/-- The values of a weight of level at most `K` at the coroots of the affine algebra. -/
def Label.coord (w : D.Label K) : Option ι → ℕ
  | none => K - ∑ i, D.comark i * w.1 i
  | some i => w.1 i

theorem Label.value_eq_coord (w : D.Label K) (o : Option ι) :
    D.value (K : ℂ) (fun i => (w.1 i : ℂ)) o = w.coord o := by
  cases o with
  | none => simp [value, coord, Nat.cast_sub w.2]
  | some i => rfl

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The forms on a representation of `g` that give its fusion with the weights `x` and `y`. -/
def fusionForms (R : g →ₗ⁅ℂ⁆ Module.End ℂ V) (x y : D.Label K) :
    Submodule ℂ (Module.Dual ℂ V) where
  carrier := {ζ | (∀ i z, ζ (R (D.gen.h i) z) = ((y.1 i : ℂ) - x.1 i) * ζ z) ∧
    (∀ i z, ζ ((R (D.gen.e i) ^ (y.1 i + 1)) z) = 0) ∧
    ∀ z, ζ ((R D.E ^ (x.coord none + 1)) z) = 0}
  add_mem' := fun ⟨h, h', h''⟩ ⟨k, k', k''⟩ => ⟨fun i z => by simp [h, k, mul_add],
    fun i z => by simp [h', k'], fun z => by simp [h'', k'']⟩
  zero_mem' := by simp
  smul_mem' c ζ := fun ⟨h, h', h''⟩ => ⟨fun i z => by simp [h, mul_left_comm],
    fun i z => by simp [h'], fun z => by simp [h'']⟩

end LieAlgebra.AffineDatum
