/-
Complex conjugation of the generalized Frobenius–Schur indicators `ν^X_{0,l}(V)` of a spherical
fusion category over `ℂ`: it exchanges `l` and `-l`.
-/
import Canon.Lemmas.Center.ForgetMultiplicity
import Canon.Lemmas.DrinfeldCenter.FusionPivotal
import Canon.Lemmas.FrobeniusSchur.GenAdditive
import Canon.Lemmas.FrobeniusSchur.GenSRule
import Canon.Lemmas.FrobeniusSchur.LoopIntegral
import Canon.Lemmas.Semisimple.MorphismFormula
import Canon.Lemmas.TensorCat.ModularUnitary
import Canon.Lemmas.TensorCat.SphericalDimNeZero

/-!
# Complex conjugation of the loop indicators

Let `C` be a spherical fusion category over `ℂ`, `Z(C)` its Drinfeld centre, a modular category
with S-matrix `s`, and `U : Z(C) ⥤ C` the forgetful functor.  Complex conjugation sends the
generalized Frobenius–Schur indicator `ν^X_{0,l}(V)` to `ν^X_{0,-l}(V)`, for every object `X`
of the centre (`FrobeniusSchur.conj_genIndicator_zero`).

The S-rule `FrobeniusSchur.finsum_sMatrix_mul_genIndicator` at `(m, l) = (1, 0)` writes the
trace of the loop of `W` around the dual of a simple object `b` of the centre as
`(dim C)⁻¹ ∑ a, s_{b,a} * dim Hom(U a, W)`.

* `ModularData.conj_eq_of_sum_mul_natCast`, `ModularData.conj_eq_self_of_sq_eq_sum_sq`: the two
  numerical steps.
* `TensorCat.IsPremodular.conj_sMatrix`: in a pre-modular category over `ℂ`,
  `conj s_{x,y} = s_{x,y*}`; `TensorCat.IsPremodular.conj_ribbonScalarDim`: the dimensions of
  the simple objects are real.
* `CenterInduction.finrank_forget_dual_out_hom`: `dim Hom(U a*, W) = dim Hom(U a, W')` for a
  left dual `W'` of `W`.
* `FrobeniusSchur.conj_categoryDim`: the dimension of a spherical fusion category over `ℂ` is
  real.
* `FrobeniusSchur.conj_eq_rightDual_of_sRule`: a function `u` on the objects of `C` with
  `∑ a, s_{b,a} * dim Hom(U a, W) = dim C * u W` for all `W` satisfies `conj (u W) = u Wᘁ`.
* `FrobeniusSchur.genIndicator.conj_genIndicator_zero_of_loopOp`: if conjugation sends the
  trace of the loop operator of every `W` to that of `Wᘁ`, it sends `ν^X_{0,l}(V)` to
  `ν^X_{0,-l}(V)`.
* `FrobeniusSchur.conj_genIndicator_zero_of_sRule`: `conj ν^X_{0,l}(V) = ν^X_{0,-l}(V)` when
  the formula above holds for `u W = ν^X_{0,1}(W)`.
* `FrobeniusSchur.genIndicator_one_zero`: `ν^X_{1,0}(V) = dim Hom(X, V)`.
* `FrobeniusSchur.conj_genIndicator_zero_rightDual_out`, `FrobeniusSchur.conj_genIndicator_zero`:
  the statement for the duals of the chosen simple objects of the centre, from the S-rule, and
  for every object of the centre, by additivity of the indicators in that object.
-/

open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

universe w v u

open CategoryTheory MonoidalCategory
open scoped ComplexConjugate

namespace ModularData

/-- A complex number whose square is a sum of squares of real numbers is real. -/
theorem conj_eq_self_of_sq_eq_sum_sq {I : Type*} [Fintype I] {D : ℂ} {d : I → ℂ}
    (hd : ∀ a, conj (d a) = d a) (h : D ^ 2 = ∑ a, d a ^ 2) : conj D = D := by
  rw [Complex.conj_eq_iff_im]
  have hr : ∀ a, d a ^ 2 = ((((d a).re ^ 2 : ℝ)) : ℂ) := fun a => by
    rw [Complex.ofReal_pow, Complex.conj_eq_iff_re.1 (hd a)]
  have h1 : (D ^ 2).im = 0 := by
    rw [h, Complex.im_sum]
    exact Finset.sum_eq_zero fun a _ => by rw [hr, Complex.ofReal_im]
  have h2 : 0 ≤ (D ^ 2).re := by
    rw [h, Complex.re_sum]
    exact Finset.sum_nonneg fun a _ => by rw [hr, Complex.ofReal_re]; positivity
  have e1 : (D ^ 2).im = 2 * D.re * D.im := by rw [sq, Complex.mul_im]; ring
  have e2 : (D ^ 2).re = D.re ^ 2 - D.im ^ 2 := by rw [sq, Complex.mul_re]; ring
  rw [e1] at h1
  rw [e2] at h2
  rcases mul_eq_zero.1 h1 with h0 | h0
  · have h3 : D.re = 0 := by linarith
    rw [h3] at h2
    have h4 : D.im ^ 2 ≤ 0 := by linarith
    exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm h4 (sq_nonneg _))
  · exact h0

/-- Let `S` be a matrix whose complex conjugate is obtained by applying an involution `dual` to
the column index, and `D` a nonzero real number.  If `∑ y, S x y * n y = D * u` and
`∑ y, S x y * n (dual y) = D * u'` for natural numbers `n y`, then `u'` is the complex
conjugate of `u`. -/
theorem conj_eq_of_sum_mul_natCast {I : Type*} [Fintype I] {S : I → I → ℂ} {dual : I → I}
    (hdual : Function.Involutive dual) (hS : ∀ x y, conj (S x y) = S x (dual y)) {D : ℂ}
    (hD0 : D ≠ 0) (hD : conj D = D) {n n' : I → ℕ} (hn : ∀ y, n' y = n (dual y)) (x : I)
    {u u' : ℂ} (h : ∑ y, S x y * (n y : ℂ) = D * u) (h' : ∑ y, S x y * (n' y : ℂ) = D * u') :
    conj u = u' := by
  have key : D * conj u = D * u' :=
    calc D * conj u = conj (D * u) := by rw [map_mul, hD]
      _ = ∑ y, S x (dual y) * (n y : ℂ) := by
        rw [← h, map_sum]
        exact Finset.sum_congr rfl fun y _ => by rw [map_mul, hS, Complex.conj_natCast]
      _ = ∑ y, S x y * (n' y : ℂ) :=
        Fintype.sum_equiv hdual.toPerm _ _ fun y => by
          show _ = S x (dual y) * (n' (dual y) : ℂ)
          rw [hn, hdual y]
      _ = D * u' := h'
  exact mul_left_cancel₀ hD0 key

end ModularData

namespace TensorCat

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Fintype (SimpleClass C)]

/-- The dimensions of the simple objects of a pre-modular category over `ℂ` are real. -/
theorem IsPremodular.conj_ribbonScalarDim {θ : 𝟭 C ≅ 𝟭 C} (h : IsPremodular ℂ θ)
    (x : SimpleClass C) : conj (ribbonScalarDim ℂ θ x.out) = ribbonScalarDim ℂ θ x.out := by
  have := h.1
  have hr : IsRibbon θ := h.2
  exact ModularData.conj_dim
    (N := fun x y z : SimpleClass C => fusionCoeff ℂ x.out y.out z.out)
    (S := sMatrix ℂ θ) (dual := SimpleClass.dual ℂ) (one := SimpleClass.unit ℂ C)
    (d := fun x => ribbonScalarDim ℂ θ x.out)
    (SimpleClass.dual_involutive ℂ) (SimpleClass.fusionCoeff_dual_frobenius ℂ)
    (fun x y z => fusionCoeff_comm ℂ x.out y.out z.out)
    (sMatrix_mul_sMatrix ℂ θ hr.1) (sMatrix_symm ℂ θ) (sMatrix_unit_right ℂ θ)
    (hr.ribbonScalarDim_dual_out ℂ) (ribbonScalarDim_unit_out ℂ θ hr.1) x

/-- Complex conjugation of an entry of the S-matrix of a pre-modular category over `ℂ` amounts
to passing to the dual class in one index. -/
theorem IsPremodular.conj_sMatrix [IsFusion ℂ C] {θ : 𝟭 C ≅ 𝟭 C} (h : IsPremodular ℂ θ)
    (x y : SimpleClass C) : conj (sMatrix ℂ θ x y) = sMatrix ℂ θ x (SimpleClass.dual ℂ y) := by
  have hr : IsRibbon θ := h.2
  exact ModularData.conj_S_apply
    (N := fun x y z : SimpleClass C => fusionCoeff ℂ x.out y.out z.out)
    (S := sMatrix ℂ θ) (dual := SimpleClass.dual ℂ) (one := SimpleClass.unit ℂ C)
    (d := fun x => ribbonScalarDim ℂ θ x.out)
    (SimpleClass.dual_involutive ℂ) (SimpleClass.fusionCoeff_dual_frobenius ℂ)
    (fun x y z => fusionCoeff_comm ℂ x.out y.out z.out)
    (sMatrix_mul_sMatrix ℂ θ hr.1) (sMatrix_symm ℂ θ) (sMatrix_unit_right ℂ θ)
    (fun x => ribbonScalarDim_ne_zero ℂ θ x.out)
    (hr.ribbonScalarDim_dual_out ℂ) (ribbonScalarDim_unit_out ℂ θ hr.1) x y

end TensorCat

namespace CenterInduction

open TensorCat CategoryTheory.Semisimple

section Dual

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsFusion k C] [IsFusion k (DrinfeldCenter C)]

/-- **Multiplicities and duals.**  For a class `z` of simple objects of the Drinfeld centre and
an object `W` of `C` with a left dual `W'`, the space of morphisms from the underlying object
of the dual class of `z` to `W` has the dimension of the space of morphisms from the underlying
object of `z` to `W'`. -/
theorem finrank_forget_dual_out_hom (z : SimpleClass (DrinfeldCenter C)) (W W' : C)
    [ExactPairing W' W] :
    Module.finrank k ((DrinfeldCenter.forget C).obj (SimpleClass.dual k z).out ⟶ W) =
      Module.finrank k ((DrinfeldCenter.forget C).obj z.out ⟶ W') := by
  have hC : IsFusion k C := inferInstance
  have h := isSplitSemisimple_out k hC
  obtain ⟨p⟩ := SimpleClass.nonempty_exactPairing_out_dual k z
  let _ : ExactPairing ((DrinfeldCenter.forget C).obj z.out)
      ((DrinfeldCenter.forget C).obj (SimpleClass.dual k z).out) :=
    Functor.Monoidal.mapExactPairing (DrinfeldCenter.forget C) z.out (SimpleClass.dual k z).out
  rw [finrank_hom_dual (k := k) ((DrinfeldCenter.forget C).obj z.out)
    ((DrinfeldCenter.forget C).obj (SimpleClass.dual k z).out) W' W]
  exact (h.decomp _).some.finrank_hom_symm (h.decomp _).some h.orth h.scalar
    fun i => SimpleClass.id_out_ne_zero i

end Dual

end CenterInduction

namespace FrobeniusSchur

open TensorCat

section Core

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [PivotalCategoryB C]
  [IsSpherical C]

/-- The dimension of a spherical fusion category over `ℂ` is a real number. -/
theorem conj_categoryDim (hC : IsFusion ℂ C) :
    conj (PivotalCategoryB.categoryDim ℂ (fun x : SimpleClass C => x.out)) =
      PivotalCategoryB.categoryDim ℂ (fun x : SimpleClass C => x.out) := by
  classical
  have := hC
  have hdim : PivotalCategoryB.categoryDim ℂ (fun a : SimpleClass C => a.out) ≠ 0 :=
    PivotalCategoryB.categoryDim_out_ne_zero ℂ
  have hZ : IsFusion ℂ (DrinfeldCenter C) := DrinfeldCenter.isFusion_of_isFusion ℂ hC hdim
  have hmod : IsModular ℂ (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality) :=
    DrinfeldCenter.isModular_pivotalTwist ℂ hC hdim
  have hfinZ : Finite (SimpleClass (DrinfeldCenter C)) :=
    SimpleClass.finite_of_isFiniteAbelian ℂ _
  let _ : Fintype (SimpleClass (DrinfeldCenter C)) := Fintype.ofFinite _
  have h1 : PivotalCategoryB.categoryDim ℂ (fun x : SimpleClass C => x.out) ^ 2 =
      ∑ a : SimpleClass (DrinfeldCenter C), PivotalCategoryB.scalarDim ℂ a.out ^ 2 := by
    rw [← DrinfeldCenter.categoryDim_eq_sq ℂ hC hdim]
    exact finsum_eq_sum_of_fintype _
  refine ModularData.conj_eq_self_of_sq_eq_sum_sq (fun a => ?_) h1
  rw [← ribbonScalarDim_pivotalTwist]
  exact hmod.1.conj_ribbonScalarDim a

/-- **Conjugation and duals, from the S-rule.**  Let `C` be a spherical fusion category over
`ℂ`, `b` a class of simple objects of its Drinfeld centre and `u` a function on the objects of
`C` with `∑ a, s_{b,a} * dim Hom(U a, W) = dim C * u W` for every object `W`, the sum over the
classes of simple objects of the centre, `U` the forgetful functor.  Then
`conj (u W) = u Wᘁ`. -/
theorem conj_eq_rightDual_of_sRule (hC : IsFusion ℂ C) (b : SimpleClass (DrinfeldCenter C))
    (u : C → ℂ)
    (hS : ∀ W : C, ∑ᶠ a : SimpleClass (DrinfeldCenter C),
        sMatrix ℂ (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality) b a *
          (Module.finrank ℂ ((DrinfeldCenter.forget C).obj a.out ⟶ W) : ℂ) =
        PivotalCategoryB.categoryDim ℂ (fun x : SimpleClass C => x.out) * u W) (W : C) :
    conj (u W) = u (Wᘁ : C) := by
  classical
  have := hC
  have hdim : PivotalCategoryB.categoryDim ℂ (fun a : SimpleClass C => a.out) ≠ 0 :=
    PivotalCategoryB.categoryDim_out_ne_zero ℂ
  have hZ : IsFusion ℂ (DrinfeldCenter C) := DrinfeldCenter.isFusion_of_isFusion ℂ hC hdim
  have hmod : IsModular ℂ (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality) :=
    DrinfeldCenter.isModular_pivotalTwist ℂ hC hdim
  have hfinZ : Finite (SimpleClass (DrinfeldCenter C)) :=
    SimpleClass.finite_of_isFiniteAbelian ℂ _
  let _ : Fintype (SimpleClass (DrinfeldCenter C)) := Fintype.ofFinite _
  have h1 := hS W
  have h2 := hS (Wᘁ : C)
  rw [finsum_eq_sum_of_fintype] at h1 h2
  let _ : ExactPairing (Wᘁ : C) W := PivotalCategoryB.leftDualPairing W
  exact ModularData.conj_eq_of_sum_mul_natCast (SimpleClass.dual_involutive ℂ)
    hmod.1.conj_sMatrix hdim (conj_categoryDim hC)
    (n := fun a => Module.finrank ℂ ((DrinfeldCenter.forget C).obj a.out ⟶ W))
    (n' := fun a => Module.finrank ℂ ((DrinfeldCenter.forget C).obj a.out ⟶ (Wᘁ : C)))
    (fun y => (CenterInduction.finrank_forget_dual_out_hom ℂ y W (Wᘁ : C)).symm) b h1 h2

end Core

namespace genIndicator

section Conj

open scoped ComplexConjugate

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- If complex conjugation sends the trace of the loop operator of every object to the trace
of the loop operator of its dual, then it sends `ν^X_{0,l}(V)` to `ν^X_{0,-l}(V)`. -/
theorem conj_genIndicator_zero_of_loopOp (X : Center C)
    (h : ∀ W : C, conj (LinearMap.trace ℂ (X.1 ⟶ 𝟙_ C) (loopOp ℂ X W)) =
      LinearMap.trace ℂ (X.1 ⟶ 𝟙_ C) (loopOp ℂ X (Wᘁ : C))) (V : C) (l : ℤ) :
    conj (genIndicator ℂ X V 0 l) = genIndicator ℂ X V 0 (-l) := by
  have key : ∀ (V : C) (n : ℕ), conj (LinearMap.trace ℂ (X.1 ⟶ 𝟙_ C) (loopOp ℂ X V ^ n)) =
      LinearMap.trace ℂ (X.1 ⟶ 𝟙_ C) (loopOp ℂ X (Vᘁ : C) ^ n) := by
    intro V n
    rcases n with _ | n
    · rw [pow_zero, pow_zero]
      by_cases hfin : Module.Finite ℂ (X.1 ⟶ 𝟙_ C)
      · rw [LinearMap.trace_one, Complex.conj_natCast]
      · rw [LinearMap.trace, dif_neg, LinearMap.zero_apply, map_zero]
        rintro ⟨s, ⟨b⟩⟩
        exact hfin (Module.Finite.of_basis b)
    · rw [← loopOp_tensorPow_succ, h, loopOp_rightDual_tensorPow_succ]
  obtain ⟨n, rfl | rfl⟩ := l.eq_nat_or_neg
  · rw [genIndicator_zero_natCast_eq_trace, key, genIndicator_zero_neg_natCast_eq_trace]
  · rw [neg_neg, genIndicator_zero_neg_natCast_eq_trace, key, genIndicator_zero_natCast_eq_trace,
      loopOp_congr ℂ X (PivotalCategoryB.pivotalIso V).symm]

end Conj

end genIndicator

section Corollaries

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [PivotalCategoryB C]
  [IsSpherical C]

/-- **Conjugation of the loop indicators.**  Let `X` be an object of the Drinfeld centre of a
spherical fusion category `C` over `ℂ` and `b` a class of simple objects of the centre with
`∑ a, s_{b,a} * dim Hom(U a, W) = dim C * ν^X_{0,1}(W)` for every object `W` of `C`.  Then
`conj ν^X_{0,l}(V) = ν^X_{0,-l}(V)` for every object `V` and every integer `l`. -/
theorem conj_genIndicator_zero_of_sRule (hC : IsFusion ℂ C)
    (b : SimpleClass (DrinfeldCenter C)) (X : Center C)
    (hS : ∀ W : C, ∑ᶠ a : SimpleClass (DrinfeldCenter C),
        sMatrix ℂ (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality) b a *
          (Module.finrank ℂ ((DrinfeldCenter.forget C).obj a.out ⟶ W) : ℂ) =
        PivotalCategoryB.categoryDim ℂ (fun x : SimpleClass C => x.out) *
          genIndicator ℂ X W 0 1) (V : C) (l : ℤ) :
    conj (genIndicator ℂ X V 0 l) = genIndicator ℂ X V 0 (-l) := by
  refine genIndicator.conj_genIndicator_zero_of_loopOp X (fun W => ?_) V l
  have h1 : ∀ W : C, genIndicator ℂ X W 0 1 =
      LinearMap.trace ℂ (X.1 ⟶ 𝟙_ C) (genIndicator.loopOp ℂ X W) := fun W => by
    have h := genIndicator_zero_natCast_eq_trace ℂ X W 1
    rwa [Nat.cast_one, pow_one] at h
  have h : conj (genIndicator ℂ X W 0 1) = genIndicator ℂ X (Wᘁ : C) 0 1 :=
    conj_eq_rightDual_of_sRule hC b (fun W => genIndicator ℂ X W 0 1) hS W
  rwa [h1, h1] at h

end Corollaries

section OneZero

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- `ν^X_{1,0}(V)` is the dimension of `Hom(X, V)`. -/
theorem genIndicator_one_zero (X : Center C) (V : C) :
    genIndicator k X V 1 0 = (Module.finrank k (X.1 ⟶ V) : k) := by
  have h := genIndicator_natCast_zero k X V 1
  rw [Nat.cast_one] at h
  rw [h]
  congr 1
  exact (Linear.homCongr k (Iso.refl X.1) (ρ_ V)).finrank_eq

end OneZero

section Final

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [PivotalCategoryB C]
  [IsSpherical C]

/-- Conjugation of the loop indicators of the duals of the chosen simple objects. -/
theorem conj_genIndicator_zero_rightDual_out (hC : IsFusion ℂ C)
    (b : SimpleClass (DrinfeldCenter C)) (V : C) (l : ℤ) :
    conj (genIndicator ℂ (show Center C from (b.outᘁ : DrinfeldCenter C)) V 0 l) =
      genIndicator ℂ (show Center C from (b.outᘁ : DrinfeldCenter C)) V 0 (-l) := by
  refine conj_genIndicator_zero_of_sRule hC b _ (fun W => ?_) V l
  have h := finsum_sMatrix_mul_genIndicator ℂ hC b W 1 0
  simp only [Nat.cast_zero, neg_zero, Nat.cast_one] at h
  rw [← h]
  exact finsum_congr fun a =>
    congrArg (sMatrix ℂ (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality) b a * ·)
      (genIndicator_one_zero ℂ (show Center C from a.out) W).symm

/-- **Conjugation of the loop indicators**: `conj ν^X_{0,l}(V) = ν^X_{0,-l}(V)` for every object
`X` of the centre of a spherical fusion category over `ℂ`. -/
theorem conj_genIndicator_zero (hC : IsFusion ℂ C) (X : Center C) (V : C) (l : ℤ) :
    conj (genIndicator ℂ X V 0 l) = genIndicator ℂ X V 0 (-l) := by
  classical
  have := hC
  have hdim : PivotalCategoryB.categoryDim ℂ (fun a : SimpleClass C => a.out) ≠ 0 :=
    PivotalCategoryB.categoryDim_out_ne_zero ℂ
  have hZ : IsFusion ℂ (DrinfeldCenter C) := DrinfeldCenter.isFusion_of_isFusion ℂ hC hdim
  have hfinZ : Finite (SimpleClass (DrinfeldCenter C)) :=
    SimpleClass.finite_of_isFiniteAbelian ℂ _
  let _ : Fintype (SimpleClass (DrinfeldCenter C)) := Fintype.ofFinite _
  have hsimple : ∀ a : SimpleClass (DrinfeldCenter C),
      conj (genIndicator ℂ (show Center C from a.out) V 0 l) =
        genIndicator ℂ (show Center C from a.out) V 0 (-l) := by
    intro a
    obtain ⟨b, ⟨p⟩⟩ := SimpleClass.exists_exactPairing_out_left ℂ a
    have e0 : a.out ≅ (b.outᘁ : DrinfeldCenter C) :=
      rightDualIso p (inferInstance : ExactPairing b.out (b.outᘁ : DrinfeldCenter C))
    have e : (show Center C from a.out) ≅ (show Center C from (b.outᘁ : DrinfeldCenter C)) := e0
    rw [genIndicator_congr_iso ℂ e V 0 l, genIndicator_congr_iso ℂ e V 0 (-l)]
    exact conj_genIndicator_zero_rightDual_out hC b V l
  rw [genIndicator_eq_finsum ℂ hC X V 0 l, genIndicator_eq_finsum ℂ hC X V 0 (-l),
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, map_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [map_mul, Complex.conj_natCast, hsimple]

end Final

end FrobeniusSchur
