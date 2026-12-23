import Canon.Lemmas.DrinfeldCenter.FusionPivotal
import Canon.Lemmas.FrobeniusSchur.GenAdditive
import Canon.Lemmas.FrobeniusSchur.GenRotation
import Canon.Lemmas.FrobeniusSchur.GenSRule
import Canon.Lemmas.FrobeniusSchur.Rotation

/-!
# The Frobenius–Schur exponent of a spherical fusion category

Let `C` be a spherical fusion category over the complex numbers, `Z(C)` its Drinfeld centre,
`U : Z(C) ⥤ C` the forgetful functor, and `θ` the twist of `Z(C)` for the pivotal structure
inherited from `C`.  Then (Ng–Schauenburg, *Frobenius–Schur indicators and exponents of
spherical categories*, Theorems 4.1 and 5.5):

* `FrobeniusSchur.categoryDim_mul_indicator`: for `n ≥ 1` and every object `V`,
  `dim C * ν_n(V) = ∑ a, dim a * θ_a ^ n * dim Hom(U a, V)`, the sum over the classes `a` of
  simple objects of `Z(C)`;
* `FrobeniusSchur.exponent_eq_orderOf_twistMatrix`: the Frobenius–Schur exponent of `C` is the
  order of the diagonal matrix of the twists of `Z(C)`.

The first formula is the S-rule `FrobeniusSchur.finsum_sMatrix_mul_genIndicator` of the
generalized indicators at the unit class of the centre, together with the full turn
`FrobeniusSchur.genIndicator_add_self`.  For the second, `θ_a ^ n = 1` for all `a` gives
`ν_n(V) = dim V` by the count `∑ a, dim a * dim Hom(U a, x) = dim C * dim x` of the induction of
a simple object `x` (`TensorCat.DrinfeldCenter.finsum_scalarDim_mul_finrank_forget_hom`); the
converse is the positivity argument `ModularData.eq_one_of_sum_mul_eq_sum`: the dimensions of
the simple objects of the modular category `Z(C)` are real and not zero, and its twists have
absolute value one.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory BraidRep TensorCat
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

universe w v u

namespace ModularData

open Finset
open scoped ComplexConjugate

/-- A complex number of absolute value one with real part one is one. -/
theorem eq_one_of_norm_eq_one_of_re_eq_one {z : ℂ} (hz : ‖z‖ = 1) (hre : z.re = 1) : z = 1 := by
  have him : z.im = 0 := by
    have h8 := Complex.sq_norm z
    rw [hz, Complex.normSq_apply, hre] at h8
    nlinarith [h8]
  exact Complex.ext (by rw [hre, Complex.one_re]) (by rw [him, Complex.one_im])

/-- **Positivity argument for two sets of labels.**  Let `D y` be real nonzero numbers, `w y`
complex numbers of absolute value one, and `mult y i` natural numbers with
`D y = ∑ i, mult y i * d i`.  If `∑ y, D y * w y * mult y i = ∑ y, D y * mult y i` for every `i`,
then every `w y` is one. -/
theorem eq_one_of_sum_mul_eq_sum {I J : Type*} [Fintype I] [Fintype J] {d : I → ℂ} {D w : J → ℂ}
    {mult : J → I → ℕ} (hD : ∀ y, D y = ∑ i, (mult y i : ℂ) * d i) (hD0 : ∀ y, D y ≠ 0)
    (hDreal : ∀ y, conj (D y) = D y) (hw : ∀ y, ‖w y‖ = 1)
    (h : ∀ i, ∑ y, D y * w y * mult y i = ∑ y, D y * mult y i) (y : J) : w y = 1 := by
  have hsum : ∑ y, D y ^ 2 * w y = ∑ y, D y ^ 2 := by
    have h1 : ∑ i, (∑ y, D y * w y * mult y i) * d i = ∑ y, D y ^ 2 * w y := by
      simp_rw [sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      have h2 : ∀ i, D y * w y * mult y i * d i = D y * w y * ((mult y i : ℂ) * d i) :=
        fun i => by ring
      rw [sum_congr rfl fun i _ => h2 i, ← mul_sum, ← hD y]
      ring
    have h3 : ∑ i, (∑ y, D y * mult y i) * d i = ∑ y, D y ^ 2 := by
      simp_rw [sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      have h2 : ∀ i, D y * mult y i * d i = D y * ((mult y i : ℂ) * d i) := fun i => by ring
      rw [sum_congr rfl fun i _ => h2 i, ← mul_sum, ← hD y]
      ring
    rw [← h1, ← h3]
    exact sum_congr rfl fun i _ => by rw [h i]
  have hre : ∀ y, D y = ((D y).re : ℂ) := fun y => (Complex.conj_eq_iff_re.mp (hDreal y)).symm
  have hre0 : ∀ y, (D y).re ≠ 0 := fun y h0 => hD0 y (by rw [hre y, h0, Complex.ofReal_zero])
  have hreal : ∑ y, (D y).re ^ 2 * (1 - (w y).re) = 0 := by
    have h5 := congrArg Complex.re hsum
    simp only [Complex.re_sum] at h5
    have h6 : ∀ y, (D y ^ 2 * w y).re = (D y).re ^ 2 * (w y).re := by
      intro y
      rw [hre y, ← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.ofReal_re]
    have h7 : ∀ y, (D y ^ 2).re = (D y).re ^ 2 := by
      intro y
      rw [hre y, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_re]
    simp_rw [h6, h7] at h5
    simp_rw [mul_sub, mul_one, sum_sub_distrib]
    linarith
  have hle : ∀ y, (w y).re ≤ 1 := fun y => (Complex.re_le_norm _).trans (hw y).le
  have hterm : ∀ y, 0 ≤ (D y).re ^ 2 * (1 - (w y).re) := fun y =>
    mul_nonneg (by positivity) (sub_nonneg.mpr (hle y))
  have hy0 := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hterm y)).mp hreal y
    (Finset.mem_univ y)
  have hpos : 0 < (D y).re ^ 2 := by
    have := hre0 y
    positivity
  have hre1 : (w y).re = 1 := by
    rcases mul_eq_zero.mp hy0 with h0 | h0
    · exact absurd h0 hpos.ne'
    · linarith
  exact eq_one_of_norm_eq_one_of_re_eq_one (hw y) hre1

end ModularData

namespace TensorCat

namespace DrinfeldCenter

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C]

/-- On the chosen representative of a class of simple objects of the Drinfeld centre, the
inverse of the twist of the centre is multiplication by the inverse of the twist scalar. -/
theorem forget_map_pivotalTwist_inv_app_out [IsFusion k (DrinfeldCenter C)]
    (a : SimpleClass (DrinfeldCenter C)) :
    (forget C).map ((pivotalTwist (DrinfeldCenter C)
      pivotalIso pivotalIso_naturality).inv.app a.out) =
      (twistScalar k (pivotalTwist (DrinfeldCenter C)
        pivotalIso pivotalIso_naturality) a.out)⁻¹ • 𝟙 ((forget C).obj a.out) := by
  have hb := IsLocallyFinite.bijective_algebraMap_end k a.out
  have h1 := twistScalar_smul_id k (pivotalTwist (DrinfeldCenter C)
    pivotalIso pivotalIso_naturality) hb
  have h0 := twistScalar_ne_zero k (pivotalTwist (DrinfeldCenter C)
    pivotalIso pivotalIso_naturality) hb
  have h2 : (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality).inv.app a.out =
      (twistScalar k (pivotalTwist (DrinfeldCenter C)
        pivotalIso pivotalIso_naturality) a.out)⁻¹ • 𝟙 a.out := by
    have h3 : (twistScalar k (pivotalTwist (DrinfeldCenter C)
      pivotalIso pivotalIso_naturality) a.out • 𝟙 a.out) ≫
        (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality).inv.app a.out = 𝟙 _ := by
      rw [h1]
      exact (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality).hom_inv_id_app a.out
    rw [Linear.smul_comp, Category.id_comp] at h3
    rw [← h3, smul_smul, inv_mul_cancel₀ h0, one_smul]
  rw [h2, forget_map_smul]
  exact congrArg _ ((forget C).map_id a.out)

/-- The dimension of a simple object `a` of the Drinfeld centre of a fusion category is the sum
over the classes `x` of simple objects of the category of the multiplicity `dim Hom(U a, x)`
times the dimension of `x`. -/
theorem scalarDim_out_eq_sum_finrank_forget_hom (hC : IsFusion k C) [Fintype (SimpleClass C)]
    (a : SimpleClass (DrinfeldCenter C)) :
    PivotalCategoryB.scalarDim k a.out =
      ∑ x : SimpleClass C, (Module.finrank k ((forget C).obj a.out ⟶ x.out) : k) *
        PivotalCategoryB.scalarDim k x.out := by
  have hunit : Function.Bijective (algebraMap k (End (𝟙_ C))) := hC.unit_end
  have h := isSplitSemisimple_out k hC
  have h0 : ∀ i : SimpleClass C, 𝟙 i.out ≠ 0 := fun i => SimpleClass.id_out_ne_zero i
  obtain ⟨D⟩ := h.decomp ((forget C).obj a.out)
  have key := D.cyclic_id_eq_sum_finrank_to_smul h.orth h.scalar h0
    (fun (A : C) (f : A ⟶ A) => PivotalCategoryB.scalarTrace k f)
    (PivotalCategoryB.scalarTrace_zero k)
    (fun _ f g => PivotalCategoryB.scalarTrace_add k hunit f g)
    (fun _ _ f g => PivotalCategoryB.scalarTrace_comp_comm k f g)
  rw [scalarDim_eq_forget]
  refine Eq.trans key ?_
  exact Finset.sum_congr rfl fun i _ => by rw [nsmul_eq_mul]; rfl

variable [CharZero k] [IsSpherical C]

/-- **The dimension of the induction of a simple object.**  For a class `x` of simple objects of
a spherical fusion category `C`, the sum over the classes `a` of simple objects of the Drinfeld
centre of `dim a * dim Hom(U a, x)` is `dim C * dim x`: both sides are the dimension of the
induction of `x` to the centre. -/
theorem finsum_scalarDim_mul_finrank_forget_hom (hC : IsFusion k C) (x : SimpleClass C) :
    ∑ᶠ a : SimpleClass (DrinfeldCenter C), PivotalCategoryB.scalarDim k a.out *
        (Module.finrank k ((forget C).obj a.out ⟶ x.out) : k) =
      PivotalCategoryB.categoryDim k (fun x : SimpleClass C => x.out) *
        PivotalCategoryB.scalarDim k x.out := by
  have := hC
  have hdim : PivotalCategoryB.categoryDim k (fun a : SimpleClass C => a.out) ≠ 0 :=
    PivotalCategoryB.categoryDim_out_ne_zero k
  have hZ : IsFusion k (DrinfeldCenter C) := isFusion_of_isFusion k hC hdim
  have hfinZ : Finite (SimpleClass (DrinfeldCenter C)) :=
    SimpleClass.finite_of_isFiniteAbelian k _
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  let _ : Fintype (SimpleClass (DrinfeldCenter C)) := Fintype.ofFinite _
  have := IsLocallyFinite.hasFiniteBiproducts k C
  have hunit : Function.Bijective (algebraMap k (End (𝟙_ C))) := hC.unit_end
  have h := isSplitSemisimple_out k hC
  have h0 : ∀ i : SimpleClass C, 𝟙 i.out ≠ 0 := fun i => SimpleClass.id_out_ne_zero i
  have hY := isSplitSemisimple_out k hZ
  have hY0 : ∀ a : SimpleClass (DrinfeldCenter C), 𝟙 a.out ≠ 0 := fun a =>
    SimpleClass.id_out_ne_zero a
  obtain ⟨E⟩ := hY.decomp
    (CenterInduction.induction (fun i : SimpleClass C => ((i.out)ᘁ : C)) x.out h)
  have key := CenterInduction.cyclic_id_induction_eq_sum
    (fun i : SimpleClass C => ((i.out)ᘁ : C)) h
    (fun a : SimpleClass (DrinfeldCenter C) => a.out)
    (fun _ f => PivotalCategoryB.scalarTrace k f)
    hY.orth hY.scalar hY0 (PivotalCategoryB.scalarTrace_zero k)
    (fun _ f g => PivotalCategoryB.scalarTrace_add k hunit f g)
    (fun _ _ f g => PivotalCategoryB.scalarTrace_comp_comm k f g) x E
  have key2 := CenterInduction.cyclic_id_indObj_mul (fun i : SimpleClass C => i.out)
    (fun i : SimpleClass C => ((i.out)ᘁ : C)) x.out
    (fun _ f => PivotalCategoryB.scalarTrace k f) (PivotalCategoryB.scalarTrace_zero k)
    (fun _ f g => PivotalCategoryB.scalarTrace_add k hunit f g)
    (fun _ _ f g => PivotalCategoryB.scalarTrace_comp_comm k f g)
    (fun B B' => PivotalCategoryB.scalarDim_tensor k hunit B B')
  rw [key] at key2
  rw [finsum_eq_sum_of_fintype]
  unfold PivotalCategoryB.categoryDim
  rw [finsum_eq_sum_of_fintype, mul_comm]
  refine Eq.trans ?_ (key2.trans ?_)
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [nsmul_eq_mul, mul_comm, scalarDim_eq_forget,
      (h.decomp _).some.finrank_hom_comm h.orth h.scalar h0 x]
    rfl
  · congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sq]
    exact congrArg (· * _) (PivotalCategoryB.scalarDim_rightDual_of_isSpherical k hunit i.out)

end DrinfeldCenter

end TensorCat

namespace FrobeniusSchur

section TRule

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C]

/-- **Full turns of one tensor factor.**  If the inverse of the twist of an object `X` of the
Drinfeld centre is the scalar `c` and `c * t = 1`, then `ν^X_{1,-n}(V) = t ^ n * ν^X_{1,0}(V)`
for every natural number `n`. -/
theorem genIndicator_one_neg_natCast (X : DrinfeldCenter C) (V : C) (c t : k)
    (hc : (DrinfeldCenter.forget C).map ((pivotalTwist (DrinfeldCenter C)
      pivotalIso pivotalIso_naturality).inv.app X) =
      c • 𝟙 ((DrinfeldCenter.forget C).obj X)) (hct : c * t = 1) (n : ℕ) :
    genIndicator k X V ((1 : ℕ) : ℤ) (-(n : ℤ)) = t ^ n * genIndicator k X V ((1 : ℕ) : ℤ) 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : genIndicator k X V ((1 : ℕ) : ℤ) (-(n : ℤ)) =
        c * genIndicator k X V ((1 : ℕ) : ℤ) (-((n + 1 : ℕ) : ℤ)) := by
      have h1 := genIndicator_add_self k X V 0 (-((n + 1 : ℕ) : ℤ)) c hc
      have e : -((n + 1 : ℕ) : ℤ) + ((0 + 1 : ℕ) : ℤ) = -(n : ℤ) := by
        push_cast
        ring
      rw [e] at h1
      exact h1
    have h' : genIndicator k X V ((1 : ℕ) : ℤ) (-((n + 1 : ℕ) : ℤ)) =
        t * genIndicator k X V ((1 : ℕ) : ℤ) (-(n : ℤ)) := by
      rw [h, ← mul_assoc, mul_comm t c, hct, one_mul]
    rw [h', ih, pow_succ]
    ring

/-- For a class `a` of simple objects of the Drinfeld centre, `ν^a_{1,-n}(V)` is the `n`-th
power of the twist of `a` times the dimension of `Hom(U a, V)`. -/
theorem genIndicator_out_one_neg_natCast [IsAlgClosed k] [IsFusion k (DrinfeldCenter C)]
    (a : SimpleClass (DrinfeldCenter C)) (V : C) (n : ℕ) :
    genIndicator k (show Center C from a.out) V ((1 : ℕ) : ℤ) (-(n : ℤ)) =
      twistScalar k (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality) a.out ^ n *
        (Module.finrank k ((DrinfeldCenter.forget C).obj a.out ⟶ V) : k) := by
  have hb := IsLocallyFinite.bijective_algebraMap_end k a.out
  have h0 := twistScalar_ne_zero k (pivotalTwist (DrinfeldCenter C)
    pivotalIso pivotalIso_naturality) hb
  have h1 : genIndicator k (show Center C from a.out) V ((1 : ℕ) : ℤ) 0 =
      (Module.finrank k ((DrinfeldCenter.forget C).obj a.out ⟶ V) : k) := by
    rw [genIndicator_natCast_zero]
    exact congrArg _ (Linear.homCongr k (Iso.refl _) (ρ_ V)).finrank_eq
  exact (genIndicator_one_neg_natCast k a.out V _ _
    (DrinfeldCenter.forget_map_pivotalTwist_inv_app_out k a) (inv_mul_cancel₀ h0) n).trans
      (congrArg _ h1)

end TRule

section Exp

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [PivotalCategoryB C]
  [IsSpherical C]

/-- (EXP-1) For a spherical fusion category over `ℂ`, `n ≥ 1` and an object `V`:
`dim C * ν_n(V) = ∑ a, dim a * θ_a ^ n * dim Hom(U a, V)`, the sum over the classes of simple
objects of the centre. -/
theorem categoryDim_mul_indicator (hC : IsFusion ℂ C) (V : C) (n : ℕ) (hn : 0 < n) :
    PivotalCategoryB.categoryDim ℂ (fun x : SimpleClass C => x.out) * indicator ℂ n V =
      ∑ᶠ a : SimpleClass (DrinfeldCenter C), PivotalCategoryB.scalarDim ℂ a.out *
        twistScalar ℂ (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality) a.out ^ n *
        (Module.finrank ℂ ((DrinfeldCenter.forget C).obj a.out ⟶ V) : ℂ) := by
  have := hC
  have hdim : PivotalCategoryB.categoryDim ℂ (fun a : SimpleClass C => a.out) ≠ 0 :=
    PivotalCategoryB.categoryDim_out_ne_zero ℂ
  have hZ : IsFusion ℂ (DrinfeldCenter C) := DrinfeldCenter.isFusion_of_isFusion ℂ hC hdim
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  -- the dual of the representative of the unit class of the centre is isomorphic to the unit
  obtain ⟨e⟩ := SimpleClass.nonempty_unit_out_iso (C := DrinfeldCenter C) ℂ
  let p : ExactPairing (SimpleClass.unit ℂ (DrinfeldCenter C)).out (𝟙_ (DrinfeldCenter C)) :=
    exactPairingCongrLeft e
  have e' : ((SimpleClass.unit ℂ (DrinfeldCenter C)).outᘁ : DrinfeldCenter C) ≅
      𝟙_ (DrinfeldCenter C) := rightDualIso inferInstance p
  have h1 : genIndicator ℂ (show Center C from
      ((SimpleClass.unit ℂ (DrinfeldCenter C)).outᘁ : DrinfeldCenter C)) V ((m + 1 : ℕ) : ℤ)
        ((1 : ℕ) : ℤ) = indicator ℂ (m + 1) V := by
    rw [Nat.cast_one, ← genIndicator_unit_one]
    exact genIndicator_congr_iso ℂ e' V _ _
  -- the S-rule at the unit class, with one tensor factor
  have hS := finsum_sMatrix_mul_genIndicator ℂ hC (SimpleClass.unit ℂ (DrinfeldCenter C)) V 1
    (m + 1)
  rw [h1] at hS
  rw [← hS]
  refine finsum_congr fun a => ?_
  rw [sMatrix_unit_left, ribbonScalarDim_pivotalTwist, genIndicator_out_one_neg_natCast, mul_assoc]

/-- In a spherical fusion category over `ℂ`, for `n ≥ 1`: the indicators `ν_n(V)` of all simple
objects `V` are their dimensions if and only if `θ_a ^ n = 1` for all classes `a` of simple
objects of the Drinfeld centre, `θ` being the twist of the centre. -/
theorem indicator_smul_id_eq_dim_iff_center_twistScalar_pow_eq_one (hC : IsFusion ℂ C)
    [Fintype (SimpleClass (DrinfeldCenter C))] [DecidableEq (SimpleClass (DrinfeldCenter C))]
    (n : ℕ) (hn : 0 < n) :
    (∀ V : C, Simple V → indicator ℂ n V • 𝟙 (𝟙_ C) = PivotalCategoryB.dim V) ↔
      ∀ a : SimpleClass (DrinfeldCenter C),
        twistScalar ℂ (pivotalTwist (DrinfeldCenter C)
          pivotalIso pivotalIso_naturality) a.out ^ n = 1 := by
  have := hC
  have hdim : PivotalCategoryB.categoryDim ℂ (fun a : SimpleClass C => a.out) ≠ 0 :=
    PivotalCategoryB.categoryDim_out_ne_zero ℂ
  have hZ : IsFusion ℂ (DrinfeldCenter C) := DrinfeldCenter.isFusion_of_isFusion ℂ hC hdim
  have hmod : IsModular ℂ (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality) :=
    DrinfeldCenter.isModular_pivotalTwist ℂ hC hdim
  have hr : IsRibbon (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality) := hmod.1.2
  have hunit : Function.Bijective (algebraMap ℂ (End (𝟙_ C))) := hC.unit_end
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian ℂ C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have hsd : ∀ V : C, PivotalCategoryB.scalarDim ℂ V • 𝟙 (𝟙_ C) = PivotalCategoryB.dim V :=
    fun V => endScalar_smul_id_eq hunit (PivotalCategoryB.dim V)
  have hdimsum : ∀ x : SimpleClass C,
      ∑ a : SimpleClass (DrinfeldCenter C), PivotalCategoryB.scalarDim ℂ a.out *
        (Module.finrank ℂ ((DrinfeldCenter.forget C).obj a.out ⟶ x.out) : ℂ) =
      PivotalCategoryB.categoryDim ℂ (fun x : SimpleClass C => x.out) *
        PivotalCategoryB.scalarDim ℂ x.out := fun x =>
    (finsum_eq_sum_of_fintype _).symm.trans
      (DrinfeldCenter.finsum_scalarDim_mul_finrank_forget_hom ℂ hC x)
  constructor
  · intro h a
    have hind : ∀ x : SimpleClass C, indicator ℂ n x.out = PivotalCategoryB.scalarDim ℂ x.out := by
      intro x
      apply hunit.injective
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
      exact (h x.out inferInstance).trans (hsd x.out).symm
    have hfrob := SimpleClass.fusionCoeff_dual_frobenius ℂ (C := DrinfeldCenter C)
    have hcomm : ∀ x y z : SimpleClass (DrinfeldCenter C), fusionCoeff ℂ x.out y.out z.out =
        fusionCoeff ℂ y.out x.out z.out := fun x y z => fusionCoeff_comm ℂ x.out y.out z.out
    have hddual := hr.ribbonScalarDim_dual_out ℂ (C := DrinfeldCenter C)
    have hreal := ModularData.conj_dim (S := sMatrix ℂ (pivotalTwist (DrinfeldCenter C)
      pivotalIso pivotalIso_naturality))
      (SimpleClass.dual_involutive ℂ) hfrob hcomm
      (sMatrix_mul_sMatrix ℂ (pivotalTwist (DrinfeldCenter C)
        pivotalIso pivotalIso_naturality) hr.1)
      (sMatrix_symm ℂ (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality))
      (sMatrix_unit_right ℂ (pivotalTwist (DrinfeldCenter C)
        pivotalIso pivotalIso_naturality)) hddual
      (ribbonScalarDim_unit_out ℂ (pivotalTwist (DrinfeldCenter C)
        pivotalIso pivotalIso_naturality) hr.1)
    refine ModularData.eq_one_of_sum_mul_eq_sum (I := SimpleClass C)
      (d := fun x => PivotalCategoryB.scalarDim ℂ x.out)
      (D := fun a : SimpleClass (DrinfeldCenter C) => PivotalCategoryB.scalarDim ℂ a.out)
      (w := fun a => twistScalar ℂ (pivotalTwist (DrinfeldCenter C)
        pivotalIso pivotalIso_naturality) a.out ^ n)
      (mult := fun a x => Module.finrank ℂ ((DrinfeldCenter.forget C).obj a.out ⟶ x.out))
      (fun a => DrinfeldCenter.scalarDim_out_eq_sum_finrank_forget_hom ℂ hC a) (fun a => ?_)
      (fun a => ?_) (fun a => ?_) (fun x => ?_) a
    · rw [← ribbonScalarDim_pivotalTwist]
      exact ribbonScalarDim_ne_zero ℂ _ a.out
    · rw [← ribbonScalarDim_pivotalTwist]
      exact hreal a
    · obtain ⟨m, hm, hx⟩ := hmod.exists_twistScalar_pow_eq_one ℂ a
      rw [norm_pow, Complex.norm_eq_one_of_pow_eq_one hx hm.ne', one_pow]
    · rw [hdimsum x, ← hind x, categoryDim_mul_indicator hC x.out n hn,
        finsum_eq_sum_of_fintype]
  · intro h V hV
    obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso V
    have h1 := categoryDim_mul_indicator hC V n hn
    rw [finsum_eq_sum_of_fintype] at h1
    have h2 : ∑ a : SimpleClass (DrinfeldCenter C), PivotalCategoryB.scalarDim ℂ a.out *
        twistScalar ℂ (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality) a.out ^ n *
        (Module.finrank ℂ ((DrinfeldCenter.forget C).obj a.out ⟶ V) : ℂ) =
        PivotalCategoryB.categoryDim ℂ (fun x : SimpleClass C => x.out) *
          PivotalCategoryB.scalarDim ℂ V := by
      rw [← PivotalCategoryB.scalarDim_eq_of_iso ℂ e, ← hdimsum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [h a, mul_one, (Linear.homCongr ℂ (Iso.refl _) e).finrank_eq]
    rw [mul_left_cancel₀ hdim (h1.trans h2)]
    exact hsd V

/-- (EXP-2) The Frobenius–Schur exponent of a spherical fusion category over `ℂ` is the order of
the diagonal matrix of the twists of its Drinfeld centre. -/
theorem exponent_eq_orderOf_twistMatrix (hC : IsFusion ℂ C)
    [Fintype (SimpleClass (DrinfeldCenter C))] [DecidableEq (SimpleClass (DrinfeldCenter C))] :
    exponent ℂ C = orderOf (twistMatrix ℂ (pivotalTwist (DrinfeldCenter C)
      pivotalIso pivotalIso_naturality)) := by
  have := hC
  have hdim : PivotalCategoryB.categoryDim ℂ (fun a : SimpleClass C => a.out) ≠ 0 :=
    PivotalCategoryB.categoryDim_out_ne_zero ℂ
  have hmod : IsModular ℂ (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality) :=
    DrinfeldCenter.isModular_pivotalTwist ℂ hC hdim
  have hfin := hmod.isOfFinOrder_diagonal_twistScalar ℂ
  have hmem : ∀ N : ℕ, 0 < N → ((∀ V : C, Simple V →
      indicator ℂ N V • 𝟙 (𝟙_ C) = PivotalCategoryB.dim V) ↔
        twistMatrix ℂ (pivotalTwist (DrinfeldCenter C)
          pivotalIso pivotalIso_naturality) ^ N = 1) := by
    intro N hN
    rw [twistMatrix_pow_eq_one_iff]
    exact indicator_smul_id_eq_dim_iff_center_twistScalar_pow_eq_one hC N hN
  apply le_antisymm
  · exact Nat.sInf_le ⟨hfin.orderOf_pos, (hmem _ hfin.orderOf_pos).mpr (pow_orderOf_eq_one _)⟩
  · refine le_csInf ⟨_, hfin.orderOf_pos, (hmem _ hfin.orderOf_pos).mpr (pow_orderOf_eq_one _)⟩ ?_
    rintro N ⟨hN, h⟩
    exact orderOf_le_of_pow_eq_one hN ((hmem N hN).mp h)

end Exp

end FrobeniusSchur
