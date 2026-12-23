/-
The dimensions of the simple objects of an indecomposable module category.
-/
import Canon.Lemmas.FurtherProofs.StrongFrobenius.WeightRules
import Canon.Lemmas.TensorCat.ComponentFPdimBound
import Canon.Lemmas.TensorCat.IndecomposableGenerator
import Canon.Lemmas.TensorCat.PositiveModuleTrace

/-!
# Dimensions in an indecomposable module category

Let `C` be a fusion category with positive dimensions and `M` an indecomposable semisimple module
category with a positive module trace. The traces of the identities of the objects `m` of `M` are
proportional to the square roots of `∑ i, d_i * dim Hom(i ⊙ m, m)`: both are the Frobenius–Perron
eigenvector of the action.

* `FurtherNotions.GappedBoundary.scalarDim_eq_FPdim`: positive dimensions are the Frobenius–Perron
  dimensions.
* `FurtherNotions.GappedBoundary.tr_id_action`: the trace of the identity of `X ⊙ m`.
* `FurtherNotions.GappedBoundary.exists_eq_mul_of_action`: the eigenvector is unique up to a factor.
* `FurtherNotions.GappedBoundary.exists_tr_eq_mul_sqrt`: the comparison;
  `FurtherNotions.GappedBoundary.exists_tr_id_eq_mul_sqrt`: for the simple objects.
-/

universe v u v₂ u₂

noncomputable section

namespace FurtherNotions.GappedBoundary

open CategoryTheory MonoidalCategory MonoidalLeftAction Module TensorCat
open PivotalCategoryB (scalarDim)
open FurtherProofs.StrongFrobenius (moduleWeight)
open scoped ComplexOrder

section Dimension

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [PivotalCategoryB C]
  [IsFusion ℂ C]

/-- Positive dimensions are the Frobenius–Perron dimensions. -/
theorem scalarDim_eq_FPdim (hpos : ∀ i : SimpleClass C, 0 < scalarDim ℂ i.out) (X : C) :
    scalarDim ℂ X = (FPdim X : ℂ) := by
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian ℂ C
  have := Fintype.ofFinite (SimpleClass C)
  have hU : Function.Bijective (algebraMap ℂ (End (𝟙_ C))) := IsFusion.unit_end
  have hre : ∀ i : SimpleClass C, ((scalarDim ℂ i.out).re : ℂ) = scalarDim ℂ i.out := fun i =>
    Complex.ext rfl (Complex.pos_iff.1 (hpos i)).2
  have hsum : ∀ Y : C, scalarDim ℂ Y =
      ((∑ a : SimpleClass C, (finrank ℂ (a.out ⟶ Y) : ℝ) * (scalarDim ℂ a.out).re : ℝ) : ℂ) :=
    fun Y => by
      rw [StringNet.scalarDim_eq_sum_finrank_mul ℂ Y]
      push_cast
      exact Finset.sum_congr rfl fun a _ => by rw [hre]
  have hX : ∀ Y : C, ((scalarDim ℂ Y).re : ℂ) = scalarDim ℂ Y := fun Y => by
    rw [hsum Y, Complex.ofReal_re]
  rw [← hX X, eq_FPdim_of_pos_of_mul ℂ (fun Y : C => (scalarDim ℂ Y).re)
    (fun e => by rw [PivotalCategoryB.scalarDim_eq_of_iso ℂ e])
    (fun Y => by rw [hsum Y, Complex.ofReal_re])
    (fun Y Z => by
      rw [PivotalCategoryB.scalarDim_tensor ℂ hU, ← hX Y, ← hX Z, ← Complex.ofReal_mul,
        Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_re])
    (by rw [PivotalCategoryB.scalarDim_unit ℂ hU, Complex.one_re])
    (fun a => (Complex.pos_iff.1 (hpos a)).1)]

end Dimension

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear ℂ M] [MonoidalLeftAction C M]

section Trace

variable [RightRigidCategory C] [PivotalCategoryB C] [IsFusion ℂ C] [ActionLinear ℂ C M]

/-- The trace of the identity of `X ⊙ m` is the dimension of `X` times that of `m`. -/
theorem tr_id_action (Θ : ModuleTrace ℂ C M) (X : C) (m : M) :
    Θ.tr (X ⊙ₗ m) (𝟙 (X ⊙ₗ m)) = scalarDim ℂ X * Θ.tr m (𝟙 m) := by
  have hd : PivotalCategoryB.dim X = scalarDim ℂ X • 𝟙 (𝟙_ C) :=
    (endScalar_smul_id_eq (IsFusion.unit_end (k := ℂ) (C := C)) (PivotalCategoryB.dim X)).symm
  have h : actionPartialTrace (𝟙 (X ⊙ₗ m)) = scalarDim ℂ X • 𝟙 m := by
    have h1 : actionPartialTrace (𝟙 (X ⊙ₗ m)) =
        (λₗ[C] m).inv ≫ PivotalCategoryB.dim X ⊵ₗ m ≫ (λₗ[C] m).hom := by
      simp [actionPartialTrace, PivotalCategoryB.dim, PivotalCategoryB.leftTrace]
    rw [h1, hd, ActionLinear.smul_actionHomLeft, id_actionHomLeft]
    simp
  rw [Θ.tr_action, h, map_smul, smul_eq_mul]

end Trace

section Eigenvector

variable [IsFusion ℂ C] [IsModuleCategory ℂ C M] [IsSemisimple M] [Fintype (SimpleClass M)]

/-- **The eigenvector of the action is unique up to a factor**: of two additive functions on an
indecomposable module category that are multiplied by the Frobenius–Perron dimensions, the second
positive on the simple objects, the first is a multiple of the second. -/
theorem exists_eq_mul_of_action (hM : IsIndecomposableModuleCategory C M) {f g : M → ℝ}
    (hf : ∀ (X : C) (m : M), f (X ⊙ₗ m) = FPdim X * f m)
    (hf' : ∀ m, f m = ∑ j : SimpleClass M, (finrank ℂ (m ⟶ j.out) : ℝ) * f j.out)
    (hg : ∀ (X : C) (m : M), g (X ⊙ₗ m) = FPdim X * g m)
    (hg' : ∀ m, g m = ∑ j : SimpleClass M, (finrank ℂ (m ⟶ j.out) : ℝ) * g j.out)
    (hpos : ∀ j : SimpleClass M, 0 < g j.out) :
    ∃ r, ∀ m : M, f m = r * g m := by
  obtain ⟨m, hm⟩ := exists_simple_of_isIndecomposableModuleCategory ℂ hM
  obtain ⟨m₀, -⟩ := SimpleClass.exists_nonempty_iso_out m hm
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ
    (fun j : SimpleClass M => f j.out / g j.out) ⟨m₀, Finset.mem_univ _⟩
  suffices h : ∀ j : SimpleClass M, f j.out = f i.out / g i.out * g j.out from
    ⟨f i.out / g i.out, fun m => by
      rw [hf', hg' m, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [h j, mul_left_comm]⟩
  intro j
  have hle : ∀ j : SimpleClass M, 0 ≤ f j.out - f i.out / g i.out * g j.out := fun j =>
    sub_nonneg.2 ((le_div_iff₀ (hpos j)).1 (hi j (Finset.mem_univ _)))
  obtain ⟨X, ⟨ρ⟩⟩ := isGeneratedBy_of_isIndecomposableModuleCategory ℂ hM i.out j.out
  have h0 : ∑ l : SimpleClass M, (finrank ℂ (X ⊙ₗ i.out ⟶ l.out) : ℝ) *
      (f l.out - f i.out / g i.out * g l.out) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, mul_left_comm _ (f i.out / g i.out),
      ← Finset.mul_sum]
    rw [← hf', ← hg', hf, hg, mul_left_comm, div_mul_cancel₀ _ (hpos i).ne', sub_self]
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun l _ =>
    mul_nonneg (Nat.cast_nonneg _) (hle l)).1 h0 j (Finset.mem_univ _)
  refine sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left (Nat.cast_ne_zero.2 fun h2 => ?_))
  have := IsLocallyFinite.finite_hom (k := ℂ) (X ⊙ₗ i.out) j.out
  have := Module.finrank_zero_iff.1 h2
  refine id_nonzero j.out ?_
  rw [← ρ.retract, Subsingleton.elim ρ.r 0, Limits.comp_zero]

end Eigenvector

section Comparison

variable [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [PivotalCategoryB C]
  [IsFusion ℂ C] [IsModuleCategory ℂ C M] [IsSemisimple M] [Finite (SimpleClass M)]

/-- **The traces of the objects** of an indecomposable module category with a positive module trace
are proportional to the square roots of the dimensions of their objects of endomorphisms. -/
theorem exists_tr_eq_mul_sqrt (hpos : ∀ i : SimpleClass C, 0 < scalarDim ℂ i.out)
    (hM : IsIndecomposableModuleCategory C M) {Θ : ModuleTrace ℂ C M}
    (hΘ : ∀ m : SimpleClass M, 0 < Θ.tr m.out (𝟙 m.out)) :
    ∃ c : ℝ, 0 < c ∧ ∀ m : M, Θ.tr m (𝟙 m) = (c * √(∑ᶠ i : SimpleClass C,
      ‖scalarDim ℂ i.out‖ * finrank ℂ (i.out ⊙ₗ m ⟶ m)) : ℝ) := by
  have := Fintype.ofFinite (SimpleClass M)
  have hre : ∀ j : SimpleClass M, ((Θ.tr j.out (𝟙 j.out)).re : ℂ) = Θ.tr j.out (𝟙 j.out) :=
    fun j => Complex.ext rfl (Complex.pos_iff.1 (hΘ j)).2
  have hsum : ∀ n : M, Θ.tr n (𝟙 n) = ((∑ j : SimpleClass M,
      (finrank ℂ (n ⟶ j.out) : ℝ) * (Θ.tr j.out (𝟙 j.out)).re : ℝ) : ℂ) := fun n => by
    rw [cyclic_id_eq_sum_simpleClass ℂ (fun m f => Θ.tr m f) (fun m => map_zero _)
      (fun m f g => map_add _ f g) fun m n f g => Θ.tr_comm f g]
    push_cast
    exact Finset.sum_congr rfl fun j _ => by
      rw [nsmul_eq_mul, hre, finrank_hom_symm_of_split ℂ
        (IsLocallyFinite.exists_eq_smul_id_of_simple ℂ (C := M)) j.out n]
  have hX : ∀ n : M, ((Θ.tr n (𝟙 n)).re : ℂ) = Θ.tr n (𝟙 n) := fun n => by
    rw [hsum n, Complex.ofReal_re]
  have hw : ∀ m : M, ∃ r : ℝ, ∀ n : M, moduleWeight ℂ C n m = r * (Θ.tr n (𝟙 n)).re := fun m =>
    exists_eq_mul_of_action hM (f := fun n => moduleWeight ℂ C n m)
      (g := fun n => (Θ.tr n (𝟙 n)).re)
      (fun X n => FurtherProofs.StrongFrobenius.moduleWeight_action ℂ X n m)
      (fun n => FurtherProofs.StrongFrobenius.moduleWeight_eq_sum ℂ n m)
      (fun X n => by
        rw [tr_id_action, scalarDim_eq_FPdim hpos, ← hX n, ← Complex.ofReal_mul,
          Complex.ofReal_re, Complex.ofReal_re])
      (fun n => by rw [hsum n, Complex.ofReal_re])
      fun j => (Complex.pos_iff.1 (hΘ j)).1
  choose r hr using hw
  obtain ⟨m₀, hm₀⟩ := exists_simple_of_isIndecomposableModuleCategory ℂ hM
  have hθ : ∀ m : M, 0 ≤ (Θ.tr m (𝟙 m)).re := fun m => by
    rw [hsum m, Complex.ofReal_re]
    exact Finset.sum_nonneg fun j _ =>
      mul_nonneg (Nat.cast_nonneg _) (Complex.pos_iff.1 (hΘ j)).1.le
  have h0 : 0 < r m₀ * (Θ.tr m₀ (𝟙 m₀)).re := hr m₀ m₀ ▸
    FurtherProofs.StrongFrobenius.moduleWeight_self_pos ℂ (Simple.not_isZero m₀)
  have hθ₀ : (Θ.tr m₀ (𝟙 m₀)).re ≠ 0 := right_ne_zero_of_mul h0.ne'
  have hself : ∀ m : M, moduleWeight ℂ C m m =
      r m₀ / (Θ.tr m₀ (𝟙 m₀)).re * (Θ.tr m (𝟙 m)).re ^ 2 := fun m => by
    have h := (hr m m₀).symm.trans
      ((FurtherProofs.StrongFrobenius.moduleWeight_comm ℂ m₀ m).trans (hr m₀ m))
    rw [hr m m, div_mul_eq_mul_div, eq_div_iff hθ₀]
    linear_combination (Θ.tr m (𝟙 m)).re * h
  have hc : 0 < r m₀ / (Θ.tr m₀ (𝟙 m₀)).re :=
    div_pos (pos_of_mul_pos_left h0 (hθ m₀)) ((hθ m₀).lt_of_ne' hθ₀)
  refine ⟨(√(r m₀ / (Θ.tr m₀ (𝟙 m₀)).re))⁻¹, inv_pos.2 (Real.sqrt_pos.2 hc), fun m => ?_⟩
  have hw : ∑ᶠ i : SimpleClass C, ‖scalarDim ℂ i.out‖ * finrank ℂ (i.out ⊙ₗ m ⟶ m) =
      moduleWeight ℂ C m m := finsum_congr fun i => by
    rw [scalarDim_eq_FPdim hpos, Complex.norm_real, Real.norm_of_nonneg
      (FrobeniusPerron.FPdim_nonneg _)]
  rw [hw, hself, Real.sqrt_mul hc.le, Real.sqrt_sq (hθ m),
    inv_mul_cancel_left₀ (Real.sqrt_pos.2 hc).ne', hX]

/-- The traces of the simple objects are proportional to these square roots. -/
theorem exists_tr_id_eq_mul_sqrt (hpos : ∀ i : SimpleClass C, 0 < scalarDim ℂ i.out)
    (hM : IsIndecomposableModuleCategory C M) {Θ : ModuleTrace ℂ C M}
    (hΘ : ∀ m : SimpleClass M, 0 < Θ.tr m.out (𝟙 m.out)) :
    ∃ c : ℝ, 0 < c ∧ ∀ m : SimpleClass M, Θ.tr m.out (𝟙 m.out) = (c * √(∑ᶠ i : SimpleClass C,
      ‖scalarDim ℂ i.out‖ * finrank ℂ (i.out ⊙ₗ m.out ⟶ m.out)) : ℝ) :=
  (exists_tr_eq_mul_sqrt hpos hM hΘ).imp fun _ h => ⟨h.1, fun m => h.2 m.out⟩

end Comparison

end FurtherNotions.GappedBoundary
