import Canon.Lemmas.TensorCat.CStar.Conjugate.Spherical
import Canon.Lemmas.TensorCat.CStar.StandardPairing

/-!
# Normalised solutions of the conjugate equations and the Frobenius–Perron dimension

* `FurtherTheory.UnitaryDim.exists_trace_twist`: the two traces of an exact pairing are the
  Frobenius–Perron trace twisted by a self-adjoint endomorphism on opposite sides.
* `FurtherTheory.UnitaryDim.FPdim_le_of_normalized`: the squared norm of a normalised solution of
  the conjugate equations is at least the Frobenius–Perron dimension, and
  `FurtherTheory.UnitaryDim.traces_eq_of_normalized`: with equality both traces are that trace.
-/

universe v u

open CategoryTheory MonoidalCategory
open scoped ComplexOrder

namespace FurtherTheory.UnitaryDim

open TensorCat DaggerCategory IsUnitaryFusion

attribute [local instance] DaggerCategory.starRingEnd DaggerCategory.starModuleEnd

section Minimality

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C]

/-- The left trace of an exact pairing is faithful. -/
theorem eq_zero_of_leftTr_comp_dagger {a b c : C} (p : ExactPairing a b) (w : a ⟶ c)
    (h : leftTr p (w ≫ dagger w) = 0) : w = 0 := by
  have := IsFusion.simple_unit ℂ C
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have h' : (dagger p.evaluation' ≫ b ◁ w) ≫ dagger (dagger p.evaluation' ≫ b ◁ w) = 0 := by
    rw [dagger_comp, dagger_dagger, dagger_whiskerLeft, Category.assoc,
      ← Category.assoc (b ◁ w), ← whiskerLeft_comp, ← leftTr_smul_id, h, zero_smul]
  have h0 : dagger p.evaluation' ≫ b ◁ w = 0 := by
    rw [← dagger_eq_zero_iff]
    apply IsUnitaryFusion.eq_zero_of_dagger_comp_self
    rw [dagger_dagger]
    exact h'
  have h1 : b ◁ dagger w ≫ p.evaluation' = 0 := by
    have := congrArg dagger h0
    rwa [dagger_comp, dagger_dagger, dagger_whiskerLeft, map_zero] at this
  have h2 : dagger w = 0 := by
    let _ := p
    let _ : HasLeftDual b := ⟨a⟩
    have hm : b ◁ dagger w ≫ ε_ a b = 0 := h1
    have h' := (tensorLeftHomEquiv_whiskerLeft_comp_evaluation (Y := c) (Z := b) (dagger w)).symm
    change dagger w ≫ (ρ_ a).inv = (tensorLeftHomEquiv c a b (𝟙_ C)) (b ◁ dagger w ≫ ε_ a b) at h'
    rw [hm] at h'
    have hz : (tensorLeftHomEquiv c a b (𝟙_ C)) 0 = 0 := by
      simp [tensorLeftHomEquiv]
    rw [hz] at h'
    exact (cancel_mono _).mp (h'.trans Limits.zero_comp.symm)
  exact (dagger_eq_zero_iff w).1 h2

/-- For an exact pairing `p` of `Z` there is a self-adjoint endomorphism `m` with
`rightTr p x = tr (x m)` and `leftTr p (x m) = tr x` for the Frobenius–Perron trace `tr`. -/
theorem exists_trace_twist {Z Z' : C} (p : ExactPairing Z Z') :
    ∃ m : Z ⟶ Z, dagger m = m ∧ (∀ x : Z ⟶ Z, rightTr p x = fpTrace Z (m ≫ x)) ∧
      ∀ x : Z ⟶ Z, fpTrace Z x = leftTr p (x ≫ m) := by
  have hunit : 𝟙 (𝟙_ C) ≠ 0 :=
    id_ne_zero_of_bijective_algebraMap (IsFusion.unit_end (k := ℂ) (C := C))
  obtain ⟨Z₀, p₀, hR, hL⟩ := exists_exactPairing_trace_eq_fpTrace Z
  obtain ⟨ψ, hψ⟩ := exists_coevaluation_comp_whiskerLeft_eq p₀ p.coevaluation'
  obtain ⟨m, hm⟩ := exists_coevaluation_comp_whiskerRight_eq p₀
    (p₀.coevaluation' ≫ Z ◁ (ψ ≫ dagger ψ))
  have hsa : dagger m = m := by
    have h := dagger_mate p₀ p₀ hR hR hm
    refine eq_of_coevaluation_comp_whiskerRight_eq p₀ ?_
    rw [h, dagger_comp, dagger_dagger, hm]
  have hi : ∀ x : Z ⟶ Z, rightTr p x = fpTrace Z (m ≫ x) := by
    intro x
    have h1 : p.coevaluation' ≫ x ▷ Z' ≫ dagger p.coevaluation' =
        p₀.coevaluation' ≫ (m ≫ x) ▷ Z₀ ≫ dagger p₀.coevaluation' := by
      rw [← hψ, dagger_comp, dagger_whiskerLeft, Category.assoc, whisker_exchange_assoc,
        ← MonoidalCategory.whiskerLeft_comp_assoc, comp_whiskerRight, Category.assoc,
        reassoc_of% hm, whisker_exchange_assoc]
    rw [← rightTr_smul_id, ← rightTr_smul_id, hR] at h1
    exact smul_id_injective ℂ hunit h1
  have hev : ψ ▷ Z ≫ p.evaluation' = p₀.evaluation' := by
    have h1 := whiskerRight_comp_evaluation_of_mate p p₀ (f := 𝟙 Z) (k := ψ)
      (by rw [id_whiskerRight, Category.comp_id, hψ])
    rwa [MonoidalCategory.whiskerLeft_id, Category.id_comp] at h1
  have hmate : p.coevaluation' ≫ m ▷ Z' = p.coevaluation' ≫ Z ◁ (dagger ψ ≫ ψ) := by
    rw [← hψ, Category.assoc, whisker_exchange, reassoc_of% hm, Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp, Category.assoc]
  have hev2 : (dagger ψ ≫ ψ) ▷ Z ≫ p.evaluation' = Z' ◁ m ≫ p.evaluation' :=
    whiskerRight_comp_evaluation_of_mate p p hmate
  refine ⟨m, hsa, hi, fun x => ?_⟩
  have h1 : dagger p₀.evaluation' ≫ Z₀ ◁ x ≫ p₀.evaluation' =
      dagger p.evaluation' ≫ Z' ◁ (x ≫ m) ≫ p.evaluation' := by
    rw [← hev, dagger_comp, dagger_whiskerRight, Category.assoc, ← whisker_exchange_assoc,
      ← comp_whiskerRight_assoc, hev2, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← leftTr_smul_id, ← leftTr_smul_id, hL] at h1
  exact smul_id_injective ℂ hunit h1

omit [IsCStarFusion C] in
/-- The right trace at the identity is the squared norm of the coevaluation. -/
theorem rightTr_id_of_norm {X Y : C} (P : ExactPairing X Y) {c : ℂ}
    (h : P.coevaluation' ≫ dagger P.coevaluation' = c • 𝟙 (𝟙_ C)) : rightTr P (𝟙 X) = c := by
  have := IsFusion.simple_unit ℂ C
  refine smul_id_injective ℂ (id_nonzero (𝟙_ C)) ?_
  beta_reduce
  rw [rightTr_smul_id, id_whiskerRight, Category.id_comp, h]

omit [IsCStarFusion C] in
/-- The left trace at the identity is the squared norm of the evaluation. -/
theorem leftTr_id_of_norm {X Y : C} (P : ExactPairing X Y) {c : ℂ}
    (h : dagger P.evaluation' ≫ P.evaluation' = c • 𝟙 (𝟙_ C)) : leftTr P (𝟙 X) = c := by
  have := IsFusion.simple_unit ℂ C
  refine smul_id_injective ℂ (id_nonzero (𝟙_ C)) ?_
  beta_reduce
  rw [leftTr_smul_id, whiskerLeft_id, Category.id_comp, h]

/-- For a normalised pairing of squared norm `c` the left trace of a positive endomorphism that
vanishes only for a standard pairing is `2 (c - FPdim X)`. -/
theorem exists_twist_defect {X Y : C} (P : ExactPairing X Y) {c : ℝ}
    (h1 : P.coevaluation' ≫ dagger P.coevaluation' = (c : ℂ) • 𝟙 (𝟙_ C))
    (h2 : dagger P.evaluation' ≫ P.evaluation' = (c : ℂ) • 𝟙 (𝟙_ C)) :
    ∃ m : X ⟶ X, (∀ x : X ⟶ X, rightTr P x = fpTrace X (m ≫ x)) ∧
      (∀ x : X ⟶ X, fpTrace X x = leftTr P (x ≫ m)) ∧
      leftTr P ((𝟙 X - m) ≫ dagger (𝟙 X - m)) = ((2 * (c - FPdim X) : ℝ) : ℂ) := by
  obtain ⟨m, hsa, hi, hii⟩ := exists_trace_twist P
  refine ⟨m, hi, hii, ?_⟩
  have e1 : leftTr P m = (FPdim X : ℂ) := by
    have := hii (𝟙 X)
    rwa [Category.id_comp, fpTrace_id, eq_comm] at this
  have e2 : leftTr P (m ≫ m) = (c : ℂ) := by
    rw [← hii m, ← rightTr_id_of_norm P h1, hi, Category.comp_id]
  have e : ((𝟙 X - m) ≫ dagger (𝟙 X - m) : End X) =
      (show End X from 𝟙 X) - (show End X from m) - (show End X from m) +
        (show End X from m ≫ m) := by
    rw [map_sub, dagger_id, hsa]
    change (𝟙 X - m) ≫ (𝟙 X - m) = 𝟙 X - m - m + m ≫ m
    simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Category.comp_id]
    abel
  rw [e, map_add, map_sub, map_sub]
  change leftTr P (𝟙 X) - leftTr P m - leftTr P m + leftTr P (m ≫ m) = _
  rw [e1, e2, leftTr_id_of_norm P h2]
  push_cast
  ring

/-- **A normalised solution has at least the squared norm of a standard one.** -/
theorem FPdim_le_of_normalized {X Y : C} (P : ExactPairing X Y) {c : ℝ}
    (h1 : P.coevaluation' ≫ dagger P.coevaluation' = (c : ℂ) • 𝟙 (𝟙_ C))
    (h2 : dagger P.evaluation' ≫ P.evaluation' = (c : ℂ) • 𝟙 (𝟙_ C)) : FPdim X ≤ c := by
  obtain ⟨m, -, -, h⟩ := exists_twist_defect P h1 h2
  have h0 := leftTr_comp_dagger_nonneg P (𝟙 X - m)
  rw [h, ← Complex.ofReal_zero, Complex.real_le_real] at h0
  linarith

/-- A normalised solution of least squared norm has both traces equal to the Frobenius–Perron
trace. -/
theorem traces_eq_of_normalized {X Y : C} (P : ExactPairing X Y)
    (h1 : P.coevaluation' ≫ dagger P.coevaluation' = (FPdim X : ℂ) • 𝟙 (𝟙_ C))
    (h2 : dagger P.evaluation' ≫ P.evaluation' = (FPdim X : ℂ) • 𝟙 (𝟙_ C)) :
    rightTr P = fpTrace X ∧ leftTr P = fpTrace X := by
  obtain ⟨m, hi, hii, h⟩ := exists_twist_defect P h1 h2
  rw [sub_self, mul_zero, Complex.ofReal_zero] at h
  have hm : m = 𝟙 X := (sub_eq_zero.1 (eq_zero_of_leftTr_comp_dagger P _ h)).symm
  subst hm
  exact ⟨LinearMap.ext fun x => by rw [hi x, Category.id_comp],
    LinearMap.ext fun x => by rw [hii x, Category.comp_id]⟩

end Minimality

end FurtherTheory.UnitaryDim
