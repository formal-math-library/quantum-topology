/-
Closures of elliptic operators on singular forms over a cobordism.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Equation.Symbol
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.ExponentialFactor
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.Weitzenbock
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.Parallel
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.ThinSet
import Canon.Lemmas.FurtherProofs.SingularCobordism.Classes
import Canon.Lemmas.FurtherProofs.SingularCobordism.TestSections
import Canon.Lemmas.FurtherProofs.SingularSigns.Closure

/-!
# Closures of elliptic operators over a cobordism

The product `ℝ × S³` with a metric which has cone angle `π` along a surface is an orbifold.  The
operators which orient the solutions over a cobordism are given on smooth one-forms with compact
support over the complement of the surface and a sheet.  Between spaces of sections with an
exponential weight their closures are elliptic operators over the orbifold.

## Main definition

* `FurtherProofs.Orbifold.IsReadAs`: operators on smooth forms, read over the orbifold.

## Main result

* `FurtherProofs.Orbifold.IsCobordism.isClosure`: **the closure**.
-/

open scoped Quaternion
open SingularInstanton MeasureTheory
open SingularInstanton.SobolevData (SquareSpace IsClosure)
open Quaternion (linearIsometryEquivTuple)
open FurtherProofs.InstantonKnot (ImaginaryForm imaginarySymbol readPath readValue)

noncomputable section

namespace FurtherProofs.Orbifold

set_option maxSynthPendingDepth 3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X]
  [BorelSpace X] {T : MetricFrame I X 4}

/-- On smooth forms with compact support over the complement of surface and sheet the operator `D`,
whose values vanish elsewhere, is the operator `L` over the orbifold `X`.  The map `r` to `ℝ × S³`
and the orthonormal frame `R` identify the orbifold with the complement. -/
def IsReadAs (F : QuaternionBundle T) (V : ℝ → Set ℍ[ℝ]) (G R : Gram4) (r : X → ℝ × ℍ[ℝ])
    (D : PairPath → PairPath)
    (L : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume) : Prop :=
  ∀ φ ∈ (cobordismSpaces V G).testSections,
    (∀ t, ∀ x ∉ V t, (D φ t).1 x = 0 ∧ ∀ a, (D φ t).2 a x = 0) ∧
      ∃ K : F.imaginaryForms.jets, ∀ᵐ x ∂T.volume,
        InstantonKnot.toForm (F.imaginaryForms.jetValue K x) = readPath R r φ x ∧
          InstantonKnot.toForm (L K x) = readValue R r (D φ) x

namespace IsCobordism

variable {F : QuaternionBundle T} {V : ℝ → Set ℍ[ℝ]} {G R : Gram4} {A₀ : PairPath}
  {r : X → ℝ × ℍ[ℝ]} {ε : ℝ}
  {A : (cobordismSpaces V G).SquareSpace (formNorm G) ε (Lp (ImaginaryForm 4) 2 T.volume)}
  {A' : (cobordismSpaces V G).SquareSpace (selfDualNorm G) ε (Lp (ImaginaryForm 4) 2 T.volume)}
  {s : ImaginaryForm 4 ≃L[ℝ] ImaginaryForm 4}

/-- The element given by the class of a section. -/
private theorem is_toClass (h : IsCobordism V G A₀ R F r) {N : PairPath → ℝ → ℍ[ℝ] → ℝ}
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : (cobordismSpaces V G).SquareSpace N ε Y} {y : Y} {ψ : PairPath}
    (hψ : ∀ t, ∀ x ∉ V t, (ψ t).1 x = 0 ∧ ∀ a, (ψ t).2 a x = 0)
    (hy : ∀ u ∈ A.space, A.Is u y → ∀ᵐ x ∂T.volume, (r x).2 ∈ V (r x).1 →
      valueAt ψ ((r x).1, linearIsometryEquivTuple (r x).2) =
        valueAt (ofClass u) ((r x).1, linearIsometryEquivTuple (r x).2)) : A.Is (toClass ψ) y := by
  have hu := A.is_symm y
  rw [h.toClass_eq hψ ((A.mem_space_iff.1 hu.mem).1.mono fun p hp => hp.2.2)
    (h.ae_mem.mp (hy _ hu.mem hu))]
  exact hu

/-- The operators over the orbifold are elliptic. -/
private theorem exists_norm_le [T2Space X] {K : ℝ} (hK : F.imaginaryForms.IsCurvatureBound K)
    (B : Lp (ImaginaryForm 4) 2 T.volume →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume) : ∃ C : ℝ, ∀ J,
      ‖J‖ ≤ C * (‖F.imaginaryForms.jetValue J‖ + ‖s.compLpL T.volume 2
        (F.imaginaryForms.diracOperator imaginarySymbol B J)‖) := by
  have h1 := QuaternionBundle.isParallelSymbol_imaginarySymbol.norm_le_diracOperator
    InstantonKnot.isDiracSymbol_imaginarySymbol hK B
  obtain ⟨c, h2⟩ : ∃ c : NNReal, ∀ f, ‖f‖ ≤ c * ‖s.compLpL T.volume 2 f‖ :=
    ⟨_, (s.compLpL T.volume 2).antilipschitz.le_mul_norm (map_zero _)⟩
  have h3 : 0 ≤ 1 + (4 : ℕ) ^ 2 * K + ‖B‖ := by
    have := hK.nonneg
    positivity
  refine ⟨c + (1 + (4 : ℕ) ^ 2 * K + ‖B‖), fun J => (h1 J).trans ?_⟩
  have h4 := h2 (F.imaginaryForms.diracOperator imaginarySymbol B J)
  have h5 := mul_nonneg c.coe_nonneg (norm_nonneg (F.imaginaryForms.jetValue J))
  have h6 := mul_nonneg h3 (norm_nonneg
    (s.compLpL T.volume 2 (F.imaginaryForms.diracOperator imaginarySymbol B J)))
  linarith

/-- The section over the orbifold given by a smooth section with compact support. -/
private theorem is_jetValue (h : IsCobordism V G A₀ R F r)
    (hA : ∀ u ∈ A.space, ∀ y, A.Is u y ↔ ∀ᵐ x ∂T.volume,
      InstantonKnot.toForm (y x) = Real.exp (ε * (r x).1) • readPath R r (ofClass u) x)
    {φ : PairPath} (hφ : φ ∈ (cobordismSpaces V G).testSections)
    {y : Lp (ImaginaryForm 4) 2 T.volume} (hy : ∀ᵐ x ∂T.volume,
      InstantonKnot.toForm (y x) = Real.exp (ε * (r x).1) • readPath R r φ x) :
    A.Is (toClass φ) y := by
  obtain ⟨-, -, -, K, -, hKV, hK⟩ := hφ
  refine h.is_toClass (fun t x hx => hK t x fun h1 => hx (hKV _ h1)) fun w hw hwJ => ?_
  filter_upwards [(hA w hw _).1 hwJ, hy] with x e1 e2 hx
  exact h.valueAt_eq_of_readPath hx
    (smul_right_injective _ (Real.exp_pos (ε * (r x).1)).ne' (e2.symm.trans e1))

/-- Smooth sections with compact support. -/
private theorem exists_test (h : IsCobordism V G A₀ R F r) (hr : T.IsExponent fun x => (r x).1)
    (hA : ∀ u ∈ A.space, ∀ y, A.Is u y ↔ ∀ᵐ x ∂T.volume,
      InstantonKnot.toForm (y x) = Real.exp (ε * (r x).1) • readPath R r (ofClass u) x)
    (hA' : ∀ u ∈ A'.space, ∀ y, A'.Is u y ↔ ∀ᵐ x ∂T.volume, InstantonKnot.toForm (s.symm (y x)) =
      Real.exp (ε * (r x).1) • readValue R r (ofClass u) x)
    {B : Lp (ImaginaryForm 4) 2 T.volume →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume}
    (hB : ∀ {θ : ℝ → ℝ} (hθ : T.IsBoundedCutoff fun x => θ (r x).1) f,
      B (lpSmul (ImaginaryForm 4) hθ f) = lpSmul (ImaginaryForm 4) hθ (B f))
    {D : PairPath → PairPath}
    (hD : IsReadAs F V G R r D (F.imaginaryForms.diracOperator imaginarySymbol B)) {φ : PairPath}
    (hφ : φ ∈ (cobordismSpaces V G).testSections) : ∃ J : F.imaginaryForms.jets,
      A.Is (toClass φ) (F.imaginaryForms.jetValue J) ∧
        A'.Is (toClass (D φ)) (s.compLpL T.volume 2
          (F.imaginaryForms.diracOperator imaginarySymbol B J -
            T.weightTerm imaginarySymbol (hr.const_mul ε) (F.imaginaryForms.jetValue J))) := by
  have : T2Space X := .of_injective_continuous h.injective h.continuous
  obtain ⟨u, hu, hc, e⟩ := h.exists_isSmooth_readPath hφ
  obtain ⟨h0, K, hK⟩ := hD φ hφ
  obtain ⟨K', hK'⟩ := hu.exists_isJet hc
  obtain rfl : K = K' := F.imaginaryForms.injective_jetValue <| Lp.ext <| by
    filter_upwards [hK, hK'.fst_ae_eq] with x e1 e2
    exact InstantonKnot.toForm.injective (e1.1.trans ((e x).symm.trans (congrArg _ e2.symm)))
  obtain ⟨J, hJ, hJ'⟩ := MetricBundle.exists_isJet_exp_smul (γ := imaginarySymbol) hr hB ε hK' hc
  refine ⟨J, h.is_jetValue hA hφ (hJ.fst_ae_eq.mono fun x hx => ?_), h.is_toClass h0 fun w hw hwJ =>
    ?_⟩
  · have e1 : F.imaginaryForms.jetValue J x = Real.exp (ε * (r x).1) • u x := hx
    rw [e1, map_smul, e]
  · filter_upwards [(hA' w hw _).1 hwJ, hJ', hK, s.coeFn_compLpL T.volume 2
      (F.imaginaryForms.diracOperator imaginarySymbol B J -
        T.weightTerm imaginarySymbol (hr.const_mul ε) (F.imaginaryForms.jetValue J))]
      with x e1 e2 e3 e4 hx
    refine h.valueAt_eq_of_readValue hx (smul_right_injective _ (Real.exp_pos (ε * (r x).1)).ne' ?_)
    beta_reduce
    rw [← e1, e4, s.symm_apply_apply, e2, map_smul, e3.2]

/-- Sections with compact support over the complement are dense. -/
private theorem dense_testSections (h : IsCobordism V G A₀ R F r)
    (hr : T.IsExponent fun x => (r x).1)
    (hA : ∀ u ∈ A.space, ∀ y, A.Is u y ↔ ∀ᵐ x ∂T.volume,
      InstantonKnot.toForm (y x) = Real.exp (ε * (r x).1) • readPath R r (ofClass u) x) :
    Dense {J | ∃ φ ∈ (cobordismSpaces V G).testSections,
      A.Is (toClass φ) (F.imaginaryForms.jetValue J)} := by
  have : T2Space X := .of_injective_continuous h.injective h.continuous
  refine (F.imaginaryForms.dense_isJet_of_isCompact h.isThin).mono ?_
  rintro J ⟨u, hJ, hc, hu⟩
  have h1 : IsSmoothFunction I fun x => Real.exp (-ε * (r x).1) :=
    Real.contDiff_exp.comp_contMDiff (hr.const_mul (-ε)).contMDiff
  have h2 : tsupport (fun x => Real.exp (-ε * (r x).1) • u x) ⊆ tsupport u :=
    tsupport_smul_subset_right _ u
  obtain ⟨φ, hφ, e⟩ := h.exists_mem_testSections (hJ.isSmooth.smul h1)
    (IsCompact.of_isClosed_subset hc (isClosed_tsupport _) h2) fun x hx => not_not.1 (hu (h2 hx))
  refine ⟨φ, hφ, h.is_jetValue hA hφ (hJ.fst_ae_eq.mono fun x hx => ?_)⟩
  have e1 : F.imaginaryForms.jetValue J x = u x := hx
  rw [e1, e, map_smul, smul_smul, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_smul]

/-- **Closures of elliptic operators** on smooth sections are operators over the orbifold. -/
theorem isClosure (h : IsCobordism V G A₀ R F r) (hr : T.IsExponent fun x => (r x).1) {K : ℝ}
    (hK : F.imaginaryForms.IsCurvatureBound K)
    (hA : ∀ u ∈ A.space, ∀ y, A.Is u y ↔ ∀ᵐ x ∂T.volume,
      InstantonKnot.toForm (y x) = Real.exp (ε * (r x).1) • readPath R r (ofClass u) x)
    (hA' : ∀ u ∈ A'.space, ∀ y, A'.Is u y ↔ ∀ᵐ x ∂T.volume, InstantonKnot.toForm (s.symm (y x)) =
      Real.exp (ε * (r x).1) • readValue R r (ofClass u) x)
    {B : Lp (ImaginaryForm 4) 2 T.volume →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume}
    (hB : ∀ {θ : ℝ → ℝ} (hθ : T.IsBoundedCutoff fun x => θ (r x).1) f,
      B (lpSmul (ImaginaryForm 4) hθ f) = lpSmul (ImaginaryForm 4) hθ (B f))
    {D : PairPath → PairPath}
    (hD : IsReadAs F V G R r D (F.imaginaryForms.diracOperator imaginarySymbol B)) :
    IsClosure A A' F.imaginaryForms.jetValue D (s.compLpL T.volume 2 ∘L
      (F.imaginaryForms.diracOperator imaginarySymbol B -
        T.weightTerm imaginarySymbol (hr.const_mul ε) ∘L F.imaginaryForms.jetValue)) := by
  have : T2Space X := .of_injective_continuous h.injective h.continuous
  have h1 : F.imaginaryForms.diracOperator imaginarySymbol B -
      T.weightTerm imaginarySymbol (hr.const_mul ε) ∘L F.imaginaryForms.jetValue =
        F.imaginaryForms.diracOperator imaginarySymbol
          (B - T.weightTerm imaginarySymbol (hr.const_mul ε)) := by
    rw [MetricBundle.diracOperator, MetricBundle.diracOperator, ContinuousLinearMap.sub_comp,
      add_sub_assoc]
  exact ⟨F.imaginaryForms.injective_jetValue, h1 ▸ exists_norm_le hK _,
    h.exists_test hr hA hA' hB hD, h.dense_testSections hr hA⟩

end IsCobordism

end FurtherProofs.Orbifold
