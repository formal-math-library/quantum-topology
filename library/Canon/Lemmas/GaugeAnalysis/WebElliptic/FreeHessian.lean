/-
The unperturbed extended Hessian of a connection of a bifold bundle, as an operator on pairs of
forms, and its symbol.
-/
import Canon.Lemmas.GaugeAnalysis.WebElliptic.PairSymbol
import Mathlib.Analysis.Matrix.PosDef
import Canon.Lemmas.GaugeAnalysis.WebElliptic.Covariance
import Canon.Lemmas.GaugeAnalysis.WebElliptic.PairForms

/-!
# The unperturbed extended Hessian

The operator `(γ, b) ↦ (-d_B^* b, *d_B b - d_B γ)` maps pairs of forms to pairs of forms.  On the
product of a pair with a function it differs from the multiple of its value by the symbol applied to
the differential of the function, and this symbol is invertible for a non-zero differential.

## Main definitions

* `GaugeAnalysis.freeHessian`: the operator on pairs of forms.

## Main results

* `GaugeAnalysis.bijective_pairSymbol`: the symbol of a non-zero covector is bijective.
* `GaugeAnalysis.pairValue_freePart_smul_add`: the symbol is that of the operator.
-/

open Filter Set InstantonWeb Matrix
open scoped Manifold ContDiff Topology Matrix

set_option maxSynthPendingDepth 3

noncomputable section

namespace GaugeAnalysis

section Symbol

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (G : Matrix (Fin 3) (Fin 3) ℝ) (ξ : Fin 3 → ℝ)

/-- The square of the symbol on a section component. -/
theorem symbolFst_symbolSnd_zero (a : V) :
    symbolFst G ξ (symbolSnd G ξ a 0) = -(∑ μ, ∑ ν, ξ μ * G⁻¹ μ ν * ξ ν) • a := by
  simp [symbolFst, symbolSnd, smul_smul, Finset.sum_smul]

variable {G ξ} in
/-- The symbol of a non-zero covector is injective. -/
theorem eq_zero_of_symbol (hG : G.PosDef) (hξ : ξ ≠ 0) {a : V} {b : Fin 3 → V}
    (h1 : symbolFst G ξ b = 0) (h2 : ∀ μ, symbolSnd G ξ a b μ = 0) : a = 0 ∧ ∀ ν, b ν = 0 := by
  replace h2 : ∀ μ, (Real.sqrt G.det)⁻¹ •
      (∑ d, G μ d • (ξ (d + 1) • b (d + 2) - ξ (d + 2) • b (d + 1))) = ξ μ • a := fun μ =>
    sub_eq_zero.1 (h2 μ)
  set s := (Real.sqrt G.det)⁻¹
  have hs : s ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 hG.det_pos).ne'
  set η : Fin 3 → ℝ := ξ ᵥ* G⁻¹ with hη
  set q : ℝ := η ⬝ᵥ ξ with hq
  have hq0 : q ≠ 0 := by
    have h := hG.inv.dotProduct_mulVec_pos hξ
    rw [star_trivial, dotProduct_mulVec] at h
    exact h.ne'
  have hηG : η ᵥ* G = ξ := by
    rw [hη, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hG.det_pos.ne'),
      Matrix.vecMul_one]
  have hν : ∑ ν, η ν • b ν = 0 := by
    rw [← h1, symbolFst, Finset.sum_comm]
    simp only [← Finset.sum_smul]
    rfl
  -- contracting the second block with `η` gives `q • γ = 0`
  have hγ : a = 0 := by
    have e : ∑ μ, η μ • (ξ μ • a) = 0 := by
      simp only [← h2, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      have hd : ∀ d, ∑ μ, η μ * (s * G μ d) = s * ξ d := fun d => by
        rw [← hηG, Matrix.vecMul, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun μ _ => by ring
      simp only [← Finset.sum_smul, hd]
      simp only [Fin.sum_univ_three, smul_sub, smul_smul, show (0 : Fin 3) + 1 = 1 from rfl,
        show (0 : Fin 3) + 2 = 2 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
        show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 1 = 0 from rfl,
        show (2 : Fin 3) + 2 = 1 from rfl]
      module
    simp only [smul_smul, ← Finset.sum_smul] at e
    exact (smul_eq_zero.1 e).resolve_left hq0
  have hcross : ∀ d : Fin 3, ξ (d + 1) • b (d + 2) = ξ (d + 2) • b (d + 1) := by
    intro d
    have e : ∀ μ, ∑ k, G μ k • (ξ (k + 1) • b (k + 2) - ξ (k + 2) • b (k + 1)) = 0 := fun μ =>
      (smul_eq_zero.1 ((h2 μ).trans (by simp [hγ]))).resolve_left hs
    have e' : ∑ μ, G⁻¹ d μ • (∑ k, G μ k •
        (ξ (k + 1) • b (k + 2) - ξ (k + 2) • b (k + 1))) = 0 := by simp [e]
    simp only [Finset.smul_sum, smul_smul] at e'
    rw [Finset.sum_comm] at e'
    simp only [← Finset.sum_smul, ← Matrix.mul_apply,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hG.det_pos.ne'), Matrix.one_apply, ite_smul,
      one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at e'
    exact sub_eq_zero.1 e'
  have hsym : ∀ μ ν, ξ μ • b ν = ξ ν • b μ := by
    intro μ ν
    have h0 := hcross 0
    have h1' := hcross 1
    have h2' := hcross 2
    fin_cases μ <;> fin_cases ν <;>
      first | rfl | exact h0 | exact h0.symm | exact h1' | exact h1'.symm | exact h2' | exact h2'.symm
  refine ⟨hγ, fun ν => ?_⟩
  have e : q • b ν = 0 := by
    rw [hq, dotProduct, Finset.sum_smul]
    simp only [mul_smul, fun μ => hsym μ ν]
    simp only [smul_comm (η _) (ξ ν), ← Finset.smul_sum, hν, smul_zero]
  exact (smul_eq_zero.1 e).resolve_left hq0

end Symbol

/-- The first component of the symbol. -/
theorem fst_pairSymbol (G : Matrix (Fin 3) (Fin 3) ℝ) (ξ : Fin 3 → ℝ) (v : PairFibre 3) :
    (pairSymbol G ξ v).1 = ∑ μ, ∑ ν, (ξ μ * G⁻¹ μ ν) • v.2 ν :=
  rfl

/-- The second component of the symbol. -/
theorem snd_pairSymbol (G : Matrix (Fin 3) (Fin 3) ℝ) (ξ : Fin 3 → ℝ) (v : PairFibre 3)
    (μ : Fin 3) : (pairSymbol G ξ v).2 μ = (Real.sqrt G.det)⁻¹ •
      (∑ d, G μ d • (ξ (d + 1) • v.2 (d + 2) - ξ (d + 2) • v.2 (d + 1))) - ξ μ • v.1 :=
  rfl

/-- The symbol of a non-zero covector is bijective. -/
theorem bijective_pairSymbol {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : G.PosDef) {ξ : Fin 3 → ℝ}
    (hξ : ξ ≠ 0) : Function.Bijective (pairSymbol G ξ) := by
  suffices h : Function.Injective (pairSymbol G ξ) from
    ⟨h, LinearMap.surjective_of_injective h⟩
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have h := eq_zero_of_symbol hG hξ (a := v.1) (b := v.2) (congrArg (fun w : PairFibre 3 => w.1) hv)
    fun μ => congrArg (fun w : PairFibre 3 => w.2 μ) hv
  exact PairFibre.ext h.1 h.2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M}
  {A : BifoldAtlas 3 I M S} {P : BifoldBundle A} {B : FrameOneForm A} {g : BifoldMetric A}

section Rules

variable {i : A.Index} {x : Coord 3}

/-- A section that is smooth in a chart is differentiable at its points. -/
theorem differentiableAt_of_isZeroForm {γ : FrameZeroForm A} (hγ : P.IsZeroForm γ)
    (hx : x ∈ A.domain i) : DifferentiableAt ℝ (γ i) x :=
  ((hγ.1 i).contDiffAt ((A.isOpen_domain i).mem_nhds hx)).differentiableAt (by simp)

/-- A 1-form that is smooth in a chart is differentiable at its points. -/
theorem differentiableAt_of_isOneForm {b : FrameOneForm A} (hb : P.IsOneForm b)
    (hx : x ∈ A.domain i) (μ : Fin 3) : DifferentiableAt ℝ (fun y => b i y μ) x :=
  ((hb.1 i μ).contDiffAt ((A.isOpen_domain i).mem_nhds hx)).differentiableAt (by simp)

/-- The covariant derivative of a combination with a variable coefficient. -/
theorem covAt_smul_add {B : Coord 3 → Fin 3 → End3} {μ : Fin 3} {c : Coord 3 → ℝ}
    {f h : Coord 3 → End3} (hc : DifferentiableAt ℝ c x) (hf : DifferentiableAt ℝ f x)
    (hh : DifferentiableAt ℝ h x) :
    covAt B μ (fun y => c y • f y + h y) x =
      c x • covAt B μ f x + pderiv μ c x • f x + covAt B μ h x := by
  have e : pderiv μ (fun y => c y • f y + h y) x =
      pderiv μ (fun y => c y • f y) x + pderiv μ h x := by
    simp only [pderiv]
    rw [fderiv_fun_add (hc.fun_smul hf) hh]
    rfl
  simp only [covAt, e, pderiv_smul hc hf, mul_add, add_mul, mul_smul_end3, smul_mul_end3,
    smul_add, smul_sub_end3]
  abel

/-- The unperturbed Hessian on a combination with a variable coefficient. -/
theorem pairValue_freePart_smul_add {u w z : FramePair A}
    (hu : u ∈ pairForms P) (hw : w ∈ pairForms P) (hx : x ∈ A.domain i) {c : Coord 3 → ℝ}
    (hc : DifferentiableAt ℝ c x)
    (hz1 : ∀ᶠ y in 𝓝 x, z.1 i y = c y • u.1 i y + w.1 i y)
    (hz2 : ∀ᶠ y in 𝓝 x, ∀ μ, z.2 i y μ = c y • u.2 i y μ + w.2 i y μ) :
    pairValue (freePart g B z) i x =
      c x • pairValue (freePart g B u) i x +
        pairSymbol (g.gram i x) (fun μ => pderiv μ c x) (pairValue u i x) +
          pairValue (freePart g B w) i x := by
  have hD : ∀ μ, covDeriv B z.1 i x μ = c x • covDeriv B u.1 i x μ + pderiv μ c x • u.1 i x +
      covDeriv B w.1 i x μ := fun μ => by
    refine Eq.trans ?_ (covAt_smul_add hc (differentiableAt_of_isZeroForm hu.1 hx)
      (differentiableAt_of_isZeroForm hw.1 hx))
    exact covAt_congr hz1
  have hone : ∀ μ ν, covAt (B i) μ (fun y => z.2 i y ν) x =
      c x • covAt (B i) μ (fun y => u.2 i y ν) x + pderiv μ c x • u.2 i x ν +
        covAt (B i) μ (fun y => w.2 i y ν) x := fun μ ν => by
    rw [← covAt_smul_add hc (differentiableAt_of_isOneForm hu.2 hx ν)
      (differentiableAt_of_isOneForm hw.2 hx ν)]
    exact covAt_congr (hz2.mono fun y hy => hy ν)
  have hcurl : ∀ (v : FrameOneForm A) μ ν, covCurl B v i x μ ν =
      covAt (B i) μ (fun y => v i y ν) x - covAt (B i) ν (fun y => v i y μ) x := fun v μ ν => by
    simp only [covCurl, covAt]
    abel
  have hC : ∀ μ ν, covCurl B z.2 i x μ ν = c x • covCurl B u.2 i x μ ν +
      (pderiv μ c x • u.2 i x ν - pderiv ν c x • u.2 i x μ) + covCurl B w.2 i x μ ν := fun μ ν => by
    simp only [hcurl, hone, smul_sub_end3]
    abel
  have hR : ∀ μ, covAt (B i) μ (raised g z.2 i μ) x =
      c x • covAt (B i) μ (raised g u.2 i μ) x + pderiv μ c x • raised g u.2 i μ x +
        covAt (B i) μ (raised g w.2 i μ) x := fun μ => by
    rw [← covAt_smul_add hc
      (((contDiffOn_raised hu.2 i μ).contDiffAt ((A.isOpen_domain i).mem_nhds hx)).differentiableAt
        (by simp))
      (((contDiffOn_raised hw.2 i μ).contDiffAt ((A.isOpen_domain i).mem_nhds hx)).differentiableAt
        (by simp))]
    refine covAt_congr (hz2.mono fun y hy => ?_)
    simp only [raised, hy, smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
    congr 1
    exact Finset.sum_congr rfl fun ν _ => by ring_nf
  have hval : ∀ v : FramePair A, (freePart g B v).1 i x =
      (Real.sqrt (g.gram i x).det)⁻¹ • ∑ μ, covAt (B i) μ (raised g v.2 i μ) x := fun v => by
    simp [freePart, hx, covAdjoint, covAt]
  have hval' : ∀ (v : FramePair A) μ, (freePart g B v).2 i x μ =
      starTwo g (covCurl B v.2) i x μ - covDeriv B v.1 i x μ := fun v μ => by
    simp [freePart, hx]
  refine PairFibre.ext ?_ fun μ => ?_
  · simp only [fst_pairValue, snd_pairValue, hval, hR, fst_pairSymbol, PairFibre.fst_smul,
      PairFibre.fst_add, map_smul, map_sum, map_add, Finset.sum_add_distrib, smul_add, Finset.smul_sum,
      smul_smul, mul_comm (c x), raised]
    congr 2
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
    congr 1
    field_simp [(sqrt_det_pos g hx).ne']
  · simp only [fst_pairValue, snd_pairValue, hval', starTwo, hC, hD, snd_pairSymbol,
      PairFibre.snd_smul, PairFibre.snd_add, map_sub, map_smul, map_sum,
      map_add, Finset.sum_add_distrib, smul_add, smul_sub, Finset.sum_sub_distrib, Finset.smul_sum,
      smul_smul, mul_comm, mul_left_comm]
    abel

end Rules

end GaugeAnalysis

end
