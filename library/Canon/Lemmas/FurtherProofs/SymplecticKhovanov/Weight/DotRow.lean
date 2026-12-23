/-
The resultant of the first row at the dots over the middle of the bigon.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.PoleResidue
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.RowBlowDown
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.TotalDot

/-!
# The dot and the first row

Over the middle of the bigon the dot of the total space says that the first row has a common zero at
a root of the determinant.  So its resultant is zero there.  It is zero on all dots nearby, so its
derivative is zero on the vectors on which the derivative of the condition is.

## Main results

* `SymplecticKhovanov.coeffResultant_eq_zero_of_eval`,
  `SymplecticKhovanov.isClosed_setOf_eval_rowPolynomial`: first rows with a common zero.
* `SymplecticKhovanov.IsFirstRow.mem_fibre_totalDot_iff`: the dots over the middle of the bigon.
* `SymplecticKhovanov.IsFirstRow.derivAt_eq_zero_of_form_totalDot`: the resultant there.
-/

open EmbeddedKahler FloerAnalysis Polynomial FurtherProofs.SeidelSmith SeidelSmith Set
open scoped ContDiff Manifold

noncomputable section

namespace SymplecticKhovanov

variable {m : ℕ}

section Resultant

variable {w v : Fin 2 → Fin (m + 1) → ℂ} {t : ℂ} (h : ∀ b, (rowPolynomial w b).eval t = 0)

include h

/-- The resultant of polynomials with a common zero. -/
theorem coeffResultant_eq_zero_of_eval : coeffResultant w = 0 := by
  obtain ⟨p, q, -, -, hpq⟩ := exists_mul_add_mul_eq_C_resultant (rowPolynomial w 0)
    (rowPolynomial w 1) (natDegree_rowPolynomial_le w 0) (natDegree_rowPolynomial_le w 1)
      (.inl m.succ_ne_zero)
  have h1 := congrArg (eval t) hpq
  rw [eval_add, eval_mul, eval_mul, h, h, zero_mul, zero_mul, add_zero, eval_C] at h1
  exact h1.symm

/-- It does not change as long as the zero is kept. -/
theorem fderiv_coeffResultant_eq_zero (hv : ∀ b, (rowTail b v).eval t = 0) :
    fderiv ℂ coeffResultant w v = 0 := by
  have h1 := (contDiff_coeffResultant.differentiable (by simp) w).lineDeriv_eq_fderiv (v := v)
  rw [← h1, lineDeriv]
  have h2 : (fun s : ℂ => coeffResultant (w + s • v)) = fun _ => 0 := funext fun s =>
    coeffResultant_eq_zero_of_eval (t := t) fun b => by
      rw [rowPolynomial_add_smul, eval_sub, h, eval_mul, hv, mul_zero, sub_zero]
  rw [h2, deriv_const]

end Resultant

/-- A common zero is a closed condition. -/
theorem isClosed_setOf_eval_rowPolynomial (t : ℂ) :
    IsClosed {w : Fin 2 → Fin (m + 1) → ℂ | ∀ b, (rowPolynomial w b).eval t = 0} := by
  have h (b : Fin 2) : (fun w : Fin 2 → Fin (m + 1) → ℂ => (rowPolynomial w b).eval t) = fun w =>
      (Matrix.scalar (Fin 2) (X ^ (m + 1)) 0 b).eval t - (leval t ∘ₗ rowTail b) w :=
    funext fun w => eval_sub _ _ _
  simp only [ofPred_forall]
  exact isClosed_iInter fun b => isClosed_eq (h b ▸ continuous_const.sub
    (LinearMap.toContinuousLinearMap (leval t ∘ₗ rowTail b)).continuous) continuous_const

/-- On a fibre the resultant of the first row does not change as long as its value at a root is
zero. -/
theorem derivAt_coeffResultant_eq_zero {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Fin (2 * (m + 1)) → ℂ) M] {ι : M → Slice (m + 1)}
    (hι : IsKahlerEmbedding (d := 2 * (m + 1)) ι) {μ : Fin (2 * (m + 1)) → ℂ}
    {a : Fin (2 * (m + 1))} {x : M} (hx : rootValue μ (ι x) a 0 = 0) {u : Fin (2 * (m + 1)) → ℂ}
    (hu : ∀ b, derivAt (E := Fin (2 * (m + 1)) → ℂ) (fun x => rootValue μ (ι x) a 0 b) x u = 0) :
    derivAt (E := Fin (2 * (m + 1)) → ℂ) (fun x => coeffResultant (rowCoeff (ι x))) x u = 0 := by
  have h1 := derivAt_comp hι (x := x) ((contDiff_coeffResultant.differentiable (by simp)
    (rowCoeff (ι x))).hasFDerivAt.comp (ι x) (LinearMap.toContinuousLinearMap rowCoeff).hasFDerivAt)
      u
  refine h1.trans (fderiv_coeffResultant_eq_zero (t := centred μ a) (fun b => ?_) fun b => ?_)
  · rw [rowPolynomial_rowCoeff]
    exact congrFun hx b
  · have h2 := derivAt_comp hι (x := x) ((valueEntry (centred μ a) 0 b).hasFDerivAt.const_add
      (rootValue μ 0 a 0 b)) u
    have h3 : (fun x => rootValue μ (ι x) a 0 b) =
        (fun y => rootValue μ 0 a 0 b + valueEntry (centred μ a) 0 b y) ∘ ι :=
      funext fun x => eval_blockPolynomial_centred μ (ι x) a 0 b
    have h4 := hu b
    rw [h3, h2, valueEntry_apply, neg_eq_zero] at h4
    exact (congrArg (eval (centred μ a)) (rowTail_rowCoeff _ b)).trans h4

section Dot

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

variable {d N : ℕ} {M X : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {j : M → X} {v : M → Matrix (Fin 2) (Fin 2) ℂ}
  (hv : ∀ a b, ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ fun x => v x a b)
  (hj : Manifold.IsChartExtension (Fin d → ℂ) j) {c : ℂ}

/-- **At the dots over the middle of the bigon** the first row is zero.  A function of the extension
does not change there along the vectors on which the derivative of the condition is zero if on the
manifold it does not change as long as the first row does not. -/
theorem exists_derivAt_eq_zero_of_form_totalDot (hS : ∀ x, v x ∈ singularMatrices) {E : X → ℂ}
    (hE : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ E) (h : ∀ x (w : Fin d → ℂ), v x 0 = 0 →
      (∀ b, derivAt (E := Fin d → ℂ) (fun x => v x 0 b) x w = 0) →
        derivAt (E := Fin d → ℂ) (E ∘ j) x w = 0)
    {p : (X × (Fin N → ℂ)) × PlanePair} (hp : p ∈ (totalDot hv hj N c).fibre 0) {q : ℝ × ℝ}
    (hq : q ∈ HeegaardFloer.strip) (hq' : |q.2| ≤ 1 / 8)
    (hpq : p.2 = (rightCorner, stripForm planeBigon q)) : (∃ x, j x = p.1.1 ∧ v x 0 = 0) ∧
      ∀ u : Fin (d + N + (1 + 1)) → ℂ, (totalDot hv hj N c).form p u = 0 →
        derivAt (E := Fin (d + N + (1 + 1)) → ℂ)
          (fun p : (X × (Fin N → ℂ)) × PlanePair => E p.1.1) p u = 0 := by
  rw [totalDot, PointCondition.fibre_extend] at hp
  obtain ⟨⟨⟨x, z⟩, ζ⟩, hp, rfl⟩ := hp
  have hζ := eventually_dotAngle_eq hq hq'
  rw [← hpq] at hζ
  have h0 : v x 0 = 0 := (mem_fibre_turningLine_iff_of_eq (v := fun p : M × (Fin N → ℂ) => v p.1) _
    (hS x) hζ.self_of_nhds).1 hp
  refine ⟨⟨x, rfl, h0⟩, fun u hu => ?_⟩
  rw [totalDot, PointCondition.form_extend _ _ hp.1] at hu
  obtain ⟨⟨w, u'⟩, rfl⟩ := (joinEquiv (d + N) (1 + 1)).surjective u
  obtain ⟨⟨w, w'⟩, rfl⟩ := (joinEquiv d N).surjective w
  have h1 := h x w h0 fun b => ((derivAt_comp_fst (f := fun x => v x 0 b) (p := (x, z)) w w'
    ((hv 0 b x).mdifferentiableAt (by simp))).symm.trans (derivAt_comp_fst
      (f := fun p : M × (Fin N → ℂ) => v p.1 0 b) (p := ((x, z), ζ)) _ u'
        ((contMDiff_comp_fst hv 0 b _).mdifferentiableAt (by simp))).symm).trans
          (derivAt_eq_zero_of_form_turningLine (v := fun p : M × (Fin N → ℂ) => v p.1) _
            (fun p => hS p.1) hp hζ hu b)
  have h2 := hj.mfderiv_comp (hE.mdifferentiableAt (x := j x) (by simp))
  refine (derivAt_comp_fst (f := fun p : X × (Fin N → ℂ) => E p.1) _ u' ?_).trans
    ((derivAt_comp_fst (f := E) w w' (hE.mdifferentiableAt (by simp))).trans
      ((congrArg (fun L => L w) h2).symm.trans h1))
  exact ((hE.comp (contMDiff_fst.comp contMDiff_ofJoined)).mdifferentiableAt (by simp))

end Dot

section Row

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

variable {N : ℕ} {M P X : Type*} [TopologicalSpace M] [ChartedSpace (Fin (2 * (m + 1)) → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin (2 * (m + 1)) → ℂ) ∞ M] [TopologicalSpace X]
  [ChartedSpace (Fin (2 * (m + 1)) → ℂ) X] [IsManifold 𝓘(ℝ, Fin (2 * (m + 1)) → ℂ) ∞ X]
  {ι : M → Slice (m + 1)} {κ : P → Slice (m + 1)} {j : M → X} {i : P → X}
  {r : X → Fin 2 → Fin (m + 1) → ℂ} {μ : Fin (2 * (m + 1)) → ℂ} {a : Fin (2 * (m + 1))}
  (hv : ∀ b b', ContMDiff 𝓘(ℝ, Fin (2 * (m + 1)) → ℂ) 𝓘(ℝ, ℂ) ∞ fun x => rootValue μ (ι x) a b b')
  (hj : Manifold.IsChartExtension (Fin (2 * (m + 1)) → ℂ) j) {c : ℂ}

/-- So the resultant of the first row is zero there, and it does not change along these vectors. -/
theorem IsFirstRow.derivAt_eq_zero_of_form_totalDot (hr : IsFirstRow ι κ j i r)
    (hι : IsKahlerEmbedding (d := 2 * (m + 1)) ι) (hS : ∀ x, rootValue μ (ι x) a ∈ singularMatrices)
    {p : (X × (Fin N → ℂ)) × PlanePair} (hp : p ∈ (totalDot hv hj N c).fibre 0) {q : ℝ × ℝ}
    (hq : q ∈ HeegaardFloer.strip) (hq' : |q.2| ≤ 1 / 8)
    (hpq : p.2 = (rightCorner, stripForm planeBigon q)) :
    coeffResultant (r p.1.1) = 0 ∧ ∀ u : Fin (2 * (m + 1) + N + (1 + 1)) → ℂ,
      (totalDot hv hj N c).form p u = 0 →
        derivAt (E := Fin (2 * (m + 1) + N + (1 + 1)) → ℂ)
          (fun p : (X × (Fin N → ℂ)) × PlanePair => coeffResultant (r p.1.1)) p u = 0 := by
  have hr' : (fun x => coeffResultant (r x)) ∘ j = fun x => coeffResultant (rowCoeff (ι x)) :=
    funext fun x => congrArg coeffResultant (hr.apply_left x)
  obtain ⟨⟨x, hx, h0⟩, h1⟩ := exists_derivAt_eq_zero_of_form_totalDot hv hj hS
    (E := fun x => coeffResultant (r x)) (((contDiff_coeffResultant.restrict_scalars ℝ).of_le
      (by exact_mod_cast le_top)).contMDiff.comp hr.contMDiff) (fun x w h2 h3 => by
        rw [hr']
        exact derivAt_coeffResultant_eq_zero hι h2 h3) hp hq hq' hpq
  refine ⟨hx ▸ (congrFun hr' x).trans (coeffResultant_eq_zero_of_eval (t := centred μ a)
    fun b => ?_), h1⟩
  rw [rowPolynomial_rowCoeff]
  exact congrFun h0 b

/-- Over the middle of the bigon the dots are the common zeros of the first row at the root. -/
theorem IsFirstRow.mem_fibre_totalDot_iff (hr : IsFirstRow ι κ j i r)
    (hS : ∀ x, rootValue μ (ι x) a ∈ singularMatrices) {q : ℝ × ℝ} (hq : q ∈ HeegaardFloer.strip)
    (hq' : |q.2| ≤ 1 / 8) {p : X × (Fin N → ℂ)} (hp : p.1 ∈ range j) :
    (p, rightCorner, stripForm planeBigon q) ∈ (totalDot hv hj N c).fibre 0 ↔
      ∀ b, (rowPolynomial (r p.1) b).eval (centred μ a) = 0 := by
  obtain ⟨x, hx⟩ := hp
  have h1 := (eventually_mem_fibre_totalDot_iff hv hj (c := c) hS hq hq').self_of_nhds x p.2
  rw [show ((j x, p.2), rightCorner, stripForm planeBigon q) =
    (p, rightCorner, stripForm planeBigon q) from Prod.ext (Prod.ext hx rfl) rfl] at h1
  simp only [h1, ← hx, hr.apply_left, rowPolynomial_rowCoeff, funext_iff]
  rfl

end Row

end SymplecticKhovanov
