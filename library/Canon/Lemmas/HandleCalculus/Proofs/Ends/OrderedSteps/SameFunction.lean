/-
Ordered functions with a common standard pseudo-gradient.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Ends.GenericPath
import Canon.Lemmas.HandleCalculus.Proofs.Ends.Interior
import Canon.Lemmas.HandleCalculus.Proofs.Ends.OrderedSteps.Levels
import Canon.Lemmas.HandleCalculus.Proofs.Ends.Stability
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Rechart.LinearIndex
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Rechart.Ordered

/-!
# Ordered functions with a common pseudo-gradient

The values of an ordered function at the linear zeros of a pseudo-gradient are ordered by the
index, and conversely.  Two tame Morse functions with a common standard pseudo-gradient with
linear zeros are joined by a tame path of Morse functions through one for which the linear charts
are strict, whose values are as near as wanted to those of the first; so two ordered functions are
joined by a path of ordered ones.  A node of a function gives its field an ordered function.

## Main results

* `HandleCalculus.Ends.IsOrdered.values`, `isOrdered_of_values`: ordered values at linear zeros;
* `HandleCalculus.Ends.IsMorse.exists_normalised`: ordered values made those of an ordered
  function;
* `HandleCalculus.Ends.IsGradient.eqvGen_isOrderedStep`: two ordered functions with one field;
* `HandleCalculus.Ends.IsGradient.exists_isOrdered`: a node gives an ordered function.
-/

noncomputable section

open Set Filter Function Canon Canon.FlowHandle
open scoped Manifold ContDiff Topology

namespace HandleCalculus

section Local

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {f g : M → ℝ} {X : M → EuclideanSpace ℝ (Fin n)} {p : M} {i j : ℕ}
  {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}

/-- A linear zero of a pseudo-gradient and an adapted chart of the function have one index. -/
theorem index_eq_of_isAdaptedChart (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (hX : IsPseudoGradient f X)
    (hp : IsLinearZero X p i) (he : IsAdaptedChart f p j e) : i = j := by
  obtain ⟨S, hS⟩ := exists_chartHessian_eq_of_mem_maximalAtlas he.mem_atlas he.mem_source
    (hf.contMDiffAt.of_le (WithTop.coe_le_coe.2 le_top))
    (isCriticalPoint_of_field_eq_zero hX hp.field_eq_zero)
  exact index_eq_of_chartHessian hf hX hp he.le (A := S) fun v => by
    rw [hS, he.map_center, he.hessian]

omit [IsManifold (𝓡 n) ∞ M] in
/-- The differential of a convex combination is that combination of the differentials. -/
theorem differential_convexComb_apply (hf : MDifferentiable (𝓡 n) 𝓘(ℝ, ℝ) f)
    (hg : MDifferentiable (𝓡 n) 𝓘(ℝ, ℝ) g) (s : ℝ) (x : M) (v : EuclideanSpace ℝ (Fin n)) :
    differential (𝓡 n) 𝓘(ℝ, ℝ) (fun y => (1 - s) * f y + s * g y) x v =
      (1 - s) * differential (𝓡 n) 𝓘(ℝ, ℝ) f x v + s * differential (𝓡 n) 𝓘(ℝ, ℝ) g x v := by
  rw [Ends.differential_combination (hf x) (hg x), add_apply, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul]

/-- A convex combination of two functions with one pseudo-gradient has it, and the same critical
points. -/
theorem isPseudoGradient_convexComb (hX : IsPseudoGradient f X) (hX' : IsPseudoGradient g X)
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (hg : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ g) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : IsPseudoGradient (fun y => (1 - s) * f y + s * g y) X ∧
      ∀ x, IsCriticalPoint (𝓡 n) (fun y => (1 - s) * f y + s * g y) x ↔
        IsCriticalPoint (𝓡 n) f x := by
  have hfd := hf.mdifferentiable (by simp)
  have hgd := hg.mdifferentiable (by simp)
  have hiff : ∀ x, IsCriticalPoint (𝓡 n) g x ↔ IsCriticalPoint (𝓡 n) f x := fun x => by
    rw [← hX.eq_zero_iff, ← hX'.eq_zero_iff]
  have hpos : ∀ x, ¬IsCriticalPoint (𝓡 n) f x →
      0 < differential (𝓡 n) 𝓘(ℝ, ℝ) (fun y => (1 - s) * f y + s * g y) x (X x) := fun x hx => by
    rw [differential_convexComb_apply hfd hgd]
    exact convex_Ioi (0 : ℝ) (hX.pos x hx) (hX'.pos x fun h => hx ((hiff x).1 h))
      (sub_nonneg.2 hs.2) hs.1 (sub_add_cancel 1 s)
  have hiff' : ∀ x, IsCriticalPoint (𝓡 n) (fun y => (1 - s) * f y + s * g y) x ↔
      IsCriticalPoint (𝓡 n) f x := fun x => by
    constructor
    · intro hc
      by_contra hx
      have := hpos x hx
      simp only [differential, hc.2] at this
      exact lt_irrefl (0 : ℝ) this
    · intro hx
      refine ⟨((contMDiff_const.mul hf).add (contMDiff_const.mul hg)).mdifferentiable (by simp) x,
        ContinuousLinearMap.ext fun v => ?_⟩
      have := differential_convexComb_apply hfd hgd s x v
      simp only [differential, hx.2, ((hiff x).2 hx).2] at this
      refine this.trans ?_
      show (1 - s) * (0 : ℝ) + s * 0 = 0
      ring
  exact ⟨⟨hX.contMDiff_field, fun p hp => hX.eq_zero p ((hiff' p).1 hp),
    fun x hx => hpos x fun h => hx ((hiff' x).2 h)⟩, hiff'⟩

/-- A strict chart stays strict for a convex combination with a function which has the same
pseudo-gradient, if the strict one enters it. -/
theorem isStrictChart_convexComb (hX : IsPseudoGradient f X) (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (hg : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ g) (hp : IsCriticalPoint (𝓡 n) f p)
    (he : Rechart.IsStrictChart g X p i e) {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 1) :
    Rechart.IsStrictChart (fun y => (1 - s) * f y + s * g y) X p i e := by
  refine ⟨he.toIsLinearChart, he.le, fun v hv => ?_⟩
  have h0t : (0 : EuclideanSpace ℝ (Fin n)) ∈ e.target :=
    he.map_center ▸ e.map_source he.mem_source
  have hF := contDiffAt_comp_symm hf he.mem_atlas h0t
  have hG := contDiffAt_comp_symm hg he.mem_atlas h0t
  have hd1 : fderiv ℝ ((fun y => (1 - s) * f y + s * g y) ∘ e.symm) =ᶠ[𝓝 0]
      fun z => (1 - s) • fderiv ℝ (f ∘ e.symm) z + s • fderiv ℝ (g ∘ e.symm) z := by
    filter_upwards [hF.eventually (by simp), hG.eventually (by simp)] with z hz hz'
    exact (((hz.differentiableAt (by simp)).hasFDerivAt.const_mul (1 - s)).add
      ((hz'.differentiableAt (by simp)).hasFDerivAt.const_mul s)).fderiv
  have hd2 : HasFDerivAt (fun z => (1 - s) • fderiv ℝ (f ∘ e.symm) z + s • fderiv ℝ (g ∘ e.symm) z)
      ((1 - s) • fderiv ℝ (fderiv ℝ (f ∘ e.symm)) 0 + s • fderiv ℝ (fderiv ℝ (g ∘ e.symm)) 0)
      0 :=
    (((hF.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)).hasFDerivAt.const_smul
      (1 - s)).add (((hG.fderiv_right (m := 1) le_rfl).differentiableAt
        (by simp)).hasFDerivAt.const_smul s)
  have hnn : 0 ≤ fderiv ℝ (fderiv ℝ (f ∘ e.symm)) 0 v (linField i v) := by
    have h' : fderiv ℝ (f ∘ e.symm) 0 = 0 := by
      rw [← he.map_center]
      exact (fderiv_comp_symm_eq_zero_iff he.mem_atlas hf he.mem_source).1 hp
    have := Rechart.le_apply_linField hF h' (i := i) (c := 0) ?_ v
    · simpa using this
    filter_upwards [e.open_target.eventually_mem h0t] with y hy
    have hd := Rechart.differential_apply_eq_fderiv he.toIsLinearChart hf (e.map_target hy)
    rw [e.right_inv hy] at hd
    rw [zero_mul, ← hd]
    by_cases hcy : IsCriticalPoint (𝓡 n) f (e.symm y)
    · rw [hX.eq_zero _ hcy, map_zero]
    · exact (hX.pos _ hcy).le
  rw [hd1.fderiv_eq, hd2.fderiv, add_apply, smul_apply, smul_apply, add_apply, smul_apply,
    smul_apply, smul_eq_mul, smul_eq_mul]
  nlinarith [mul_pos h0 (he.pos v hv), mul_nonneg (sub_nonneg.2 h1) hnn]

/-- The centre of a strict chart is non-degenerate, if it is critical. -/
theorem isNondegenerateCriticalPoint_of_isStrictChart (hg : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ g)
    (hp : IsCriticalPoint (𝓡 n) g p) (he : Rechart.IsStrictChart g X p i e) :
    IsNondegenerateCriticalPoint (𝓡 n) g p := by
  refine (isNondegenerateCriticalPoint_iff_of_mem_maximalAtlas he.mem_atlas he.mem_source
    BoundarylessManifold.isInteriorPoint
    (hg.contMDiffAt.of_le (WithTop.coe_le_coe.2 le_top))).2 ⟨?_, fun u hu => ?_⟩
  · have := (fderiv_comp_symm_eq_zero_iff he.mem_atlas hg he.mem_source).1 hp
    simpa [comp_def] using this
  · by_contra hne
    have h1 := hu (linField i u)
    have h2 := he.pos u hne
    simp [comp_def, he.map_center] at h1
    rw [show (fun y => g (e.symm y)) = g ∘ e.symm from rfl] at h1
    exact h2.ne' h1

/-- A convex combination of a function with a pseudo-gradient and one for which linear charts of
that field are strict is a Morse function, if the second enters it. -/
theorem isMorseFunction_convexComb (hX : IsPseudoGradient f X) (hX' : IsPseudoGradient g X)
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (hg : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ g)
    (hs : ∀ p, IsCriticalPoint (𝓡 n) g p → ∃ i e, Rechart.IsStrictChart g X p i e) {s : ℝ}
    (h0 : 0 < s) (h1 : s ≤ 1) :
    IsMorseFunction (𝓡 n) fun y => (1 - s) * f y + s * g y := by
  have hiff := (isPseudoGradient_convexComb hX hX' hf hg ⟨h0.le, h1⟩).2
  have hc : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun y => (1 - s) * f y + s * g y :=
    (contMDiff_const.mul hf).add (contMDiff_const.mul hg)
  refine ⟨hc, fun p hp => ?_⟩
  have hpf := (hiff p).1 hp
  obtain ⟨i, e, he⟩ := hs p (by rwa [← hX'.eq_zero_iff, hX.eq_zero_iff])
  exact isNondegenerateCriticalPoint_of_isStrictChart hc hp
    (isStrictChart_convexComb hX hf hg hpf he h0 h1)

end Local

namespace Ends

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {E : Ends 4 M} {f g : M → ℝ} {X : M → EuclideanSpace ℝ (Fin 4)}

/-- The values of an ordered function at the linear zeros of a pseudo-gradient. -/
theorem IsOrdered.values (hf : E.IsOrdered f) (hX : IsPseudoGradient f X) {p : M} {i : ℕ}
    (hp : IsLinearZero X p i) :
    (i ≤ 1 → f p < 0) ∧ (i = 2 → 0 < f p ∧ f p < 1) ∧ (3 ≤ i → 1 < f p) := by
  obtain ⟨j, e, he⟩ := exists_isAdaptedChart hf.isMorse.isMorse
    (isCriticalPoint_of_field_eq_zero hX hp.field_eq_zero)
  obtain rfl := index_eq_of_isAdaptedChart hf.isMorse.isMorse.1 hX hp he
  exact ⟨hf.low p i e he, fun h => hf.middle p e (h ▸ he), hf.high p i e he⟩

/-- A tame Morse function with ordered values at the linear zeros of a pseudo-gradient is
ordered. -/
theorem isOrdered_of_values (hf : E.IsMorse f) (hX : IsPseudoGradient f X)
    (hlin : ∀ p, X p = 0 → ∃ i, IsLinearZero X p i)
    (hv : ∀ p i, IsLinearZero X p i →
      (i ≤ 1 → f p < 0) ∧ (i = 2 → 0 < f p ∧ f p < 1) ∧ (3 ≤ i → 1 < f p)) :
    E.IsOrdered f := by
  have key : ∀ p i e, IsAdaptedChart f p i e →
      (i ≤ 1 → f p < 0) ∧ (i = 2 → 0 < f p ∧ f p < 1) ∧ (3 ≤ i → 1 < f p) := fun p i e he => by
    obtain ⟨k, hk⟩ := hlin p (hX.eq_zero p (he.isCriticalPoint hf.isMorse.1))
    obtain rfl := index_eq_of_isAdaptedChart hf.isMorse.1 hX hk he
    exact hv p k hk
  exact ⟨hf, fun p i e he => (key p i e he).1, fun p e he => (key p 2 e he).2.1 rfl,
    fun p i e he => (key p i e he).2.2⟩

/-- An increasing affine change of a tame Morse function keeps its standard pseudo-gradients and
takes values ordered between `a` and `b` to ordered ones. -/
theorem IsMorse.exists_normalised (hh : E.IsMorse f) {a b : ℝ} (hl : a < b) :
    ∃ h : M → ℝ, (∀ X, E.IsGradient f X → E.IsGradient h X) ∧
      ∀ X, E.IsGradient f X → (∀ p, X p = 0 → ∃ i, IsLinearZero X p i) →
        (∀ p i, IsLinearZero X p i →
          (i ≤ 1 → f p < a) ∧ (i = 2 → a < f p ∧ f p < b) ∧ (3 ≤ i → b < f p)) →
        E.IsOrdered h := by
  have hc : 0 < (b - a)⁻¹ := inv_pos.2 (sub_pos.2 hl)
  set L : ℝ → ℝ := fun y => (b - a)⁻¹ * (y - a) with hL
  have hLd : ∀ y, HasDerivAt L (b - a)⁻¹ y := fun y => by
    simpa [hL] using ((hasDerivAt_id y).sub_const a).const_mul (b - a)⁻¹
  have hLs : ContDiff ℝ ∞ L := contDiff_const.mul (contDiff_id.sub contDiff_const)
  have hne : ∀ y, deriv L y ≠ 0 := fun y => by rw [(hLd y).deriv]; exact hc.ne'
  have hd : ∀ x v, differential (𝓡 4) 𝓘(ℝ, ℝ) (L ∘ f) x v =
      (b - a)⁻¹ * differential (𝓡 4) 𝓘(ℝ, ℝ) f x v := fun x v => by
    rw [differential, mfderiv_comp x (hLs.differentiable (by simp) _).mdifferentiableAt
      (hh.isMorse.1.mdifferentiableAt (by simp)), mfderiv_eq_fderiv, (hLd _).hasFDerivAt.fderiv]
    exact mul_comm _ _
  have hciff : ∀ x, IsCriticalPoint (𝓡 4) (L ∘ f) x ↔ IsCriticalPoint (𝓡 4) f x := fun x =>
    isCriticalPoint_comp_of_deriv_ne_zero (hh.isMorse.1.mdifferentiableAt (by simp))
      (hLs.differentiable (by simp) _) (hne _)
  have hm : E.IsMorse (L ∘ f) := by
    refine ⟨⟨hLs.contMDiff.comp hh.isMorse.1, fun x hx =>
      isNondegenerateCriticalPoint_comp_of_deriv_ne_zero
        (hLs.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)) (hne _)
        (hh.isMorse.2 x ((hciff x).1 hx))⟩, ⟨?_, ?_, ?_⟩⟩
    · exact Tendsto.const_mul_atTop hc (tendsto_atTop_add_const_right _ (-a) hh.isTame.tendsto_top)
    · exact Tendsto.const_mul_atBot hc (tendsto_atBot_add_const_right _ (-a) hh.isTame.tendsto_bot)
    · filter_upwards [hh.isTame.pos] with x hx
      rw [hd]
      positivity
  have hgrad : ∀ X, E.IsGradient f X → E.IsGradient (L ∘ f) X := fun X hX =>
    ⟨⟨hX.pseudo.contMDiff_field, fun p hp => hX.pseudo.eq_zero p ((hciff p).1 hp), fun x hx => by
      rw [hd]
      exact mul_pos hc (hX.pseudo.pos x fun h' => hx ((hciff x).2 h'))⟩, hX.std⟩
  refine ⟨L ∘ f, hgrad, fun X hX hlin hv => isOrdered_of_values hm (hgrad X hX).pseudo hlin
    fun p k hk => ⟨fun h1 => ?_, fun h2 => ?_, fun h3 => ?_⟩⟩
  · exact mul_neg_of_pos_of_neg hc (sub_neg.2 ((hv p k hk).1 h1))
  · refine ⟨mul_pos hc (sub_pos.2 ((hv p k hk).2.1 h2).1), ?_⟩
    show (b - a)⁻¹ * (f p - a) < 1
    rw [inv_mul_lt_iff₀ (sub_pos.2 hl), mul_one]
    exact sub_lt_sub_right ((hv p k hk).2.1 h2).2 a
  · show 1 < (b - a)⁻¹ * (f p - a)
    rw [lt_inv_mul_iff₀ (sub_pos.2 hl), mul_one]
    exact sub_lt_sub_right ((hv p k hk).2.2 h3) a

/-- The smooth transition from one tame function to another is a tame family. -/
theorem IsTameFamily.segment (hf : E.IsTame f) (hg : E.IsTame g)
    (hfs : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f) (hgs : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ g) :
    E.IsTameFamily fun t x =>
      (1 - Real.smoothTransition t) * f x + Real.smoothTransition t * g x where
  contMDiff := by
    have hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞
        fun q : ℝ × M => Real.smoothTransition q.1 :=
      Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst
    exact ((contMDiff_const.sub hσ).mul (hfs.comp contMDiff_snd)).add
      (hσ.mul (hgs.comp contMDiff_snd))
  isTame t := hf.convexComb hg (hfs.mdifferentiable (by simp)) (hgs.mdifferentiable (by simp))
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  eventually_pos t := by
    filter_upwards [tendsto_snd.eventually (hf.pos.and hg.pos)] with q hq
    rw [differential_convexComb_apply (hfs.mdifferentiable (by simp))
      (hgs.mdifferentiable (by simp))]
    exact convex_Ioi (0 : ℝ) hq.1 hq.2 (sub_nonneg.2 (Real.smoothTransition.le_one _))
      (Real.smoothTransition.nonneg _) (sub_add_cancel 1 _)

namespace IsGradient

/-- Two tame Morse functions with one standard pseudo-gradient, for the second of which linear
charts of it are strict, are joined by a tame path of Morse functions with the convex values. -/
theorem exists_segment (hX : E.IsGradient f X) (hX' : E.IsGradient g X) (hf : E.IsMorse f)
    (hg : E.IsMorse g)
    (hs : ∀ p, IsCriticalPoint (𝓡 4) g p → ∃ i e, Rechart.IsStrictChart g X p i e) :
    ∃ H : ℝ → M → ℝ, E.IsTameFamily H ∧ H 0 = f ∧ H 1 = g ∧ ∀ t,
      IsMorseFunction (𝓡 4) (H t) ∧ IsPseudoGradient (H t) X ∧
        ∀ x, ∃ s ∈ Icc (0 : ℝ) 1, H t x = (1 - s) * f x + s * g x := by
  refine ⟨_, IsTameFamily.segment hf.isTame hg.isTame hf.isMorse.1 hg.isMorse.1,
    funext fun x => ?_, funext fun x => ?_, fun t => ?_⟩
  · simp [Real.smoothTransition.zero_of_nonpos]
  · simp [Real.smoothTransition.one_of_one_le]
  have hσ : Real.smoothTransition t ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  refine ⟨?_, (isPseudoGradient_convexComb hX.pseudo hX'.pseudo hf.isMorse.1 hg.isMorse.1 hσ).1,
    fun x => ⟨_, hσ, rfl⟩⟩
  rcases hσ.1.eq_or_lt with h | h
  · simpa [← h] using hf.isMorse
  · exact isMorseFunction_convexComb hX.pseudo hX'.pseudo hf.isMorse.1 hg.isMorse.1 hs h hσ.2

variable [T2Space M] [SigmaCompactSpace M]

/-- Near each function with a standard pseudo-gradient there is one for which linear charts of
that field are strict. -/
theorem exists_strict_near (hX : E.IsGradient f X) (hf : E.IsMorse f)
    (hlin : ∀ p, X p = 0 → ∃ i, IsLinearZero X p i) {η : ℝ} (hη : 0 < η) :
    ∃ g : M → ℝ, E.IsMorse g ∧ E.IsGradient g X ∧
      (∀ p, IsCriticalPoint (𝓡 4) g p → ∃ i e, Rechart.IsStrictChart g X p i e) ∧
      ∀ p, X p = 0 → |g p - f p| < η := by
  obtain ⟨Y, hY, -, hYad, -⟩ := hX.exists_generic_adapted hf isClosed_empty fun _ _ h => h
  choose k hk using fun q : {p // IsCriticalPoint (𝓡 4) f p} =>
    hlin q.1 (hX.pseudo.eq_zero q.1 q.2)
  choose χ hχ using fun q => (hk q).exists_chart
  obtain ⟨K, hK, hKc⟩ := hf.exists_compact_mem_interior
  obtain ⟨g, hgm, hcg, hXg, -, hgf, hs⟩ := Rechart.exists_strict_perturbation hf.isMorse
    hf.finite_setOf_isCriticalPoint hK hKc hX.pseudo (fun q => (hk q).1) hχ hY.pseudo hYad
  have hg : E.IsMorse g :=
    ⟨hgm, hf.isTame.congr (mem_of_superset hK.compl_mem_cocompact hgf)⟩
  have hfin := hX.finite_setOf_eq_zero hf
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ p ∈ {p | X p = 0},
      |(1 - s) * f p + s * g p - f p| < η := hfin.eventually_all.2 fun p _ => by
    have hc : Continuous fun s : ℝ => |(1 - s) * f p + s * g p - f p| := by fun_prop
    exact (hc.tendsto' 0 0 (by simp)).eventually (eventually_lt_nhds hη)
  obtain ⟨s, ⟨hs₁, hs1⟩, hs0⟩ := (((hev.and (eventually_le_nhds one_pos)).filter_mono
    nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  replace hs0 : 0 < s := hs0
  have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs0.le, hs1⟩
  have hsg : ∀ p, IsCriticalPoint (𝓡 4) g p → ∃ i e, Rechart.IsStrictChart g X p i e :=
    fun p hp => ⟨_, _, (hs ⟨p, (hcg p).1 hp⟩).1⟩
  have hc := isMorseFunction_convexComb hX.pseudo hXg hf.isMorse.1 hgm.1 hsg hs0 hs1
  have hc' := isPseudoGradient_convexComb hX.pseudo hXg hf.isMorse.1 hgm.1 hsI
  refine ⟨_, ⟨hc, hf.isTame.convexComb hg.isTame (hf.isMorse.1.mdifferentiable (by simp))
    (hgm.1.mdifferentiable (by simp)) hsI⟩, ⟨hc'.1, hX.std⟩, fun p hp => ?_, fun p hp => hs₁ p hp⟩
  have hpf := (hc'.2 p).1 hp
  exact ⟨_, _, isStrictChart_convexComb hX.pseudo hf.isMorse.1 hgm.1 hpf
    (hs ⟨p, hpf⟩).1 hs0 hs1⟩

/-- **One field.**  Two ordered functions with one standard pseudo-gradient with linear zeros are
joined by two tame paths of ordered functions. -/
theorem eqvGen_isOrderedStep (hX : E.IsGradient f X) (hX' : E.IsGradient g X)
    (hf : E.IsOrdered f) (hg : E.IsOrdered g) (hlin : ∀ p, X p = 0 → ∃ i, IsLinearZero X p i) :
    Relation.EqvGen E.IsOrderedStep f g := by
  have hfin := hX.finite_setOf_eq_zero hf.isMorse
  obtain ⟨η, hη, hηv⟩ : ∃ η > 0, ∀ p ∈ {p | X p = 0}, ∀ y : ℝ, |y - f p| < η →
      ∀ i, IsLinearZero X p i → (i ≤ 1 → y < 0) ∧ (i = 2 → 0 < y ∧ y < 1) ∧ (3 ≤ i → 1 < y) := by
    have : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ p ∈ {p | X p = 0}, ∀ y : ℝ, |y - f p| < η →
        ∀ i, IsLinearZero X p i →
          (i ≤ 1 → y < 0) ∧ (i = 2 → 0 < y ∧ y < 1) ∧ (3 ≤ i → 1 < y) :=
      hfin.eventually_all.2 fun p hp => by
        obtain ⟨k, hk⟩ := hlin p hp
        have h := hf.values hX.pseudo hk
        have hev : ∀ᶠ y in 𝓝 (f p),
            (k ≤ 1 → y < 0) ∧ (k = 2 → 0 < y ∧ y < 1) ∧ (3 ≤ k → 1 < y) :=
          (eventually_imp_distrib_left.2 fun hk' => eventually_lt_nhds (h.1 hk')).and
            ((eventually_imp_distrib_left.2 fun hk' => (eventually_gt_nhds (h.2.1 hk').1).and
              (eventually_lt_nhds (h.2.1 hk').2)).and
              (eventually_imp_distrib_left.2 fun hk' => eventually_gt_nhds (h.2.2 hk')))
        obtain ⟨r, hr, hrv⟩ := Metric.eventually_nhds_iff.1 hev
        filter_upwards [Ioo_mem_nhdsGT hr] with η hη y hy i hi
        rw [hi.unique hk]
        exact hrv ((Real.dist_eq y (f p)).trans_lt (hy.trans hη.2))
    obtain ⟨η, hη, hη0⟩ := (this.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    exact ⟨η, hη0, hη⟩
  obtain ⟨k, hk, hXk, hs, hkv⟩ := hX.exists_strict_near hf.isMorse hlin hη
  have hko : E.IsOrdered k := isOrdered_of_values hk hXk.pseudo hlin fun p i hp =>
    hηv p hp.field_eq_zero _ (hkv p hp.field_eq_zero) i hp
  have leg : ∀ h : M → ℝ, E.IsOrdered h → E.IsGradient h X → E.IsOrderedStep h k := by
    intro h hh hXh
    obtain ⟨H, hH, h0, h1, hm⟩ := hXh.exists_segment hXk hh.isMorse hk hs
    refine .inl ⟨H, hH, fun t _ => isOrdered_of_values (hH.isMorse (hm t).1) (hm t).2.1 hlin
      fun p i hp => ?_, h0, h1⟩
    obtain ⟨s, hs', hv⟩ := (hm t).2.2 p
    obtain ⟨a₁, a₂, a₃⟩ := hh.values hXh.pseudo hp
    obtain ⟨b₁, b₂, b₃⟩ := hko.values hXk.pseudo hp
    have hs1 := sub_nonneg.2 hs'.2
    have hsum := sub_add_cancel (1 : ℝ) s
    rw [hv]
    exact ⟨fun hi => convex_Iio (0 : ℝ) (a₁ hi) (b₁ hi) hs1 hs'.1 hsum,
      fun hi => convex_Ioo (0 : ℝ) 1 (a₂ hi) (b₂ hi) hs1 hs'.1 hsum,
      fun hi => convex_Ioi (1 : ℝ) (a₃ hi) (b₃ hi) hs1 hs'.1 hsum⟩
  exact .trans _ _ _ (.rel _ _ (leg f hf hX)) (.symm _ _ (.rel _ _ (leg g hg hX')))

/-- **An ordered function.**  A standard pseudo-gradient with a node has an ordered function. -/
theorem exists_isOrdered (hX : E.IsGradient f X) (hf : E.IsMorse f) {φ : ℝ → M → M}
    {N : Cerf.Node M} (hN : Cerf.IsFieldNode X φ N) : ∃ h, E.IsOrdered h ∧ E.IsGradient h X := by
  obtain ⟨Y, hY, -, hYad, -⟩ := hX.exists_generic_adapted hf isClosed_empty fun _ _ h => h
  choose i e he using fun q : {p // IsCriticalPoint (𝓡 4) f p} =>
    Rechart.exists_isStrictChart_of_isAdaptedAt hf.isMorse.1 (hYad q.1 q.2)
  have hi : ∀ q : {p // IsCriticalPoint (𝓡 4) f p}, IsLinearZero X q.1 (i q) := fun q => by
    obtain ⟨k, hk⟩ := hN.isLinearZero q.1 (hX.pseudo.eq_zero q.1 q.2)
    obtain ⟨j, a, ha⟩ := exists_isAdaptedChart hf.isMorse q.2
    have hiY : IsLinearZero Y q.1 (i q) :=
      ⟨(he q).le, e q, (he q).mem_atlas, (he q).mem_source, (he q).map_center,
        (he q).differential_apply⟩
    rwa [index_eq_of_isAdaptedChart hf.isMorse.1 hY.pseudo hiY ha,
      ← index_eq_of_isAdaptedChart hf.isMorse.1 hX.pseudo hk ha]
  obtain ⟨h, a, b, hh, hcrit, hhX, hv, -⟩ :=
    Rechart.exists_ordered hf he hX hN.isFlow fun x A B hAB hta htb => by
      rcases Nat.lt_or_ge (i B) 2 with hB1 | hB2
      · have hA0 : 0 < N.cut A.1 := (hN.isFlowCut.ne_zero_of_field_eq_zero
          (hi A).field_eq_zero).lt_or_gt.resolve_left fun hlt =>
            absurd ((hN.neg_iff _ _ (hi A)).1 hlt) (by omega)
        exact Cerf.not_tendsto_of_isFlowCut hN.isFlowCut hN.isFlow hA0
          ((hN.neg_iff _ _ (hi B)).2 (by omega)) hta htb
      · have hiB : i B = 2 := by omega
        have hxB := hN.noConnection x A.1 B.1 (i A) (hi A) (by omega) (hiB ▸ hi B) hta htb
        subst hxB
        have hAB' : A.1 = B.1 := tendsto_nhds_unique hta (tendsto_const_nhds.congr fun t =>
          (hX.pseudo.flow_eq_self hN.isFlow B.2 t).symm)
        rw [Subtype.ext hAB'] at hAB
        omega
  obtain ⟨h', hgrad, hord⟩ := hh.exists_normalised hv.lt
  refine ⟨h', hord X hhX hN.isLinearZero fun p k hk => ?_, hgrad X hhX⟩
  let q : {p // IsCriticalPoint (𝓡 4) f p} := ⟨p, hX.pseudo.eq_zero_iff.1 hk.field_eq_zero⟩
  rw [show k = i q from hk.unique (hi q)]
  exact ⟨hv.low q, hv.middle q, hv.high q⟩

end IsGradient

end Ends

end HandleCalculus

end
