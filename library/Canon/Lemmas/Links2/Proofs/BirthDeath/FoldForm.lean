import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Step.BirthsLocal
import Canon.Lemmas.Links2.Morse.Separable
import Canon.Lemmas.Links2.Proofs.CobordismLow.FramedCriticalPoint

/-!
# Birth–death singularities in the form of a birth

A part of a framed family of surfaces has the form of a birth when in suitable coordinates `(X, Y)`
its two times are `X` and `μ(X) + ε Y²`, where the third derivative of `μ` is positive, and the
frames and labels are aligned with the coordinates.  The official birth–death singularities of the
second time are then its degenerate critical points.  Conversely, a degenerate critical point of the
second time lies in a part of this form exactly if it is an official framed birth, with a frame with
which the label agrees and along whose last vector the first time grows.

## Main results

* `Published2.Links.BirthDeath.isSingularity_fold_iff`: the singularities of `g(x) + ε y²`.
* `Published2.Links.BirthDeath.isSingularity_iff_of_isBirthForm`: the singularities of the second
  time in a part with the form of a birth.
* `Published2.Links.BirthDeath.exists_isBirthForm_one_iff`, `exists_isBirthForm_neg_one_iff`: the
  critical points around which a part has the form of a birth.
-/

open Filter Topology Set
open scoped Manifold ContDiff

namespace Published2.Links.BirthDeath

open Published2.BirthDeath

section Fold

variable {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (ε : ℝ)

private theorem fold_eq : (fun y : EuclideanSpace ℝ (Fin 2) => g (y 0) + ε * y 1 ^ 2) =
    fun y => ∑ i, (![g, fun t => ε * t ^ 2] : Fin 2 → ℝ → ℝ) i (y i) :=
  funext fun y => by simp

include hg

private theorem hasDerivAt_fold : ∀ i t, HasDerivAt
    ((![g, fun t => ε * t ^ 2] : Fin 2 → ℝ → ℝ) i)
    ((![deriv g, fun t => 2 * ε * t] : Fin 2 → ℝ → ℝ) i t) t := Fin.forall_fin_two.2
  ⟨fun t => (hg.differentiable (by simp) t).hasDerivAt, fun t => by
    simpa [mul_comm, mul_left_comm, mul_assoc] using (hasDerivAt_pow 2 t).const_mul ε⟩

private theorem hasDerivAt_fold' : ∀ i t, HasDerivAt
    ((![deriv g, fun t => 2 * ε * t] : Fin 2 → ℝ → ℝ) i)
    ((![iteratedDeriv 2 g, fun _ => 2 * ε] : Fin 2 → ℝ → ℝ) i t) t := Fin.forall_fin_two.2
  ⟨fun t => by
    have h1 : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.1 hg).2
    simpa [iteratedDeriv_succ] using (h1.differentiable (by simp) t).hasDerivAt,
    fun t => by simpa using (hasDerivAt_id t).const_mul (2 * ε)⟩

/-- The degenerate critical points of `g(x) + ε y²`. -/
theorem isCriticalPoint_fold_iff {ε : ℝ} (hε : ε ≠ 0) (x : EuclideanSpace ℝ (Fin 2)) :
    (Manifold.IsCriticalPoint (𝓡 2)
        (fun y : EuclideanSpace ℝ (Fin 2) => g (y 0) + ε * y 1 ^ 2) x ∧
      ¬ Manifold.IsNondegenerateCriticalPointB (𝓡 2)
        (fun y : EuclideanSpace ℝ (Fin 2) => g (y 0) + ε * y 1 ^ 2) x) ↔
      (deriv g (x 0) = 0 ∧ x 1 = 0) ∧ iteratedDeriv 2 g (x 0) = 0 := by
  rw [fold_eq, Morse.isCriticalPoint_sum_coord_iff fun i => hasDerivAt_fold hg ε i _,
    Morse.isNondegenerateCriticalPointB_sum_coord_iff (hasDerivAt_fold hg ε)
      (hasDerivAt_fold' hg ε), Fin.forall_fin_two, Fin.forall_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_eq_zero, OfNat.ofNat_ne_zero, hε,
    false_or, or_self, not_false_eq_true, and_true, ne_eq]
  tauto

/-- **The singularities of a fold.** For a smooth function `g` and `ε ≠ 0` the function
`g(x) + ε y²` has a birth–death singularity exactly at the points `(x, 0)` where the first two
derivatives of `g` vanish and the third does not; the index is `0` for `ε > 0` and `1` for `ε < 0`.
-/
theorem isSingularity_fold_iff {ε : ℝ} (hε : ε ≠ 0) (x : EuclideanSpace ℝ (Fin 2)) (m : ℕ) :
    IsSingularity (𝓡 2) (fun y : EuclideanSpace ℝ (Fin 2) => g (y 0) + ε * y 1 ^ 2) x m ↔
      (deriv g (x 0) = 0 ∧ x 1 = 0) ∧ iteratedDeriv 2 g (x 0) = 0 ∧ iteratedDeriv 3 g (x 0) ≠ 0 ∧
        m = if ε < 0 then 1 else 0 := by
  have hh := hasDerivAt_fold hg ε
  have hh' := hasDerivAt_fold' hg ε
  have hF := fold_eq (g := g) ε
  set h : Fin 2 → ℝ → ℝ := ![g, fun t => ε * t ^ 2]
  set h' : Fin 2 → ℝ → ℝ := ![deriv g, fun t => 2 * ε * t] with h'def
  set h'' : Fin 2 → ℝ → ℝ := ![iteratedDeriv 2 g, fun _ => 2 * ε] with h''def
  have hs : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 2) => g (y 0) + ε * y 1 ^ 2 := by
    fun_prop
  have hker (w : EuclideanSpace ℝ (Fin 2)) : w ∈ LinearMap.ker (Manifold.chartHessianB (𝓡 2)
      (fun y : EuclideanSpace ℝ (Fin 2) => g (y 0) + ε * y 1 ^ 2) x :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) ↔
      iteratedDeriv 2 g (x 0) * w 0 = 0 ∧ w 1 = 0 := by
    have key (u : EuclideanSpace ℝ (Fin 2)) : Manifold.chartHessianB (𝓡 2)
        (fun y : EuclideanSpace ℝ (Fin 2) => g (y 0) + ε * y 1 ^ 2) x w u =
          iteratedDeriv 2 g (x 0) * (w 0 * u 0) + 2 * ε * (w 1 * u 1) := by
      rw [Manifold.chartHessian_eq_fderiv_fderiv, hF, Morse.fderiv_fderiv_sum_coord hh hh']
      simp [h''def]
    rw [LinearMap.mem_ker]
    refine ⟨fun h0 => ?_, fun h0 => ContinuousLinearMap.ext fun u => (key u).trans ?_⟩
    · have h1 := (key (EuclideanSpace.single 0 1)).symm.trans (DFunLike.congr_fun h0 _)
      have h2 := (key (EuclideanSpace.single 1 1)).symm.trans (DFunLike.congr_fun h0 _)
      simpa [hε] using And.intro h1 h2
    · rw [h0.2, ← mul_assoc, h0.1]
      simp
  have h3 (v : EuclideanSpace ℝ (Fin 2)) (hv : v 1 = 0) : iteratedDeriv 3 (fun r : ℝ =>
      g ((x + r • v) 0) + ε * (x + r • v) 1 ^ 2) 0 = v 0 ^ 3 * iteratedDeriv 3 g (x 0) := by
    have h1 : ContDiff ℝ (3 : ℕ) fun t => g (x 0 + t) :=
      (hg.comp (contDiff_const.add contDiff_id)).of_le (by norm_cast)
    have h2 : (fun r : ℝ => g ((x + r • v) 0) + ε * (x + r • v) 1 ^ 2) =
        fun r => ε * x 1 ^ 2 + g (x 0 + v 0 * r) := funext fun r => by
      simp [hv, add_comm, mul_comm]
    rw [h2, iteratedDeriv_const_add (by norm_num), iteratedDeriv_comp_const_mul h1,
      iteratedDeriv_comp_const_add]
    simp
  rw [isSingularity_iff (.of_forall fun y => hs.contMDiff.contMDiffAt)
    BoundarylessManifold.isInteriorPoint, hF, Morse.isCriticalPoint_sum_coord_iff fun i => hh i _,
    Morse.morseIndexB_sum_coord hh hh', ← hF]
  have hi : iteratedDeriv 2 g (x 0) = 0 →
      {i | h'' i (x i) < 0}.ncard = if ε < 0 then 1 else 0 := fun h0 => by
    have h1 : {i | h'' i (x i) < 0} = if ε < 0 then {1} else ∅ := by
      ext i
      fin_cases i <;> split_ifs with hε' <;> simp [h''def, h0] <;> linarith
    rw [h1]
    split_ifs <;> simp
  constructor
  · rintro ⟨hc, rfl, v, hv, hk, ht⟩
    have hv' := (hker v).1 (hk ▸ Submodule.mem_span_singleton_self v)
    have hv0 : v 0 ≠ 0 := fun h0 => hv (by ext i; fin_cases i; exacts [h0, hv'.2])
    have h0 := (mul_eq_zero.1 hv'.1).resolve_right hv0
    exact ⟨⟨hc 0, by simpa [h'def, hε] using hc 1⟩, h0,
      fun h4 => ht ((h3 v hv'.2).trans (by rw [h4, mul_zero])), hi h0⟩
  · rintro ⟨⟨h1, h2⟩, h0, h4, rfl⟩
    refine ⟨Fin.forall_fin_two.2 ⟨h1, by simp [h'def, h2]⟩, hi h0, EuclideanSpace.single 0 1,
      by simp, ?_, fun h5 => h4 ?_⟩
    · ext w
      rw [hker, h0, zero_mul, Submodule.mem_span_singleton]
      constructor
      · rintro ⟨-, hw⟩
        exact ⟨w 0, by ext i; fin_cases i <;> simp [hw]⟩
      · rintro ⟨c, rfl⟩
        simp
    · simpa using (h3 (EuclideanSpace.single 0 1) (by simp)).symm.trans h5

end Fold

/-- Being a birth–death singularity depends only on the function near the point. -/
theorem isSingularity_congr {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {f f' : M → ℝ} {p : M} {m : ℕ} (h : f =ᶠ[𝓝 p] f')
    (hf : IsSingularity I f p m) : IsSingularity I f' p m := by
  obtain ⟨n, φ, hm, hp, h0, hφ⟩ := hf
  obtain ⟨U, hU, hUo, hpU⟩ := mem_nhds_iff.1 h
  let e := φ.toOpenPartialHomeomorph.restrOpen U hUo
  refine ⟨n, ⟨e.toPartialEquiv, e.open_source, e.open_target,
    φ.contMDiffOn_toFun.mono inter_subset_left, φ.contMDiffOn_invFun.mono inter_subset_left⟩, hm,
    ⟨hp, hpU⟩, h0, fun x hx => ?_⟩
  rw [← show f x = f' x from hU hx.2, ← show f p = f' p from hU hpU]
  exact hφ x hx.1

open CobordismLow.Sites in
/-- **The form of a birth.** Let a part of a family of surfaces have the form of a birth with the
sign `ε ≠ 0`.  In some patch of coordinates that covers the part, the second time of each surface of
the family has its official birth–death singularities exactly at the degenerate critical points, and
their index is `0` for `ε > 0` and `1` for `ε < 0`. -/
theorem isSingularity_iff_of_isBirthForm {m : ℕ} {k : Fin 2 → ℕ} {a : SimplexCategory}
    {σ : Canon.Bordism.StructuredFamily
      (Canon.Bordism.fieldStructure CobordismLow.DimensionTwo.Framed.labelType) m k a}
    {W : Set (Canon.Bordism.Point 2 a.len)} {ε : ℝ} (hε : ε ≠ 0) (h : IsBirthForm ε σ W) :
    ∃ (N : ℕ) (dom : Set ((Fin 2 → ℝ) × Canon.TopologicalSimplex a.len))
      (φ : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len → (Fin N → ℝ) × (Fin 2 → ℝ)),
      IsPatchOf σ.family.total W dom φ ∧
        ∀ (s : Canon.TopologicalSimplex a.len) (x : EuclideanSpace ℝ (Fin 2)), (x.ofLp, s) ∈ dom →
          ∀ j, IsSingularity (𝓡 2)
              (fun y : EuclideanSpace ℝ (Fin 2) => (φ (y.ofLp, s)).2 1) x j ↔
            (Manifold.IsCriticalPoint (𝓡 2)
                (fun y : EuclideanSpace ℝ (Fin 2) => (φ (y.ofLp, s)).2 1) x ∧
              ¬ Manifold.IsNondegenerateCriticalPointB (𝓡 2)
                (fun y : EuclideanSpace ℝ (Fin 2) => (φ (y.ofLp, s)).2 1) x) ∧
            j = if ε < 0 then 1 else 0 := by
  obtain ⟨N, dom, φ, μ, hφ, hμ, hR, ht, -⟩ := h
  refine ⟨N, dom, φ, hφ, fun s x hx j => ?_⟩
  have hg : ContDiff ℝ ∞ fun t => μ (t, s) :=
    contDiff_iff_contDiffAt.2 fun t => hμ.1 (t, s) (mem_univ _)
  have he : (fun y : EuclideanSpace ℝ (Fin 2) => (φ (y.ofLp, s)).2 1) =ᶠ[𝓝 x]
      fun y => μ (y 0, s) + ε * y 1 ^ 2 := by
    have hc : Continuous fun y : EuclideanSpace ℝ (Fin 2) => (y.ofLp, s) := by fun_prop
    filter_upwards [(hφ.isOpen.preimage hc).mem_nhds hx] with y hy
    exact (ht _ hy).2
  have h1 : IsSingularity (𝓡 2) (fun y : EuclideanSpace ℝ (Fin 2) => (φ (y.ofLp, s)).2 1) x j ↔
      IsSingularity (𝓡 2)
        (fun y : EuclideanSpace ℝ (Fin 2) => μ (y 0, s) + ε * y 1 ^ 2) x j :=
    ⟨isSingularity_congr he, isSingularity_congr he.symm⟩
  rw [h1, isSingularity_fold_iff hg hε, Manifold.isCriticalPoint_iff_fderiv,
    Manifold.isNondegenerateCriticalPoint_iff_fderiv, he.differentiableAt_iff, he.fderiv_eq,
    he.fderiv.fderiv_eq, ← Manifold.isNondegenerateCriticalPoint_iff_fderiv,
    ← Manifold.isCriticalPoint_iff_fderiv, isCriticalPoint_fold_iff hg hε]
  have h3 := (hR s (x 0)).ne'
  tauto

section Neighbourhood

open Canon.Bordism _root_.CobordismLow.Sites _root_.CobordismLow.DimensionTwo.Framed
open FramedFunction Published2.Links.CobordismLow
open _root_.CobordismLow.Opens (value)

variable {m : ℕ} {k : Fin 2 → ℕ} {a : SimplexCategory}
  {σ : StructuredFamily (fieldStructure labelType) m k a} {p : σ.family.total}
  {c : ℝ × ℝ → Ambient 2}
  (hc : IsFrameChart (fibre σ.family.total p.1.2) p.1.1 (value σ p).1 c)
  (hs : ∀ᶠ ξ in 𝓝 0, ContDiffAt ℝ ∞ (fun ξ => (c ξ).2 1) ξ)
  (hcrit : fderiv ℝ (fun ξ => (c ξ).2 1) 0 = 0)

include hc hs hcrit

/-- **The form of a birth of a minimum and a saddle.** Read the surface through the point `p` in a
chart whose differential at `0` is the frame.  If `p` is a degenerate critical point of the second
time, some part of the family around `p` has the form of a birth with the sign `1` exactly if the
second time has an official framed birth–death singularity of the index `0` at `p`, with whose frame
the label agrees and along whose frame the first time grows. -/
theorem exists_isBirthForm_one_iff :
    ((∃ W : Set (Point 2 a.len), IsOpen W ∧ p.1 ∈ W ∧ IsBirthForm 1 σ W) ∧
        ¬ Manifold.IsNondegenerateCriticalPointB 𝓘(ℝ, ℝ × ℝ) (fun ξ => (c ξ).2 1) 0) ↔
      ∃ v : Fin 1 → ℝ × ℝ, IsFramedBirthDeathPoint 𝓘(ℝ, ℝ × ℝ) (fun ξ => (c ξ).2 1) 0 v ∧
        LabelAgrees (criticalData c (value σ p).2) v ∧
          0 < fderiv ℝ (fun ξ => (c ξ).2 0) 0 (v 0) := by
  have hJ := isDataOf_criticalData (a := (value σ p).2) hs hcrit
  rw [hJ.isNondegenerateCriticalPoint_iff, not_not]
  constructor
  · rintro ⟨⟨W, -, hpW, hW⟩, hd⟩
    obtain ⟨hQ, hS⟩ := hW.isCriticalIn isOpenCondition_birthStep.isKernelDetermined
      (fun _ _ _ _ _ hA hκ hJ => hJ.birthStep hA hκ) hpW c hc hcrit
    have hb := (hQ.resolve_left fun h => h.2.ne' hd).resolve_left fun h => h.1.ne hd
    obtain ⟨v, hv, hl⟩ := hJ.isBirthZeroOne_iff.1 hb
    exact ⟨v, hv, hl, (hJ.isConeSlope_iff hv hl (A := (fderiv ℝ (fun ξ => (c ξ).2 0) 0).toLinearMap)
      rfl).1 (hS hb)⟩
  · rintro ⟨v, hv, hl, hv0⟩
    have hb := hJ.isBirthZeroOne_iff.2 ⟨v, hv, hl⟩
    exact ⟨exists_birthForm_nhds_zeroOne hc hcrit hb ((hJ.isConeSlope_iff hv hl
      (A := (fderiv ℝ (fun ξ => (c ξ).2 0) 0).toLinearMap) rfl).2 hv0), hb.1⟩

/-- **The form of a birth of a saddle and a maximum.** In the same way, a part around a degenerate
critical point of the second time has the form of a birth with the sign `-1` exactly if the second
time has an official framed birth–death singularity of the index `1` there, with whose frame the
label agrees and along the second vector of whose frame the first time grows. -/
theorem exists_isBirthForm_neg_one_iff :
    ((∃ W : Set (Point 2 a.len), IsOpen W ∧ p.1 ∈ W ∧ IsBirthForm (-1) σ W) ∧
        ¬ Manifold.IsNondegenerateCriticalPointB 𝓘(ℝ, ℝ × ℝ) (fun ξ => (c ξ).2 1) 0) ↔
      ∃ v : Fin 2 → ℝ × ℝ, IsFramedBirthDeathPoint 𝓘(ℝ, ℝ × ℝ) (fun ξ => (c ξ).2 1) 0 v ∧
        LabelAgrees (criticalData c (value σ p).2) v ∧
          0 < fderiv ℝ (fun ξ => (c ξ).2 0) 0 (v 1) := by
  have hJ := isDataOf_criticalData (a := (value σ p).2) hs hcrit
  rw [hJ.isNondegenerateCriticalPoint_iff, not_not]
  constructor
  · rintro ⟨⟨W, -, hpW, hW⟩, hd⟩
    have hQ := hW.isCriticalIn (isKernelDetermined_isSaddle.or (isKernelDetermined_isMaximum.or
      (isKernelDetermined_isBirthOneTwo.and isKernelDetermined_isFoldSlope)))
      (fun c κ M a J hA hκ hJ => by
        rcases eq_or_ne c 0 with rfl | h0
        · have hb := hA.isBirthOneTwo hJ.label hκ (fun v _ => hJ.cubic v) hJ.hessian
          exact .inr (.inr ⟨hb, (hJ.secondStep hA hκ).2 hb⟩)
        · exact (hJ.isSaddle_or_isMaximum hA h0).imp_right .inl) hpW c hc hcrit
    obtain ⟨hb, hS⟩ := (hQ.resolve_left fun h => h.1.ne hd).resolve_left fun h => h.2.1.ne' hd
    obtain ⟨v, hv, hl⟩ := hJ.isBirthOneTwo_iff.1 hb
    exact ⟨v, hv, hl, (hJ.isFoldSlope_iff hv hl (A := (fderiv ℝ (fun ξ => (c ξ).2 0) 0).toLinearMap)
      rfl).1 hS⟩
  · rintro ⟨v, hv, hl, hv1⟩
    have hb := hJ.isBirthOneTwo_iff.2 ⟨v, hv, hl⟩
    exact ⟨exists_birthForm_nhds_oneTwo hc hcrit hb ((hJ.isFoldSlope_iff hv hl
      (A := (fderiv ℝ (fun ξ => (c ξ).2 0) 0).toLinearMap) rfl).2 hv1), hb.1⟩

end Neighbourhood

end Published2.Links.BirthDeath
