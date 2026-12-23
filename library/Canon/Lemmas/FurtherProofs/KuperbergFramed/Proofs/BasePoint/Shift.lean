/-
An isotopy which moves a point along the first axis of a chart.
-/
import Canon.Lemmas.Manifold.ChartImplant
import Canon.Lemmas.Manifold.ChartTranslation
import Canon.Lemmas.FurtherProofs.SmallFacts.Proofs.FieldFlow

/-!
# Shifts along an axis of a chart

In a chart with values in three-space there is an isotopy with compact support which moves a given
point of the first axis to another one and does not change the last two coordinates.

## Main results

* `exists_shift`: the isotopy.
-/

open Set Filter Metric Manifold
open scoped Manifold ContDiff Topology

namespace FurtherProofs.KuperbergFramed

/-- A flow of three-space with compact support which moves a point of the first axis to another one
and does not change the last two coordinates. -/
theorem exists_shiftFlow {b b' : ℝ} (hb : b ≤ b') :
    ∃ (R : ℝ) (X : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ), ContDiff ℝ ∞ X ∧
      (∀ v, X (0, v) = v 0) ∧ (∀ s t v, X (s + t, v) = X (s, !₂[X (t, v), v 1, v 2])) ∧
      (∀ t v, R ≤ ‖v‖ → X (t, v) = v 0) ∧ X (1, !₂[b, 0, 0]) = b' := by
  classical
  -- a function which is one on the segment
  let f : ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)) :=
    ⟨|b| + |b'| + 1, |b| + |b'| + 2, by positivity, by linarith⟩
  set V : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun v =>
    ((b' - b) * f v) • EuclideanSpace.single 0 (1 : ℝ)
  have hV : ContDiff ℝ ∞ V := (contDiff_const.mul f.contDiff).smul contDiff_const
  have hVc : HasCompactSupport V := (f.hasCompactSupport.mul_left (f := fun _ => b' - b)).smul_right
  obtain ⟨g, hg, h0, hadd, hd, hrest, hcurve⟩ := SmallFacts.exists_fieldFlow hV hVc
  have hcoord : ∀ t v (i : Fin 3), i ≠ 0 → g t v i = v i := fun t v i hi => by
    have h1 : ∀ s, HasDerivAt (fun s => g s v i) 0 s := fun s => by
      have h2 := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt s (hd v s)
      refine h2.congr_deriv ?_
      simp [V, hi]
    have h2 := is_const_of_deriv_eq_zero (fun s => (h1 s).differentiableAt)
      (fun s => (h1 s).deriv) t 0
    rwa [h0] at h2
  have hgX : ∀ t v, g t v = !₂[g t v 0, v 1, v 2] := fun t v => by
    ext i
    fin_cases i
    · rfl
    · exact hcoord t v 1 (by decide)
    · exact hcoord t v 2 (by decide)
  refine ⟨|b| + |b'| + 3, fun q => g q.1 q.2 0,
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp hg,
    fun v => congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 0) (h0 v), fun s t v => ?_,
    fun t v hv => ?_, ?_⟩
  · show g (s + t) v 0 = g s !₂[g t v 0, v 1, v 2] 0
    rw [← hgX, hadd]
  · show g t v 0 = v 0
    rw [hrest]
    refine fun h => ?_
    have h1 : tsupport V ⊆ closedBall 0 (|b| + |b'| + 2) := by
      refine closure_minimal (fun w hw => ?_) isClosed_closedBall
      by_contra h2
      refine hw ?_
      have h3 : f w = 0 := f.zero_of_le_dist (not_le.1 h2).le
      simp [V, h3]
    have h2 := mem_closedBall_zero_iff.1 (h1 h)
    linarith
  · have hline : ∀ s : ℝ, (!₂[b + s * (b' - b), 0, 0] : EuclideanSpace ℝ (Fin 3)) =
        !₂[b, 0, 0] + s • ((b' - b) • EuclideanSpace.single 0 (1 : ℝ)) := fun s => by
      ext i
      fin_cases i <;> simp
    have h1 := hcurve (fun s => !₂[b + s * (b' - b), 0, 0]) 1 zero_le_one fun s hs => by
      have h2 : f (!₂[b + s * (b' - b), 0, 0] : EuclideanSpace ℝ (Fin 3)) = 1 := by
        refine f.one_of_mem_closedBall (mem_closedBall_zero_iff.2 ?_)
        have h3 : ‖(!₂[b + s * (b' - b), 0, 0] : EuclideanSpace ℝ (Fin 3))‖ =
            |b + s * (b' - b)| := by
          simp [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_sq_eq_abs]
        rw [h3]
        show |b + s * (b' - b)| ≤ |b| + |b'| + 1
        rw [abs_le]
        constructor <;> nlinarith [hs.1, hs.2, neg_abs_le b, le_abs_self b, neg_abs_le b',
          le_abs_self b', abs_nonneg b, abs_nonneg b']
      simp only [V, h2, mul_one]
      simp_rw [hline]
      have h4 := ((hasDerivAt_id s).smul_const
        ((b' - b) • (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3)))).const_add
          !₂[b, 0, 0]
      rw [one_smul] at h4
      exact h4
    show g 1 !₂[b, 0, 0] 0 = b'
    simp only [zero_mul, add_zero, one_mul] at h1
    rw [h1]
    simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  {ψ : EuclideanSpace ℝ (Fin 3) → M}

/-- **A shift along the first axis of a chart.** There is an isotopy with compact support in the
chart which moves a given point of the first axis to another one and does not change the last two
coordinates. -/
theorem exists_shift (hψ : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ ψ)
    (hinj : Function.Injective ψ) {b b' : ℝ} (hb : b ≤ b') :
    ∃ (R : ℝ) (X : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ) (Ψ : ℝ → M ≃ₘ⟮I, I⟯ M), ContDiff ℝ ∞ X ∧
      (∀ t v, R ≤ ‖v‖ → X (t, v) = v 0) ∧ X (1, !₂[b, 0, 0]) = b' ∧
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => Ψ p.1 p.2) ∧ (∀ x, Ψ 0 x = x) ∧
      (∀ s t x, Ψ (s + t) x = Ψ s (Ψ t x)) ∧ (∀ t v, Ψ t (ψ v) = ψ !₂[X (t, v), v 1, v 2]) ∧
      ∀ t, ∀ x ∉ ψ '' closedBall 0 R, Ψ t x = x := by
  obtain ⟨R, X, hX, h0, hadd, hR, hb'⟩ := exists_shiftFlow hb
  have hinv := Function.leftInverse_invFun hinj
  set f : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun q =>
    !₂[X q, q.2 1, q.2 2] with hf
  have hfs : ContDiff ℝ ∞ f := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · exact hX
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp contDiff_snd
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp contDiff_snd
  have hfid : ∀ t v, R ≤ ‖v‖ → f (t, v) = v := fun t v hv => by
    ext i
    fin_cases i
    · exact hR t v hv
    · rfl
    · rfl
  have hf0 : ∀ v, f (0, v) = v := fun v => by
    ext i
    fin_cases i
    · exact h0 v
    · rfl
    · rfl
  have hfadd : ∀ s t v, f (s + t, v) = f (s, f (t, v)) := fun s t v => by
    ext i
    fin_cases i
    · exact hadd s t v
    · rfl
    · rfl
  have hfid' : ∀ t, ∀ q ∉ closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, f (t, q) = q :=
    fun t q hq => hfid t q (by rw [mem_closedBall_zero_iff, not_le] at hq; exact hq.le)
  obtain ⟨Ψ, hΨ, hΨf⟩ := exists_diffeomorph_implant (I := I) (V := ℝ) (g := Function.invFun ψ)
    hψ.contMDiff hψ.isOpen_range hinv
    (fun x hx => contMDiffAt_invFun_of_isLocalDiffeomorph hψ hinj hx) (isCompact_closedBall 0 R)
    (h := f) hfs hfid' fun t => ⟨fun q => f (-t, q),
      hfs.comp (contDiff_const.prodMk contDiff_id), fun q => by
        show f (-t, f (t, q)) = q
        rw [← hfadd, neg_add_cancel, hf0], fun q => by
        show f (t, f (-t, q)) = q
        rw [← hfadd, add_neg_cancel, hf0]⟩
  have happ : ∀ t v, Ψ t (ψ v) = ψ (f (t, v)) := fun t v => by rw [hΨf, implant_apply hinv]
  have hout : ∀ t, ∀ x ∉ range ψ, Ψ t x = x := fun t x hx => by rw [hΨf, implant_of_notMem _ hx]
  refine ⟨R, X, Ψ, hX, hR, hb', hΨ, fun x => ?_, fun s t x => ?_, happ, fun t x hx => ?_⟩
  · by_cases hx : x ∈ range ψ
    · obtain ⟨v, rfl⟩ := hx
      rw [happ, hf0]
    · exact hout 0 x hx
  · by_cases hx : x ∈ range ψ
    · obtain ⟨v, rfl⟩ := hx
      rw [happ, happ, happ, hfadd]
    · rw [hout _ x hx, hout _ x hx, hout _ x hx]
  · rw [hΨf, implant_of_notMem_image hinv (hfid' t) hx]

end FurtherProofs.KuperbergFramed
