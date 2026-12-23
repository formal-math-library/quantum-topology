/-
Holonomies between two slices of a four-manifold.
-/
import Canon.Lemmas.Manifold.BallChart
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cut.CurveSections
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cut.SliceSections
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Section.AtlasSpinors
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Section.MeanPhases

/-!
# The holonomy between two slices

If two slices of a four-manifold are the ends of a cylinder, with any metric, then the quotient of
their characters is the character of a section without zeros over the fields: the holonomy along
the lines over a small ball of the slice, corrected by the phases of the two slices.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.Neck.exists_isSection_holonomy`: the section.
-/

open scoped Manifold ContDiff ComplexConjugate Topology NNReal
open Set Manifold MeasureTheory Metric Module

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- The differential of a map with a smooth left inverse is injective. -/
private theorem injective_mfderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H N] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H' M] {q : N → M} {r : M → N} {p : N}
    (hq : MDifferentiableAt I I' q p) (hr : MDifferentiableAt I' I r (q p))
    (h : r ∘ q =ᶠ[𝓝 p] id) : Function.Injective (mfderiv I I' q p) := by
  have h1 := (mfderiv_comp p hr hq).symm.trans (h.mfderiv_eq.trans mfderiv_id)
  exact Function.LeftInverse.injective (g := mfderiv I' I r (q p)) fun v => DFunLike.congr_fun h1 v

/-- The measure on the image of a compact set under a local diffeomorphism. -/
private theorem exists_map_le {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
    [BorelSpace Y] [T2Space Y] (T : MetricFrame (𝓡 3) Y 3) {β : EuclideanSpace ℝ (Fin 3) → Y}
    (hβ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ β) {D : Set (EuclideanSpace ℝ (Fin 3))}
    (hD : IsCompact D) : ∃ C : ℝ≥0, (volume.restrict D).map β ≤ C • T.volume := by
  obtain ⟨C, -, hC⟩ := exists_map_restrict_le T hβ.contMDiff rfl hD fun w _ => by
    rw [← (hβ w).mfderivToContinuousLinearEquiv_coe (by simp)]
    exact ((hβ w).mfderivToContinuousLinearEquiv (by simp)).injective
  exact ⟨C, hC⟩

/-- The argument of the product of two maps to the circle at the ends of a curve. -/
private theorem exp_argument (x y a b : ℝ) {z w : ℂ}
    (hz : Complex.exp (x * Complex.I) = z * Complex.exp (a * Complex.I))
    (hw : Complex.exp (y * Complex.I) = w * Complex.exp (b * Complex.I)) :
    Complex.exp ((x - y - a + b : ℝ) * Complex.I) = z * conj w := by
  have h1 (r : ℝ) : conj (Complex.exp (r * Complex.I)) = Complex.exp (-(r * Complex.I)) := by
    rw [← Complex.exp_conj]
    simp
  have h2 := congrArg conj hw
  rw [map_mul, h1, h1] at h2
  have h3 : ((x - y - a + b : ℝ) * Complex.I : ℂ) =
      x * Complex.I + -(y * Complex.I) + -(a * Complex.I) + b * Complex.I := by
    push_cast
    ring
  rw [h3, Complex.exp_add, Complex.exp_add, Complex.exp_add, hz, h2, Complex.exp_neg,
    Complex.exp_neg]
  field_simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] {T : MetricFrame I M 4} {S : SpincBundle T}

/-- **The holonomy between two slices** turns the character of one of them to that of the other
one. -/
theorem SpincBundle.Neck.exists_isSection_holonomy {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] (n n' : S.Neck)
    (f : n.datum.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y) (f' : n'.datum.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y) {c : ℝ × Y → M}
    (hc : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) I ∞ c) {t t' a a' : ℝ} (ht : t ∈ n.times)
    (ht' : t' ∈ n'.times) (haa : a ≤ a') (h : ∀ y, n.map (t, y) = c (a, f y))
    (h' : ∀ y, n'.map (t', y) = c (a', f' y)) (P : PhaseAtlas n.datum.frame)
    (P' : PhaseAtlas n'.datum.frame) : ∃ θ : (M → PairSpace) → ℂ, (∀ v, ‖θ v‖ = 1) ∧
      S.IsSection (fun g => P.character (fun y => g (n.map (t, y))) *
        conj (P'.character fun y => g (n'.map (t', y)))) θ := by
  obtain ⟨y₀⟩ : Nonempty Y := ⟨f (Classical.arbitrary n.datum.Slice)⟩
  obtain ⟨k, hk⟩ := P.exists_weight_ne_zero (f.symm y₀)
  obtain ⟨l, hl⟩ := P'.exists_weight_ne_zero (f'.symm y₀)
  obtain ⟨β, hβ, -, rfl⟩ := Manifold.exists_ballChart (E := EuclideanSpace ℝ (Fin 3)) y₀
  have hβs : ContMDiff (𝓡 3) (𝓡 3) ∞ β := hβ.contMDiff
  have hβ' : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (f.symm ∘ β) :=
    fun w => (hβ w).comp _ _ (f.symm.isLocalDiffeomorph _)
  have hβ'' : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (f'.symm ∘ β) :=
    fun w => (hβ w).comp _ _ (f'.symm.isLocalDiffeomorph _)
  have hb : Continuous (f.symm ∘ β) := hβ'.contMDiff.continuous
  have hb' : Continuous (f'.symm ∘ β) := hβ''.contMDiff.continuous
  obtain ⟨R, hR, hRβ⟩ : ∃ R > 0, ∀ w ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      P.weight k (f.symm (β w)) ≠ 0 ∧ P'.weight l (f'.symm (β w)) ≠ 0 := by
    have h1 := (((P.contMDiff_weight k).continuous.comp hb).continuousAt
      (x := 0)).eventually_ne hk
    have h2 := (((P'.contMDiff_weight l).continuous.comp hb').continuousAt
      (x := 0)).eventually_ne hl
    exact nhds_basis_closedBall.eventually_iff.1 (h1.and h2)
  set D := closedBall (0 : EuclideanSpace ℝ (Fin 3)) R
  have hD : IsCompact D := isCompact_closedBall 0 R
  have : IsFiniteMeasure (volume.restrict D) := ⟨by simpa using hD.measure_lt_top⟩
  set ρ := (volume.real D)⁻¹
  let q (p : ℝ × EuclideanSpace ℝ (Fin 3)) : M := c (p.1, β p.2)
  have hq : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) I ∞ q :=
    hc.contMDiff.comp (contDiff_fst.contMDiff.prodMk (hβs.comp contDiff_snd.contMDiff))
  have hqi (p) : Function.Injective (mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) I q p) := by
    obtain ⟨Φ, hΦ, hΦβ⟩ := hβ p.2
    obtain ⟨Ψ, hΨ, hΨc⟩ := hc (p.1, β p.2)
    have h1 {p'} (hp : (p'.1, β p'.2) ∈ Ψ.source) : Ψ.symm (q p') = (p'.1, β p'.2) :=
      (congrArg Ψ.symm (hΨc hp)).trans (Ψ.left_inv hp)
    have h2 : MDifferentiableAt I (𝓘(ℝ, ℝ).prod (𝓡 3)) Ψ.symm (q p) := by
      rw [show q p = Ψ (p.1, β p.2) from hΨc hΨ]
      exact (Ψ.contMDiffOn_invFun.contMDiffAt (Ψ.open_target.mem_nhds (Ψ.map_source hΨ))
        ).mdifferentiableAt (by simp)
    have h3 : MDifferentiableAt (𝓡 3) (𝓡 3) Φ.symm (Ψ.symm (q p)).2 := by
      rw [h1 hΨ, hΦβ hΦ]
      exact (Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds (Φ.map_source hΦ))
        ).mdifferentiableAt (by simp)
    refine injective_mfderiv (r := fun x => ((Ψ.symm x).1, Φ.symm (Ψ.symm x).2))
      (hq.mdifferentiable (by simp) p) ((mdifferentiableAt_fst.comp _ h2).prodMk_space
        (MDifferentiableAt.comp (g := Φ.symm) (f := fun x => (Ψ.symm x).2) (q p) h3
          (mdifferentiableAt_snd.comp _ h2))) ?_
    have h4 : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 3) => (p.1, β p.2) :=
      continuous_fst.prodMk (hβs.continuous.comp continuous_snd)
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (Φ.open_source.mem_nhds hΦ),
      h4.continuousAt.preimage_mem_nhds (Ψ.open_source.mem_nhds hΨ)] with p' hp' hp''
    change ((Ψ.symm (q p')).1, Φ.symm (Ψ.symm (q p')).2) = p'
    rw [h1 hp'', hΦβ hp']
    exact Prod.ext rfl (Φ.left_inv hp')
  obtain ⟨C, hC⟩ := exists_map_le n.datum.metric hβ' hD
  obtain ⟨C', hC'⟩ := exists_map_le n'.datum.metric hβ'' hD
  let μ : Measure n.datum.Slice := (volume.restrict D).map (f.symm ∘ β)
  let μ' : Measure n'.datum.Slice := (volume.restrict D).map (f'.symm ∘ β)
  have : IsFiniteMeasure μ := Measure.isFiniteMeasure_map _ _
  have : IsFiniteMeasure μ' := Measure.isFiniteMeasure_map _ _
  have h1 := n.isSection_slice (SliceDatum.isEquivariantFunction_exp (P.isSmoothing_phase k)
    (μ := μ) hC (ρ / 2)) ht
  have h2 := n'.isSection_slice (SliceDatum.isEquivariantFunction_exp (P'.isSmoothing_phase l)
    (μ := μ') hC' (-ρ / 2)) ht'
  obtain ⟨ψ, θ, hθ, h3, hψ⟩ := S.exists_isSection_curves hq haa hD (fun p _ => hqi p) ρ
  refine ⟨_, fun v => ?_, ((h1.mul h2).mul h3).congr fun g hg hg1 => ?_⟩
  · rw [norm_mul, norm_mul, hθ, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I,
      one_mul, one_mul]
  obtain ⟨φ, hφ, hφg, hψg⟩ := hψ g hg hg1
  set u : n.datum.Slice → ℂ := fun y => g (n.map (t, y))
  set u' : n'.datum.Slice → ℂ := fun y => g (n'.map (t', y))
  have hu : u ∈ MonopoleFloer.gaugeGroup _ := n.comp_mem_gaugeGroup hg hg1 ht
  have hu' : u' ∈ MonopoleFloer.gaugeGroup _ := n'.comp_mem_gaugeGroup hg hg1 ht'
  set b := P.phase k (gaugeShift n.datum.frame u)
  set b' := P'.phase l (gaugeShift n'.datum.frame u')
  have hb1 : Continuous b := ((P.isSmoothing_phase k).contMDiff n.datum.isLocalFrameOn
    (contMDiff_gaugeShift n.datum.isLocalFrameOn hu)).continuous
  have hb2 : Continuous b' := ((P'.isSmoothing_phase l).contMDiff n'.datum.isLocalFrameOn
    (contMDiff_gaugeShift n'.datum.isLocalFrameOn hu')).continuous
  let B (w : EuclideanSpace ℝ (Fin 3)) : ℝ :=
    φ (a, w) - φ (a', w) - b (f.symm (β w)) + b' (f'.symm (β w))
  have hB (w) (hw : w ∈ D) :
      Complex.exp (B w * Complex.I) = P.character u * conj (P'.character u') := by
    refine exp_argument _ _ _ _ (((hφg _).trans (congrArg g ?_)).trans
      (P.hasConstant_character hu k (f.symm (β w)) (hRβ w hw).1)) (((hφg _).trans
        (congrArg g ?_)).trans (P'.hasConstant_character hu' l (f'.symm (β w)) (hRβ w hw).2))
    · exact (congrArg (fun y => c (a, y)) (f.apply_symm_apply _).symm).trans (h _).symm
    · exact (congrArg (fun y => c (a', y)) (f'.apply_symm_apply _).symm).trans (h' _).symm
  have hs (r : ℝ) : Continuous fun w : EuclideanSpace ℝ (Fin 3) => φ (r, w) :=
    hφ.comp (continuous_const.prodMk continuous_id)
  have ha1 : Continuous fun w => b (f.symm (β w)) := hb1.comp hb
  have ha2 : Continuous fun w => b' (f'.symm (β w)) := hb2.comp hb'
  have hBc : Continuous B := (((hs _).sub (hs _)).sub ha1).add ha2
  have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ D := mem_closedBall_self hR.le
  have h4 (w) (hw : w ∈ D) : B w = B 0 := Circle.isCoveringMap_exp.constOn_of_comp
    (convex_closedBall _ _).isPreconnected hBc.continuousOn
      (fun a ha a' ha' => Circle.ext (by simp only [Circle.coe_exp, hB _ ha, hB _ ha'])) hw h0
  have h5 : ρ * ∫ w in D, B w = B 0 := by
    rw [setIntegral_congr_fun measurableSet_closedBall h4, setIntegral_const, smul_eq_mul]
    exact inv_mul_cancel_left₀ (ENNReal.toReal_pos (measure_closedBall_pos volume 0 hR).ne'
      hD.measure_lt_top.ne).ne' _
  have e1 : ∫ y, b y ∂μ = ∫ w in D, b (f.symm (β w)) :=
    integral_map hb.aemeasurable hb1.aestronglyMeasurable
  have e2 : ∫ y, b' y ∂μ' = ∫ w in D, b' (f'.symm (β w)) :=
    integral_map hb'.aemeasurable hb2.aestronglyMeasurable
  have hi {F : EuclideanSpace ℝ (Fin 3) → ℝ} (hF : Continuous F) : IntegrableOn F D :=
    hF.continuousOn.integrableOn_compact hD
  have e3 : ∫ w in D, B w = (∫ w in D, φ (a, w) - φ (a', w)) - (∫ w in D, b (f.symm (β w))) +
      ∫ w in D, b' (f'.symm (β w)) :=
    (integral_add (hi (((hs _).sub (hs _)).sub ha1)) (hi ha2)).trans
      (congrArg₂ (· + ·) (integral_sub (hi ((hs _).sub (hs _))) (hi ha1)) rfl)
  refine (congrArg₂ (· * ·) (congrArg₂ (· * ·)
    (congrArg (fun r : ℝ => Complex.exp ((-2 * (ρ / 2) * r : ℝ) * Complex.I)) e1)
    (congrArg (fun r : ℝ => Complex.exp ((-2 * (-ρ / 2) * r : ℝ) * Complex.I)) e2)) hψg).trans
      (Eq.trans ?_ (hB 0 h0))
  rw [← h5, e3, ← Complex.exp_add, ← Complex.exp_add]
  push_cast
  ring_nf

end FurtherProofs.MonopoleKnot
