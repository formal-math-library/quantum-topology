/-
Weights along a solid torus of loops pushed forward to smooth families of one-forms.
-/
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Canon.Lemmas.GaugeAnalysis.WebLoopPairing
import Canon.Lemmas.GaugeAnalysis.WebTorusPush

/-!
# One-forms dual to weights along loops

A covariant weight along a solid torus, cut off by a function with compact support in a set where
the torus is immersed, gives one-forms, smooth in parameter and point, whose inner products with
test forms are the integrals of the pairings along the loops.

## Main results

* `GaugeAnalysis.exists_coordProd`: `ℝ³` is `ℝ × ℝ²`, volume and all.
* `GaugeAnalysis.exists_loopPush`: the one-forms of a cut-off weight along loops.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb MeasureTheory

set_option maxSynthPendingDepth 3

noncomputable section

namespace GaugeAnalysis

/-- The space `ℝ³` is `ℝ × ℝ²` by a linear map that preserves volume. -/
theorem exists_coordProd :
    ∃ e : Coord 3 ≃L[ℝ] ℝ × Coord 2, MeasurePreserving e volume volume := by
  set T : Coord 3 →ₗ[ℝ] ℝ × Coord 2 :=
    { toFun := fun x => (x 0, WithLp.toLp 2 fun k : Fin 2 => x k.succ)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hT : Function.Bijective T := by
    refine ⟨fun x y h => PiLp.ext (Fin.cases (congrArg Prod.fst h)
        fun k => congrArg (fun p : ℝ × Coord 2 => p.2 k) h),
      fun p => ⟨WithLp.toLp 2 (Fin.cons p.1 p.2), Prod.ext rfl (PiLp.ext fun k => ?_)⟩⟩
    exact Fin.cons_succ (α := fun _ : Fin 3 => ℝ) p.1 (fun j => p.2 j) k
  refine ⟨(LinearEquiv.ofBijective T hT).toContinuousLinearEquiv, ?_⟩
  exact ((MeasurePreserving.id (volume : Measure ℝ)).prod
      (PiLp.volume_preserving_toLp (Fin 2))).comp
    ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).comp
      (PiLp.volume_preserving_ofLp (Fin 3)))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {S : Set M} {A : BifoldAtlas 3 I M S}

/-- **The one-forms of a cut-off weight along a solid torus of loops.** -/
theorem exists_loopPush (g : BifoldMetric A) (P : BifoldBundle A) {q : ℝ × Coord 2 → M}
    (hq : ContMDiff 𝓘(ℝ, ℝ × Coord 2) I ∞ q) {O : Set (ℝ × Coord 2)} (hO : IsOpen O)
    (hOS : ∀ p ∈ O, q p ∉ S ∧ Function.Injective (mfderiv 𝓘(ℝ, ℝ × Coord 2) I q p))
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {Z₀ : Set Z}
    {Φ : Z → ℝ × Coord 2 → A.Index → Coord 3 → End3}
    (hcov : ∀ z ∈ Z₀, ∀ p ∈ O, ∀ i j x y, A.IsRegularPoint i x → A.IsRegularPoint j y →
      A.chart i x = q p → A.chart j y = q p →
        Φ z p j y = P.transition i j x y * Φ z p i x * star (P.transition i j x y))
    (hskew : ∀ z ∈ Z₀, ∀ p ∈ O, ∀ i x, A.IsRegularPoint i x → A.chart i x = q p →
      star (Φ z p i x) = -Φ z p i x)
    (hΦ : ∀ (i : A.Index) (γ : ℝ × Coord 2 → Coord 3), ∀ z ∈ Z₀, ∀ p ∈ O,
      ContDiffAt ℝ ∞ γ p → (∀ᶠ r in 𝓝 p, A.IsRegularPoint i (γ r) ∧ A.chart i (γ r) = q r) →
        ContDiffAt ℝ ∞ (fun r : Z × (ℝ × Coord 2) => Φ r.1 r.2 i (γ r.2)) (z, p))
    {ρ : ℝ × Coord 2 → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ)
    (hρO : tsupport ρ ⊆ O) :
    ∃ ν : Z → FrameOneForm A, (∀ z ∈ Z₀, P.IsOneForm (ν z)) ∧
      (∀ i μ, ContDiffOn ℝ ∞ (fun r : Z × Coord 3 => ν r.1 i r.2 μ) (Z₀ ×ˢ A.domain i)) ∧
      ∀ z ∈ Z₀, ∀ (i : A.Index) (K : Set (Coord 3)), IsCompact K →
        (∀ x ∈ K, A.IsRegularPoint i x) → InjOn (A.chart i) K → ∀ b, P.IsOneForm b →
          (∀ j y, y ∈ A.domain j → A.chart j y ∉ A.chart i '' K → b j y = 0) →
            ∫ x in K, Perturbation.innerDensity g i (ν z) b x =
              ∫ p, ρ p * loopPairing (fun t => q (t, p.2)) (Φ z p) b p.1 := by
  obtain ⟨e, he⟩ := exists_coordProd
  have hes : ContDiff ℝ ∞ (e : Coord 3 → ℝ × Coord 2) := e.contDiff
  have himm : ∀ r, e r ∈ O → Function.Injective (mfderiv 𝓘(ℝ, Coord 3) I (q ∘ e) r) := by
    intro r hr
    rw [mfderiv_comp r ((hq (e r)).mdifferentiableAt (by simp))
      e.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, e.fderiv]
    exact (hOS _ hr).2.comp e.injective
  obtain ⟨ν, hν, hνs, hνi⟩ := exists_torusPush (X := Z) g P (W := e ⁻¹' O)
    (C := e ⁻¹' tsupport ρ) (hO.preimage e.continuous) (q := q ∘ e)
    ((hq.comp hes.contMDiff).contMDiffOn) (fun r hr => himm r hr) (fun r hr => (hOS _ hr).1)
    (e.toHomeomorph.isCompact_preimage.2 hρc) (preimage_mono hρO) (e.symm (1, 0)) (Z := Z₀)
    (Φ := fun z r i x => ρ (e r) • Φ z (e r) i x)
    (fun i γ W hW hWO hγ hl => by
      rintro ⟨z, r⟩ ⟨hz, hr⟩
      have h := hΦ i (fun p => γ (e.symm p)) z hz (e r) (hWO hr)
        ((hγ.contDiffAt (hW.mem_nhds (show e.symm (e r) ∈ W by simpa using hr))).comp (e r)
          e.symm.contDiff.contDiffAt)
        (by
          filter_upwards [e.symm.continuous.continuousAt.preimage_mem_nhds
            (hW.mem_nhds (show e.symm (e r) ∈ W by simpa using hr))] with p hp
          simpa using hl _ hp)
      refine ((hρ.contDiffAt.comp (z, r) (hes.contDiffAt.comp (z, r) contDiffAt_snd)).smul
        ((ContDiffAt.comp (f := fun s : Z × Coord 3 => (s.1, e s.2)) (z, r) h
          (contDiffAt_fst.prodMk (hes.contDiffAt.comp (z, r) contDiffAt_snd))).congr_of_eventuallyEq
            (Eventually.of_forall fun s => by simp))).contDiffWithinAt)
    (fun z hz r hr i x hx hix => by
      rw [star_smul, star_trivial, hskew z hz _ hr i x hx hix, smul_neg])
    (fun z hz r hr hrC i x _ _ => by
      rw [image_eq_zero_of_notMem_tsupport (show e r ∉ tsupport ρ from hrC)]
      exact zero_smul ℝ _)
  refine ⟨ν, hν, hνs, fun z hz i K hK hKreg hKinj b hb hb0 => ?_⟩
  set F : ℝ × Coord 2 → ℝ := fun p => ρ p * loopPairing (fun t => q (t, p.2)) (Φ z p) b p.1
  rw [hνi z hz i K hK hKreg hKinj b hb hb0 (fun r => F (e r)) fun r hr j γ hγ hl => ?_]
  · rw [he.setIntegral_preimage_emb e.toHomeomorph.measurableEmbedding F (tsupport ρ)]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => ?_
    simp [F, image_eq_zero_of_notMem_tsupport hp]
  · have hline : HasDerivAt (fun s : ℝ => e.symm (s, (e r).2)) (e.symm (1, 0)) (e r).1 :=
      e.symm.hasFDerivAt.comp_hasDerivAt _
        ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _))
    have hbase : e.symm ((e r).1, (e r).2) = r := e.symm_apply_apply r
    have hcomp : ContDiffAt ℝ 1 (fun s : ℝ => γ (e.symm (s, (e r).2))) (e r).1 :=
      ContDiffAt.comp (g := γ) (f := fun s : ℝ => e.symm (s, (e r).2)) (e r).1
        (show ContDiffAt ℝ 1 γ (e.symm ((e r).1, (e r).2)) by
          rw [hbase]; exact hγ.of_le (by simp))
        (e.symm.contDiff.comp (contDiff_id.prodMk contDiff_const)).contDiffAt
    have hlift : ∀ᶠ s in 𝓝 (e r).1, A.IsRegularPoint j (γ (e.symm (s, (e r).2))) ∧
        A.chart j (γ (e.symm (s, (e r).2))) = q (s, (e r).2) := by
      have ht : Tendsto (fun s : ℝ => e.symm (s, (e r).2)) (𝓝 (e r).1) (𝓝 r) := by
        simpa only [hbase] using hline.continuousAt.tendsto
      filter_upwards [ht.eventually hl] with s hs
      simpa using hs
    simp only [F]
    rw [loopPairing_eq hb (hcov z hz _ (hρO hr)) hcomp hlift]
    have hd : deriv (fun s : ℝ => γ (e.symm (s, (e r).2))) (e r).1 =
        fderiv ℝ γ r (e.symm (1, 0)) :=
      ((hγ.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq _ hline hbase.symm).deriv
    rw [hd, hbase, formPotential_apply, innerEnd_sum_right, Finset.mul_sum]
    simp only [innerEnd_smul_right, innerEnd_smul_left, mul_left_comm]

end GaugeAnalysis

end
