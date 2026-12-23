/-
Bounds of forms which see a window of an end.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.LimitsBefore
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.UniformSliceBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.Windows
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.LocalFormBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.SmallVector
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.SlowCutoff
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.UniformLimit

/-!
# Forms on windows of an end

A form on the connections over a cylinder is carried to the windows of an end.  On the solutions of
the linearised equation near a window it has one bound by the norms in `L²` near this window, for
all windows far out.  The connections need to be solutions before later and later times only.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.exists_eventually_enorm_le`: forms along a
  sequence of connections which converges.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.HasLimitsBefore.exists_enorm_le_window`:
  forms on windows.
-/

open scoped Manifold ContDiff Topology Quaternion ENNReal NNReal
open Set Manifold MeasureTheory Module Filter
open FurtherProofs.PropertyP (FormSpace selfDualForm)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {P : Perturbation F}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}
  {W : F.Ends N ε}

namespace QuaternionBundle.Ends

variable {k : κ} {R : ℝ}

/-- **Forms are bounded along solutions which converge** to a connection where the linearised
equation is onto. -/
theorem exists_eventually_enorm_le [T2Space M] [SigmaCompactSpace M] [Finite κ] (W : F.Ends N ε)
    (hE : finrank ℝ E = 4) {B : M → FormSpace} (hB : P.IsOntoAt B) {A : ℕ → M → FormSpace}
    (hA : ∀ n, F.IsConnection (A n))
    (hA0 : ∀ K, IsCompact K → ∀ᶠ n in hyperfilter ℕ, ∀ x ∈ K, P.equation (A n) x = 0)
    (hAB : ∀ K, IsCompact K → ∀ δ : ℝ, 0 < δ → ∀ᶠ n in hyperfilter ℕ, ∃ g ∈ F.gaugeGroup,
      ∀ x ∈ K, ‖F.gaugeTransform g (A n) x - B x‖ ≤ δ)
    {k : ℕ} {b : ℕ → Fin k → M → FormSpace} (hb : ∀ n j, F.IsConnection (b n j))
    (hb2 : ∀ n j, eLpNorm (b n j) 2 T.volume ≠ ⊤)
    (hbK : ∀ K, IsCompact K → ∃ C : ℝ≥0, ∀ᶠ n in hyperfilter ℕ, ∀ j,
      eLpNorm (b n j) 2 (T.volume.restrict K) ≤ C)
    (hb0 : ∀ K, IsCompact K → ∀ᶠ n in hyperfilter ℕ, ∀ j, ∀ x ∈ K,
      F.deformation (A n) (b n j) x + P.deriv (A n) (b n j) x = 0)
    {𝒟 : Set (M → FormSpace)} {Ω : SectionForm M FormSpace k} {Ω' : SectionForm M FormSpace (k + 1)}
    (hΩ : F.forms.IsExtDeriv 𝒟 Ω Ω') (hΩ' : F.IsBasic 𝒟 Ω)
    (h𝒟 : F.IsSolution P.toFun B → (∃ C, F.HasGap B C) → F.IsNeighbourhood 𝒟 B) :
    ∃ C : ℝ≥0, ∀ᶠ n in hyperfilter ℕ, ‖Ω (A n) (b n)‖ₑ ≤ C := by
  have h := W.isEndSystem
  obtain ⟨hBc, ⟨D, hD⟩, -⟩ := id hB
  obtain ⟨S, hS⟩ := h.exists_isSobolevPiece_univ
  obtain ⟨c, hc⟩ := h.exists_isCurvatureBound fun k => (W.toEnd k).isSliceBundle_imaginaryForms
  obtain ⟨χ, hχ⟩ := h.exists_isSlowCutoff
  obtain ⟨q, hq⟩ := hB.exists_hasDualBound (F.imaginaryForms.isEmbedded hS)
  have hs := Perturbation.isSolution_of_forall_norm_sub_le hBc hA hA0 hAB
  have hgap := hq.hasGap hBc
  obtain ⟨C, hC⟩ := P.exists_isSliceBound hc (F.imaginaryForms.isEmbedded hS) D P.bound q
  refine (hC B hD (fun i x => ?_) hgap).exists_eventually_enorm_le hE hχ h.isExhaustion hs
    (tendsto_natCast_atTop_atTop.mono_left Nat.hyperfilter_le_atTop) hA hA0 hAB hb hb2 hbK hb0 hΩ
      hΩ' (h𝒟 hs ⟨q, hgap⟩)
  have h1 : ‖F.selfDualCurvature B i x‖ ≤ ‖selfDualForm (F.selfDualCurvature B) x‖ :=
    PiLp.norm_apply_le (selfDualForm (F.selfDualCurvature B) x) i.succ
  rw [eq_neg_of_add_eq_zero_left (congrFun (Perturbation.isSolution_iff.1 hs).2 x), norm_neg] at h1
  exact h1.trans (NNReal.coe_le_coe.2 (enorm_le_coe.1 (P.enorm_le x hBc)))

/-- **Forms which see a window of an end** have one bound at the solutions up to later and later
times.  The vectors need to solve the linearised equation near the window only. -/
theorem HasLimitsBefore.exists_enorm_le_window {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {Z : Set κ} {b : ι → ℝ} {K : ι → Set (M → FormSpace)}
    (hK : W.HasLimitsBefore l P Z b K) (hE' : finrank ℝ E' = 3)
    (hP : (W.toEnd k).IsSliceTermAfter P.toFun R) {q : ℕ}
    {𝒟 : Set (ℝ × (N k).Slice → FormSpace)} {Ψ : SectionForm (ℝ × (N k).Slice) FormSpace q}
    {Ψ' : SectionForm (ℝ × (N k).Slice) FormSpace (q + 1)}
    (hΨ : (N k).bundle.cylinder.forms.IsExtDeriv 𝒟 Ψ Ψ') (hΨ' : (N k).bundle.cylinder.IsBasic 𝒟 Ψ)
    (h𝒟 : ∀ B, (N k).bundle.cylinder.IsSolution (N k).perturbation.toFun B →
      (∃ C, (N k).bundle.cylinder.HasGap B C) → (N k).bundle.cylinder.IsNeighbourhood 𝒟 B) :
    ∃ D : ℕ, ∀ᶠ i in l, ∀ A ∈ K i, ∀ t : ℝ, D ≤ t → (k ∈ Z → t + D ≤ b i) →
      ∀ C, (N k).bundle.cylinder.IsConnection C → W.IsWindow k t D A C →
        ∀ c : Fin q → ℝ × (N k).Slice → FormSpace, (∀ j, (N k).IsTangentOn C D (c j)) →
          ‖Ψ C c‖ₑ ≤ D * ∏ j, eLpNorm (c j) 2
            ((N k).frame.cylinder.volume.restrict {p : ℝ × (N k).Slice | |p.1| ≤ D}) := by
  by_contra! h
  -- a sequence of vectors of norm at most one with large values
  have h1 (n : ℕ) : ∃ᶠ i in l, ∃ A ∈ K i, ∃ t : ℝ, n ≤ t ∧ (k ∈ Z → t + n ≤ b i) ∧
      ∃ C, (N k).bundle.cylinder.IsConnection C ∧ W.IsWindow k t n A C ∧
        ∃ c : Fin q → ℝ × (N k).Slice → FormSpace, (∀ j, (N k).IsTangentOn C n (c j)) ∧
          (∀ j, eLpNorm (c j) 2
            ((N k).frame.cylinder.volume.restrict {p : ℝ × (N k).Slice | |p.1| ≤ n}) ≤ 1) ∧
              n < ‖Ψ C c‖ₑ := by
    refine (h n).mono fun i ⟨A, hA, t, ht, htb, C, hC, hCA, c, hc, hn⟩ =>
      ⟨A, hA, t, ht, htb, C, hC, hCA, ?_⟩
    by_contra! h'
    refine hn.not_ge ?_
    have h2 := enorm_alternating_le_of_le_one (Ψ C) (S := {c | (N k).IsTangentOn C n c}) (B := n)
      (fun r a ha => ha.const_smul hC r) (fun r a => eLpNorm_const_smul r a 2 _)
      (fun a ha => ne_top_of_le_ne_top ha.eLpNorm_ne_top
        (eLpNorm_mono_measure _ Measure.restrict_le_self))
      (fun v hv hv1 => by simpa using h' v hv hv1) hc
    simpa using h2
  obtain ⟨i, hi, h2⟩ := exists_seq_of_frequently h1
  choose A hA t ht htb C hC hCA c hc hc1 hcn using h2
  have hn : Tendsto (Nat.cast : ℕ → ℝ) (hyperfilter ℕ) atTop :=
    tendsto_natCast_atTop_atTop.mono_left Nat.hyperfilter_le_atTop
  have htt : Tendsto t (hyperfilter ℕ) atTop := tendsto_atTop_mono ht hn
  obtain ⟨B, hB, hAB⟩ := hK.exists_limit_far hi hA htt fun hk =>
    tendsto_atTop_mono (fun n => le_sub_iff_add_le'.2 (htb n hk)) hn
  have hU {L : Set (ℝ × (N k).Slice)} (hL : IsCompact L) : ∃ m : ℕ, ∀ p ∈ L, |p.1| < m := by
    obtain ⟨m, hm⟩ := hL.bddAbove_image (f := fun p => |p.1|) (by fun_prop)
    obtain ⟨m', hm'⟩ := exists_nat_gt m
    exact ⟨m', fun x hx => (hm (mem_image_of_mem _ hx)).trans_lt hm'⟩
  have hC' := (N k).cylinder.exists_eventually_enorm_le
    (by rw [finrank_prod, finrank_self, hE']) hB hC (fun L hL => ?_) (fun L hL δ hδ => ?_)
    (fun n j => (hc n j).isConnection) (fun n j => (hc n j).eLpNorm_ne_top) (fun L hL => ?_)
    (fun L hL => ?_) hΨ hΨ' (h𝒟 B)
  · obtain ⟨C', hC'⟩ := hC'
    obtain ⟨n, h2, h3⟩ := (hC'.and (Nat.hyperfilter_le_atTop (eventually_ge_atTop ⌈C'⌉₊))).exists
    refine (hcn n).not_ge (h2.trans ?_)
    exact_mod_cast (Nat.le_ceil C').trans (Nat.cast_le.2 h3)
  · obtain ⟨m, hm⟩ := hU hL
    filter_upwards [hn.eventually_ge_atTop (m : ℝ), htt.eventually_ge_atTop (max R 0 + m)] with
      n hnm htm p hp
    rw [((hCA n).mono hnm).equation_eq hP htm (hK.isConnection (hA n)) (hm p hp)]
    refine hK.equation_eq_zero (hA n) _ (W.piece_subset_beforeOn (fun hk s hs => ?_)
      (windowMap_mem_piece (hm p hp) (by linarith [le_max_right R 0])))
    linarith [hs.2, htb n hk]
  · obtain ⟨m, hm⟩ := hU hL
    filter_upwards [hAB m δ hδ, hn.eventually_ge_atTop (m : ℝ)] with n ⟨u, hu, h⟩ hnm
    refine ⟨u, hu, fun p hp => le_of_eq_of_le (congrArg (‖· - B p‖) (PiLp.ext fun i => ?_))
      (h p (hm p hp).le)⟩
    rw [gaugeTransform_apply, gaugeTransform_apply, hCA n p ((hm p hp).le.trans hnm)]
  · obtain ⟨m, hm⟩ := hU hL
    refine ⟨1, (hn.eventually_ge_atTop (m : ℝ)).mono fun n hnm j => ?_⟩
    exact (eLpNorm_mono_measure _ (Measure.restrict_mono
      (fun p hp => (hm p hp).le.trans hnm) le_rfl)).trans (hc1 n j)
  · obtain ⟨m, hm⟩ := hU hL
    exact (hn.eventually_ge_atTop (m : ℝ)).mono fun n hnm j p hp =>
      (hc n j).deformation_add_deriv p ((hm p hp).le.trans hnm)

end QuaternionBundle.Ends

end FurtherProofs.InstantonKnot
