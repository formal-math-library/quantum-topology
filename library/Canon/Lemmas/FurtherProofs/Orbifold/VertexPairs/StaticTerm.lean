/-
Perturbations which are the same at all times on a part of a four-orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Components.Averages
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Cylinder
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.TermSupport
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.CarriedPerturbation
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.CompactCutoff
import Canon.Lemmas.FurtherProofs.Orbifold.SecondOrder.SmallerSupport

/-!
# Perturbations which are the same at all times

A four-orbifold with ends contains the product of the line and an open set `O` of a slice, for all
times.  The perturbation of the slice only depends on the connection on a closed set in `O`.  Then
it is a perturbation on the four-orbifold, which is the same at all times.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_staticTerm`: the perturbation.
-/

open scoped Manifold ContDiff Topology Quaternion ENNReal NNReal
open Set Filter Manifold MeasureTheory
open FurtherProofs.InstantonKnot (headForm timeSlice)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} {N' : κ → SliceDatum J} {ε : κ → ℝ}
  (W : F.Ends N' ε) {N : SliceDatum J} {j : OpenPartialHomeomorph (ℝ × N.Slice) M}
  {O K : Set N.Slice} {c : ℝ} (hO : j.source = univ ×ˢ O) (hK : IsClosed K) (hKO : K ⊆ O)
  (hτ : ∀ t, c ≤ |t| → ∀ y ∈ O, W.time (j (t, y)) = |t| - c)
include hO hK hKO hτ

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- Closed sets of the slice, for all times, have closed images. -/
theorem QuaternionBundle.Ends.isClosed_image_univ_prod [T2Space M] :
    IsClosed (j '' univ ×ˢ K) := by
  have hc : Continuous W.time := W.isEndSystem.contMDiff.continuous
  refine isClosed_of_closure_subset fun x hx => ?_
  have h1 : x ∈ closure ({y | W.time y < W.time x + 1} ∩ j '' univ ×ˢ K) :=
    (isOpen_lt hc continuous_const).inter_closure ⟨lt_add_one (W.time x), hx⟩
  have h2 : IsCompact (j '' Icc (-(|c| + |W.time x| + 1)) (|c| + |W.time x| + 1) ×ˢ K) :=
    (isCompact_Icc.prod hK.isCompact).image_of_continuousOn
      (j.continuousOn.mono fun p hp => hO.ge ⟨mem_univ _, hKO hp.2⟩)
  refine image_mono (prod_mono_left (subset_univ _)) (closure_minimal ?_ h2.isClosed h1)
  rintro _ ⟨hy, ⟨t, y⟩, ⟨-, hyK⟩, rfl⟩
  refine mem_image_of_mem j ⟨abs_le.1 ?_, hyK⟩
  have h3 := abs_nonneg c
  have h4 := abs_nonneg (W.time x)
  rcases le_total c |t| with ht | ht
  · have h5 := hτ t ht y (hKO hyK)
    have h6 : W.time (j (t, y)) < W.time x + 1 := hy
    have h7 := le_abs_self c
    have h8 := le_abs_self (W.time x)
    linarith
  · have h7 := le_abs_self c
    linarith

variable [J.Boundaryless] [T2Space M]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- **A cut-off** on both orbifolds, which is one near the set `K` for all times. -/
private theorem exists_isSharedCutoff (hj : N.frame.cylinder.IsIdentification T j) :
    ∃ δ χ χ', N.frame.cylinder.IsSharedCutoff T j δ χ χ' ∧ ∀ p ∈ univ ×ˢ K, χ =ᶠ[𝓝 p] 1 := by
  have hO' : IsOpen O := by
    have h1 := j.open_source.preimage (Continuous.prodMk_right (0 : ℝ))
    rwa [hO, mk_preimage_prod_right (mem_univ _)] at h1
  obtain ⟨L, hL, hKL, hLO⟩ := exists_compact_between hK.isCompact hO' hKO
  obtain ⟨θ, hθ, h1, h0, hθ'⟩ := exists_isSmoothFunction_one_nhds J hK hKL
  have hs : IsSmoothFunction (𝓘(ℝ, ℝ).prod J) fun p : ℝ × N.Slice => θ p.2 :=
    ContMDiff.comp (g := θ ∘ OrbifoldSpace.proj) hθ contMDiff_snd
  have ht : tsupport θ ⊆ O := (closure_minimal (fun y (hy : θ y ≠ 0) => by_contra fun h =>
    hy (h0 y h)) hL.isClosed).trans hLO
  have ht' : tsupport (fun p : ℝ × N.Slice => θ p.2) = univ ×ˢ tsupport θ :=
    (isOpenMap_snd.preimage_closure_eq_closure_preimage continuous_snd
      (Function.support θ)).symm.trans univ_prod.symm
  obtain ⟨D, hD⟩ := (MetricBundle.isBoundedCutoff_of_hasCompactSupport N.frame hθ
    (HasCompactSupport.of_compactSpace θ)).exists_bound
  obtain ⟨χ', hχ'⟩ := hj.exists_isSharedCutoff_of_isClosed
    (δ := √3 * |D|) hs (ht'.trans_subset (hO ▸ prod_mono_right ht))
    (ht' ▸ W.isClosed_image_univ_prod hO (isClosed_tsupport θ) ht hτ)
    (fun p => abs_le.2 ⟨by linarith [(hθ' p.2).1], (hθ' p.2).2⟩) (by positivity) fun p => by
      rw [Fin.sum_univ_succ, N.frame.frameDeriv_cylinder_zero (hs.isDiffFunctionAt p),
        deriv_const p.1 (θ p.2), mul_pow, Real.sq_sqrt (by norm_num), sq_abs]
      simp only [N.frame.frameDeriv_cylinder_succ _ (hs.isDiffFunctionAt p)]
      rw [zero_pow two_ne_zero, zero_add]
      refine (Finset.sum_le_card_nsmul _ _ (D ^ 2) fun i _ => ?_).trans_eq (by simp)
      exact sq_le_sq.2 (((hD p.2).2 i).trans (le_abs_self D))
  refine ⟨_, _, χ', hχ', fun p hp => ?_⟩
  exact continuous_snd.continuousAt.eventually (eventually_nhdsSet_iff_forall.1 h1 p.2 hp.2)

variable [I.Boundaryless]

/-- **The perturbation of a slice which is the same at all times**, on a four-orbifold which
contains a part of the slice for all times. -/
theorem QuaternionBundle.Ends.exists_staticTerm
    (hj : N.bundle.toMetricBundle.cylinder.IsIdentification F.toMetricBundle j)
    (hN : DependsOn N.term.majorant.toFun K) :
    ∃ P : Perturbation F, P.support = j '' univ ×ˢ K ∧
      DependsOn P.majorant.toFun (j '' univ ×ˢ K) ∧
      (∃ R, P.IsLocalOver fun x => max R (W.time x)) ∧
      ∀ A B, F.IsConnection A → N.bundle.cylinder.IsConnection B →
        (∀ p ∈ univ ×ˢ K, B p = A (j p)) → ∀ p ∈ j.source,
          P.toFun A (j p) = N.perturbation.toFun B p := by
  obtain ⟨δ, χ, χ', hχ, h1⟩ := exists_isSharedCutoff W hO hK hKO hτ hj.toIsIdentification
  obtain ⟨Q, hQC, hQJ, hQA, -⟩ := N.perturbation.exists_support_eq (C := univ ×ˢ K)
    fun A hA p hp => by
      refine (N.term.perturbation_toFun _ _ _ _).trans ?_
      rw [N.term.toFun_eq_zero_of_notMem hK hN (hA.isConnectionPath_timeSlice.isConnection p.1)
        fun h => hp ⟨mem_univ _, h⟩, map_zero, smul_zero]
  obtain ⟨k, -, -, hk⟩ := N.term.exists_majorant_eq (φ := fun _ => 1) contDiff_const fun k =>
    ⟨1, fun t => by rw [iteratedDeriv_const]; split_ifs <;> simp⟩
  have hJ {f g : ℝ × N.Slice → ℝ≥0∞} {p} (hfg : ∀ y ∈ K, f (p.1, y) = g (p.1, y)) :
      Q.majorant.toFun f p = Q.majorant.toFun g p := by
    rw [hQJ]
    refine (hk f p).trans (Eq.trans ?_ (hk g p).symm)
    exact congrArg ((k : ℝ≥0∞) * ·) (indicator_eq_indicator Iff.rfl (congrFun (hN hfg) p.2))
  have hC : IsClosed ((univ : Set ℝ) ×ˢ K) := isClosed_univ.prod hK
  obtain ⟨P, hP, hPJ, hPA⟩ := hχ.exists_perturbation (F' := N.bundle.cylinder) (Q := Q)
    (C := univ ×ˢ K) h1 hj (fun f g hfg p hp => hJ fun y hy => hfg ⟨mem_univ _, hy⟩) hC hQC.le
  have hj' {p : ℝ × N.Slice} (hp : p ∈ univ ×ˢ K) : p ∈ j.source := hO.ge ⟨hp.1, hKO hp.2⟩
  refine ⟨P, hP, fun f g hfg => ?_, ?_, fun A B hA hB hAB p hp => ?_⟩
  · rw [hPJ, hPJ, show _ = _ from indicator_congr (f := f ∘ j)
      (g := g ∘ j) fun p hp => hfg _ (mem_image_of_mem j hp)]
  · obtain ⟨R, hR⟩ := ((isCompact_Icc.prod hK.isCompact).image_of_continuousOn
      (j.continuousOn.mono fun p hp => hj' ⟨mem_univ _, hp.2⟩)).bddAbove_image
        (f := W.time) W.isEndSystem.contMDiff.continuous.continuousOn
    refine ⟨R, fun f g x hfg => ?_⟩
    rw [hPJ, hPJ]
    by_cases hx : x ∈ j '' univ ×ˢ K
    · rw [indicator_of_mem hx, indicator_of_mem hx]
      obtain ⟨⟨t, z⟩, hz, rfl⟩ := hx
      rw [j.left_inv (hj' hz)]
      refine hJ fun y hy => indicator_eq_indicator Iff.rfl (hfg _ ?_)
      rcases le_total c |t| with ht | ht
      · exact congrArg (max R) ((hτ t ht y (hKO hy)).trans (hτ t ht z (hKO hz.2)).symm)
      · have h2 {y} (hy : y ∈ K) : max R (W.time (j (t, y))) = R :=
          max_eq_left (hR ⟨_, ⟨(t, y), ⟨abs_le.1 ht, hy⟩, rfl⟩, rfl⟩)
        exact (h2 hy).trans (h2 hz.2).symm
    · rw [indicator_of_notMem hx, indicator_of_notMem hx]
  · have hA' : N.bundle.cylinder.IsConnection fun p => χ p • A (j p) :=
      ⟨hχ.isSmooth_smul_comp hj.forms hA.1, fun p i => by
        show (χ p • A (j p) i).re = 0
        rw [Quaternion.re_smul, hA.2, smul_zero]⟩
    rw [hPA, indicator_of_mem (j.map_source hp), j.left_inv hp, hQA _ hA']
    refine congrArg (fun b : N.Slice → _ => (1 : ℝ) • headForm 3 ℍ[ℝ] (b p.2)) ?_
    refine N.term.toFun_congr_of_dependsOn hN (hA'.isConnectionPath_timeSlice.isConnection p.1)
      (hB.isConnectionPath_timeSlice.isConnection p.1) fun y hy => PiLp.ext fun i => ?_
    have h2 : χ (p.1, y) • A (j (p.1, y)) = B (p.1, y) := by
      rw [(h1 (p.1, y) ⟨mem_univ _, hy⟩).eq_of_nhds, Pi.one_apply, one_smul,
        hAB (p.1, y) ⟨mem_univ _, hy⟩]
    exact congrArg (fun a : FormSpace => a i.succ) h2

end FurtherProofs.Orbifold
