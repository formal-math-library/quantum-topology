/-
Functions on an orbifold which are zero near a point, one outside a small set, and nearly constant
in the mean.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.ScaledCutoff
import Canon.Lemmas.FurtherProofs.Orbifold.Compactness.Cut
import Canon.Lemmas.FurtherProofs.Orbifold.FibreSum
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FrameDeriv

/-!
# Small cut-offs over orbifolds

On a four-dimensional orbifold there are functions which are zero near a given point, one outside a
small set, and whose derivative is small in the mean: points have capacity zero.  Such a function is
the average over the moves of one on the manifold over the orbifold.

## Main results

* `FurtherProofs.Orbifold.MetricFrame.norm_frameDeriv_comp_move_le`: the derivative of a function
  which is carried by a move.
* `FurtherProofs.Orbifold.MetricFrame.exists_mean`: means of functions over the moves.
* `FurtherProofs.Orbifold.MetricFrame.exists_small_cutoff`: small cut-offs.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.Orbifold.MetricFrame

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]

/-- **The derivative of a function which is carried by a move.** -/
theorem norm_frameDeriv_comp_move_le {n : ℕ} (T : MetricFrame I X n) {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {ψ : Cover I X → V} {m : Move I X} {y : Cover I X}
    (hy : y ∈ (move m).source) (hψ : MDifferentiableAt I 𝓘(ℝ, V) ψ (move m y)) (i : Fin n) :
    ‖Manifold.frameDeriv T.cover.frame i (fun z => ψ (move m z)) y‖ ≤
      n * ∑ j, ‖Manifold.frameDeriv T.cover.frame j ψ (move m y)‖ := by
  set k := T.cover.index y
  have hk := T.cover.mem_source_index y
  have h1 : mfderiv I I (move m) y (T.cover.frame i y) =
      ∑ a, T.cover.turn k y a i • T.cover.gauge (T.carry m k) a (move m y) := by
    rw [T.cover.frame_eq_sum_gauge k i y, map_sum]
    exact Finset.sum_congr rfl fun a _ => (map_smul _ _ _).trans
      (congrArg (fun v : TangentSpace I (move m y) => T.cover.turn k y a i • v)
        (T.mfderiv_gauge a hy hk))
  have h2 : Manifold.frameDeriv T.cover.frame i (fun z => ψ (move m z)) y = ∑ a,
      T.cover.turn k y a i • ∑ j, T.cover.turn (T.carry m k) (move m y) a j •
        Manifold.frameDeriv T.cover.frame j ψ (move m y) := by
    have h3 : Manifold.frameDeriv T.cover.frame i (fun z => ψ (move m z)) y =
        mfderiv I 𝓘(ℝ, V) ψ (move m y) (mfderiv I I (move m) y (T.cover.frame i y)) := by
      rw [Manifold.frameDeriv, show (fun z => ψ (move m z)) = ψ ∘ move m from rfl,
        mfderiv_comp y hψ (((contMDiffOn_move m).contMDiffAt
          ((move m).open_source.mem_nhds hy)).mdifferentiableAt (by simp))]
      rfl
    rw [h3, h1, map_sum]
    refine Finset.sum_congr rfl fun a _ => (map_smul _ _ _).trans (congrArg _ ?_)
    exact (map_sum _ _ _).trans (Finset.sum_congr rfl fun j _ => map_smul _ _ _)
  have h4 (k : T.cover.Index) (x : Cover I X) (a b : Fin n) (v : V) :
      ‖T.cover.turn k x a b • v‖ ≤ ‖v‖ := by
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (T.cover.abs_turn_le_one k x a b)
  rw [h2]
  refine (norm_sum_le_of_le _ fun a _ => (h4 _ _ _ _ _).trans
    (norm_sum_le_of_le _ fun j _ => h4 _ _ _ _ _)).trans_eq ?_
  simp

/-- **The mean of a function with small support** over the moves. -/
theorem exists_mean [T2Space X] [I.Boundaryless] {n : ℕ} (T : MetricFrame I X n)
    {W : Set (Cover I X)} {s : Finset (Move I X)} (h : IsUniformized W s) {ψ : Cover I X → ℝ}
    (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (hcs : HasCompactSupport ψ) (hW : tsupport ψ ⊆ W)
    {S : Set (Cover I X)} {c : ℝ} (hc : 0 ≤ c)
    (hd : ∀ u i, |Manifold.frameDeriv T.cover.frame i ψ u| ≤ S.indicator (fun _ => c) u) :
    ∃ f : X → ℝ, IsSmoothFunction I f ∧
      (∀ u ∈ W, f (proj u) = (s.card : ℝ)⁻¹ * ∑ m ∈ s, ψ (move m u)) ∧
      Function.support f ⊆ proj '' Function.support ψ ∧
      ∀ x i, |T.frameDeriv i f x| ≤ (proj '' S).indicator (fun _ => n ^ 2 * c) x := by
  obtain ⟨g, hg, hgW, hgs⟩ := h.exists_sum hψ hcs hW
  have hf : IsSmoothFunction I fun x => (s.card : ℝ)⁻¹ * g x := contMDiff_const.mul hg
  have hfs : (Function.support fun x => (s.card : ℝ)⁻¹ * g x) ⊆ proj '' Function.support ψ :=
    (Function.support_mul_subset_right _ _).trans hgs
  refine ⟨_, hf, fun u hu => by rw [hgW u hu], hfs, fun x i => ?_⟩
  by_cases hx : ∃ u ∈ W, proj u = x
  · obtain ⟨u, hu, rfl⟩ := hx
    have hs0 : (s.card : ℝ) ≠ 0 := by
      obtain ⟨m, hm, -⟩ := h.surjOn hu ⟨hu, rfl⟩
      exact Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem hm)
    have h1 : (fun x => (s.card : ℝ)⁻¹ * g x) ∘ proj =ᶠ[𝓝 u]
        fun v => ∑ m ∈ s, (s.card : ℝ)⁻¹ • ψ (move m v) := by
      filter_upwards [h.isOpen.mem_nhds hu] with v hv
      rw [Function.comp_apply, hgW v hv, Finset.mul_sum]
      rfl
    have h2 (m) (hm : m ∈ s) : MDifferentiableAt I 𝓘(ℝ) (fun v => ψ (move m v)) u :=
      ((hψ _).comp u ((contMDiffOn_move m).contMDiffAt
        ((move m).open_source.mem_nhds (h.subset_source hm hu)))).mdifferentiableAt (by simp)
    have h3 : T.frameDeriv i (fun x => (s.card : ℝ)⁻¹ * g x) (proj u) = ∑ m ∈ s,
        (s.card : ℝ)⁻¹ • Manifold.frameDeriv T.cover.frame i (fun v => ψ (move m v)) u := by
      have h4 := MetricBundle.IsDiffAt.deriv_proj (F := MetricBundle.trivial T ℝ)
        (f := fun x => (s.card : ℝ)⁻¹ * g x) (y := u) (hf.isDiffFunctionAt _) i
      rw [MetricBundle.deriv_trivial, MetricBundle.trivial_cover,
        InstantonKnot.MetricBundle.deriv_trivial] at h4
      have h5 : Manifold.frameDeriv T.cover.frame i ((fun x => (s.card : ℝ)⁻¹ * g x) ∘ proj) u =
          Manifold.frameDeriv T.cover.frame i
            (fun v => ∑ m ∈ s, (s.card : ℝ)⁻¹ • ψ (move m v)) u := by
        rw [Manifold.frameDeriv, h1.mfderiv_eq]
        rfl
      rw [← h4, h5]
      refine (Manifold.frameDeriv_finsetSum _ _ s (f := fun m v => (s.card : ℝ)⁻¹ • ψ (move m v))
        fun m hm => (h2 m hm).const_smul _).trans ?_
      exact Finset.sum_congr rfl fun m hm => Manifold.frameDeriv_clm_apply _ _
        ((s.card : ℝ)⁻¹ • ContinuousLinearMap.id ℝ ℝ) (h2 m hm)
    have h4 (m) (hm : m ∈ s) : |Manifold.frameDeriv T.cover.frame i (fun v => ψ (move m v)) u| ≤
        (proj '' S).indicator (fun _ => n ^ 2 * c) (proj u) := by
      refine (T.norm_frameDeriv_comp_move_le (h.subset_source hm hu)
        (hψ.mdifferentiable (by simp) _) i).trans ?_
      have h5 : S.indicator (fun _ => c) (move m u) ≤
          (proj '' S).indicator (fun _ => c) (proj u) := by
        by_cases hmu : move m u ∈ S
        · have h6 : proj u ∈ proj '' S := ⟨move m u, hmu, proj_move m (h.subset_source hm hu)⟩
          rw [indicator_of_mem hmu, indicator_of_mem h6]
        · rw [indicator_of_notMem hmu]
          exact indicator_nonneg (fun _ _ => hc) _
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => (hd _ j).trans h5)
        (by positivity)).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, ← sq]
      by_cases h6 : proj u ∈ proj '' S
      · rw [indicator_of_mem h6, indicator_of_mem h6]
      · rw [indicator_of_notMem h6, indicator_of_notMem h6, mul_zero]
    rw [h3]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun m hm => ?_).trans_eq
      (?_ : ∑ m ∈ s, (s.card : ℝ)⁻¹ * (proj '' S).indicator (fun _ => n ^ 2 * c) (proj u) = _))
    · rw [smul_eq_mul, abs_mul, abs_inv, Nat.abs_cast]
      exact mul_le_mul_of_nonneg_left (h4 m hm) (by positivity)
    · rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hs0, one_mul]
  · have h1 : IsClosed (proj '' tsupport ψ : Set X) :=
      (hcs.isCompact.image continuous_proj).isClosed
    have h2 : (fun x => (s.card : ℝ)⁻¹ * g x) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [h1.isOpen_compl.mem_nhds fun ⟨u, hu, hux⟩ => hx ⟨u, hW hu, hux⟩] with z hz
      exact Function.notMem_support.1 fun hz' => hz (image_mono subset_closure (hfs hz'))
    rw [T.frameDeriv_congr i h2, T.frameDeriv_fun_const, abs_zero]
    exact indicator_nonneg (fun _ _ => by positivity) _

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X]
  (T : MetricFrame I X 4)

/-- **Small cut-offs** near a point. -/
theorem exists_small_cutoff [T2Space X] [I.Boundaryless] {x : X} {N : Set X} (hN : N ∈ 𝓝 x)
    {ε : ℝ≥0∞}
    (hε : 0 < ε) :
    ∃ (Y : X → ℝ) (S : Set X) (c : ℝ), IsSmoothFunction I Y ∧ Y =ᶠ[𝓝 x] 0 ∧ MeasurableSet S ∧
      S ⊆ N ∧ (∀ y ∉ S, Y y = 1) ∧ 1 ≤ c ∧
      (∀ y i, |T.frameDeriv i Y y| ≤ S.indicator (fun _ => c) y) ∧
      ∀ p ∈ errorExponents, eLpNorm (S.indicator fun _ => c) p T.volume ≤ ε := by
  have : LocallyCompactSpace (Cover I X) := Manifold.locallyCompact_of_finiteDimensional I
  have hN' : proj ⁻¹' N ∈ 𝓝 (lift x : Cover I X) :=
    continuous_proj.continuousAt.preimage_mem_nhds (by rwa [proj_lift])
  obtain ⟨W, s, hx, hWN, h, hs⟩ := exists_isUniformized_centred hN'
  obtain ⟨K, hK, hKW, hKc⟩ := local_compact_nhds (h.isOpen.mem_nhds hx)
  obtain ⟨Z, S, c, hZ, hZ0, hS, hSK, hZ1, hc, hZd, hZε⟩ :=
    T.cover.exists_cutoff_eLpNorm_le hK (ENNReal.div_pos hε.ne' (ENNReal.ofNat_ne_top (n := 16)))
  -- the mean over the moves
  have hψ : ContMDiff I 𝓘(ℝ) ∞ fun u => 1 - Z u := contMDiff_const.sub hZ
  have hψS : Function.support (fun u => 1 - Z u) ⊆ S := fun u hu => by
    by_contra hn
    exact hu (sub_eq_zero.2 (hZ1 u hn).symm)
  have hψK : tsupport (fun u => 1 - Z u) ⊆ K := closure_minimal (hψS.trans hSK) hKc.isClosed
  have hψd (u : Cover I X) (i : Fin 4) :
      |Manifold.frameDeriv T.cover.frame i (fun u => 1 - Z u) u| ≤ S.indicator (fun _ => c) u := by
    have h1 := Manifold.frameDeriv_fun_add T.cover.frame i (f := fun u => 1 - Z u) (g := Z) (x := u)
      (hψ.mdifferentiable (by simp) _) (hZ.mdifferentiable (by simp) _)
    simp only [sub_add_cancel, Manifold.frameDeriv_fun_const] at h1
    rw [eq_neg_of_add_eq_zero_left h1.symm, abs_neg]
    exact hZd u i
  obtain ⟨f, hf, hfW, hfS, hfd⟩ := T.exists_mean h hψ
    (hKc.of_isClosed_subset (isClosed_tsupport _) hψK) (hψK.trans hKW) (by linarith) hψd
  have hs0 : (s.card : ℝ) ≠ 0 := by
    obtain ⟨m, hm, -⟩ := h.surjOn hx ⟨hx, rfl⟩
    exact Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem hm)
  have hYs : IsSmoothFunction I fun y => 1 - f y := contMDiff_const.sub hf
  refine ⟨fun y => 1 - f y, proj '' S, 16 * c, hYs, ?_, (isOpenMap_proj S hS).measurableSet, ?_,
    fun y hy => sub_eq_self.2 (Function.notMem_support.1 fun hy' => hy (image_mono hψS (hfS hy'))),
    by linarith, fun y i => ?_, fun p hp => ?_⟩
  · rw [← proj_lift (I := I) x, ← map_proj_nhds]
    refine eventually_map.2 ?_
    have h1 : ∀ᶠ u in 𝓝 (lift x : Cover I X), ∀ m ∈ s, Z (move m u) = 0 :=
      (eventually_all_finset s).2 fun m hm => by
        have h2 := ((move m).continuousAt (h.subset_source hm hx)).tendsto
        rw [hs m hm] at h2
        exact h2.eventually hZ0
    filter_upwards [h.isOpen.mem_nhds hx, h1] with u hu hu'
    rw [hfW u hu, Finset.sum_congr rfl fun m hm => by rw [hu' m hm, sub_zero], Finset.sum_const,
      nsmul_one, inv_mul_cancel₀ hs0, sub_self, Pi.zero_apply]
  · rintro _ ⟨u, hu, rfl⟩
    exact hWN (hKW (hSK hu))
  · have h1 := T.frameDeriv_fun_add i (f := fun y => 1 - f y) (g := f) (x := y)
      (hYs.isDiffFunctionAt _) (hf.isDiffFunctionAt _)
    simp only [sub_add_cancel, T.frameDeriv_fun_const] at h1
    rw [eq_neg_of_add_eq_zero_left h1.symm, abs_neg]
    exact (hfd y i).trans_eq (by norm_num)
  · have hp1 := one_le_and_ne_top hp
    have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1.1).ne'
    have h1 := hZε p hp1.1 (le_of_mem_errorExponents hp)
    rw [eLpNorm_indicator_const hS.measurableSet hp0 hp1.2] at h1
    rw [eLpNorm_indicator_const (isOpenMap_proj S hS).measurableSet hp0 hp1.2, enorm_mul, mul_assoc]
    refine le_trans ?_ (ENNReal.mul_div_le (a := OfNat.ofNat 16) (b := ε))
    refine mul_le_mul' (le_of_eq ?_) (le_trans ?_ h1)
    · rw [Real.enorm_of_nonneg (by norm_num), ENNReal.ofReal_ofNat]
    · gcongr
      exact T.volume_image_le hS.measurableSet (isOpenMap_proj S hS).measurableSet

end FurtherProofs.Orbifold.MetricFrame
