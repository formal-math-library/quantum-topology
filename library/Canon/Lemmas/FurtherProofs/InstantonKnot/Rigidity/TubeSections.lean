/-
Sections over a four-manifold which are given in the coordinates of a flat tube.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.OrderSize
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.TubeVolume

/-!
# Sections in the coordinates of a tube

A function of the coordinates of a flat tube which has the period of the tube and vanishes off a
shell gives a self-dual two-form on the manifold.  It is smooth, and its covariant derivatives are
bounded by the derivatives of the function.

## Main definitions

* `FurtherProofs.InstantonKnot.IsShellFunction`: the functions.
* `FurtherProofs.InstantonKnot.FlatTube.spread`: the two-forms.

## Main results

* `FurtherProofs.InstantonKnot.FlatTube.isSmooth_spread`: smoothness.
* `FurtherProofs.InstantonKnot.FlatTube.values_read_spread`: the two-form in the gauge.
* `FurtherProofs.InstantonKnot.FlatTube.enorm_spread_le`: the size.
* `FurtherProofs.InstantonKnot.FlatTube.exists_orderSize_spread_le`: the covariant derivatives.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- A smooth function of the coordinates of a tube which has the period `ℓ` and vanishes outside the
distances between `R / 2` and `R` from the axis. -/
structure IsShellFunction (ℓ σ ρ R : ℝ) (h : ℝ × EuclideanSpace ℝ (Fin 3) → ℍ[ℝ]) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ h (tubeDomain σ ρ)
  add_period {v : ℝ × EuclideanSpace ℝ (Fin 3)} (n : ℤ) : v ∈ tubeDomain σ ρ →
    h (v.1 + n * ℓ, v.2) = h v
  eq_zero {v : ℝ × EuclideanSpace ℝ (Fin 3)} : v ∈ tubeDomain σ ρ →
    ¬ (R / 2 ≤ ‖v.2‖ ∧ ‖v.2‖ ≤ R) → h v = 0

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : MetricFrame I M 4} {ℓ c σ ρ R : ℝ}

namespace FlatTube

variable (U : FlatTube T ℓ c σ ρ) (F : QuaternionBundle T)
  {h : ℝ × EuclideanSpace ℝ (Fin 3) → ℍ[ℝ]} {v : ℝ × EuclideanSpace ℝ (Fin 3)}

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
/-- The points of a shell have coordinates in one period. -/
theorem exists_map_eq_of_mem_shell (hℓ : 0 < ℓ) (hσ : σ < R / 2) (hR : R < ρ) {x : M}
    (hx : x ∈ U.shell R) : ∃ v ∈ tubeDomain σ ρ, U.map v = x ∧ v.1 ∈ Ico 0 ℓ ∧
      R / 2 ≤ ‖v.2‖ ∧ ‖v.2‖ ≤ R := by
  have hS (y : EuclideanSpace ℝ (Fin 3)) (hy : y ∈ {y | R / 2 ≤ ‖y‖ ∧ ‖y‖ ≤ R}) :
      σ < ‖y‖ ∧ ‖y‖ < ρ := ⟨hσ.trans_le hy.1, hy.2.trans_lt hR⟩
  obtain ⟨v, hv, rfl⟩ := (U.image_slices hℓ hS).subset hx
  exact ⟨v, hS _ hv.2, rfl, hv⟩

omit [FiniteDimensional ℝ E] in
/-- A function on the manifold which is smooth in the coordinates of a tube is smooth. -/
theorem contMDiffAt_of_comp_map {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {g : M → W}
    (hℓ : 0 < ℓ) (hv : v ∈ tubeDomain σ ρ) (hg : ContDiffAt ℝ ∞ (fun v => g (U.map v)) v) :
    ContMDiffAt I 𝓘(ℝ, W) ∞ g (U.map v) := by
  obtain ⟨Φ, hΦ, hUΦ⟩ := U.isLocalDiffeomorphAt_map hℓ hv
  have h1 : U.map v ∈ Φ.target := by
    rw [hUΦ hΦ]
    exact Φ.map_source hΦ
  have h2 : Φ.invFun (U.map v) = v := by
    rw [hUΦ hΦ]
    exact Φ.left_inv hΦ
  have h3 : ContMDiffAt I 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) ∞ Φ.invFun (U.map v) :=
    Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds h1)
  refine (ContMDiffAt.comp (U.map v) (g := fun v => g (U.map v)) (by
    rw [h2]
    exact hg.contMDiffAt) h3).congr_of_eventuallyEq ?_
  filter_upwards [Φ.open_target.mem_nhds h1] with x hx
  have h4 : U.map (Φ.invFun x) = x := (hUΦ (Φ.map_target hx)).trans (Φ.right_inv hx)
  exact congrArg g h4.symm

/-- The self-dual two-form with the function `h` of the coordinates as its first component in the
gauge of the tube, over a shell. -/
def spread (R : ℝ) (h : ℝ × EuclideanSpace ℝ (Fin 3) → ℍ[ℝ]) :
    M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ] :=
  F.values.ofGauge U.gauge (U.shell R) fun x => WithLp.toLp 2 (Pi.single 1 (h (U.coord x)))

omit [FiniteDimensional ℝ E] in
theorem spread_of_mem {x : M} (hx : x ∈ U.shell R) (h : ℝ × EuclideanSpace ℝ (Fin 3) → ℍ[ℝ]) :
    U.spread F R h x =
      (F.values.turn U.gauge x).symm (WithLp.toLp 2 (Pi.single 1 (h (U.coord x)))) :=
  indicator_of_mem hx fun x =>
    (F.values.turn U.gauge x).symm (WithLp.toLp 2 (Pi.single 1 (h (U.coord x))))

omit [FiniteDimensional ℝ E] in
theorem spread_of_notMem {x : M} (hx : x ∉ U.shell R) (h : ℝ × EuclideanSpace ℝ (Fin 3) → ℍ[ℝ]) :
    U.spread F R h x = 0 :=
  indicator_of_notMem hx fun x =>
    (F.values.turn U.gauge x).symm (WithLp.toLp 2 (Pi.single 1 (h (U.coord x))))

omit [FiniteDimensional ℝ E] in
theorem spread_add (h h' : ℝ × EuclideanSpace ℝ (Fin 3) → ℍ[ℝ]) :
    U.spread F R (h + h') = U.spread F R h + U.spread F R h' := by
  funext x
  by_cases hx : x ∈ U.shell R
  · rw [Pi.add_apply, U.spread_of_mem F hx, U.spread_of_mem F hx, U.spread_of_mem F hx, ← map_add,
      ← WithLp.toLp_add, ← Pi.single_add]
    rfl
  · rw [Pi.add_apply, U.spread_of_notMem F hx, U.spread_of_notMem F hx, U.spread_of_notMem F hx,
      add_zero]

omit [FiniteDimensional ℝ E] in
theorem spread_smul (t : ℝ) (h : ℝ × EuclideanSpace ℝ (Fin 3) → ℍ[ℝ]) :
    U.spread F R (t • h) = t • U.spread F R h := by
  funext x
  by_cases hx : x ∈ U.shell R
  · rw [Pi.smul_apply, U.spread_of_mem F hx, U.spread_of_mem F hx, ← map_smul, ← WithLp.toLp_smul,
      ← Pi.single_smul]
    rfl
  · rw [Pi.smul_apply, U.spread_of_notMem F hx, U.spread_of_notMem F hx, smul_zero]

omit [FiniteDimensional ℝ E] in
theorem spread_sub (h h' : ℝ × EuclideanSpace ℝ (Fin 3) → ℍ[ℝ]) :
    U.spread F R (h - h') = U.spread F R h - U.spread F R h' := by
  rw [sub_eq_add_neg, sub_eq_add_neg, ← neg_one_smul ℝ h', spread_add, spread_smul, neg_one_smul]

omit [FiniteDimensional ℝ E] in
/-- The size of the two-form. -/
theorem enorm_spread_le (hσ : σ < R / 2) (hR : R < ρ) {x : M} {B : ℝ≥0∞}
    (hB : ∀ v : ℝ × EuclideanSpace ℝ (Fin 3), R / 2 ≤ ‖v.2‖ → ‖v.2‖ ≤ R → U.map v = x →
      ‖h v‖ₑ ≤ B) : ‖U.spread F R h x‖ₑ ≤ B := by
  by_cases hx : x ∈ U.shell R
  · rw [U.spread_of_mem F hx, LinearIsometryEquiv.enorm_map]
    obtain ⟨v, hv, rfl⟩ := hx
    obtain ⟨-, h2, h3, -⟩ := U.coord_map ⟨hσ.trans_le hv.1, hv.2.trans_lt hR⟩
    refine le_trans (le_of_eq ?_) (hB (U.coord (U.map v)) (h3 ▸ hv.1) (h3 ▸ hv.2) h2)
    rw [← ofReal_norm, ← ofReal_norm]
    exact congrArg ENNReal.ofReal (PiLp.norm_single 2 (fun _ : Fin 4 => ℍ[ℝ]) 1 _)
  · rw [U.spread_of_notMem F hx, enorm_zero]
    exact zero_le

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem map_mem_shell_iff (hv : v ∈ tubeDomain σ ρ) (hσ : σ < R / 2) (hR : R < ρ) :
    U.map v ∈ U.shell R ↔ R / 2 ≤ ‖v.2‖ ∧ ‖v.2‖ ≤ R := by
  refine ⟨fun ⟨w, hw, h⟩ => ?_, fun h => ⟨v, h, rfl⟩⟩
  have h1 := (U.map_eq_iff (v := w) ⟨hσ.trans_le hw.1, hw.2.trans_lt hR⟩ hv).1 h
  rwa [← h1.1]

omit [FiniteDimensional ℝ E] in
/-- **The two-form in the gauge.** -/
theorem values_read_spread (hσ : σ < R / 2) (hR : R < ρ) (hh : IsShellFunction ℓ σ ρ R h)
    (hv : v ∈ tubeDomain σ ρ) : F.values.read U.gauge (U.spread F R h) (U.map v) =
      WithLp.toLp 2 (Pi.single 1 (h v)) := by
  obtain ⟨-, -, h2, n, h1⟩ := U.coord_map hv
  by_cases hx : U.map v ∈ U.shell R
  · have h3 : U.coord (U.map v) = (v.1 + n * ℓ, v.2) := Prod.ext h1 h2
    rw [MetricBundle.read, spread, MetricBundle.ofGauge, indicator_of_mem hx,
      LinearIsometryEquiv.apply_symm_apply, h3, hh.add_period n hv]
  · rw [MetricBundle.read, spread, MetricBundle.ofGauge, indicator_of_notMem hx, map_zero,
      hh.eq_zero hv fun h => hx ((U.map_mem_shell_iff hv hσ hR).2 h), Pi.single_zero]
    rfl

omit [FiniteDimensional ℝ E] in
/-- **The two-form is smooth.** -/
theorem isSmooth_spread [T2Space M] (hℓ : 0 < ℓ) (hσ : σ < R / 2) (hR : R < ρ)
    (hh : IsShellFunction ℓ σ ρ R h) : F.values.IsSmooth (U.spread F R h) := by
  have hC := (U.isCompact_shell hℓ hσ hR).isClosed
  set g : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ] :=
    (U.shell R).indicator fun x => WithLp.toLp 2 (Pi.single 1 (h (U.coord x)))
  have hg : U.spread F R h = F.values.ofGauge U.gauge (U.shell R) g := by
    refine indicator_congr fun x hx => ?_
    simp only [g, indicator_of_mem hx]
  have hgv {w : ℝ × EuclideanSpace ℝ (Fin 3)} (hw : w ∈ tubeDomain σ ρ) :
      g (U.map w) = WithLp.toLp 2 (Pi.single 1 (h w)) := by
    rw [← U.values_read_spread F hσ hR hh hw, hg]
    exact (F.values.read_ofGauge fun hx => indicator_of_notMem hx _).symm
  rw [hg]
  refine F.values.isSmooth_ofGauge hC ?_ (fun x hx => ContMDiffAt.contMDiffWithinAt ?_)
    fun x _ hx => indicator_of_notMem hx _
  · rintro _ ⟨v, hv, rfl⟩
    exact U.map_mem ⟨hσ.trans_le hv.1, hv.2.trans_lt hR⟩
  · by_cases hxC : x ∈ U.shell R
    · obtain ⟨v, hv, rfl⟩ := hxC
      have hv' : v ∈ tubeDomain σ ρ := ⟨hσ.trans_le hv.1, hv.2.trans_lt hR⟩
      have hD := (isOpen_tubeDomain σ ρ).mem_nhds hv'
      refine U.contMDiffAt_of_comp_map hℓ hv' ?_
      refine ContDiffAt.congr_of_eventuallyEq ?_
        (Filter.eventually_of_mem hD fun w hw => hgv hw)
      exact ((PiLp.contDiff_toLp (n := ∞)).contDiffAt.comp v (contDiffAt_pi.2 fun i => by
        by_cases hi : i = 1
        · subst hi
          simpa using hh.contDiffOn.contDiffAt hD
        · simpa [Pi.single_eq_of_ne hi] using contDiffAt_const))
    · refine (contMDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
      filter_upwards [hC.isOpen_compl.mem_nhds hxC] with y hy
      exact indicator_of_notMem hy _

theorem norm_tubeVec_le (i : Fin 4) : ‖tubeVec i‖ ≤ 1 := by
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [tubeVec, Prod.norm_def]
  · simp [tubeVec, Prod.norm_def]

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
/-- The frame of the gauge and that of the coordinates. -/
theorem gauge_map (hc : c ≠ 0) (hv : v ∈ tubeDomain σ ρ) (i : Fin 4) :
    T.gauge U.gauge i (U.map v) =
      c⁻¹ • mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) I U.map v (tubeVec i) := by
  rw [U.mfderiv_map i hv, smul_smul, inv_mul_cancel₀ hc, one_smul]

omit [CompleteSpace E] in
/-- **Derivatives along the frame of the gauge** are derivatives in the coordinates. -/
theorem exists_foldr_frameDeriv_eq {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {g : M → W}
    (hc : c ≠ 0) (hg : ContMDiffOn I 𝓘(ℝ, W) ∞ g (T.source U.gauge)) (l : List (Fin 4)) :
    ∃ w : Fin l.length → ℝ × EuclideanSpace ℝ (Fin 3), (∀ j, ‖w j‖ ≤ 1) ∧
      ∀ v (hv : v ∈ tubeDomain σ ρ), l.foldr (frameDeriv (T.gaugeFrame U.gauge))
        (fun y : T.piece U.gauge => g y) ⟨U.map v, U.map_mem hv⟩ =
          (c⁻¹) ^ l.length • iteratedFDeriv ℝ l.length (fun v => g (U.map v)) v w := by
  have he := T.isLocalFrameOn_gaugeFrame U.gauge
  have hmap {v : ℝ × EuclideanSpace ℝ (Fin 3)} (hv : v ∈ tubeDomain σ ρ) :=
    U.contMDiffOn_map.contMDiffAt ((isOpen_tubeDomain σ ρ).mem_nhds hv)
  have hD {v : ℝ × EuclideanSpace ℝ (Fin 3)} (hv : v ∈ tubeDomain σ ρ) :
      ContDiffAt ℝ ∞ (fun v => g (U.map v)) v :=
    ((hg.contMDiffAt ((T.isOpen_source _).mem_nhds (U.map_mem hv))).comp v (hmap hv)).contDiffAt
  suffices h : ContMDiff I 𝓘(ℝ, W) ∞ (l.foldr (frameDeriv (T.gaugeFrame U.gauge))
      fun y : T.piece U.gauge => g y) ∧ ∃ w : Fin l.length → ℝ × EuclideanSpace ℝ (Fin 3),
        (∀ j, ‖w j‖ ≤ 1) ∧ ∀ v (hv : v ∈ tubeDomain σ ρ),
          l.foldr (frameDeriv (T.gaugeFrame U.gauge)) (fun y : T.piece U.gauge => g y)
            ⟨U.map v, U.map_mem hv⟩ =
              (c⁻¹) ^ l.length • iteratedFDeriv ℝ l.length (fun v => g (U.map v)) v w from h.2
  induction l with
  | nil =>
    refine ⟨fun x => contMDiffAt_subtype_iff.2 (hg.contMDiffAt ((T.isOpen_source _).mem_nhds x.2)),
      Fin.elim0, fun j => j.elim0, fun v hv => ?_⟩
    simp
  | cons i l ih =>
    obtain ⟨hu, w, hw, h⟩ := ih
    refine ⟨contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hu,
      Fin.cons (tubeVec i) w, Fin.cases (norm_tubeVec_le i) hw, fun v hv => ?_⟩
    set u : T.piece U.gauge → W := l.foldr (frameDeriv (T.gaugeFrame U.gauge)) fun y => g y
    classical
    let u' (x : M) : W := if hx : x ∈ T.piece U.gauge then u ⟨x, hx⟩ else 0
    have hu' : (fun y : T.piece U.gauge => u' y) = u := funext fun y => dif_pos y.2
    have hd : MDifferentiableAt I 𝓘(ℝ, W) u' (U.map v) := by
      have h1 := hu ⟨U.map v, U.map_mem hv⟩
      rw [← hu'] at h1
      exact (contMDiffAt_subtype_iff.1 h1).mdifferentiableAt (by simp)
    have h1 : (fun v => u' (U.map v)) =ᶠ[𝓝 v] fun v =>
        (c⁻¹) ^ l.length • iteratedFDeriv ℝ l.length (fun v => g (U.map v)) v w := by
      filter_upwards [(isOpen_tubeDomain σ ρ).mem_nhds hv] with y hy
      exact (dif_pos (U.map_mem hy)).trans (h y hy)
    have h2 : HasFDerivAt (iteratedFDeriv ℝ l.length fun v => g (U.map v))
        (fderiv ℝ (iteratedFDeriv ℝ l.length fun v => g (U.map v)) v) v :=
      (((hD hv).iteratedFDeriv_right (m := 1) (i := l.length)
        (by exact_mod_cast le_top)).differentiableAt one_ne_zero).hasFDerivAt
    have h3 : fderiv ℝ (fun v => u' (U.map v)) v (tubeVec i) = (c⁻¹) ^ l.length •
        iteratedFDeriv ℝ (l.length + 1) (fun v => g (U.map v)) v (Fin.cons (tubeVec i) w) := by
      have h4 := (((ContinuousMultilinearMap.apply ℝ
        (fun _ : Fin l.length => ℝ × EuclideanSpace ℝ (Fin 3)) W w).hasFDerivAt.comp v
          h2).const_smul ((c⁻¹) ^ l.length)).congr_of_eventuallyEq h1
      rw [h4.fderiv, iteratedFDeriv_succ_apply_left, Fin.cons_zero, Fin.tail_cons]
      rfl
    have h4 : frameDeriv (T.gaugeFrame U.gauge) i u ⟨U.map v, U.map_mem hv⟩ =
        c⁻¹ • fderiv ℝ (fun v => u' (U.map v)) v (tubeVec i) := by
      have h5 : fderiv ℝ (fun v => u' (U.map v)) v (tubeVec i) =
          mfderiv I 𝓘(ℝ, W) u' (U.map v)
            (mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) I U.map v (tubeVec i)) := by
        rw [← mfderiv_eq_fderiv]
        exact congrArg (fun L : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] W => L (tubeVec i))
          (mfderiv_comp v hd ((hmap hv).mdifferentiableAt (by simp)))
      rw [← hu', T.frameDeriv_gaugeFrame U.gauge (x := ⟨U.map v, U.map_mem hv⟩) hd i, h5]
      refine Eq.trans ?_ (map_smul (mfderiv I 𝓘(ℝ, W) u' (U.map v)) _ _)
      rw [← U.gauge_map hc hv i]
      exact ((map_sum (mfderiv I 𝓘(ℝ, W) u' (U.map v)) _ _).trans
        (Finset.sum_congr rfl fun j _ => map_smul _ _ _)).symm
    rw [List.foldr_cons]
    refine h4.trans ?_
    rw [h3, smul_smul]
    exact congrArg (· • _) (pow_succ' _ _).symm

/-- **The covariant derivatives of the two-form** are bounded by the derivatives of the function of
the coordinates. -/
theorem exists_orderSize_spread_le [T2Space M] (hℓ : 0 < ℓ) (hσ : σ < R / 2) (hR : R < ρ)
    (m : ℕ) : ∃ C : ℝ≥0, ∀ h, IsShellFunction ℓ σ ρ R h → ∀ v : ℝ × EuclideanSpace ℝ (Fin 3),
      R / 2 ≤ ‖v.2‖ → ‖v.2‖ ≤ R → ∀ B : ℝ≥0∞, (∀ i ≤ m, ‖iteratedFDeriv ℝ i h v‖ₑ ≤ B) →
        F.values.orderSize m (U.spread F R h) (U.map v) ≤ C * B := by
  have hdom {v : ℝ × EuclideanSpace ℝ (Fin 3)} (h1 : R / 2 ≤ ‖v.2‖) (h2 : ‖v.2‖ ≤ R) :
      v ∈ tubeDomain σ ρ := ⟨hσ.trans_le h1, h2.trans_lt hR⟩
  have hL : IsCompact (Subtype.val ⁻¹' U.shell R : Set (T.piece U.gauge)) := by
    refine Topology.IsInducing.subtypeVal.isCompact_preimage' (U.isCompact_shell hℓ hσ hR) ?_
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨⟨U.map v, U.map_mem (hdom hv.1 hv.2)⟩, rfl⟩
  obtain ⟨C, hC⟩ := F.values.exists_orderSize_le_of_read hL m
  let J : ℍ[ℝ] →L[ℝ] PiLp 2 fun _ : Fin 4 => ℍ[ℝ] :=
    ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℍ[ℝ]).symm :
      (Fin 4 → ℍ[ℝ]) →L[ℝ] PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) ∘L
        ContinuousLinearMap.single ℝ (fun _ : Fin 4 => ℍ[ℝ]) 1
  set P : ℝ≥0 := max 1 ‖c⁻¹‖₊
  refine ⟨C * (P ^ m * ‖J‖₊), fun h hh v h1 h2 B hB => ?_⟩
  have hv := hdom h1 h2
  have hs := U.isSmooth_spread F hℓ hσ hR hh
  rw [ENNReal.coe_mul, mul_assoc]
  refine hC _ hs ⟨U.map v, U.map_mem hv⟩ ⟨v, ⟨h1, h2⟩, rfl⟩ _ fun l hl => ?_
  obtain ⟨w, hw, hl'⟩ := U.exists_foldr_frameDeriv_eq (U.scale_ne_zero hℓ hv) (hs U.gauge) l
  have h3 : (fun v => F.values.read U.gauge (U.spread F R h) (U.map v)) =ᶠ[𝓝 v]
      fun v => J (h v) := by
    filter_upwards [(isOpen_tubeDomain σ ρ).mem_nhds hv] with y hy
    exact U.values_read_spread F hσ hR hh hy
  have h4 := J.norm_iteratedFDeriv_comp_left
    (hh.contDiffOn.contDiffAt ((isOpen_tubeDomain σ ρ).mem_nhds hv)) (n := l.length)
      (by exact_mod_cast le_top)
  have h5 := hB l.length hl
  refine (congrArg (‖·‖ₑ) (hl' v hv)).trans_le ?_
  rw [(h3.iteratedFDeriv ℝ l.length).eq_of_nhds, enorm_smul, enorm_pow, ENNReal.coe_mul, mul_assoc,
    ENNReal.coe_pow]
  refine mul_le_mul' ?_ ?_
  · refine (pow_le_pow_left' ?_ _).trans (pow_le_pow_right₀ ?_ hl)
    · exact ENNReal.coe_le_coe.2 (le_max_right _ _)
    · exact_mod_cast le_max_left _ _
  · refine le_trans ?_ (mul_le_mul' le_rfl h5)
    have h6 := (ContinuousMultilinearMap.le_opNorm (iteratedFDeriv ℝ l.length
      (fun v => J (h v)) v) w).trans (mul_le_of_le_one_right (norm_nonneg _)
        (Finset.prod_le_one (fun _ _ => norm_nonneg _) fun j _ => hw j))
    exact ENNReal.coe_le_coe.2 (h6.trans h4)

end FlatTube

end FurtherProofs.InstantonKnot
