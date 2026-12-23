/-
Straightening a curve that is transverse to a level.
-/
import Canon.InstantonFloer.Admissible.Sutured
import Canon.Lemmas.Analysis.BumpTranslation
import Canon.Lemmas.Manifold.MovePoints
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Straightening a transverse curve

A curve transverse to a fibre of a map to the circle is near each crossing parametrised by the
imaginary part of the map.  In a product of a closed manifold with the line, finitely many curves
that cross a level are straightened next to it by diffeomorphisms of the levels.

## Main results

* `FurtherProofs.InstantonKnot.exists_crossing_curve`
* `FurtherProofs.InstantonKnot.exists_straightening`
-/

noncomputable section

open Set Filter Function Metric Topology
open scoped Manifold ContDiff

namespace FurtherProofs.InstantonKnot

open InstantonFloer.Admissible

section Crossing

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [T2Space N] {θ : N → ℂ} {w : Set N} {m : N}

/-- **A transverse curve near a crossing** is parametrised by the imaginary part of the map. -/
theorem exists_crossing_curve (hθ : ContMDiff I 𝓘(ℝ, ℂ) ∞ θ) (hw : IsTransverseCurve I θ w)
    (hm : θ m = 1) (hmw : m ∈ w) :
    ∃ (V : Set ℝ) (γ : ℝ → N), IsOpen V ∧ (0 : ℝ) ∈ V ∧ ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ V ∧ γ 0 = m ∧
      (∀ t ∈ V, γ t ∈ w ∧ (θ (γ t)).im = t) ∧
      ∀ᶠ y in 𝓝 m, (θ y).im ∈ V ∧ (y ∈ w → y = γ (θ y).im) := by
  obtain ⟨n, c, hemb, hdis, hweq, hder⟩ := hw
  obtain ⟨k, u₀, rfl⟩ := by rw [hweq] at hmw; exact mem_iUnion.1 hmw
  obtain ⟨s₀, rfl⟩ := Circle.exp_surjective u₀
  set e : ℝ → N := fun s => c k (Circle.exp s) with he
  have hed : ContMDiff 𝓘(ℝ, ℝ) I ∞ e := (c k).contMDiff.comp (contMDiff_circleExp (m := ∞))
  set F : ℝ → ℝ := fun s => (θ (e s)).im with hF
  have hFs : ContDiff ℝ ∞ F := Complex.imCLM.contDiff.comp (hθ.comp hed).contDiff
  -- the derivative of the imaginary part along the curve
  have hF0 : deriv F s₀ ≠ 0 := by
    intro h0
    obtain ⟨-, h2⟩ := hder k s₀
    refine h2 hm ?_
    have h1 : deriv F s₀ = ((show EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ from
        mfderiv I 𝓘(ℝ, ℂ) θ (e s₀)) (mfderiv 𝓘(ℝ, ℝ) I e s₀ (1 : ℝ))).im := by
      have hd : DifferentiableAt ℝ (θ ∘ e) s₀ :=
        (hθ.comp hed).contDiff.differentiable (by simp) s₀
      rw [← fderiv_apply_one_eq_deriv, show F = Complex.imCLM ∘ (θ ∘ e) from rfl,
        fderiv_comp s₀ Complex.imCLM.differentiableAt hd, ContinuousLinearMap.fderiv,
        ← mfderiv_eq_fderiv, mfderiv_comp s₀ ((hθ _).mdifferentiableAt (by simp))
          ((hed _).mdifferentiableAt (by simp))]
      rfl
    rw [h0] at h1
    show (2 * Real.pi)⁻¹ * (starRingEnd ℂ (θ (e s₀)) *
      (show EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ from mfderiv I 𝓘(ℝ, ℂ) θ (e s₀))
        (mfderiv 𝓘(ℝ, ℝ) I e s₀ (1 : ℝ))).im = 0
    rw [show θ (e s₀) = 1 from hm, map_one, one_mul, ← h1, mul_zero]
  obtain ⟨T₀, hT₀⟩ : ∃ T₀ : ℝ ≃L[ℝ] ℝ, (T₀ : ℝ →L[ℝ] ℝ) = fderiv ℝ F s₀ :=
    ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hF0), by
      refine ContinuousLinearMap.ext_ring ?_
      show (1 : ℝ) * deriv F s₀ = fderiv ℝ F s₀ 1
      rw [one_mul, fderiv_apply_one_eq_deriv]⟩
  have hFd : HasFDerivAt F (T₀ : ℝ →L[ℝ] ℝ) s₀ := by
    rw [hT₀]
    exact (hFs.differentiable (by simp) s₀).hasFDerivAt
  have hJ : IsOpen {s | deriv F s ≠ 0} :=
    isOpen_ne_fun (hFs.continuous_deriv (by simp)) continuous_const
  set τ := ((hFs.contDiffAt (x := s₀)).toOpenPartialHomeomorph F hFd (by simp)).restrOpen _ hJ
  have hs₀ : s₀ ∈ τ.source :=
    ⟨ContDiffAt.mem_toOpenPartialHomeomorph_source hFs.contDiffAt hFd (by simp), hF0⟩
  have hF00 : F s₀ = 0 := by simp [hF, show θ (e s₀) = 1 from hm]
  have hτ : ContDiffOn ℝ ∞ τ.symm τ.target := fun t ht =>
    (τ.contDiffAt_symm_deriv (τ.map_target ht).2 ht
      (hFs.differentiable (by simp) _).hasDerivAt hFs.contDiffAt).contDiffWithinAt
  -- an open set that meets the curve only in the branch
  obtain ⟨O₁, hO₁, hO₁e⟩ := (hemb k).isInducing.isOpen_iff.1
    (isLocalHomeomorph_circleExp.isOpenMap τ.source τ.open_source)
  have hO₂ : IsOpen (⋃ l ∈ ({k}ᶜ : Set (Fin n)), range (c l))ᶜ :=
    (Set.Finite.isClosed_biUnion (Set.toFinite _) fun l _ =>
      (isCompact_range (c l).2.continuous).isClosed).isOpen_compl
  have h0 : (0 : ℝ) ∈ τ.target := hF00 ▸ τ.map_source hs₀
  refine ⟨τ.target, fun t => e (τ.symm t), τ.open_target, h0, hed.comp_contMDiffOn hτ.contMDiffOn,
    ?_, fun t ht => ⟨?_, τ.right_inv ht⟩, ?_⟩
  · show e (τ.symm 0) = e s₀
    rw [← hF00]
    exact congrArg e (τ.left_inv hs₀)
  · rw [hweq]
    exact mem_iUnion.2 ⟨k, mem_range_self _⟩
  have h1 : e s₀ ∈ O₁ := by
    have h : Circle.exp s₀ ∈ c k ⁻¹' O₁ := by
      rw [hO₁e]
      exact mem_image_of_mem _ hs₀
    exact h
  have h2 : e s₀ ∈ (⋃ l ∈ ({k}ᶜ : Set (Fin n)), range (c l))ᶜ := fun h => by
    obtain ⟨l, hl, v, hv⟩ := mem_iUnion₂.1 h
    exact Set.disjoint_left.1 (hdis hl) ⟨v, hv⟩ (mem_range_self _)
  have h3 : ∀ᶠ y in 𝓝 (e s₀), (θ y).im ∈ τ.target :=
    (Complex.continuous_im.comp hθ.continuous).continuousAt.eventually_mem
      (τ.open_target.mem_nhds (τ.map_source hs₀))
  filter_upwards [hO₁.mem_nhds h1, hO₂.mem_nhds h2, h3] with y hy₁ hy₂ hy₃
  refine ⟨hy₃, fun hy => ?_⟩
  rw [hweq] at hy
  obtain ⟨l, v, rfl⟩ := mem_iUnion.1 hy
  obtain rfl : l = k := by
    by_contra hne
    exact hy₂ (mem_iUnion₂.2 ⟨l, hne, mem_range_self _⟩)
  obtain ⟨s, hs, rfl⟩ : v ∈ Circle.exp '' τ.source := hO₁e ▸ hy₁
  exact (congrArg e (τ.left_inv hs)).symm

end Crossing

section Straightening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]

/-- **Pushes next to a point.**  A smooth family of diffeomorphisms, with parameters in the model
space, moves the point `b` to all points near it and fixes the points outside a neighbourhood. -/
theorem exists_pushes (b : S) {W : Set S} (hW : W ∈ 𝓝 b) :
    ∃ G G' : E × S → S, ContMDiff (𝓘(ℝ, E).prod I) I ∞ G ∧ ContMDiff (𝓘(ℝ, E).prod I) I ∞ G' ∧
      (∀ v x, G' (v, G (v, x)) = x) ∧ (∀ v x, G (v, G' (v, x)) = x) ∧
      (∀ v, ∀ x ∉ W, G (v, x) = x) ∧ (∀ x, G (0, x) = x) ∧
      ∀ᶠ y in 𝓝 b, G (extChartAt I b y - extChartAt I b b, b) = y := by
  set φ := extChartAt I b with hφ
  set c := φ b with hc
  obtain ⟨R, hR, hRt⟩ := Metric.mem_nhds_iff.1
    (inter_mem (extChartAt_target_mem_nhds (I := I) b) (extChartAt_preimage_mem_nhds hW))
  obtain ⟨ε, T, hε, hTs, hTs', hTid, hTtr, hT0⟩ :=
    BumpTranslation.exists_family c (r := R / 4) (by positivity)
  set K : Set E := closedBall c (R / 2) with hK
  have hKt : K ⊆ φ.target ∩ φ.symm ⁻¹' W :=
    (closedBall_subset_ball (by linarith)).trans hRt
  have hKt' : K ⊆ φ.target := hKt.trans inter_subset_left
  have hid : ∀ v y, y ∉ K → T v y = y := fun v y hy => hTid v y fun h => hy (by
    rw [show 2 * (R / 4) = R / 2 by ring] at h
    exact ball_subset_closedBall h)
  have hid' : ∀ v y, y ∉ K → (T v).symm y = y := fun v y hy =>
    (T v).symm_apply_eq.2 (hid v y hy).symm
  have hmap : ∀ v, ∀ y ∈ K, T v y ∈ K := fun v y hy => by
    by_contra h
    exact h ((T v).injective (hid v _ h) |>.symm ▸ hy)
  have hmap' : ∀ v, ∀ y ∈ K, (T v).symm y ∈ K := fun v y hy => by
    by_contra h
    exact h ((T v).symm.injective (hid' v _ h) |>.symm ▸ hy)
  refine ⟨fun p => Manifold.chartExtend I b K (fun y => T p.1 y) p.2,
    fun p => Manifold.chartExtend I b K (fun y => (T p.1).symm y) p.2,
    Manifold.contMDiff_chartExtend (isCompact_closedBall _ _) hKt' hTs hid hmap,
    Manifold.contMDiff_chartExtend (isCompact_closedBall _ _) hKt' hTs' hid' hmap',
    fun v => Manifold.chartExtend_chartExtend hKt' (hmap v) (T v).symm_apply_apply,
    fun v => Manifold.chartExtend_chartExtend hKt' (hmap' v) (T v).apply_symm_apply,
    fun v x hx => Manifold.chartExtend_of_notMem ?_, fun x => ?_, ?_⟩
  · rintro ⟨y, hy, rfl⟩
    exact hx (hKt hy).2
  · by_cases hx : x ∈ φ.source
    · show Manifold.chartExtend I b K (fun y => T 0 y) x = x
      rw [Manifold.chartExtend_of_mem_source (hid 0) hx, hT0, φ.left_inv hx]
    · refine Manifold.chartExtend_of_notMem ?_
      rintro ⟨y, hy, rfl⟩
      exact hx (φ.map_target (hKt' hy))
  · have h1 : ∀ᶠ y in 𝓝 b, ‖φ y - c‖ < ε := by
      have h2 : ContinuousAt (fun y => ‖φ y - c‖) b :=
        ((continuousAt_extChartAt b).sub continuousAt_const).norm
      exact h2.eventually_lt continuousAt_const (by simpa [hc] using hε)
    filter_upwards [h1, extChartAt_source_mem_nhds (I := I) b] with y hy hys
    show Manifold.chartExtend I b K (fun z => T (φ y - c) z) b = y
    rw [Manifold.chartExtend_of_mem_source (hid _) (mem_extChartAt_source b),
      hTtr _ hy.le _ (mem_closedBall_self (by positivity)), add_sub_cancel, φ.left_inv hys]

/-- **Following finitely many points.**  A smooth family of diffeomorphisms, the identity at the
time `a`, moves finitely many points along given curves for a short time. -/
theorem exists_follow {P : Set S} (hP : P.Finite) {σ : S → ℝ → S} {a : ℝ} {V : Set ℝ} (hV : V ∈ 𝓝 a)
    (hσ : ∀ s ∈ P, ContMDiffOn 𝓘(ℝ, ℝ) I ∞ (σ s) V) (ha : ∀ s ∈ P, σ s a = s) :
    ∃ Φ Ψ : ℝ × S → S, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ Φ ∧ ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ Ψ ∧
      (∀ t s, Ψ (t, Φ (t, s)) = s) ∧ (∀ t s, Φ (t, Ψ (t, s)) = s) ∧ (∀ s, Φ (a, s) = s) ∧
      ∀ s ∈ P, ∀ᶠ t in 𝓝 a, Φ (t, s) = σ s t := by
  obtain ⟨U, hU, hdis⟩ := hP.t2_separation
  suffices h : ∃ Φ Ψ : ℝ × S → S, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ Φ ∧
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ Ψ ∧ (∀ t s, Ψ (t, Φ (t, s)) = s) ∧
      (∀ t s, Φ (t, Ψ (t, s)) = s) ∧ (∀ s, Φ (a, s) = s) ∧
      (∀ s ∈ P, ∀ᶠ t in 𝓝 a, Φ (t, s) = σ s t) ∧ ∀ t, ∀ s ∉ ⋃ b ∈ P, U b, Φ (t, s) = s by
    obtain ⟨Φ, Ψ, h1, h2, h3, h4, h5, h6, -⟩ := h
    exact ⟨Φ, Ψ, h1, h2, h3, h4, h5, h6⟩
  induction P, hP using Set.Finite.induction_on with
  | empty =>
    exact ⟨Prod.snd, Prod.snd, contMDiff_snd, contMDiff_snd, by simp, by simp, by simp, by simp,
      by simp⟩
  | @insert b P hb hP ih =>
    obtain ⟨Φ, Ψ, h1, h2, h3, h4, h5, h6, h7⟩ := ih (fun s hs => hσ s (mem_insert_of_mem b hs))
      (fun s hs => ha s (mem_insert_of_mem b hs)) (hdis.subset (subset_insert b P))
    obtain ⟨G, G', hG, hG', hGl, hGr, hGo, hG0, hGb⟩ := exists_pushes (I := I) b
      ((hU b).2.mem_nhds (hU b).1)
    have hbP : ∀ y ∈ U b, y ∉ ⋃ s ∈ P, U s := fun y hy h => by
      obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 h
      exact disjoint_left.1 (hdis (mem_insert b P) (mem_insert_of_mem b hs) fun e =>
        hb (e ▸ hs)) hy hys
    -- the curve of the new point, stopped near `a`
    have hσb := hσ b (mem_insert b P)
    have hab := ha b (mem_insert b P)
    obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.1 (inter_mem (interior_mem_nhds.2 hV)
      ((hσb.continuousOn.continuousAt hV).preimage_mem_nhds
        (show (extChartAt I b).source ∈ 𝓝 (σ b a) by
          rw [hab]
          exact extChartAt_source_mem_nhds b)))
    let f : ContDiffBump a := ⟨r / 4, r / 2, by positivity, by linarith⟩
    let κ : ℝ → ℝ := fun t => a + f t * (t - a)
    have hκ : ContDiff ℝ ∞ κ :=
      contDiff_const.add (f.contDiff.mul (contDiff_id.sub contDiff_const))
    have hκr : ∀ t, κ t ∈ ball a r := fun t => by
      rw [mem_ball, dist_eq_norm, show κ t - a = f t * (t - a) by simp [κ], norm_mul]
      by_cases ht : dist t a < r / 2
      · rw [Real.norm_of_nonneg f.nonneg]
        calc _ ≤ 1 * ‖t - a‖ := by gcongr; exact f.le_one
          _ < r := by rw [one_mul, ← dist_eq_norm]; linarith
      · rw [f.zero_of_le_dist (not_lt.1 ht), norm_zero, zero_mul]
        exact hr
    have hκa : ∀ᶠ t in 𝓝 a, κ t = t := by
      filter_upwards [f.eventuallyEq_one] with t ht
      simp [κ, ht]
    let v : ℝ → E := fun t => extChartAt I b (σ b (κ t)) - extChartAt I b b
    have hv : ContDiff ℝ ∞ v := by
      refine ContDiff.sub (contMDiff_iff_contDiff.1 fun t => ?_) contDiff_const
      have h8 := hrV (hκr t)
      refine (contMDiffAt_extChartAt' ?_).comp t ((hσb.contMDiffAt
        (mem_interior_iff_mem_nhds.1 h8.1)).comp t hκ.contMDiff.contMDiffAt)
      rw [← extChartAt_source (I := I)]
      exact h8.2
    have hva : v a = 0 := by
      have h8 : κ a = a := by simp [κ]
      simp only [v, h8, hab, sub_self]
    refine ⟨fun p => Φ (p.1, G (v p.1, p.2)), fun p => G' (v p.1, Ψ p),
      h1.comp (contMDiff_fst.prodMk (hG.comp ((hv.contMDiff.comp contMDiff_fst).prodMk
        contMDiff_snd))), hG'.comp ((hv.contMDiff.comp contMDiff_fst).prodMk h2),
      fun t s => ?_, fun t s => ?_, fun s => ?_, fun s hs => ?_, fun t s hs => ?_⟩
    · show G' (v t, Ψ (t, Φ (t, G (v t, s)))) = s
      rw [h3, hGl]
    · show Φ (t, G (v t, G' (v t, Ψ (t, s)))) = s
      rw [hGr, h4]
    · show Φ (a, G (v a, s)) = s
      rw [hva, hG0, h5]
    · rcases hs with rfl | hs
      · have h8 : Tendsto (σ s) (𝓝 a) (𝓝 s) := by
          simpa only [hab] using (hσb.continuousOn.continuousAt hV).tendsto
        filter_upwards [hκa, h8.eventually hGb, h8.eventually ((hU s).2.mem_nhds (hU s).1)]
          with t ht ht' htU
        show Φ (t, G (extChartAt I s (σ s (κ t)) - extChartAt I s s, s)) = σ s t
        rw [ht, ht', h7 t _ (hbP _ htU)]
      · filter_upwards [h6 s hs] with t ht
        show Φ (t, G (v t, s)) = σ s t
        rw [hGo _ s fun h => hbP s h (mem_biUnion hs (hU s).1), ht]
    · rw [biUnion_insert, mem_union, not_or] at hs
      show Φ (t, G (v t, s)) = s
      rw [hGo _ s hs.1, h7 t s hs.2]

/-- **Straightening curves next to a level.**  In the product of a closed manifold `S` with the line
let the set `W` be, next to the level `a`, a finite number of smooth curves that cross the levels.
Diffeomorphisms of the levels make them straight lines next to the level `a`. -/
theorem exists_straightening [CompactSpace S] {P : Set S} (hP : P.Finite) {W : Set (ℝ × S)} {a : ℝ}
    (hσ : ∀ s ∈ P, ∃ V ∈ 𝓝 a, ∃ σ : ℝ → S, ContMDiffOn 𝓘(ℝ, ℝ) I ∞ σ V ∧ σ a = s ∧
      ∀ᶠ p : ℝ × S in 𝓝 (a, s), p ∈ W ↔ p.2 = σ p.1)
    (h0 : ∀ s ∉ P, ∀ᶠ p in 𝓝 (a, s), p ∉ W) :
    ∃ Φ Ψ : ℝ × S → S, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ Φ ∧ ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ Ψ ∧
      (∀ t s, Ψ (t, Φ (t, s)) = s) ∧ (∀ t s, Φ (t, Ψ (t, s)) = s) ∧ (∀ s, Φ (a, s) = s) ∧
      ∀ᶠ t in 𝓝 a, ∀ s, (t, Φ (t, s)) ∈ W ↔ s ∈ P := by
  classical
  choose! V hV σ hσs hσa hσW using hσ
  obtain ⟨Φ, Ψ, h1, h2, h3, h4, h5, h6⟩ := exists_follow (I := I) hP (σ := σ)
    ((biInter_mem hP).2 hV) (fun s hs => (hσs s hs).mono (biInter_subset_of_mem hs)) hσa
  refine ⟨Φ, Ψ, h1, h2, h3, h4, h5, ?_⟩
  have h7 : ∀ s, Tendsto (fun p : ℝ × S => (p.1, Φ p)) (𝓝 (a, s)) (𝓝 (a, s)) := fun s => by
    have h8 := (continuous_fst.prodMk h1.continuous).tendsto (a, s)
    rwa [h5] at h8
  have h9 := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := a)
    (P := fun t s => (t, Φ (t, s)) ∈ W ↔ s ∈ P) fun s _ => ?_
  · exact h9.mono fun t ht s => ht s (mem_univ s)
  by_cases hs : s ∈ P
  · have h8 : ∀ᶠ p : ℝ × S in 𝓝 (a, s), p.2 ∈ P → p.2 = s := by
      have := (hP.subset (sdiff_subset (t := {s}))).isClosed.isOpen_compl.mem_nhds
        (show s ∈ (P \ {s})ᶜ from fun h => h.2 rfl)
      filter_upwards [(continuous_snd.tendsto (a, s)).eventually this] with p hp hpP
      by_contra h
      exact hp ⟨hpP, h⟩
    filter_upwards [(h7 s).eventually (hσW s hs), h8,
      (continuous_fst.tendsto (a, s)).eventually (h6 s hs)] with p hp hpP hps
    rw [hp]
    show Φ p = σ s p.1 ↔ p.2 ∈ P
    rw [← hps]
    refine ⟨fun h => ?_, fun h => by rw [← hpP h]⟩
    have := congrArg (fun y => Ψ (p.1, y)) h
    rw [show Φ p = Φ (p.1, p.2) from rfl] at this
    simp only [h3] at this
    exact this ▸ hs
  · have h8 : ∀ᶠ p : ℝ × S in 𝓝 (a, s), p.2 ∉ P :=
      (continuous_snd.tendsto (a, s)).eventually (hP.isClosed.isOpen_compl.mem_nhds hs)
    filter_upwards [(h7 s).eventually (h0 s hs), h8] with p hp hpP
    exact iff_of_false hp hpP

end Straightening

end FurtherProofs.InstantonKnot

end
