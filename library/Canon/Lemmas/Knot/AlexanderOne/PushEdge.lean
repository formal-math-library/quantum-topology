/-
A profile of depths along the edge of a surface of Euclidean space.
-/
import Canon.Lemmas.Knot.CollarCoordinates
import Canon.Lemmas.TopManifold.SubtypeChart
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Topology.Order.IntermediateValue

/-!
# A depth profile of a surface with an edge

For a surface `F` of `ℝ³` with boundary curve a knot `K`, the collar coordinate transverse to the
knot, capped by a constant, is a continuous function on `F` that vanishes exactly on `K`.  Near
every point of `K` it is the first coordinate of a chart of `ℝ³` that carries `F` to a
half-plane.

## Main results

* `Knot.AlexanderOne.exists_edgeChart_of_transverse`: the chart built on a function that vanishes
  on the edge with non-zero transverse derivative.
* `Knot.AlexanderOne.exists_depthProfile`: the profile.
-/

open scoped Manifold ContDiff Topology
open Set Metric TopManifold

noncomputable section

namespace Knot.AlexanderOne

/-- **A chart with a given transverse coordinate.**  Let `φ` be a chart of `ℝ³` and `H` a smooth
function near `q = φ p`, where `q` lies on the line `y₀ = y₁ = 0`.  If `H` vanishes on that line
near `q`, is non-negative on the half-plane `y₀ = 0`, `y₁ ≥ 0` near `q` and has non-zero
derivative at `q` across the line, then near `q` the map `y ↦ (H y, y₂, y₀)` is a chart in which
the half-plane is `w₂ = 0`, `w₀ ≥ 0`. -/
theorem exists_edgeChart_of_transverse {H : EuclideanSpace ℝ (Fin 3) → ℝ}
    {D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ} {q : EuclideanSpace ℝ (Fin 3)}
    (hq0 : q 0 = 0) (hq1 : q 1 = 0) (hD : HasStrictFDerivAt H D q)
    (hD1 : D (EuclideanSpace.single 1 1) ≠ 0) {O : Set (EuclideanSpace ℝ (Fin 3))}
    (hO : IsOpen O) (hqO : q ∈ O)
    (hline : ∀ y ∈ O, y 0 = 0 → y 1 = 0 → H y = 0)
    (hhalf : ∀ y ∈ O, y 0 = 0 → 0 ≤ y 1 → 0 ≤ H y) :
    ∃ m : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)),
      q ∈ m.source ∧ m.source ⊆ O ∧ (∀ y ∈ m.source, m y 0 = H y) ∧
        ∀ y ∈ m.source, (y 0 = 0 ∧ 0 ≤ y 1) ↔ (m y 2 = 0 ∧ 0 ≤ m y 0) := by
  set e : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm :
      (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)) with he
  set A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    e.comp (ContinuousLinearMap.pi ![D, EuclideanSpace.proj 2, EuclideanSpace.proj 0]) with hA
  let F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun y => !₂[H y, y 2, y 0]
  have hF : HasStrictFDerivAt F A q := by
    rw [hasStrictFDerivAt_piLp]
    intro i
    fin_cases i
    · exact hD
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasStrictFDerivAt
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasStrictFDerivAt
  have hinj : Function.Injective A := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have h : ∀ i, A v i = 0 := fun i => by rw [hv]; rfl
    have h0 : D v = 0 := h 0
    have h2 : v 2 = 0 := h 1
    have h3 : v 0 = 0 := h 2
    have hv1 : v = v 1 • EuclideanSpace.single 1 1 := by
      ext i
      fin_cases i <;> simp [h2, h3]
    rw [hv1, map_smul, smul_eq_mul, mul_eq_zero] at h0
    rw [hv1, h0.resolve_right hD1, zero_smul]
  set A' : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (LinearEquiv.ofInjectiveEndo A.toLinearMap hinj).toContinuousLinearEquiv with hA'
  have hAA' : (A' : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) = A := by
    ext v : 1
    rfl
  rw [← hAA'] at hF
  obtain ⟨m₀, hqm, hm⟩ : ∃ m₀ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3)), q ∈ m₀.source ∧ ∀ y, m₀ y = F y :=
    ⟨hF.toOpenPartialHomeomorph _, hF.mem_toOpenPartialHomeomorph_source, fun y => rfl⟩
  obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.1 (hO.inter m₀.open_source) q ⟨hqO, hqm⟩
  have hr2 : 0 < r / 2 := half_pos hr
  refine ⟨m₀.restrOpen (ball q (r / 2)) isOpen_ball, ⟨hqm, mem_ball_self hr2⟩,
    fun y hy => (hrO (ball_subset_ball (by linarith) hy.2)).1, fun y _ => by simp [hm, F],
    fun y hy => ?_⟩
  have hm2 : m₀.restrOpen (ball q (r / 2)) isOpen_ball y 2 = y 0 := by simp [hm, F]
  have hm0 : m₀.restrOpen (ball q (r / 2)) isOpen_ball y 0 = H y := by simp [hm, F]
  rw [hm2, hm0]
  refine and_congr_right fun h0 => ⟨fun h1 => ?_, fun hH => ?_⟩
  · exact hhalf y (hrO (ball_subset_ball (by linarith) hy.2)).1 h0 h1
  by_contra hlt
  rw [not_le] at hlt
  -- along the line through `y` across the edge the function is injective
  let L : ℝ → EuclideanSpace ℝ (Fin 3) := fun u => !₂[0, u, y 2]
  have hL : Continuous L := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> fun_prop
  have hLy : L (y 1) = y := by
    ext i
    fin_cases i <;> simp [L, h0]
  have hyd : dist y q < r / 2 := hy.2
  have hLmem : ∀ u ∈ Icc (y 1) (r / 4), L u ∈ ball q r := by
    intro u hu
    rw [mem_ball, dist_eq_norm]
    have hsplit : L u - q = (y - q) + (u - y 1) • EuclideanSpace.single 1 1 := by
      ext i
      fin_cases i <;> simp [L, h0, hq0]
    have h1 : |y 1| < r / 2 := by
      have := PiLp.norm_apply_le (y - q) 1
      rw [PiLp.sub_apply, hq1, sub_zero, Real.norm_eq_abs, ← dist_eq_norm] at this
      linarith
    have h2 : ‖(u - y 1) • (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 3))‖ = u - y 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith [hu.1])]
      simp
    -- the coordinate is not further from `0` than at the two ends
    rcases le_or_gt u 0 with hu0 | hu0
    · have h3 : ‖L u - q‖ ^ 2 ≤ ‖y - q‖ ^ 2 := by
        simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, PiLp.sub_apply,
          Real.norm_eq_abs, sq_abs]
        simp [L, h0, hq0, hq1]
        nlinarith [hu.1]
      have h4 := pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero |>.1 h3
      rw [dist_eq_norm] at hyd
      linarith
    · have h3 : L u - q = (L 0 - q) + u • EuclideanSpace.single 1 1 := by
        ext i
        fin_cases i <;> simp [L, hq0, hq1]
      have h5 : ‖L 0 - q‖ ^ 2 ≤ ‖y - q‖ ^ 2 := by
        simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, PiLp.sub_apply,
          Real.norm_eq_abs, sq_abs]
        simp [L, h0, hq0, hq1]
        nlinarith
      have h6 := pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero |>.1 h5
      have h7 : ‖u • (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 3))‖ = u := by
        rw [norm_smul, Real.norm_of_nonneg hu0.le]
        simp
      rw [h3]
      refine (norm_add_le _ _).trans_lt ?_
      rw [h7]
      rw [dist_eq_norm] at hyd
      linarith [hu.2]
  have hHc : ContinuousOn (fun u => H (L u)) (Icc (y 1) (r / 4)) := by
    have h1 : ContinuousOn (fun u => m₀ (L u) 0) (Icc (y 1) (r / 4)) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp_continuousOn
        (m₀.continuousOn.comp hL.continuousOn fun u hu => (hrO (hLmem u hu)).2)
    exact h1.congr fun u _ => by simp [hm, F]
  have hHi : InjOn (fun u => H (L u)) (Icc (y 1) (r / 4)) := by
    intro u hu u' hu' h
    have h1 : m₀ (L u) = m₀ (L u') := by
      ext i
      fin_cases i
      · simpa [hm, F] using h
      · simp [hm, F, L]
      · simp [hm, F, L]
    simpa [L] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1)
      (m₀.injOn (hrO (hLmem u hu)).2 (hrO (hLmem u' hu')).2 h1)
  have hy1r : y 1 ≤ r / 4 := by linarith
  have hH0 : H (L 0) = 0 :=
    hline _ (hrO (hLmem 0 ⟨hlt.le, by linarith⟩)).1 (by simp [L]) (by simp [L])
  have hHpos : 0 ≤ H (L (r / 4)) :=
    hhalf _ (hrO (hLmem _ ⟨hy1r, le_rfl⟩)).1 (by simp [L]) (by simp [L]; linarith)
  rcases hHc.strictMonoOn_of_injOn_Icc' hy1r hHi with hmono | hanti
  · have := hmono ⟨le_rfl, hy1r⟩ ⟨hlt.le, by linarith⟩ hlt
    simp only [hLy, hH0] at this
    linarith
  · have := hanti ⟨hlt.le, by linarith⟩ ⟨hy1r, le_rfl⟩ (show (0 : ℝ) < r / 4 by linarith)
    simp only [hH0] at this
    linarith

/-- **The depth profile of a surface with a knot for edge.**  A function on `ℝ³`, continuous and
non-negative on `F`, that vanishes on `F` exactly at the points of `K`, and that near every point
of `K` is the first coordinate of a chart carrying `F` to the half-plane `w₂ = 0`, `w₀ ≥ 0`. -/
theorem exists_depthProfile {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {F : Set (EuclideanSpace ℝ (Fin 3))}
    (hedge : ∀ p ∈ K.carrier, IsSurfaceWithEdgeAt F K.carrier p) :
    ∃ e : EuclideanSpace ℝ (Fin 3) → ℝ, ContinuousOn e F ∧ (∀ x ∈ F, 0 ≤ e x) ∧
      (∀ x ∈ F, e x = 0 ↔ x ∈ K.carrier) ∧
      ∀ p ∈ K.carrier, ∃ ψ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3))
          (EuclideanSpace ℝ (Fin 3)), p ∈ ψ.source ∧
        (∀ x ∈ ψ.source, x ∈ F ↔ ψ x 2 = 0 ∧ 0 ≤ ψ x 0) ∧
        ∀ x ∈ ψ.source, x ∈ F → e x = ψ x 0 := by
  obtain ⟨ε, β, h, U, hε, hU, hβ, hper, hβ0, hβh, -, hh, hFU⟩ := exists_collarCoordinates hedge
  have : DecidablePred (· ∈ U) := fun x => Classical.propDecidable _
  let e : EuclideanSpace ℝ (Fin 3) → ℝ := fun x => if x ∈ U then min (h x) (ε / 2) else ε / 2
  have he2 : ε / 2 < ε := by linarith
  have hK : ∀ t, K 0 t ∈ F ∩ U ∧ h (K 0 t) = 0 := fun t => hβ0 t ▸ hβh 0 t le_rfl hε
  have hKmem : ∀ p ∈ K.carrier, ∃ t, K 0 t = p := by
    intro p hp
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hp
    exact ⟨t, by rw [Subsingleton.elim i 0]⟩
  have hrec : ∀ x ∈ F ∩ U, ∃ θ, β (h x, θ) = x := by
    intro x hx
    obtain ⟨-, -, V, hV, θ, -, hθ⟩ := hFU x hx
    exact ⟨θ x, hθ x ⟨hx.1, mem_of_mem_nhds hV⟩⟩
  -- the part of the collar of height at most `ε / 2` is closed
  set T := β '' (Icc 0 (ε / 2) ×ˢ Icc 0 (2 * Real.pi)) with hT
  have hTc : IsClosed T := ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
    (hβ.continuousOn.mono fun z hz => ⟨⟨hz.1.1, hz.1.2.trans_lt he2⟩, mem_univ _⟩)).isClosed
  have hTU : T ⊆ U := by
    rintro _ ⟨⟨s, t⟩, ⟨hs, -⟩, rfl⟩
    exact (hβh s t hs.1 (hs.2.trans_lt he2)).1.2
  have hmemT : ∀ x ∈ F ∩ U, h x ≤ ε / 2 → x ∈ T := by
    intro x hx hle
    obtain ⟨θ, hθ⟩ := hrec x hx
    have hp : Function.Periodic (fun t => β (h x, t)) (2 * Real.pi) := fun t => hper _ t
    obtain ⟨t, ht, hteq⟩ := hp.exists_mem_Ico₀ Real.two_pi_pos θ
    exact ⟨(h x, t), ⟨⟨(hFU x hx).1, hle⟩, Ico_subset_Icc_self ht⟩, hteq.symm.trans hθ⟩
  refine ⟨e, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun p hp => ?_⟩
  · by_cases hxU : x ∈ U
    · refine ((hh.continuous.min (continuous_const (y := ε / 2))).continuousAt.congr
        ?_).continuousWithinAt
      filter_upwards [hU.mem_nhds hxU] with y hy
      simp [e, hy]
    · refine ContinuousWithinAt.congr_of_eventuallyEq (f := fun _ => ε / 2)
        continuousWithinAt_const ?_ (by simp [e, hxU])
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (hTc.isOpen_compl.mem_nhds fun h' => hxU (hTU h'))] with y hyF hyT
      by_cases hyU : y ∈ U
      · simp only [e, hyU, if_true]
        exact min_eq_right (le_of_lt (not_le.1 fun hle => hyT (hmemT y ⟨hyF, hyU⟩ hle)))
      · simp [e, hyU]
  · simp only [e]
    split_ifs with hxU
    · exact le_min (hFU x ⟨hx, hxU⟩).1 (by linarith)
    · linarith
  · constructor
    · intro h0
      by_cases hxU : x ∈ U
      · simp only [e, hxU, if_true] at h0
        have hx0 : h x = 0 := by
          rcases min_choice (h x) (ε / 2) with h1 | h1 <;> rw [h1] at h0
          · exact h0
          · linarith
        obtain ⟨θ, hθ⟩ := hrec x ⟨hx, hxU⟩
        rw [hx0, hβ0] at hθ
        exact hθ ▸ mem_iUnion.2 ⟨0, θ, rfl⟩
      · simp only [e, hxU, if_false] at h0
        linarith
    · intro hxK
      obtain ⟨t, rfl⟩ := hKmem x hxK
      simp only [e, (hK t).1.2, if_true, (hK t).2]
      exact min_eq_left (by linarith)
  obtain ⟨t₀, rfl⟩ := hKmem p hp
  obtain ⟨φ, hφ, hpφ, hF, hC⟩ := hedge _ hp
  have memF : ∀ x ∈ φ.source, x ∈ F ↔ φ x ∈ {y | y 0 = 0 ∧ 0 ≤ y 1} := fun x hx =>
    mem_iff_of_image_source_inter_eq φ hF hx
  have memC : ∀ x ∈ φ.source, x ∈ K.carrier ↔ φ x ∈ {y | y 0 = 0 ∧ y 1 = 0} := fun x hx =>
    mem_iff_of_image_source_inter_eq φ hC hx
  obtain ⟨hq0, hq1⟩ : φ (K 0 t₀) 0 = 0 ∧ φ (K 0 t₀) 1 = 0 := (memC _ hpφ).1 hp
  set H : EuclideanSpace ℝ (Fin 3) → ℝ := fun y => h (φ.symm y) with hH
  have hsymm : ContDiffOn ℝ ∞ φ.symm φ.target :=
    (contMDiffOn_symm_of_mem_maximalAtlas hφ).contDiffOn
  have hqt : φ (K 0 t₀) ∈ φ.target := φ.map_source hpφ
  have hHs : ContDiffAt ℝ ∞ H (φ (K 0 t₀)) :=
    hh.contDiffAt.comp _ (hsymm.contDiffAt (φ.open_target.mem_nhds hqt))
  set D := fderiv ℝ H (φ (K 0 t₀)) with hD
  have hstrict : HasStrictFDerivAt H D (φ (K 0 t₀)) := hHs.hasStrictFDerivAt (by simp)
  set O : Set (EuclideanSpace ℝ (Fin 3)) :=
    φ.target ∩ φ.symm ⁻¹' (U ∩ {x | h x < ε / 2}) with hOdef
  have hO : IsOpen O :=
    φ.isOpen_inter_preimage_symm (hU.inter (isOpen_lt hh.continuous continuous_const))
  have hqO : φ (K 0 t₀) ∈ O := by
    refine ⟨hqt, ?_⟩
    rw [mem_preimage, φ.left_inv hpφ]
    exact ⟨(hK t₀).1.2, by rw [mem_ofPred_eq, (hK t₀).2]; linarith⟩
  have hline : ∀ y ∈ O, y 0 = 0 → y 1 = 0 → H y = 0 := by
    intro y hy h0 h1
    have hyK : φ.symm y ∈ K.carrier :=
      (memC _ (φ.map_target hy.1)).2 (by rw [φ.right_inv hy.1]; exact ⟨h0, h1⟩)
    obtain ⟨t, ht⟩ := hKmem _ hyK
    rw [hH]
    dsimp only
    rw [← ht, (hK t).2]
  have hhalf : ∀ y ∈ O, y 0 = 0 → 0 ≤ y 1 → 0 ≤ H y := by
    intro y hy h0 h1
    exact (hFU _ ⟨(memF _ (φ.map_target hy.1)).2 (by rw [φ.right_inv hy.1]; exact ⟨h0, h1⟩),
      hy.2.1⟩).1
  -- the transverse derivative does not vanish
  have hD2 : D (EuclideanSpace.single 2 1) = 0 := by
    have hline' : (fun s : ℝ => H (φ (K 0 t₀) + s • EuclideanSpace.single 2 1)) =ᶠ[𝓝 0]
        fun _ => 0 := by
      have hc : Continuous fun s : ℝ =>
          φ (K 0 t₀) + s • (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)) := by fun_prop
      have h0 : φ (K 0 t₀) + (0 : ℝ) • EuclideanSpace.single 2 1 ∈ O := by simpa using hqO
      filter_upwards [hc.continuousAt.preimage_mem_nhds (hO.mem_nhds h0)] with s hs
      exact hline _ hs (by simp [hq0]) (by simp [hq1])
    have h1 : HasDerivAt (fun s : ℝ => φ (K 0 t₀) + s • EuclideanSpace.single 2 1)
        (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
        (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3))).const_add (φ (K 0 t₀))
    have h2 := hstrict.hasFDerivAt.comp_hasDerivAt_of_eq 0 h1 (by simp)
    exact h2.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hline')
  have hD1 : D (EuclideanSpace.single 1 1) ≠ 0 := by
    intro h0
    -- the radial curve of the collar, read in the chart
    set c : ℝ → EuclideanSpace ℝ (Fin 3) := fun s => φ (β (s, t₀)) with hc
    have hmem0 : ((0 : ℝ), t₀) ∈ Ico (0 : ℝ) ε ×ˢ (univ : Set ℝ) := ⟨⟨le_rfl, hε⟩, mem_univ _⟩
    have hc0 : c 0 = φ (K 0 t₀) := by rw [hc]; dsimp only; rw [hβ0]
    have hβd : DifferentiableWithinAt ℝ (fun s => β (s, t₀)) (Ico 0 ε) 0 :=
      ((hβ.differentiableOn (by simp)) (0, t₀) hmem0).comp (0 : ℝ)
        (differentiableWithinAt_id.prodMk (differentiableWithinAt_const t₀))
        (show MapsTo (fun s : ℝ => (s, t₀)) (Ico 0 ε) (Ico 0 ε ×ˢ univ) from
          fun s hs => ⟨hs, mem_univ _⟩)
    have hφd : DifferentiableAt ℝ φ (β (0, t₀)) := by
      rw [hβ0]
      exact ((contMDiffOn_of_mem_maximalAtlas hφ).contDiffOn.contDiffAt
        (φ.open_source.mem_nhds hpφ)).differentiableAt (by simp)
    have hcd : DifferentiableWithinAt ℝ c (Ico 0 ε) 0 :=
      hφd.comp_differentiableWithinAt 0 hβd
    set v := derivWithin c (Ico 0 ε) 0 with hv
    have hcv : HasDerivWithinAt c v (Ico 0 ε) 0 := hcd.hasDerivWithinAt
    have hu : UniqueDiffWithinAt ℝ (Ico (0 : ℝ) ε) 0 :=
      uniqueDiffOn_Ico (0 : ℝ) ε 0 (show (0 : ℝ) ∈ Ico 0 ε from ⟨le_rfl, hε⟩)
    have hev : ∀ᶠ s in 𝓝[Ico 0 ε] (0 : ℝ), β (s, t₀) ∈ φ.source := by
      refine hβd.continuousWithinAt.preimage_mem_nhdsWithin ?_
      rw [hβ0]
      exact φ.open_source.mem_nhds hpφ
    have hv0 : v 0 = 0 := by
      have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivWithinAt
        (0 : ℝ) hcv
      refine hu.eq_deriv _ h1 ((hasDerivWithinAt_const (0 : ℝ) (Ico 0 ε) (0 : ℝ)).congr_of_eventuallyEq
        ?_ ?_)
      · filter_upwards [hev, self_mem_nhdsWithin] with s hs hsI
        exact ((memF _ hs).1 (hβh s t₀ hsI.1 hsI.2).1.1).1
      · change c 0 0 = 0
        rw [hc0, hq0]
    have h1 : HasDerivWithinAt (fun s => H (c s)) (D v) (Ico 0 ε) 0 :=
      hstrict.hasFDerivAt.comp_hasDerivWithinAt_of_eq 0 hcv hc0.symm
    have h2 : D v = 1 := by
      refine hu.eq_deriv _ h1 ((hasDerivWithinAt_id (0 : ℝ) (Ico 0 ε)).congr_of_eventuallyEq ?_ ?_)
      · filter_upwards [hev, self_mem_nhdsWithin] with s hs hsI
        simp only [hH, hc, φ.left_inv hs, id_eq, (hβh s t₀ hsI.1 hsI.2).2]
      · simp only [hH, hc0, φ.left_inv hpφ, (hK t₀).2, id_eq]
    have h3 : v = v 1 • EuclideanSpace.single 1 1 + v 2 • EuclideanSpace.single 2 1 := by
      ext i
      fin_cases i <;> simp [hv0]
    rw [h3, map_add, map_smul, map_smul, h0, hD2] at h2
    simp at h2
  obtain ⟨m, hqm, hmO, hm0, hmiff⟩ :=
    exists_edgeChart_of_transverse hq0 hq1 hstrict hD1 hO hqO hline hhalf
  refine ⟨φ.trans m, ⟨hpφ, hqm⟩, fun x hx => ?_, fun x hx hxF => ?_⟩
  · rw [memF x hx.1]
    exact hmiff _ hx.2
  · have hxm : φ x ∈ m.source := hx.2
    obtain ⟨-, hxO⟩ := hmO hxm
    rw [mem_preimage, φ.left_inv hx.1] at hxO
    show e x = m (φ x) 0
    rw [hm0 _ hxm]
    simp only [e, hxO.1, if_true, hH, φ.left_inv hx.1]
    exact min_eq_left (le_of_lt hxO.2)

end Knot.AlexanderOne
