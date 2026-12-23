/-
Estimates for the maps of a cell near the complex structure.
-/
import Canon.Lemmas.FloerTheory.BorderedNice.Planar.Caccioppoli
import Canon.Lemmas.FloerTheory.BorderedNice.Planar.CircleAverage
import Canon.Lemmas.FloerTheory.BorderedNice.Regularity.Proofs.ConformalModel
import Canon.Lemmas.FloerTheory.BorderedNice.Regularity.StructureBound
import Canon.Lemmas.FloerTheory.BorderedNice.Regularity.Witness

/-!
# Estimates near the complex structure

In a conformal model a map of the cell for a structure within `ε` of the complex one has complex
linear derivative for a structure within `ε` of the standard one.  Its derivative is integrable
with a bound that does not depend on the structure, so the averages of it over arcs about the
centre are, up to a multiple of `ε`, those of a map for the complex structure.

## Main definitions

* `FloerTheory.BorderedNice.Cell.IsDiscMap`: the maps of a cell.

## Main results

* `FloerTheory.BorderedNice.Cell.exists_isDiscMap`: a curve has one.
* `FloerTheory.BorderedNice.Cell.ConformalModel.exists_average_bound`: the averages.
-/

open Set Filter Metric MeasureTheory HeegaardFloer BorderedFloer BorderedFloer.Strips
open scoped Real Topology Manifold ContDiff

noncomputable section

namespace FloerTheory.BorderedNice.Cell

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {n : H.Surface → ℤ} (C : Cell H x y ρs n)

/-- A map of the open disc of a cell to the strip that solves the equation of the structures and
has real part one on the lower and zero on the upper edges. -/
structure IsDiscMap (J : H.StructureFamily) (f : H.Surface → ℂ) : Prop where
  /-- It is smooth. -/
  smooth : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f (C.param '' ball 0 1)
  /-- It maps into the open strip. -/
  re_mem : ∀ a ∈ C.param '' ball 0 1, (f a).re ∈ Ioo (0 : ℝ) 1
  /-- It solves the equation. -/
  equation : ∀ a ∈ C.param '' ball 0 1,
    let d : ℂ → ℂ := fun η => mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f a η
    ∀ ξ : ℂ, d (J (f a).re a ξ) = Complex.I * d ξ
  /-- The limit at the lower edges. -/
  tendsto_alpha : ∀ a ∈ C.alphaEdges, a ∉ C.betaEdges →
    Tendsto (fun b => (f b).re) (𝓝[C.param '' ball 0 1] a) (𝓝 1)
  /-- The limit at the upper edges. -/
  tendsto_beta : ∀ a ∈ C.betaEdges, a ∉ C.alphaEdges →
    Tendsto (fun b => (f b).re) (𝓝[C.param '' ball 0 1] a) (𝓝 0)

/-- A curve whose domain is the cell has a map of the cell. -/
theorem exists_isDiscMap {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
    [CompactSpace X] [BorderedRiemannSurface X] {J : H.StructureFamily} {V : Set H.Surface}
    {Pm Pp E : Set X} {u : X → H.Surface} {v : X → ℂ} (h : H.IsEmbeddedCurve J x y ρs Pm Pp E u v)
    (hn : H.IsDomain u n)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) :
    ∃ f, C.IsDiscMap J f ∧ ∀ q, u q ∈ C.param '' ball 0 1 → f (u q) = v q := by
  obtain ⟨f, hf, hsm, hd⟩ := C.exists_map h hn hJ
  exact ⟨f, ⟨hsm, fun a ha => (hd a ha).1, fun a ha => (hd a ha).2,
    fun a => (C.tendsto_re_map h hn hJ hf (a := a)).1,
    fun a => (C.tendsto_re_map h hn hJ hf (a := a)).2⟩, hf⟩

namespace ConformalModel

variable {C} {a₀ : H.Surface} (M : C.ConformalModel a₀) {J : H.StructureFamily}
  {f : H.Surface → ℂ}

/-- The model takes the open disc into that of the cell. -/
theorem map_mem {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : M.map z ∈ C.param '' ball 0 1 :=
  M.image_ball ▸ mem_image_of_mem _ hz

/-- A map of the cell read in a model is smooth, with real part in the unit interval and the same
limits as the potential, and has complex linear derivative for a structure as near the standard one
as the structures of the surface are to the complex one. -/
theorem exists_reading (hf : C.IsDiscMap J f) {ε : ℝ}
    (hε : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (a : H.Surface) (v : ℂ),
      ‖(show ℂ from J s a v) - Complex.I * v‖ ≤ ε * ‖v‖) :
    ContDiffOn ℝ ∞ (f ∘ M.map) (ball 0 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ((f ∘ M.map) z).re ∈ Icc (0 : ℝ) 1) ∧
      (∀ c : ℂ, ‖c‖ = 1 → c ∉ M.sing →
        Tendsto (fun z => ((f ∘ M.map) z).re - M.potential z) (𝓝[ball 0 1] c) (𝓝 0)) ∧
      ∃ T : ℂ → ℂ →L[ℝ] ℂ, (∀ z ∈ ball (0 : ℂ) 1, ∀ a : ℂ,
          ‖T z a - Complex.I * a‖ ≤ ε * ‖a‖) ∧
        ∀ z ∈ ball (0 : ℂ) 1, ∀ a : ℂ,
          fderiv ℝ (f ∘ M.map) z (T z a) = Complex.I * fderiv ℝ (f ∘ M.map) z a := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := IsManifold.real_of_complex _
  have hG : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ M.map (ball 0 1) :=
    StableMappingClass.Moduli.contMDiffOn_real_of_mdifferentiableOn isOpen_ball
      fun z hz => (M.mdifferentiableAt z hz).mdifferentiableWithinAt
  have hF : ContDiffOn ℝ ∞ (f ∘ M.map) (ball 0 1) :=
    contMDiffOn_iff_contDiffOn.1 (hf.smooth.comp hG fun z hz => M.map_mem hz)
  refine ⟨hF, fun z hz => Ioo_subset_Icc_self (hf.re_mem _ (M.map_mem hz)), fun c hc hcS => ?_, ?_⟩
  · have hmap : Tendsto M.map (𝓝[ball 0 1] c) (𝓝[C.param '' ball 0 1] M.map c) :=
      (((M.continuousOn c (mem_closedBall_zero_iff.2 hc.le)).mono
        ball_subset_closedBall).tendsto_nhdsWithin fun z hz => M.map_mem hz)
    rcases M.limit c hc hcS with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · simpa using ((hf.tendsto_alpha _ h1 h2).comp hmap).sub h3
    · simpa using ((hf.tendsto_beta _ h1 h2).comp hmap).sub h3
  -- the structure pulled back by the multiplication that the derivative is
  set d : ℂ → ℂ := fun z => mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) M.map z (1 : ℂ)
  set K : ℂ → ℂ →L[ℝ] ℂ := fun z => J (f (M.map z)).re (M.map z)
  set T : ℂ → ℂ →L[ℝ] ℂ := fun z => (ContinuousLinearMap.mul ℝ ℂ (d z)⁻¹).comp
    ((K z).comp (ContinuousLinearMap.mul ℝ ℂ (d z)))
  refine ⟨T, fun z hz a => ?_, fun z hz a => ?_⟩
  · have hd : d z ≠ 0 := M.mfderiv_ne_zero z hz
    have h : ‖K z (d z * a) - Complex.I * (d z * a)‖ ≤ ε * ‖d z * a‖ :=
      hε _ (Ioo_subset_Icc_self (hf.re_mem _ (M.map_mem hz))) _ _
    have e : T z a - Complex.I * a = (d z)⁻¹ * (K z (d z * a) - Complex.I * (d z * a)) := by
      show (d z)⁻¹ * K z (d z * a) - _ = _
      field_simp
    rw [e, norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 hd)]
    refine h.trans_eq ?_
    rw [norm_mul]
    ring
  · have hd : d z ≠ 0 := M.mfderiv_ne_zero z hz
    set L : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) M.map z
    set D : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (M.map z)
    have hL : ∀ v : ℂ, L v = v * d z := by
      intro v
      obtain ⟨hI, -⟩ := mfderiv_real_of_mdifferentiableAt (M.mdifferentiableAt z hz)
      have hLI : L Complex.I = Complex.I * L 1 := hI
      have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by
        simp [Complex.real_smul, Complex.re_add_im]
      conv_lhs => rw [hv]
      rw [map_add, map_smul, map_smul, hLI, Complex.real_smul, Complex.real_smul, ← mul_assoc,
        ← add_mul, Complex.re_add_im]
      rfl
    have hc : fderiv ℝ (f ∘ M.map) z = D.comp L := by
      rw [← mfderiv_eq_fderiv]
      exact mfderiv_comp z ((hf.smooth.contMDiffAt
        (C.isOpen_image.mem_nhds (M.map_mem hz))).mdifferentiableAt (by simp))
          ((hG.contMDiffAt (isOpen_ball.mem_nhds hz)).mdifferentiableAt (by simp))
    rw [hc]
    show D (L (T z a)) = Complex.I * D (L a)
    rw [hL, hL]
    have e : T z a * d z = K z (a * d z) := by
      show (d z)⁻¹ * K z (d z * a) * d z = _
      rw [mul_comm (d z) a]
      field_simp
    rw [e]
    exact hf.equation _ (M.map_mem hz) _

/-- **The averages over arcs about the centre** are near those of a map for the complex
structure: over circles the real parts, over arcs the imaginary parts, corrected along the radii
by the real parts. -/
theorem exists_average_bound {j : H.StructureFamily} {f₀ : H.Surface → ℂ}
    (hf₀ : C.IsDiscMap j f₀)
    (hj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (a : H.Surface) (v : ℂ), (show ℂ from j s a v) = Complex.I * v) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (J : H.StructureFamily) (f : H.Surface → ℂ) (ε : ℝ), C.IsDiscMap J f →
      0 ≤ ε → ε ≤ 1 / 8 →
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ (a : H.Surface) (v : ℂ),
        ‖(show ℂ from J s a v) - Complex.I * v‖ ≤ ε * ‖v‖) →
      let G : ℂ → ℂ := fun z => f (M.map z) - f₀ (M.map z)
      (∀ r : ℝ, 0 < r → r < 1 → |∫ t in -π..π, (G (circleMap 0 r t)).re| ≤ ε / r * L) ∧
      ∀ r R : ℝ, 0 < r → r ≤ R → R < 1 → ∀ a b : ℝ, -π ≤ a → a ≤ b → b ≤ π →
        |(∫ t in a..b, ((G (circleMap 0 R t)).im - (G (circleMap 0 r t)).im)) +
          ∫ ρ in r..R, ρ⁻¹ * ((G (circleMap 0 ρ b)).re - (G (circleMap 0 ρ a)).re)| ≤
            ε / r * L := by
  obtain ⟨L, hL⟩ := exists_integral_norm_fderiv_le M.norm_sing M.potential_contDiffOn
    M.potential_mem M.norm_fderiv_potential_le
  obtain ⟨hF₀, hb₀, hlim₀, T₀, hT₀, heq₀⟩ := M.exists_reading hf₀ (ε := 0) fun s hs a v => by
    rw [hj s hs a v, sub_self, norm_zero, zero_mul]
  set F₀ := f₀ ∘ M.map
  have hF₀d : DifferentiableOn ℂ F₀ (ball 0 1) := by
    intro z hz
    have hd := ((hF₀.differentiableOn (by simp)).differentiableAt
      (isOpen_ball.mem_nhds hz)).hasFDerivAt
    have hTI : ∀ a, T₀ z a = Complex.I * a := fun a => by
      have := hT₀ z hz a
      rw [zero_mul] at this
      exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
    have hlin := eq_mul_of_map_I_mul (L := fderiv ℝ F₀ z) fun a => by rw [← hTI, heq₀ z hz]
    have hfd : HasFDerivAt F₀ (ContinuousLinearMap.toSpanSingleton ℂ (fderiv ℝ F₀ z 1)) z :=
      hasFDerivAt_of_restrictScalars ℝ hd (ContinuousLinearMap.ext fun a => by simp [hlin a])
    exact hfd.differentiableAt.differentiableWithinAt
  have hint₀ := hL F₀ T₀ hF₀ (fun z hz a => (hT₀ z hz a).trans
    (by gcongr; norm_num)) heq₀ hb₀ hlim₀
  refine ⟨|L|, abs_nonneg _, fun J f ε hf hε0 hε8 hJ => ?_⟩
  intro G
  obtain ⟨hF, hb, hlim, T, hT, heq⟩ := M.exists_reading hf hJ
  set F := f ∘ M.map
  obtain ⟨hint, hle⟩ := hL F T hF (fun z hz a => (hT z hz a).trans (by gcongr)) heq hb hlim
  have hLle : ∀ r : ℝ, 0 < r →
      ε / r * ∫ z in ball (0 : ℂ) 1, ‖fderiv ℝ F z‖ ≤ ε / r * |L| := fun r hr =>
    mul_le_mul_of_nonneg_left (hle.trans (le_abs_self L)) (div_nonneg hε0 hr.le)
  refine ⟨fun r hr hr1 => ?_, fun r R hr hrR hR a b ha hab hb' => ?_⟩
  · have hmem := circleMap_mem_ball_one (show |r| < 1 by rwa [abs_of_pos hr])
    have hi : ∀ g : ℂ → ℂ, ContinuousOn g (ball 0 1) →
        IntervalIntegrable (fun t => (g (circleMap 0 r t)).re) volume (-π) π := fun g hg =>
      (Complex.continuous_re.comp
        (hg.comp_continuous (continuous_circleMap 0 r) hmem)).intervalIntegrable _ _
    have hsplit : ∫ t in -π..π, (G (circleMap 0 r t)).re =
        (∫ t in -π..π, (F (circleMap 0 r t)).re) - 2 * π * (F₀ 0).re := by
      rw [← integral_re_circleMap hF₀d (show |r| < 1 by rwa [abs_of_pos hr]),
        ← intervalIntegral.integral_sub (hi F hF.continuousOn) (hi F₀ hF₀.continuousOn)]
      rfl
    rw [hsplit]
    refine (abs_integral_re_sub_two_pi_mul_le hε0 (hF.of_le (by exact_mod_cast le_top)) hT heq hint
      hF₀d hb hb₀ (S := M.sing) (fun c hc hcS => ?_) hr hr1).trans (hLle r hr)
    simpa using (hlim c hc hcS).sub (hlim₀ c hc hcS)
  -- turned by a right angle
  have key : ∀ (g : ℂ → ℂ) (U : ℂ → ℂ →L[ℝ] ℂ) (η : ℝ), 0 ≤ η → ContDiffOn ℝ ∞ g (ball 0 1) →
      (∀ z ∈ ball (0 : ℂ) 1, ∀ a : ℂ, ‖U z a - Complex.I * a‖ ≤ η * ‖a‖) →
      (∀ z ∈ ball (0 : ℂ) 1, ∀ a : ℂ, fderiv ℝ g z (U z a) = Complex.I * fderiv ℝ g z a) →
      IntegrableOn (fun z => ‖fderiv ℝ g z‖) (ball 0 1) →
      |(∫ t in a..b, ((g (circleMap 0 R t)).im - (g (circleMap 0 r t)).im)) +
        ∫ ρ in r..R, ρ⁻¹ * ((g (circleMap 0 ρ b)).re - (g (circleMap 0 ρ a)).re)| ≤
          η / r * ∫ z in ball (0 : ℂ) 1, ‖fderiv ℝ g z‖ := by
    intro g U η hη hg hU hgeq hgi
    set e : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ (-Complex.I)
    have hderiv : ∀ z ∈ ball (0 : ℂ) 1, fderiv ℝ (e ∘ g) z = e.comp (fderiv ℝ g z) := fun z hz =>
      (e.hasFDerivAt.comp z ((hg.differentiableOn (by simp)).differentiableAt
        (isOpen_ball.mem_nhds hz)).hasFDerivAt).fderiv
    have hnorm : ∀ z ∈ ball (0 : ℂ) 1, ‖fderiv ℝ (e ∘ g) z‖ = ‖fderiv ℝ g z‖ := fun z hz => by
      rw [hderiv z hz]
      refine le_antisymm ?_ ?_ <;> refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
        fun v => ?_
      · simpa [e] using (fderiv ℝ g z).le_opNorm v
      · simpa [e] using (e.comp (fderiv ℝ g z)).le_opNorm v
    have hi' : IntegrableOn (fun z => ‖fderiv ℝ (e ∘ g) z‖) (ball 0 1) :=
      hgi.congr_fun (fun z hz => (hnorm z hz).symm) measurableSet_ball
    have h := abs_integral_arc_sub_le hη ((e.contDiff.comp_contDiffOn hg).of_le
      (by exact_mod_cast le_top)) hU (fun z hz c => by
        rw [hderiv z hz, ContinuousLinearMap.comp_apply, hgeq z hz]
        simp [e]) hi' hr hrR hR ha hab hb'
    rw [setIntegral_congr_fun measurableSet_ball hnorm] at h
    have hre : ∀ w, ((e ∘ g) w).re = (g w).im := fun w => by simp [e]
    have him : ∀ w, ((e ∘ g) w).im = -(g w).re := fun w => by simp [e]
    simp only [hre, him, neg_sub_neg] at h
    refine le_of_eq_of_le ?_ h
    rw [sub_eq_add_neg _ (∫ ρ in r..R, _), ← intervalIntegral.integral_neg]
    congr 2
    exact intervalIntegral.integral_congr fun ρ _ => by ring
  -- for the complex structure the sum vanishes
  have h1 := (key F T ε hε0 hF hT heq hint).trans (hLle r hr)
  have h0 := key F₀ T₀ 0 le_rfl hF₀ hT₀ heq₀ hint₀.1
  rw [zero_div, zero_mul, abs_nonpos_iff] at h0
  have hmemρ : ∀ ρ ∈ Icc r R, ∀ t, circleMap 0 ρ t ∈ ball (0 : ℂ) 1 := fun ρ hρ t =>
    circleMap_mem_ball_one (by rw [abs_of_pos (hr.trans_le hρ.1)]; exact hρ.2.trans_lt hR) t
  have hiT : ∀ g : ℂ → ℂ, ContinuousOn g (ball 0 1) → IntervalIntegrable
      (fun t => (g (circleMap 0 R t)).im - (g (circleMap 0 r t)).im) volume a b := fun g hg =>
    ((Complex.continuous_im.comp (hg.comp_continuous (continuous_circleMap 0 R)
      (hmemρ R (right_mem_Icc.2 hrR)))).sub (Complex.continuous_im.comp (hg.comp_continuous
        (continuous_circleMap 0 r) (hmemρ r (left_mem_Icc.2 hrR))))).intervalIntegrable _ _
  have hiR : ∀ g : ℂ → ℂ, ContinuousOn g (ball 0 1) → IntervalIntegrable
      (fun ρ => ρ⁻¹ * ((g (circleMap 0 ρ b)).re - (g (circleMap 0 ρ a)).re)) volume r R :=
    fun g hg => by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hrR]
    have hc : ∀ t, ContinuousOn (fun ρ => (g (circleMap 0 ρ t)).re) (Icc r R) := fun t =>
      Complex.continuous_re.comp_continuousOn
        (hg.comp (by unfold circleMap; fun_prop) fun ρ hρ => hmemρ ρ hρ t)
    exact (continuousOn_id.inv₀ fun ρ hρ => (hr.trans_le hρ.1).ne').mul ((hc b).sub (hc a))
  have eT : ∫ t in a..b, ((G (circleMap 0 R t)).im - (G (circleMap 0 r t)).im) =
      (∫ t in a..b, ((F (circleMap 0 R t)).im - (F (circleMap 0 r t)).im)) -
        ∫ t in a..b, ((F₀ (circleMap 0 R t)).im - (F₀ (circleMap 0 r t)).im) := by
    rw [← intervalIntegral.integral_sub (hiT F hF.continuousOn) (hiT F₀ hF₀.continuousOn)]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [G, F, F₀, Function.comp_apply, Complex.sub_im]
    ring
  have eR : ∫ ρ in r..R, ρ⁻¹ * ((G (circleMap 0 ρ b)).re - (G (circleMap 0 ρ a)).re) =
      (∫ ρ in r..R, ρ⁻¹ * ((F (circleMap 0 ρ b)).re - (F (circleMap 0 ρ a)).re)) -
        ∫ ρ in r..R, ρ⁻¹ * ((F₀ (circleMap 0 ρ b)).re - (F₀ (circleMap 0 ρ a)).re) := by
    rw [← intervalIntegral.integral_sub (hiR F hF.continuousOn) (hiR F₀ hF₀.continuousOn)]
    refine intervalIntegral.integral_congr fun ρ _ => ?_
    simp only [G, F, F₀, Function.comp_apply, Complex.sub_re]
    ring
  rw [eT, eR, sub_add_sub_comm, h0, sub_zero]
  exact h1

end ConformalModel

end FloerTheory.BorderedNice.Cell
