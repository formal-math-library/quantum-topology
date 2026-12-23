/-
The core of the model crosscap and its transfer linking number with itself.
-/
import Canon.Lemmas.Analysis.Hadamard
import Canon.Lemmas.GordonLitherland.CrosscapLift
import Canon.Lemmas.GordonLitherland.CrosscapLinking

/-!
# The core of the crosscap against itself

Short pushes of a closed curve along fields with a positive component in a normal direction miss
the curve.  So the pushes of the core along the normal of the new surface are homotopic, off the
core, to the pushes of the model, and the transfer linking number of the core with itself is
minus the sign of the chart.

## Main results

* `Knot.GordonLitherland.eventually_forall_ne_self_add_smul`.
* `Knot.GordonLitherland.EdgeBox.isTransferLinkingNumber_coreLoop`.
-/

open Set Metric Filter Knot.GordonLitherland.Crosscap
open scoped Manifold ContDiff Topology

noncomputable section

namespace Knot.GordonLitherland

/-- **Short pushes miss the curve.**  A closed embedded curve is missed by its short pushes along
a continuous family of fields with positive component in a direction normal to it. -/
theorem eventually_forall_ne_self_add_smul {c ν : ℝ → E3} (hc : ContDiff ℝ ∞ c)
    (hper : Function.Periodic c (2 * Real.pi))
    (hinj : ∀ s t, c s = c t → ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hd : ∀ t, deriv c t ≠ 0) (hν : ∀ t, inner ℝ (ν t) (deriv c t) = (0 : ℝ))
    {V : ℝ × ℝ × ℝ → E3} (hV : Continuous V)
    (hpos : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, (0 : ℝ) < inner ℝ (ν t) (V (s, 0, t))) (b : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc 0 b, ∀ u,
      c u ≠ c t + ε • V (s, ε, t) := by
  set K : Set (ℝ × ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 b ×ˢ Icc (-Real.pi) Real.pi
  have key : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ q ∈ K, 0 < ε →
      c (q.2.1 + q.2.2) ≠ c q.2.1 + ε • V (q.1, ε, q.2.1) := by
    refine (isCompact_Icc.prod (isCompact_Icc.prod
      isCompact_Icc)).eventually_forall_of_forall_eventually ?_
    rintro ⟨s, t, h⟩ ⟨hs, -, hh⟩
    have hVc : Continuous fun z : ℝ × ℝ × ℝ × ℝ => V (z.2.1, z.1, z.2.2.1) := by fun_prop
    have hcc := hc.continuous
    rcases ne_or_eq (c (t + h)) (c t) with hne | heq
    · have hop : IsOpen {z : ℝ × ℝ × ℝ × ℝ |
          c (z.2.2.1 + z.2.2.2) ≠ c z.2.2.1 + z.1 • V (z.2.1, z.1, z.2.2.1)} :=
        isOpen_ne_fun (by fun_prop) ((hcc.comp (by fun_prop)).add (continuous_fst.smul hVc))
      filter_upwards [hop.mem_nhds (x := ((0 : ℝ), s, t, h)) (by simpa using hne)] with z hz _
      exact hz
    · obtain ⟨k, hk⟩ := hinj _ _ heq
      rw [add_sub_cancel_left] at hk
      have hk0 : k = 0 := by
        have h1 : (-1 : ℝ) < k := by nlinarith [Real.pi_pos, hh.1]
        have h2 : (k : ℝ) < 1 := by nlinarith [Real.pi_pos, hh.2]
        have h1' : (-1 : ℤ) < k := by exact_mod_cast h1
        have h2' : k < (1 : ℤ) := by exact_mod_cast h2
        omega
      obtain rfl : h = 0 := by simpa [hk0] using hk
      set ν₀ := ν t
      set d := deriv c t
      set m := inner ℝ ν₀ (V (s, 0, t)) with hm
      set M := ‖V (s, 0, t)‖ + 1
      have hm0 : 0 < m := hpos s hs t
      have hd0 : 0 < ‖d‖ := norm_pos_iff.2 (hd t)
      set η := min (‖d‖ / 2) (m * ‖d‖ / (8 * ((‖ν₀‖ + 1) * M))) with hη
      have hη0 : 0 < η := lt_min (by positivity) (by positivity)
      have hstrict : HasStrictDerivAt c d t :=
        (hc.contDiffAt.hasStrictDerivAt (by simp))
      have hlin : ∀ᶠ z : ℝ × ℝ × ℝ × ℝ in 𝓝 ((0 : ℝ), s, t, (0 : ℝ)),
          ‖c (z.2.2.1 + z.2.2.2) - c z.2.2.1 - z.2.2.2 • d‖ ≤ η * |z.2.2.2| := by
        have hmap : Tendsto (fun z : ℝ × ℝ × ℝ × ℝ => (z.2.2.1 + z.2.2.2, z.2.2.1))
            (𝓝 ((0 : ℝ), s, t, (0 : ℝ))) (𝓝 (t, t)) :=
          Continuous.tendsto' (by fun_prop) _ _ (by simp)
        filter_upwards [hmap.eventually (hstrict.hasStrictFDerivAt.isLittleO.bound hη0)] with z hz
        simpa using hz
      have hin : ∀ᶠ z : ℝ × ℝ × ℝ × ℝ in 𝓝 ((0 : ℝ), s, t, (0 : ℝ)),
          m / 2 < inner ℝ ν₀ (V (z.2.1, z.1, z.2.2.1)) :=
        ((continuous_const.inner hVc).tendsto _).eventually_const_lt (by
          show m / 2 < inner ℝ ν₀ (V (s, 0, t))
          linarith [hm])
      have hno : ∀ᶠ z : ℝ × ℝ × ℝ × ℝ in 𝓝 ((0 : ℝ), s, t, (0 : ℝ)),
          ‖V (z.2.1, z.1, z.2.2.1)‖ < M :=
        (hVc.norm.tendsto _).eventually_lt_const (lt_add_one ‖V (s, 0, t)‖)
      filter_upwards [hlin, hin, hno] with z h1 h2 h3 hz he
      obtain ⟨e, s', t', h'⟩ := z
      simp only at h1 h2 h3 hz he
      rw [he, add_sub_cancel_left] at h1
      set w := V (s', e, t')
      have hM : 0 < M := by positivity
      have hb : |h'| * ‖d‖ ≤ 2 * (e * M) := by
        have := norm_le_norm_add_norm_sub' (h' • d) (e • w)
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg hz.le,
          norm_sub_rev] at this
        nlinarith [mul_le_mul_of_nonneg_right (min_le_left _ _ : η ≤ ‖d‖ / 2) (abs_nonneg h'),
          mul_le_mul_of_nonneg_left h3.le hz.le]
      have hi := (le_abs_self _).trans (abs_real_inner_le_norm ν₀ (e • w - h' • d))
      rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, hν t, mul_zero,
        sub_zero] at hi
      have h4 : (‖ν₀‖ + 1) * η * |h'| ≤ e * m / 4 := by
        have h5 : (‖ν₀‖ + 1) * η ≤ m * ‖d‖ / (8 * M) := by
          refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans (le_of_eq ?_)
          field_simp
        refine (mul_le_mul_of_nonneg_right h5 (abs_nonneg h')).trans ?_
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left hb hm0.le]
      nlinarith [mul_le_mul_of_nonneg_left h1 (norm_nonneg ν₀), mul_lt_mul_of_pos_left h2 hz,
        mul_nonneg hη0.le (abs_nonneg h'), mul_pos hz hm0]
  filter_upwards [key.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with ε hε hε0 s hs t ht u
  set h := toIcoMod Real.two_pi_pos (-Real.pi) (u - t) with hh
  have hmem := toIcoMod_mem_Ico Real.two_pi_pos (-Real.pi) (u - t)
  have e : c (t + h) = c u := by
    have e1 : t + h = u - toIcoDiv Real.two_pi_pos (-Real.pi) (u - t) • (2 * Real.pi) := by
      rw [hh, toIcoMod]
      abel
    rw [e1, hper.sub_zsmul_eq]
  rw [← e]
  exact hε (s, t, h) ⟨hs, ht, hmem.1, by linarith [hmem.2]⟩ hε0

/-- Pushes that are homotopic off a closed curve link it alike. -/
theorem curveLinkingNumber_eq_of_homotopy_compl {a x y : ℝ → E3} (ha : ContDiff ℝ ∞ a)
    (hap : Function.Periodic a (2 * Real.pi)) (hx : IsLoopIn (range a)ᶜ x)
    (hy : IsLoopIn (range a)ᶜ y) {H : ℝ → ℝ → E3}
    (hH : ContinuousOn (fun p : ℝ × ℝ => H p.1 p.2) (Icc 0 1 ×ˢ Icc 0 (2 * Real.pi)))
    (hHa : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc 0 (2 * Real.pi), H s t ∈ (range a)ᶜ)
    (hclosed : ∀ s ∈ Icc (0 : ℝ) 1, H s 0 = H s (2 * Real.pi))
    (h0 : EqOn (H 0) x (Icc 0 (2 * Real.pi))) (h1 : EqOn (H 1) y (Icc 0 (2 * Real.pi))) :
    curveLinkingNumber a x = curveLinkingNumber a y := by
  have hswap : ∀ z, IsLoopIn (range a)ᶜ z → curveLinkingNumber a z = curveLinkingNumber z a := by
    intro z hz
    rw [curveLinkingNumber, curveLinkingNumber, Knot.linkingIntegral_symm
      (ha.of_le ENat.LEInfty.out) (hz.contDiff.of_le ENat.LEInfty.out)
      fun s t h => hz.mem t ⟨s, h⟩]
  rw [hswap x hx, hswap y hy]
  exact curveLinkingNumber_eq_of_homotopy hx hy
    ⟨ha, hap, fun t h => h (mem_range_self t)⟩ hH hHa hclosed h0 h1

/-- The velocity of the core does not vanish. -/
theorem Crosscap.deriv_core_ne_zero (t : ℝ) : deriv core t ≠ 0 := fun h => by
  have hlt : Submodule.span ℝ ({coreAcross t, coreNormal t} : Set E3) < ⊤ := by
    refine Submodule.lt_top_of_finrank_lt_finrank ?_
    have h2 := finrank_span_le_card (R := ℝ) ({coreAcross t, coreNormal t} : Set E3)
    rw [finrank_euclideanSpace_fin]
    have h3 : ({coreAcross t, coreNormal t} : Set E3).toFinset.card ≤ 2 := by
      simp only [toFinset_insert, toFinset_singleton]
      exact Finset.card_le_two
    omega
  obtain ⟨f, hf, hker⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
  exact hf (eq_zero_of_inner_eq_zero (by rw [h, map_zero])
    (hker (Submodule.subset_span (mem_insert _ _)))
    (hker (Submodule.subset_span (mem_insert_of_mem _ rfl))))

/-- Equal points of the core have parameters that differ by periods. -/
theorem Crosscap.exists_int_of_core_eq {s t : ℝ} (h : core s = core t) :
    ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  obtain ⟨hs1, -, -⟩ := holeRadius_bounds s
  obtain ⟨ht1, -, -⟩ := holeRadius_bounds t
  obtain ⟨-, e1, e2⟩ := eq_vec_iff.1 (h.trans (core_eq t))
  rw [core_eq] at e1 e2
  simp only [vec_one, vec_two] at e1 e2
  have hR : holeRadius s = holeRadius t := by
    refine (sq_eq_sq₀ (by linarith) (by linarith)).1 ?_
    linear_combination 4 / 9 * ((3 / 2 * holeRadius s * Real.cos s +
        3 / 2 * holeRadius t * Real.cos t) * e1 + (3 / 2 * holeRadius s * Real.sin s +
        3 / 2 * holeRadius t * Real.sin t) * e2) -
      holeRadius s ^ 2 * Real.sin_sq_add_cos_sq s + holeRadius t ^ 2 * Real.sin_sq_add_cos_sq t
  rw [hR] at e1 e2
  have hne : 3 / 2 * holeRadius t ≠ 0 := by linarith
  exact Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
      (Real.Angle.cos_sin_inj (mul_left_cancel₀ hne e1) (mul_left_cancel₀ hne e2)) |>.imp
    fun k hk => by rw [hk]; ring

/-- A point of the core, or of a short normal push, lies in the ball of the box. -/
theorem core_add_mem_ball {e : ℝ} (he : |e| ≤ 1) (t : ℝ) :
    core t + e • coreNormal t ∈ ball (0 : E3) 20 := by
  rw [mem_ball_zero_iff]
  have h := norm_add_le (core t) (e • coreNormal t)
  rw [norm_smul, norm_coreNormal, Real.norm_eq_abs] at h
  linarith [norm_core_lt t]

variable {n : ℕ} {L : Link (𝓡 3) E3 n} {F : Set E3} {j : Fin n}

namespace EdgeBox

variable (B : EdgeBox L F j)

/-- The chart of the box on short normal pushes of the core, as a push of the core in space. -/
def pushField (p : ℝ × ℝ) : E3 :=
  (∫ r in (0 : ℝ)..1, fderiv ℝ B.map (core p.2 + r • p.1 • coreNormal p.2)) (coreNormal p.2)

/-- The field of the pushes is continuous. -/
theorem continuous_pushField : Continuous B.pushField := by
  have hn := contDiff_coreNormal.continuous
  refine Continuous.clm_apply ?_ (hn.comp continuous_snd)
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
  exact (B.contDiff_map.continuous_fderiv (by simp)).comp
    ((contDiff_core.continuous.comp continuous_fst.snd).add
      (continuous_snd.smul (continuous_fst.fst.smul (hn.comp continuous_fst.snd))))

/-- The chart on a short normal push of the core. -/
theorem map_core_add (e t : ℝ) :
    B.map (core t + e • coreNormal t) = B.coreLoop t + e • B.pushField (e, t) := by
  set f : E3 → E3 := fun x => B.map (core t + x)
  have hf : ContDiff ℝ ∞ f := B.contDiff_map.comp (contDiff_const.add contDiff_id)
  have h := Hadamard.meanFDeriv_apply hf (e • coreNormal t)
  rw [map_smul] at h
  have hA : Hadamard.meanFDeriv f (e • coreNormal t) (coreNormal t) = B.pushField (e, t) := by
    simp only [Hadamard.meanFDeriv, pushField, f, fderiv_comp_add_left]
  rw [hA] at h
  simp only [f, add_zero] at h
  rw [h, coreLoop, add_sub_cancel]

/-- At the start the field of the pushes is the image of the normal of the model. -/
theorem pushField_zero (t : ℝ) :
    B.pushField (0, t) = fderiv ℝ B.map (core t) (coreNormal t) := by
  simp [pushField]

/-- The velocity of the core in space. -/
theorem hasDerivAt_coreLoop (t : ℝ) :
    HasDerivAt B.coreLoop (fderiv ℝ B.map (core t) (deriv core t)) t :=
  (B.contDiff_map.differentiable (by simp) (core t)).hasFDerivAt.comp_hasDerivAt t
    (contDiff_core.differentiable (by simp) t).hasDerivAt

/-- A unit normal of the new surface along the core is not tangent to the pushes of the model. -/
theorem inner_pushField_ne_zero {t : ℝ} {a : E3}
    (ha : a ≠ 0) (hker : ∀ w ∈ tangentConeAt ℝ B.surface (B.coreLoop t), inner ℝ a w = (0 : ℝ)) :
    inner ℝ a (B.pushField (0, t)) ≠ (0 : ℝ) := by
  intro h
  rw [pushField_zero] at h
  have hmem : core t ∈ ball (0 : E3) 20 := by simpa using core_add_mem_ball (e := 0) (by simp) t
  set T : E3 →L[ℝ] E3 := fderiv ℝ B.map (core t) with hT
  have h1 : inner ℝ a (T (deriv core t)) = (0 : ℝ) :=
    hker _ (BallCurve.hasDerivAt_mem_tangentConeAt (B.hasDerivAt_coreLoop t)
      fun s => B.isLoopIn_coreLoop.mem s)
  set γ : ℝ → E3 := fun a => B.map (bandPt t (1 / 2 * Real.sin a))
  have hγ : HasDerivAt γ (T ((1 / 2 : ℝ) • coreAcross t)) 0 := by
    refine (B.contDiff_map.differentiable (by simp) (core t)).hasFDerivAt.comp_hasDerivAt_of_eq 0
      ?_ (by simp [core])
    have hs : HasDerivAt (fun a : ℝ => 1 / 2 * Real.sin a) (1 / 2) 0 := by
      simpa using (Real.hasDerivAt_sin 0).const_mul (1 / 2 : ℝ)
    exact (hasDerivAt_bandPt t).scomp_of_eq 0 hs (by simp)
  have hγ0 : γ 0 = B.coreLoop t := by simp [γ, coreLoop, core]
  have h2 : inner ℝ a (T ((1 / 2 : ℝ) • coreAcross t)) = (0 : ℝ) := by
    refine hker _ (hγ0 ▸ BallCurve.hasDerivAt_mem_tangentConeAt hγ fun s => ?_)
    have hs : |1 / 2 * Real.sin s| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith [Real.abs_sin_le_one s]
    have hp := bandPt_mem_surface t hs
    refine (B.map_mem_surface_iff ?_).2 hp
    by_contra hlt
    rw [mem_ball_zero_iff, not_lt] at hlt
    have hpl := planeRadius_bounds (θ := t) hs
    have hn : ‖bandPt t (1 / 2 * Real.sin s)‖ ^ 2 ≤ 25 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simp only [bandPt, vec_zero, vec_one, vec_two]
      have hz : (1 / 2 * Real.sin s * Real.sin (twist t)) ^ 2 ≤ 1 := by
        rw [mul_pow, mul_pow]
        nlinarith [Real.sin_sq_le_one s, Real.sin_sq_le_one (twist t), sq_nonneg (Real.sin s),
          sq_nonneg (Real.sin (twist t))]
      have hpt : ∀ r : ℝ, (r * Real.cos t) ^ 2 + (r * Real.sin t) ^ 2 = r ^ 2 := fun r => by
        linear_combination r ^ 2 * Real.sin_sq_add_cos_sq t
      nlinarith [hpt (planeRadius t (1 / 2 * Real.sin s)), hpl.1, hpl.2]
    nlinarith
  rw [map_smul, real_inner_smul_right, mul_eq_zero] at h2
  have hL := eq_zero_of_inner_eq_zero (L := (innerSL ℝ a).toLinearMap.comp T.toLinearMap)
    h1 (h2.resolve_left (by norm_num)) h
  obtain ⟨v, hv⟩ := LinearMap.injective_iff_surjective (f := T.toLinearMap) |>.1
    (B.injective_fderiv_map hmem) a
  have := LinearMap.congr_fun hL v
  rw [LinearMap.comp_apply, hv] at this
  simp at this
  exact ha this

/-- **The core against itself.**  The transfer linking number of the core with itself is minus
the sign of the chart. -/
theorem isTransferLinkingNumber_coreLoop (hF : L.IsSpanningSurface F) {e : ℤ}
    (he : Real.sign (fderiv ℝ B.map 0).det = -(e : ℝ)) :
    IsTransferLinkingNumber B.surface B.coreLoop B.coreLoop e := by
  have hS := B.isSpanningSurface_surface hF
  have hC := B.isLoopIn_coreLoop
  set c := B.coreLoop with hcdef
  obtain ⟨ν₀, hν₀⟩ := exists_isNormalAlong hS.2.2.1 hS.2.2.2 hC.contDiff hC.mem
  set g : (ℝ → E3) → ℝ → ℝ := fun ν t => inner ℝ (ν t) (B.pushField (0, t)) with hg
  have hgne : ∀ ν, IsTransferLinkingNumber.IsNormalAlong B.surface c ν → ∀ t, g ν t ≠ 0 :=
    fun ν hν t => B.inner_pushField_ne_zero
      (norm_ne_zero_iff.1 (by simp [(hν.2 t).1])) (hν.2 t).2
  obtain ⟨ν, hν, hν0⟩ : ∃ ν, IsTransferLinkingNumber.IsNormalAlong B.surface c ν ∧ 0 < g ν 0 := by
    rcases (hgne ν₀ hν₀ 0).lt_or_gt with h | h
    · exact ⟨-ν₀, hν₀.neg, by simpa [hg] using h⟩
    · exact ⟨ν₀, hν₀, h⟩
  have hgc : Continuous (g ν) :=
    hν.1.continuous.inner (B.continuous_pushField.comp (continuous_const.prodMk continuous_id))
  have hgpos : ∀ t, 0 < g ν t := fun t => by
    by_contra hle
    obtain ⟨x, hx⟩ := intermediate_value_univ t 0 hgc ⟨not_lt.1 hle, hν0.le⟩
    exact hgne ν hν x hx
  have hνc : ∀ t, inner ℝ (ν t) (deriv c t) = (0 : ℝ) := fun t => (hν.2 t).2 _
    (BallCurve.hasDerivAt_mem_tangentConeAt ((hC.contDiff.differentiable (by simp)) t).hasDerivAt
      hC.mem)
  have hν2 := hν.periodic_double hS.2.2.1 hS.2.2.2 hC.mem hC.periodic
  have hmem : ∀ t, core t ∈ ball (0 : E3) 20 := fun t => by
    simpa using core_add_mem_ball (e := 0) (by simp) t
  have hd : ∀ t, deriv c t ≠ 0 := fun t h => by
    rw [hcdef, (B.hasDerivAt_coreLoop t).deriv] at h
    exact deriv_core_ne_zero t (B.injective_fderiv_map (hmem t) (h.trans (map_zero _).symm))
  have hinj : ∀ s t, c s = c t → ∃ k : ℤ, s - t = k * (2 * Real.pi) := fun s t h =>
    exists_int_of_core_eq (B.injOn_map (hmem s) (hmem t) h)
  have side : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      curveLinkingNumber c (fun t => c (2 * t) + ε • (σ • ν (2 * t))) = e := by
    intro σ hσ
    set V : ℝ × ℝ × ℝ → E3 := fun q =>
      (1 - q.1) • (σ • ν q.2.2) + q.1 • (σ • B.pushField (σ * q.2.1, q.2.2)) with hV
    have hVc : Continuous V := by
      have := hν.1.continuous
      have := B.continuous_pushField
      fun_prop
    have hsq : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have hpos : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, (0 : ℝ) < inner ℝ (σ • ν t) (V (s, 0, t)) := by
      intro s hs t
      have hnn : inner ℝ (σ • ν t) (σ • ν t) = (1 : ℝ) := by
        rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, (hν.2 t).1]
        linear_combination hsq
      have hnp : inner ℝ (σ • ν t) (σ • B.pushField (0, t)) = g ν t := by
        rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, hsq, one_mul]
      simp only [hV, mul_zero, inner_add_right, real_inner_smul_right _ _ (1 - s),
        real_inner_smul_right _ _ s, hnn, hnp]
      have := hgpos t
      rcases hs.1.lt_or_eq with h0 | h0
      · nlinarith [mul_pos h0 this, hs.2]
      · subst h0; nlinarith
    have hav := eventually_forall_ne_self_add_smul (ν := fun t => σ • ν t) hC.contDiff
      hC.periodic hinj
      hd (fun t => by rw [real_inner_smul_left, hνc t, mul_zero]) hVc hpos (4 * Real.pi)
    filter_upwards [hav, Ioo_mem_nhdsGT one_pos] with ε hε hε1
    set H : ℝ → ℝ → E3 := fun s t => c (2 * t) + ε • V (s, ε, 2 * t) with hH
    set P : ℝ → E3 := fun t => core (2 * t) + (σ * ε) • coreNormal (2 * t) with hP
    have hH1 : ∀ t, H 1 t = B.map (P t) := fun t => by
      simp only [hH, hV, sub_self, zero_smul, zero_add, one_smul, hP, B.map_core_add, ← hcdef]
      rw [smul_smul, mul_comm ε σ]
    have hH0 : ∀ t, H 0 t = c (2 * t) + ε • (σ • ν (2 * t)) := fun t => by simp [hH, hV]
    have hdbl : ∀ t, c (2 * (t + 2 * Real.pi)) = c (2 * t) := fun t => by
      rw [show 2 * (t + 2 * Real.pi) = 2 * t + 2 * Real.pi + 2 * Real.pi by ring, hC.periodic,
        hC.periodic]
    have hPper : Function.Periodic P (2 * Real.pi) := fun t => by
      simp only [hP, show 2 * (t + 2 * Real.pi) = 2 * t + 2 * Real.pi + 2 * Real.pi by ring,
        periodic_core (2 * t + 2 * Real.pi), periodic_core (2 * t), coreNormal_add_two_pi, neg_neg]
    have hHper : ∀ s ∈ Icc (0 : ℝ) 1, Function.Periodic (H s) (2 * Real.pi) := fun s _ t => by
      simp only [hH, hV]
      have hp := hPper t
      have hn : coreNormal (2 * (t + 2 * Real.pi)) = coreNormal (2 * t) := by
        rw [show 2 * (t + 2 * Real.pi) = 2 * t + 2 * Real.pi + 2 * Real.pi by ring,
          coreNormal_add_two_pi, coreNormal_add_two_pi, neg_neg]
      have hc2 : core (2 * (t + 2 * Real.pi)) = core (2 * t) := by
        rw [show 2 * (t + 2 * Real.pi) = 2 * t + 2 * Real.pi + 2 * Real.pi by ring, periodic_core,
          periodic_core]
      have hW : B.pushField (σ * ε, 2 * (t + 2 * Real.pi)) = B.pushField (σ * ε, 2 * t) := by
        simp only [pushField, hn, hc2]
      rw [hdbl t, hW, show ν (2 * (t + 2 * Real.pi)) = ν (2 * t) from hν2 t]
    have hHa : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, H s t ∈ (range c)ᶜ := by
      intro s hs t
      obtain ⟨t', ht', htt⟩ := (hHper s hs).exists_mem_Ico₀ Real.two_pi_pos t
      rw [htt]
      rintro ⟨u, hu⟩
      exact hε s hs (2 * t') ⟨by linarith [ht'.1], by linarith [ht'.2]⟩ u hu
    have hcr : ContDiff ℝ ∞ c := hC.contDiff
    have h2 : ContDiff ℝ ∞ fun t : ℝ => 2 * t := contDiff_const.mul contDiff_id
    have hPs : ContDiff ℝ ∞ P :=
      (contDiff_core.comp h2).add ((contDiff_coreNormal.comp h2).const_smul (σ * ε))
    have hx : IsLoopIn (range c)ᶜ fun t => c (2 * t) + ε • (σ • ν (2 * t)) :=
      ⟨(hcr.comp h2).add (((hν.1.comp h2).const_smul σ).const_smul ε),
        fun t => by rw [hdbl t, show ν (2 * (t + 2 * Real.pi)) = ν (2 * t) from hν2 t],
        fun t => hH0 t ▸ hHa 0 (left_mem_Icc.2 zero_le_one) t⟩
    have hy : IsLoopIn (range c)ᶜ fun t => B.map (P t) :=
      ⟨B.contDiff_map.comp hPs, fun t => congrArg B.map (hPper t),
        fun t => hH1 t ▸ hHa 1 (right_mem_Icc.2 zero_le_one) t⟩
    have hHc : Continuous fun p : ℝ × ℝ => H p.1 p.2 :=
      (hcr.continuous.comp (by fun_prop)).add ((hVc.comp (by fun_prop)).const_smul ε)
    rw [curveLinkingNumber_eq_of_homotopy_compl hcr hC.periodic hx hy hHc.continuousOn
      (fun s hs t _ => hHa s hs t)
      (fun s hs => by simpa using ((hHper s hs) 0).symm) (fun t _ => hH0 t) fun t _ => hH1 t]
    apply Link.curveLinkingNumber_eq_of_linkingIntegral_eq
    have hσε : |σ * ε| ≤ 1 := by
      rcases hσ with rfl | rfl <;> simp [abs_of_pos hε1.1, hε1.2.le]
    have hne : ∀ s t, core s ≠ P t := fun s t => by
      obtain ⟨k1, k2⟩ := core_ne_push hε1.1 hε1.2.le s (2 * t)
      rcases hσ with rfl | rfl
      · simpa [hP] using k1
      · simpa [hP, sub_eq_add_neg] using k2
    rw [hcdef]
    show linkingIntegral (fun s => B.map (core s)) (fun t => B.map (P t)) = _
    rw [linkingIntegral_comp_of_injOn_ball B.contDiff_map B.injOn_map B.det_ne_zero
      (contDiff_core.of_le ENat.LEInfty.out) (hPs.of_le ENat.LEInfty.out) periodic_core hPper hne
      hmem fun t => core_add_mem_ball hσε (2 * t), he]
    obtain ⟨i1, i2⟩ := linkingIntegral_core_coreNormal hε1.1 hε1.2.le
    rcases hσ with rfl | rfl
    · simp only [hP, one_mul]
      rw [i1]; ring
    · simp only [hP, neg_one_mul, neg_smul, ← sub_eq_add_neg]
      rw [i2]; ring
  refine ⟨ν, hν, ?_⟩
  filter_upwards [side 1 (Or.inl rfl), side (-1) (Or.inr rfl)] with ε h1 h2
  simp only [one_smul] at h1
  simp only [neg_one_smul, smul_neg, ← sub_eq_add_neg] at h2
  rw [h1, h2, two_mul]

end EdgeBox

end Knot.GordonLitherland
