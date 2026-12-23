/-
The multiplicities of the disks between a meridian and a longitude of the torus.
-/
import Canon.Lemmas.HeegaardFloer.MultiplicityUnique
import Canon.Lemmas.HeegaardFloer.TorusDisk
import Canon.Lemmas.HeegaardFloer.TorusModel

/-!
# Disks between a meridian and a longitude have multiplicity zero

A Whitney disk between a meridian and a longitude of the torus of two angles lifts to the plane
with its boundary on one horizontal and one vertical line.  Around each lattice translate of a
point off the two circles the lift turns zero times, because the straight homotopy to the
crossing stays on the two lines.  So the algebraic number of times the disk meets the point is
zero: the complement of the two circles is the only region, and the only two-chain without
boundary outside the circles has coefficient zero there.

## Main results

* `HeegaardFloer.TorusModel.eq_zero_of_hasMultiplicity`: the multiplicity is zero.
-/

open scoped Manifold ContDiff Real Topology

open Complex Metric Set Filter

noncomputable section

namespace HeegaardFloer

namespace TorusModel

open AngleTorus ModelDisk

/-- A function that is on a horizontal line on the arc of non-negative real part and on a
vertical line on the other arc does not turn around a point off the two lines. -/
theorem hasWinding_sub_of_lines {f : ℂ → ℂ} (hc : ContinuousOn f (sphere 0 1)) {a p : ℂ}
    (hα : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → (f z).im = a.im)
    (hβ : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → (f z).re = a.re)
    (hi : a.im ≠ p.im) (hr : a.re ≠ p.re) : HasWinding (fun z => f z - p) 0 := by
  set F : ℝ → ℂ → ℂ := fun s z => (1 - s : ℝ) • (f z - p) + s • (a - p) with hF
  have hne : ∀ s : ℝ, ∀ z : ℂ, ‖z‖ = 1 → F s z ≠ 0 := by
    intro s z hz h
    rcases le_total 0 z.re with hre | hre
    · have h1 := congrArg Complex.im h
      simp only [hF, add_im, smul_im, sub_im, hα z hz hre, smul_eq_mul, zero_im] at h1
      exact hi (by linarith)
    · have h1 := congrArg Complex.re h
      simp only [hF, add_re, smul_re, sub_re, hβ z hz hre, smul_eq_mul, zero_re] at h1
      exact hr (by linarith)
  have hc' : ContinuousOn (fun q : ℝ × ℂ => F q.1 q.2) (Icc (0 : ℝ) 1 ×ˢ sphere (0 : ℂ) 1) := by
    have h1 : ContinuousOn (fun q : ℝ × ℂ => f q.2) (Icc (0 : ℝ) 1 ×ˢ sphere (0 : ℂ) 1) :=
      hc.comp continuousOn_snd fun q hq => hq.2
    exact ((continuous_const.sub _root_.continuous_fst).continuousOn.smul (h1.sub continuousOn_const)).add
      (_root_.continuous_fst.continuousOn.smul continuousOn_const)
  obtain ⟨n, hn⟩ := exists_hasWinding (g := fun z => f z - p) (hc.sub continuousOn_const)
    fun z hz h => hne 0 z hz (by simp [hF, h])
  have h1 := MultiplicityUnique.hasWinding_of_homotopy hc' (fun s _ => hne s)
    (hn.congr fun z _ => by simp [hF])
  have h2 : HasWinding (fun _ : ℂ => a - p) n := h1.congr fun z _ => by simp [hF]
  rwa [h2.unique (hasWinding_const fun h => hi (by
    have := congrArg Complex.im h
    simpa [sub_eq_zero] using this))] at hn

/-- The multiplicity of a Whitney disk between a meridian and a longitude of the torus at a point
off the two circles is zero. -/
theorem eq_zero_of_hasMultiplicity {x₀ y₀ : ℝ} {x y : Fin 1 → AngleTorus}
    {u : C(closedBall (0 : ℂ) 1, Fin 1 → AngleTorus)}
    (hu : IsWhitneyDisk (torus.model (fun p : Fin 1 → AngleTorus => p) (meridian (Circle.exp y₀)))
      (torus.model (fun p : Fin 1 → AngleTorus => p) (longitude (Circle.exp x₀))) x y u)
    {w : AngleTorus} (hw₂ : w.2 ≠ Circle.exp y₀) (hw₁ : w.1 ≠ Circle.exp x₀) {n : ℤ}
    (h : HasMultiplicity (fun p : Fin 1 → AngleTorus => p) w u n) : n = 0 := by
  classical
  obtain ⟨Z, ε, hZ, hcr, rfl⟩ := h
  obtain ⟨v, hv, hv3, hv4⟩ := TorusDisk.exists_lift_of_isWhitneyDisk
    (u := ⟨fun z => u z 0, (continuous_apply 0).comp u.continuous⟩) (x := x 0) (y := y 0)
    ⟨fun z hz => congrFun (hu.1 z hz) 0, fun z hz => congrFun (hu.2.1 z hz) 0,
      fun z h1 h2 => mem_torus_model_iff.1 (hu.2.2.1 z h1 h2),
      fun z h1 h2 => mem_torus_model_iff.1 (hu.2.2.2 z h1 h2)⟩
  set V := diskExtension v with hV
  have hproj : ∀ z, proj (V z) = diskExtension u z 0 := fun z => by
    rw [hV, ← TorusDisk.diskExtension_eq_proj hv z]
    unfold diskExtension
    split_ifs <;> rfl
  have hVc : ContinuousOn V (closedBall (0 : ℂ) 1) := PlaneModel.continuousOn_diskExtension v
  have hzero : ∀ z ∈ closedBall (0 : ℂ) 1, proj (V z) = w ↔ z ∈ Z := fun z hz => by
    rw [hproj, ← hZ z hz]
    exact ⟨fun h => ⟨_, rfl, 0, h⟩, fun ⟨P, hP, k, hk⟩ => by
      rw [← hP, Subsingleton.elim (0 : Fin 1) k]; exact hk⟩
  set T : Finset ℂ := Z.image V with hT
  have hTw : ∀ p ∈ T, proj p = w := fun p hp => by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hp
    exact (hzero z (mem_closedBall_zero_iff.2 (hcr z hz).1.le)).2 hz
  have hwind : HasWinding (fun z => ∏ p ∈ T, (V z - p)) 0 := by
    have : ∀ T' ⊆ T, HasWinding (fun z => ∏ p ∈ T', (V z - p)) 0 := by
      intro T' hT'
      induction T' using Finset.induction_on with
      | empty => simpa using hasWinding_const (one_ne_zero (α := ℂ))
      | insert p T' hp ih =>
        have hsub := Finset.insert_subset_iff.1 hT'
        have hpw := hTw p hsub.1
        have h1 := (hasWinding_sub_of_lines (a := x₀ + y₀ * I) (p := p)
          (hVc.mono sphere_subset_closedBall)
          (fun z hz hre => by
            have hz' : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz.le
            rw [hV, PlaneModel.diskExtension_of_mem v hz', hv3 ⟨z, hz'⟩ hz hre]
            simp)
          (fun z hz hre => by
            have hz' : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz.le
            rw [hV, PlaneModel.diskExtension_of_mem v hz', hv4 ⟨z, hz'⟩ hz hre]
            simp)
          (fun h => hw₂ (by rw [← hpw]; simp at h; exact congrArg Circle.exp h.symm))
          (fun h => hw₁ (by rw [← hpw]; simp at h; exact congrArg Circle.exp h.symm))).mul
            (ih hsub.2)
        rw [zero_add] at h1
        exact h1.congr fun z _ => (Finset.prod_insert (s := T') (f := fun p => V z - p) hp).symm
    exact this T subset_rfl
  refine (hasWinding_sum_of_transverse
    (continuousOn_finsetProd T fun p _ => hVc.sub continuousOn_const) (fun z hz => ?_)
    fun z₀ hz₀ => ?_).unique hwind
  · rw [Finset.prod_eq_zero_iff]
    refine ⟨fun ⟨p, hp, hzp⟩ => (hzero z hz).1 ?_,
      fun hzZ => ⟨V z, Finset.mem_image_of_mem _ hzZ, sub_self _⟩⟩
    rw [sub_eq_zero.1 hzp]
    exact hTw p hp
  · obtain ⟨hlt, -, r, M, -, -, hev, hM, hε, hdet⟩ := hcr z₀ hz₀
    refine ⟨hlt, ?_⟩
    have hnhds : closedBall (0 : ℂ) 1 ∈ 𝓝 z₀ :=
      mem_of_superset (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hlt)) ball_subset_closedBall
    have hz₀w : proj (V z₀) = w := (hzero z₀ (mem_closedBall_zero_iff.2 hlt.le)).2 hz₀
    obtain ⟨c, hc⟩ := eventually_chartAt_proj w (V z₀) (hz₀w.symm ▸ mem_chart_source ℂ w)
    have hc0 := hc.self_of_nhds
    have hr : ∀ᶠ z in 𝓝 z₀, chartAt ℂ w (r z) = V z + c := by
      filter_upwards [hev, (hVc.continuousAt hnhds).eventually hc] with z hz hzc
      obtain ⟨P, hP, k, hk⟩ := hz
      rw [← hzc, hproj, ← hP, ← hk, Subsingleton.elim (0 : Fin 1) k]
    have hVd : HasFDerivAt (fun z => V z - V z₀) M z₀ :=
      (hM.sub_const (c + V z₀)).congr_of_eventuallyEq (hr.mono fun z hz => by
        change V z - V z₀ = chartAt ℂ w (r z) - (c + V z₀)
        rw [hz]
        ring)
    set h : ℂ → ℂ := fun z => ∏ p ∈ T.erase (V z₀), (V z - p) with hh
    have hh0 : h z₀ ≠ 0 := Finset.prod_ne_zero_iff.2 fun p hp =>
      sub_ne_zero.2 (Finset.ne_of_mem_erase hp).symm
    have hhc : ContinuousAt h z₀ :=
      (continuousOn_finsetProd _ fun p _ => hVc.sub continuousOn_const).continuousAt hnhds
    refine ⟨h z₀ • M, (MultiplicityUnique.hasFDerivAt_mul_of_eq_zero hVd (sub_self _)
      hhc).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_), hε, ?_⟩
    · exact (Finset.mul_prod_erase T _ (Finset.mem_image_of_mem _ hz₀)).symm
    · rw [clm_det_smul]
      have : (ε z₀ : ℝ) * (normSq (h z₀) * M.det) = normSq (h z₀) * (ε z₀ * M.det) := by ring
      rw [this]
      exact mul_pos (normSq_pos.2 hh0) hdet

end TorusModel

end HeegaardFloer
