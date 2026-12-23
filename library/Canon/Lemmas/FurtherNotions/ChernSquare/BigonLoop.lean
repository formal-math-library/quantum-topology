/-
The loops of disks of a circle of the torus and a wave over it.
-/
import Canon.Lemmas.FurtherTheory.TwoHandle.TranslateCurves
import Canon.Lemmas.FloerAnalysis.ISO.BandPeriodicClasses
import Canon.Lemmas.FloerAnalysis.Stab.CrossChart

/-!
# Loops of disks between a circle and a wave

On the torus of two angles the circle `y = 0` and the wave `y = sin x` bound two bigons.  The
classes of disks from one of their corners to itself have index zero, and the domain of one of them
is `1` on the lower bigon, `-1` on the upper one and `0` outside.

## Main results

* `FurtherNotions.ChernSquare.exists_loop`: the class of disks.
-/

open scoped Manifold ContDiff Real Topology
open Set Filter Function HeegaardFloer FloerAnalysis FloerAnalysis.TorusTranslate
open FloerAnalysis.FramedUnknot FloerAnalysis.TorusCircles

noncomputable section

namespace FurtherNotions.ChernSquare

/-- The angles of the point of the band with given coordinates. -/
def bandAngles : (ℝ × ℝ) →L[ℝ] ℂ :=
  (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) +
    (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)).smulRight (3 / 2 * Complex.I)

/-- The band about the circle `y = 0` that holds the wave. -/
def band (_ : Fin 1) (p : ℝ × ℝ) : AngleTorus := AngleTorus.proj (bandAngles p)

/-- The point of the band with given coordinates. -/
theorem band_apply (i : Fin 1) (p : ℝ × ℝ) :
    band i p = AngleTorus.mk (Circle.exp p.1) (Circle.exp (3 / 2 * p.2)) := by
  rw [band, AngleTorus.proj]
  congr 2 <;> simp [bandAngles, mul_comm]

/-- The band is embedded. -/
theorem isBandFamily_band : Isotopy.IsBandFamily ∅ band where
  isBand i := by
    have hb : Bijective bandAngles := by
      refine ⟨(injective_iff_map_eq_zero bandAngles).2 fun p hp => ?_, fun z =>
        ⟨(z.re, z.im * (2 / 3)), Complex.ext ?_ ?_⟩⟩
      · have h1 := congrArg Complex.re hp
        have h2 := congrArg Complex.im hp
        simp [bandAngles] at h1 h2
        exact Prod.ext h1 h2
      · simp [bandAngles]
      · simp [bandAngles]
        ring
    have hs : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ (band i) := fun p =>
      (Stab.hasMFDerivAt_proj _).1.comp p bandAngles.contDiff.contMDiff.contMDiffAt
    refine ⟨hs, fun s t => ?_, fun p _ => ?_, fun p q hp hq h => ?_⟩
    · rw [band_apply, band_apply, Circle.exp_add, Circle.exp_two_pi, mul_one]
    · refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
        (BoundarylessManifold.isInteriorPoint' p) (Eventually.of_forall hs) ?_
      rw [show band i = AngleTorus.proj ∘ bandAngles from rfl,
        ((Stab.hasMFDerivAt_proj _).2.comp p bandAngles.hasFDerivAt.hasMFDerivAt).mfderiv]
      exact hb
    · rw [band_apply, band_apply] at h
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst h)
      have h2 : Circle.exp (3 / 2 * p.2 - 3 / 2 * q.2) = 1 := by
        rw [Circle.exp_sub, div_eq_one]
        exact congrArg Prod.snd h
      have h3 := eq_zero_of_exp_eq_one (by
        have h4 := abs_lt.1 hp
        have h5 := abs_lt.1 hq
        have := Real.pi_gt_three
        exact abs_lt.2 ⟨by linarith, by linarith⟩) h2
      exact ⟨by linarith, m, by linarith⟩
  eq_of_apply_eq i j _ _ _ _ _ := Subsingleton.elim i j
  notMem _ _ _ := notMem_empty _

/-- The circle in the band. -/
theorem bandCurve_zero : Isotopy.bandCurve band (0, 0) = curveA := by
  funext i u
  obtain ⟨t, rfl⟩ := Circle.exp_surjective u
  rw [isBandFamily_band.bandCurve_exp (by norm_num), band_apply]
  simp [Isotopy.wave, curveA, meridianCurve]

/-- The wave in the band. -/
theorem bandCurve_wave : Isotopy.bandCurve band (2 / 3, 0) = wave := by
  funext i u
  obtain ⟨t, rfl⟩ := Circle.exp_surjective u
  rw [isBandFamily_band.bandCurve_exp (by norm_num [abs_of_pos]), band_apply]
  show _ = AngleTorus.mk _ (Circle.exp ((Circle.exp t : Circle) : ℂ).im)
  rw [wave_exp]
  congr 2
  simp only [Isotopy.wave]
  ring

/-- The point `(3 π / 2, -1 / 2)` between the circle `y = 0` and the wave. -/
def inside : AngleTorus := AngleTorus.mk (Circle.exp (3 * π / 2)) (Circle.exp (-1 / 2))

/-- The wave meets the line `x = 3 π / 2` at the height `-1` only. -/
theorem mk_notMem_wave {y : ℝ} (h₁ : y ≠ -1) (h₃ : |y + 1| < π) :
    AngleTorus.mk (Circle.exp (3 * π / 2)) (Circle.exp y) ∉ range (wave 0) := fun h => by
  have h' : Circle.exp y = Circle.exp ((Circle.exp (3 * π / 2) : Circle) : ℂ).im :=
    mem_range_graphCurve.1 h
  rw [wave_exp, show 3 * π / 2 = π / 2 + π by ring, Real.sin_add_pi, Real.sin_pi_div_two] at h'
  refine h₁ (eq_neg_of_add_eq_zero_left (eq_zero_of_exp_eq_one h₃ ?_))
  rw [← sub_neg_eq_add, Circle.exp_sub, h', div_self']

/-- The points off the circle and the wave on the line `x = 3 π / 2`. -/
theorem mk_mem_offCurves {y : ℝ} (h₀ : y ≠ 0) (h₁ : y ≠ -1) (h₂ : |y| < π) (h₃ : |y + 1| < π) :
    AngleTorus.mk (Circle.exp (3 * π / 2)) (Circle.exp y) ∈
      offCurves (range ∘ curveA) (range ∘ wave) := by
  rintro (h | h) <;> obtain ⟨i, h⟩ := mem_iUnion.1 h <;> obtain rfl := Subsingleton.elim 0 i
  · exact h₀ (eq_zero_of_exp_eq_one h₂ (mem_range_meridianCurve.1 h))
  · exact mk_notMem_wave h₁ h₃ h

/-- The points beside the circle `y = 0`. -/
theorem sidePoint_curveA (θ ε : ℝ) :
    sidePoint (curveA 0) θ ε = AngleTorus.mk (Circle.exp θ) (Circle.exp ε) := by
  have h : curveA 0 (Circle.exp θ) = AngleTorus.proj θ := by
    simp [AngleTorus.proj, curveA, meridianCurve]
  have hv : velocity (curveA 0) (Circle.exp θ) = 1 := velocity_meridianCurve 1 0 _
  rw [sidePoint, hv, h, TorusTriple.chartAt_symm_add, AngleTorus.proj]
  simp

variable {x : SymmetricProductSpace AngleTorus 1}

/-- **The loops of disks** of the circle and the wave have index zero, and one of them has the
multiplicity `1` between the two and `0` outside. -/
theorem exists_loop (hx : x ∈ torus (range ∘ curveA)) (hx' : x ∈ torus (range ∘ wave)) :
    ∃ (γ : WhitneyClass (torus (range ∘ curveA)) (torus (range ∘ wave)) x x) (f : AngleTorus → ℤ),
      IsDomain (range ∘ curveA) (range ∘ wave) γ f ∧
        IsMaslovIndex (range ∘ curveA) (range ∘ wave) γ 0 ∧ f inside = 1 ∧ f point = 0 ∧
        (∀ t, curveA 0 (Circle.exp t) ∉ range (wave 0) → HasJump f (curveA 0) t (-1)) ∧
        ∀ t, wave 0 (Circle.exp t) ∉ range (curveA 0) → HasJump f (wave 0) t 1 := by
  have key := isBandFamily_band.exists_periodicClass (v := (0, 0)) (v' := (2 / 3, 0)) (x := x)
    (by norm_num) (by norm_num [abs_of_pos]) (by norm_num)
  have hA := isBandFamily_band.isCurveFamily_bandCurve (v := (0, 0)) (by norm_num)
  have hW := isBandFamily_band.isCurveFamily_bandCurve (v := (2 / 3, 0)) (by norm_num [abs_of_pos])
  rw [bandCurve_zero] at key hA
  rw [bandCurve_wave] at key hW
  obtain ⟨γ, f, hf, hμ, h0, hj, hj'⟩ := key hx hx' fun _ => -1
  have hπ := Real.pi_gt_three
  have hout : ∀ s y : ℝ, 3 / 2 < y → y ≤ π →
      f (AngleTorus.mk (Circle.exp s) (Circle.exp y)) = 0 := fun s y hy hy' =>
    h0 _ fun i q hq h => by
      rw [band_apply] at h
      have hq' := abs_lt.1 hq
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrArg Prod.snd h)
      have h1 : (-1 : ℝ) < m := by nlinarith
      have h2 : (m : ℝ) < 0 := by nlinarith
      have h1' : (-1 : ℤ) < m := by exact_mod_cast h1
      have h2' : m < (0 : ℤ) := by exact_mod_cast h2
      omega
  have hconst : ∀ {y y' : ℝ}, (∀ t ∈ uIcc y y', t ≠ 0 ∧ t ≠ -1 ∧ |t| < π ∧ |t + 1| < π) →
      f (AngleTorus.mk (Circle.exp (3 * π / 2)) (Circle.exp y')) =
        f (AngleTorus.mk (Circle.exp (3 * π / 2)) (Circle.exp y)) := fun {y y'} h => by
    have hc : Continuous fun t : ℝ => AngleTorus.mk (Circle.exp (3 * π / 2)) (Circle.exp t) :=
      AngleTorus.continuous_mk continuous_const Circle.exp.continuous
    have hoff : ∀ t ∈ uIcc y y', AngleTorus.mk (Circle.exp (3 * π / 2)) (Circle.exp t) ∈
        offCurves (range ∘ curveA) (range ∘ wave) := fun t ht =>
      mk_mem_offCurves (h t ht).1 (h t ht).2.1 (h t ht).2.2.1 (h t ht).2.2.2
    have hI := isPreconnected_uIcc.image _ (hc.continuousOn (s := uIcc y y'))
    exact hf.eq_of_mem_connectedComponentIn hA.isClosed_range hW.isClosed_range
      (hoff y left_mem_uIcc) (hI.subset_connectedComponentIn (mem_image_of_mem _ left_mem_uIcc)
        (by rintro _ ⟨t, ht, rfl⟩; exact hoff t ht) (mem_image_of_mem _ right_mem_uIcc))
  refine ⟨γ, f, hf, hμ, ?_, hout π π (by linarith) le_rfl,
    fun t ht => hj 0 t fun j => Subsingleton.elim 0 j ▸ ht,
    fun t ht => hj' 0 t fun j => Subsingleton.elim 0 j ▸ ht⟩
  have hjump := hj 0 (3 * π / 2) fun j h => mk_notMem_wave (y := 0) (by norm_num)
    (by rw [zero_add, abs_one]; linarith) (by rwa [Circle.exp_zero, ← Subsingleton.elim j 0])
  have hev : ∀ᶠ r : ℝ in 𝓝[>] 0, r < 1 / 2 := nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num))
  obtain ⟨r, hr, hr2, hr0 : 0 < r⟩ := (hjump.and (hev.and self_mem_nhdsWithin)).exists
  rw [sidePoint_curveA, sidePoint_curveA] at hr
  have e1 := hconst (y := r) (y' := 2) fun t ht => by
    rw [uIcc_of_le (by linarith)] at ht
    have h1 := ht.1
    have h2 := ht.2
    exact ⟨by linarith, by linarith, abs_lt.2 ⟨by linarith, by linarith⟩,
      abs_lt.2 ⟨by linarith, by linarith⟩⟩
  have e2 := hconst (y := -r) (y' := -1 / 2) fun t ht => by
    rw [uIcc_of_ge (by linarith)] at ht
    have h1 := ht.1
    have h2 := ht.2
    exact ⟨by linarith, by linarith, abs_lt.2 ⟨by linarith, by linarith⟩,
      abs_lt.2 ⟨by linarith, by linarith⟩⟩
  rw [← e1, ← e2, hout _ 2 (by norm_num) (by linarith)] at hr
  rw [inside]
  linarith

end FurtherNotions.ChernSquare

end
