/-
The orientation of the annuli of a Lefschetz flow.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.CutAnnuli

/-!
# The orientation of the annuli of a Lefschetz flow

The annuli of the page of angle `π` are positive, if the boundary is oriented by the outward normal
and the page by its coorientation.  The boundary is carried back to the critical point, where the
frame is computed in the saddle coordinates.

## Main results

* `FurtherProofs.ContactClass.isPositiveFrame_saddle`: the frame in saddle coordinates.
* `FurtherProofs.ContactClass.LefschetzFlow.orientation_cutAnnulus`: the annuli are positive.
-/

open scoped Manifold ContDiff ComplexConjugate Topology
open Set Filter Function Module Manifold3

noncomputable section

namespace FurtherProofs.ContactClass

/-- The sign of the frame of an annulus in saddle coordinates. -/
theorem isPositiveFrame_saddle {r e m a b c d : ℝ} {u v w : ℂ} (hu : u ≠ 0) (hr : 0 < r)
    (hm : 0 < m) (hab : 0 < a ^ 2 + b ^ 2)
    (h : 0 < (v * (Complex.I * (r + e) * conj u) + Complex.I * (r - e) * u * w).im) :
    IsSteinFillable.IsPositiveFrame
      ![(-Complex.I * (r + e) * u, -Complex.I * (r - e) * conj u),
        ((a * Complex.I * m - b * (r - e) - c * Complex.I * (r + e)) * u,
          (-a * Complex.I * m + b * (r + e) - c * Complex.I * (r - e)) * conj u),
        ((-b * Complex.I * m - a * (r - e) - d * Complex.I * (r + e)) * u,
          (b * Complex.I * m + a * (r + e) - d * Complex.I * (r - e)) * conj u),
        (v, w)] := by
  have hu' : 0 < u.re ^ 2 + u.im ^ 2 := by
    rw [← Complex.normSq_pos, Complex.normSq_apply] at hu
    linarith
  refine (mul_pos (mul_pos hab (mul_pos (mul_pos two_pos (mul_pos hm hr)) hu')) h).trans_eq ?_
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp [Fin.succAbove]
  ring

/-- The velocity of a curve of the annulus in saddle coordinates. -/
theorem hasDerivAt_annulus {g : ℝ → ℝ} {g' : ℝ} (hg : HasDerivAt g g' 0) (h0 : g 0 = 1)
    (r k n a b : ℝ) (u : ℂ) :
    HasDerivAt (fun t : ℝ => 
      ((((g t)⁻¹ : ℝ) * (-Complex.I * (k * (3 / 2 - n * Real.exp (t * a)) / r : ℝ)) +
        Complex.I * (g t * r : ℝ)) * (u * Complex.exp ((t * b : ℝ) * Complex.I)),
      (((g t)⁻¹ : ℝ) * (Complex.I * (k * (3 / 2 - n * Real.exp (t * a)) / r : ℝ)) +
        Complex.I * (g t * r : ℝ)) * (conj u * Complex.exp (-((t * b : ℝ) * Complex.I)))))
      ((a * Complex.I * (k * n / r : ℝ) - b * (r - (k * (3 / 2 - n) / r : ℝ)) -
          (-g' : ℝ) * Complex.I * (r + (k * (3 / 2 - n) / r : ℝ))) * u,
        (-a * Complex.I * (k * n / r : ℝ) + b * (r + (k * (3 / 2 - n) / r : ℝ)) -
          (-g' : ℝ) * Complex.I * (r - (k * (3 / 2 - n) / r : ℝ))) * conj u) 0 := by
  have hgi := (hg.inv (by simp [h0])).ofReal_comp
  have hN : HasDerivAt (fun t : ℝ => ((k * (3 / 2 - n * Real.exp (t * a)) / r : ℝ) : ℂ))
      ((k * (-(n * a)) / r : ℝ) : ℂ) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => Real.exp (t * a)) a 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const a).exp
    exact ((((h1.const_mul n).const_sub (3 / 2)).const_mul k).div_const r).ofReal_comp
  have hE : HasDerivAt (fun t : ℝ => ((t * b : ℝ) : ℂ) * Complex.I) (b * Complex.I) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const b).ofReal_comp).mul_const Complex.I
  have hgr := (hg.mul_const r).ofReal_comp
  refine HasDerivAt.prodMk ?_ ?_
  · refine (((hgi.mul (hN.const_mul (-Complex.I))).add (hgr.const_mul Complex.I)).mul
      (hE.cexp.const_mul u)).congr_deriv ?_
    simp [h0]
    linear_combination ((r - k * (3 / 2 - n) / r) * u * b : ℂ) * Complex.I_sq
  · refine (((hgi.mul (hN.const_mul Complex.I)).add (hgr.const_mul Complex.I)).mul
      (hE.neg.cexp.const_mul (conj u))).congr_deriv ?_
    simp [h0]
    linear_combination -((r + k * (3 / 2 - n) / r) * conj u * b : ℂ) * Complex.I_sq

variable {V : Type*} [TopologicalSpace V] [ChartedSpace (ℂ × ℂ) V] [IsManifold 𝓘(ℂ, ℂ × ℂ) ω V]
  {ρ : V → ℝ} {c : ℝ} {F : V → ℂ}

namespace LefschetzFlow

variable {C : Finset V} {f : LefschetzFlow ρ c F C} {k s δ : ℝ} {p : V} {M : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [Nonempty M] {ι : M → V} {z : ℂ}

/-- The frame of the annulus after the direction of the flow. -/
theorem isPositiveFrame_cutAnnulus (hρ : IsSteinFillable.IsSteinDomain ρ c)
    (hF : IsLefschetzFunction ρ c F C) (hι : IsLevelMap ρ c ι) (h : f.IsCutScale k s δ)
    (hp : p ∈ C) (hz : 1 / 2 < ‖z‖) (hz' : ‖z‖ < 3) {π : M → ℂ}
    (hπ : ∀ x, π x = F (ι x) / (‖F (ι x)‖ : ℂ)) :
    ∀ v : TangentSpace (𝓡 3) (f.cutAnnulus ι k p z),
      0 < (conj (π (f.cutAnnulus ι k p z)) * (show ℂ from
        mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π (f.cutAnnulus ι k p z) v)).im → IsSteinFillable.IsPositiveFrame ![
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ × ℂ) (fun t => f t (ι (f.cutAnnulus ι k p z))) 0 (1 : ℝ),
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ × ℂ) ι (f.cutAnnulus ι k p z)
        (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (f.cutAnnulus ι k p) z (1 : ℂ)),
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ × ℂ) ι (f.cutAnnulus ι k p z)
        (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (f.cutAnnulus ι k p) z Complex.I),
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ × ℂ) ι (f.cutAnnulus ι k p z) v] := by
  obtain ⟨Φ, hΦ, hdet, hΦf, hΦA, hΦF⟩ := exists_carry_back hρ hF hι h hp hz hz'
  set A := f.cutAnnulus ι k p with hA
  set y₀ := A z with hy₀
  set φ := f.chart p with hφ
  obtain ⟨hu, hv, -⟩ := h.norm_annulus hz hz'
  have hr := half_lt_self f.size_pos
  have hr0 := half_pos f.size_pos
  set r := f.size / 2 with hrdef
  set e := k * (3 / 2 - ‖z‖) / r with he
  set m := k * ‖z‖ / r with hm
  set u : ℂ := z / ‖z‖ with hudef
  have hz0 : z ≠ 0 := norm_pos_iff.1 (lt_of_le_of_lt (by norm_num) hz)
  have hu0 : u ≠ 0 := norm_pos_iff.1 (hu ▸ one_pos)
  have hk0 := h.scale_pos
  have hFp := Complex.slitPlane_ne_zero (hF.mem_slitPlane p hp)
  have hr' : (r : ℂ) = f.size / 2 := by push_cast [hrdef]; rfl
  -- the point near the critical point
  set x : ℂ := -Complex.I * e * u with hx
  set y : ℂ := r * u with hy
  have hX : f.inPoint p u ((k * (3 / 2 - ‖z‖) : ℝ) * Complex.I) = saddlePoint φ x y := by
    rw [inPoint, ← hr', hx, he]
    congr 1
    have : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
    simp [Complex.conj_ofNat]
    field_simp
  have hxs : ‖x‖ < f.size := by
    have h1 := (h.norm_div_lt hu hv).trans hr
    have h2 : ‖x‖ = |e| := by rw [hx]; simp [hu]
    have h3 : |k * (3 / 2 - ‖z‖)| / r < f.size := by
      rw [← hr', norm_div, norm_mul, Complex.norm_conj, hu, norm_mul, Complex.norm_I,
        Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hr0.le] at h1
      simpa using h1
    rwa [h2, he, abs_div, abs_of_pos hr0]
  have hys : ‖y‖ < f.size := by
    rw [hy, norm_mul, hu, mul_one, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    exact hr
  have hΦ0 : Φ (ι y₀) = saddlePoint φ x y := by
    have h1 := hΦf 0 le_rfl
    rwa [f.isRadialFlow.map_zero, f.isRadialFlow.map_zero, hX] at h1
  have ht := f.mem_target p hp x y hxs hys
  have hφm := f.chart_mem p hp
  have hΦs : Φ (ι y₀) ∈ φ.source := hΦ0 ▸ saddlePoint_mem_source ht
  have hφs := (contMDiffAt_of_mem_maximalAtlas hφm hΦs).mdifferentiableAt (by simp)
  have hΦd := hΦ.mdifferentiableAt (by simp)
  have hG := hφs.hasMFDerivAt.comp _ hΦd.hasMFDerivAt
  have hj : 0 < jacobian (φ ∘ Φ) (ι y₀) := by
    rw [jacobian_comp _ hφs hΦd]
    exact mul_pos (jacobian_pos_of_mem_maximalAtlas hφm hΦs) hdet
  set L : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) := mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (φ ∘ Φ) (ι y₀) with hL
  have hL' : ∀ q, q = ι y₀ → HasMFDerivAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (φ ∘ Φ) q L := by
    rintro _ rfl
    exact (hφs.comp _ hΦd).hasMFDerivAt
  -- the points of the orbits near the critical point
  have hcoord : ∀ {w : ℂ}, 1 / 2 < ‖w‖ → ‖w‖ < 3 → ∀ {q : V} {t : ℝ}, q ∈ φ.source →
      ‖(saddleCoord φ q).1‖ < f.size → ‖(saddleCoord φ q).2‖ < f.size →
        q = f t (f.inPoint p (w / ‖w‖) ((k * (3 / 2 - ‖w‖) : ℝ) * Complex.I)) →
          ‖(saddleCoord φ q).2‖ / r = Real.exp (-t) ∧
            φ q = ((((Real.exp (-t))⁻¹ : ℝ) * (-Complex.I * (k * (3 / 2 - ‖w‖) / r : ℝ)) +
              Complex.I * (Real.exp (-t) * r : ℝ)) * (w / ‖w‖),
              (((Real.exp (-t))⁻¹ : ℝ) * (Complex.I * (k * (3 / 2 - ‖w‖) / r : ℝ)) +
                Complex.I * (Real.exp (-t) * r : ℝ)) * conj (w / ‖w‖)) := by
    intro w hw hw' q t hq hq1 hq2 e
    obtain ⟨hu, hv, -⟩ := h.norm_annulus hw hw'
    rw [← saddlePoint_saddleCoord hq] at e
    obtain ⟨h5, h6⟩ := f.eq_of_apply_saddlePoint_eq hρ.1.continuous hF hp
      ((h.norm_div_lt hu hv).trans hr) ((norm_half_size_mul f hu).trans_lt hr) hq1 hq2 e.symm
    constructor
    · rw [h6, norm_mul, norm_half_size_mul f hu, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_nonneg _), ← hrdef, mul_div_cancel_right₀ _ hr0.ne']
    · have h7 : φ q = ((saddleCoord φ q).1 + Complex.I * (saddleCoord φ q).2,
          conj (saddleCoord φ q).1 + Complex.I * conj (saddleCoord φ q).2) := by
        rw [saddleCoord]
        refine Prod.ext ?_ ?_
        · field_simp
          ring
        · simp only [map_div₀, map_add, map_sub, map_mul, Complex.conj_conj, Complex.conj_I,
            Complex.conj_ofNat]
          field_simp
          ring
      rw [h7, h5, h6, ← hr', Real.exp_neg, inv_inv]
      refine Prod.ext ?_ ?_
      · simp [Complex.conj_ofNat, -Complex.ofReal_exp]
        ring
      · simp [Complex.conj_ofNat, -Complex.ofReal_exp]
        ring
  have hnear := f.eventually_norm_saddleCoord_lt hp hxs hys
  rw [← hφ, ← hΦ0] at hnear
  -- the flow
  have hflow : L (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ × ℂ) (fun t => f t (ι y₀)) 0 (1 : ℝ)) =
      (-Complex.I * (r + e) * u, -Complex.I * (r - e) * conj u) := by
    have hfd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ × ℂ) (fun t => f t (ι y₀)) 0 := by
      have : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ × ℂ) ∞ fun t => f t (ι y₀) :=
        f.isRadialFlow.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)
      exact this.mdifferentiableAt (by simp)
    have h1 : HasDerivAt (fun t => φ (Φ (f t (ι y₀))))
        (L (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ × ℂ) (fun t => f t (ι y₀)) 0 (1 : ℝ))) 0 := by
      have h2 : HasFDerivAt (fun t => φ (Φ (f t (ι y₀)))) (L.comp (show ℝ →L[ℝ] ℂ × ℂ from
          mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ × ℂ) (fun t => f t (ι y₀)) 0)) 0 :=
        (HasMFDerivAt.comp (g := φ ∘ Φ) (f := fun t => f t (ι y₀)) (0 : ℝ)
          (hL' (f 0 (ι y₀)) (f.isRadialFlow.map_zero _)) hfd.hasMFDerivAt).hasFDerivAt
      exact h2.hasDerivAt
    have h2 : Tendsto (fun t => Φ (f t (ι y₀))) (𝓝 0) (𝓝 (Φ (ι y₀))) := by
      have := ContinuousAt.comp_of_eq (f := fun t => f t (ι y₀)) (x := 0) hΦ.continuousAt
        hfd.continuousAt (f.isRadialFlow.map_zero _)
      rwa [ContinuousAt, comp_apply, f.isRadialFlow.map_zero] at this
    have h3 := hasDerivAt_annulus (g := fun t => Real.exp (-t)) (g' := -1)
      (by simpa using (hasDerivAt_neg (0 : ℝ)).exp) (by simp) r k ‖z‖ 0 0 u
    refine ((uniqueDiffWithinAt_Iic (0 : ℝ)).eq_deriv _ h1.hasDerivWithinAt
      ((h3.hasDerivWithinAt (s := Iic 0)).congr_of_eventuallyEq_of_mem ?_ self_mem_Iic)).trans ?_
    · filter_upwards [(h2.eventually hnear).filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with t ⟨hq, hq1, hq2⟩ ht
      refine (hcoord hz hz' hq hq1 hq2 (hΦf t ht)).2.trans ?_
      simp [-Complex.ofReal_exp, hudef]
    · simp [he]
  -- the annulus
  have hAd : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 3) A z :=
    ((contMDiffOn_cutAnnulus hρ hF hι h hp).contMDiffAt
      (((isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)).mem_nhds ⟨hz, hz'⟩)).mdifferentiableAt
          (by simp)
  have hιd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ × ℂ) ι y₀ :=
    hι.contMDiff.mdifferentiableAt (by simp)
  have hcurve : ∀ q : ℂ, ∃ b : ℝ, L (mfderiv (𝓡 3) 𝓘(ℝ, ℂ × ℂ) ι y₀
      (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) A z (z * q))) =
        ((q.re * Complex.I * m - q.im * (r - e) - b * Complex.I * (r + e)) * u,
          (-q.re * Complex.I * m + q.im * (r + e) - b * Complex.I * (r - e)) * conj u) := by
    intro q
    have hT : HasFDerivAt (fun w => φ (Φ (ι (A w)))) (L.comp (show ℂ →L[ℝ] ℂ × ℂ from
        (mfderiv (𝓡 3) 𝓘(ℝ, ℂ × ℂ) ι y₀).comp (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) A z))) z :=
      (HasMFDerivAt.comp (g := φ ∘ Φ) (f := ι ∘ A) z (hL' _ rfl)
        (hιd.hasMFDerivAt.comp z hAd.hasMFDerivAt)).hasFDerivAt
    have hγ : HasDerivAt (fun t : ℝ => z * Complex.exp (t * q)) (z * q) 0 := by
      simpa using ((((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const q).cexp).const_mul z
    have h1 : HasDerivAt (fun t : ℝ => φ (Φ (ι (A (z * Complex.exp (t * q))))))
        (L (mfderiv (𝓡 3) 𝓘(ℝ, ℂ × ℂ) ι y₀ (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) A z (z * q)))) 0 :=
      hT.comp_hasDerivAt_of_eq 0 hγ (by simp)
    -- the time at which the orbit passes
    set g : ℝ → ℝ := fun t =>
      ‖(saddleCoord φ (Φ (ι (A (z * Complex.exp (t * q)))))).2‖ / r with hg
    have hg0 : g 0 = 1 := by
      simp only [hg, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
      change ‖(saddleCoord φ (Φ (ι y₀))).2‖ / r = 1
      rw [hΦ0, saddleCoord_saddlePoint ht, hy, norm_mul, hu, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hr0.le, div_self hr0.ne']
    have hgd : DifferentiableAt ℝ g 0 := by
      have h2 := h1.differentiableAt
      have h3 : DifferentiableAt ℝ
          (fun t : ℝ => (saddleCoord φ (Φ (ι (A (z * Complex.exp (t * q)))))).2) 0 :=
        (h2.fst.sub (Complex.conjCLE.differentiableAt.comp (0 : ℝ) h2.snd)).div_const _
      refine (h3.norm ℝ fun h0 => ?_).div_const _
      simp only [hg, h0, norm_zero, zero_div] at hg0
      exact zero_ne_one hg0
    have h3 := hasDerivAt_annulus hgd.hasDerivAt hg0 r k ‖z‖ q.re q.im u
    refine ⟨-deriv g 0, (h1.unique (h3.congr_of_eventuallyEq ?_)).trans ?_⟩
    · have h4 : Tendsto (fun t : ℝ => z * Complex.exp (t * q)) (𝓝 0) (𝓝 z) := by
        simpa [ContinuousAt] using hγ.continuousAt
      have h5 : ContinuousAt (fun w => Φ (ι (A w))) z :=
        ContinuousAt.comp (g := Φ) hΦ.continuousAt (ContinuousAt.comp (g := ι) hιd.continuousAt
          hAd.continuousAt)
      filter_upwards [h4.eventually hΦA, h4.eventually (h5.eventually hnear),
        h4.eventually (continuous_norm.continuousAt.eventually (lt_mem_nhds hz)),
        h4.eventually (continuous_norm.continuousAt.eventually (gt_mem_nhds hz'))]
        with t ⟨τ, hτ⟩ ⟨hq, hq1, hq2⟩ hw hw'
      obtain ⟨h6, h7⟩ := hcoord hw hw' hq hq1 hq2 hτ
      have h8 : g t = Real.exp (-τ) := h6
      have h9 : ‖z * Complex.exp (t * q)‖ = ‖z‖ * Real.exp (t * q.re) := by
        rw [norm_mul, Complex.norm_exp]
        simp
      have h10 : z * Complex.exp (t * q) / ‖z * Complex.exp (t * q)‖ =
          u * Complex.exp ((t * q.im : ℝ) * Complex.I) := by
        have h11 : (t * q : ℂ) = (t * q.re : ℝ) + (t * q.im : ℝ) * Complex.I := by
          apply Complex.ext <;> simp
        have h12 : (Real.exp (t * q.re) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
        rw [h9, h11, Complex.exp_add, hudef, Complex.ofReal_mul ‖z‖, ← Complex.ofReal_exp]
        field_simp
      refine h7.trans ?_
      rw [h8, h10, h9, map_mul, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
        mul_neg]
    · simp [he, hm]
  -- the third vector
  intro v hv
  have hn : 0 < ((L (mfderiv (𝓡 3) 𝓘(ℝ, ℂ × ℂ) ι y₀ v)).1 * (Complex.I * (r + e) * conj u) +
      Complex.I * (r - e) * u * (L (mfderiv (𝓡 3) 𝓘(ℝ, ℂ × ℂ) ι y₀ v)).2).im := by
    have hE : HasFDerivAt (fun v : ℂ × ℂ => -Complex.exp ((v.1 * v.2).im * Complex.I)) _
        (φ (Φ (ι y₀))) :=
      ((Complex.ofRealCLM.hasFDerivAt.comp _ (Complex.imCLM.hasFDerivAt.comp _
        (hasFDerivAt_fst.mul hasFDerivAt_snd))).mul_const Complex.I).cexp.neg
    have hπE : π =ᶠ[𝓝 y₀] fun y => -Complex.exp (((φ (Φ (ι y))).1 * (φ (Φ (ι y))).2).im *
        Complex.I) := by
      have h5 : ContinuousAt (fun y => Φ (ι y)) y₀ :=
        ContinuousAt.comp (g := Φ) hΦ.continuousAt hιd.continuousAt
      filter_upwards [hΦF, h5.eventually (φ.open_source.mem_nhds hΦs)] with q ⟨a, ha, h6⟩ hq
      rw [f.apply_eq_exp p hp _ hq] at h6
      generalize (f.chart p (Φ (ι q))).1 * (f.chart p (Φ (ι q))).2 = W at h6 ⊢
      have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
      have h7 : F (ι q) = -(a⁻¹ * Real.exp W.re : ℝ) * Complex.exp (W.im * Complex.I) := by
        have h8 : Complex.exp W = Real.exp W.re * Complex.exp (W.im * Complex.I) := by
          rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
        have h9 : a * F (ι q) = -(Real.exp W.re * Complex.exp (W.im * Complex.I)) := by
          rw [h8] at h6
          refine mul_left_cancel₀ hFp ?_
          linear_combination h6
        rw [Complex.ofReal_mul, Complex.ofReal_inv]
        field_simp
        linear_combination h9
      rw [hπ, h7, norm_mul, norm_neg, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      have h8 : ((a⁻¹ * Real.exp W.re : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (mul_pos (inv_pos.2 ha) (Real.exp_pos _)).ne'
      rw [neg_mul, neg_div, mul_div_cancel_left₀ _ h8]
    have h6 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℂ) π y₀ _ :=
      (HasMFDerivAt.comp (f := φ ∘ Φ ∘ ι) y₀ hE.hasMFDerivAt
        ((hL' _ rfl).comp y₀ hιd.hasMFDerivAt)).congr_of_eventuallyEq hπE
    rw [h6.mfderiv, hπE.self_of_nhds] at hv
    set n := L (mfderiv (𝓡 3) 𝓘(ℝ, ℂ × ℂ) ι y₀ v) with hn
    have h7 : φ (Φ (ι y₀)) = (Complex.I * (r - e) * u, Complex.I * (r + e) * conj u) := by
      rw [hΦ0, ContactClass.apply_saddlePoint ht]
      refine Prod.ext ?_ ?_
      · simp [hx, hy]
        ring
      · simp [hx, hy]
        ring
    change 0 < (conj (-Complex.exp ((((φ (Φ (ι y₀))).1 * (φ (Φ (ι y₀))).2).im : ℝ) * Complex.I)) *
      -(Complex.exp ((((φ (Φ (ι y₀))).1 * (φ (Φ (ι y₀))).2).im : ℝ) * Complex.I) *
        (Complex.I * (((φ (Φ (ι y₀))).1 * n.2 + (φ (Φ (ι y₀))).2 * n.1).im : ℝ)))).im at hv
    rw [map_neg, neg_mul_neg, ← mul_assoc, Complex.conj_mul', Complex.norm_exp_ofReal_mul_I,
      Complex.ofReal_one, one_pow, one_mul, Complex.I_mul_im, Complex.ofReal_re, h7] at hv
    refine hv.trans_eq (congrArg Complex.im ?_)
    ring
  obtain ⟨b₀, h0⟩ := hcurve z⁻¹
  obtain ⟨b₁, h1⟩ := hcurve (Complex.I * z⁻¹)
  rw [mul_inv_cancel₀ hz0] at h0
  rw [mul_left_comm, mul_inv_cancel₀ hz0, mul_one] at h1
  have hzi : 0 < (z⁻¹).re ^ 2 + (z⁻¹).im ^ 2 := by
    have := Complex.normSq_pos.2 (inv_ne_zero hz0)
    rw [Complex.normSq_apply] at this
    linarith
  have hpos := (isPositiveFrame_iff _).1 (isPositiveFrame_saddle (c := b₀) (d := b₁) hu0 hr0
    (show 0 < m by rw [hm]; positivity) hzi hn)
  rw [isPositiveFrame_iff, ← mul_pos_iff_of_pos_left hj]
  refine (hpos.trans_eq ?_).trans_eq (realBasis.det_comp L.toLinearMap _)
  refine congrArg realBasis.det (funext fun i => ?_)
  fin_cases i
  · exact hflow.symm
  · exact h0.symm
  · refine Eq.trans ?_ h1.symm
    simp
  · rfl

/-- **The annuli are positive.** -/
theorem orientation_cutAnnulus [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M}
    (hρ : IsSteinFillable.IsSteinDomain ρ c)
    (hF : IsLefschetzFunction ρ c F C) (hι : IsLevelMap ρ c ι)
    (hframe : ∀ y (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ
      (TangentSpace (𝓡 3) y)), b.orientation = o.toFun y → IsSteinFillable.IsBoundaryFrame
        (fun n => (show ℝ from mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ρ (ι y) n))
        fun j => (show ℂ × ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ × ℂ) ι y
          (b (finCongr finrank_euclideanSpace_fin.symm j))))
    {π : M → ℂ} (hπ : ∀ x, π x = F (ι x) / (‖F (ι x)‖ : ℂ)) (h : f.IsCutScale k s δ)
    (hp : p ∈ C) {z : ℂ} (hz : 1 / 2 < ‖z‖) (hz' : ‖z‖ < 3)
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ
      (TangentSpace (𝓡 3) (f.cutAnnulus ι k p z)))
    (h0 : b (finCongr finrank_euclideanSpace_fin.symm 0) =
      mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (f.cutAnnulus ι k p) z (1 : ℂ))
    (h1 : b (finCongr finrank_euclideanSpace_fin.symm 1) =
      mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (f.cutAnnulus ι k p) z Complex.I)
    (h2 : 0 < (conj (π (f.cutAnnulus ι k p z)) * (show ℂ from
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π (f.cutAnnulus ι k p z)
        (b (finCongr finrank_euclideanSpace_fin.symm 2)))).im) :
    b.orientation = o.toFun (f.cutAnnulus ι k p z) := by
  have h3 := isPositiveFrame_cutAnnulus hρ hF hι h hp hz hz' hπ _ h2
  rw [← h0, ← h1] at h3
  have h4 : 0 < (show ℝ from mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ρ (ι (f.cutAnnulus ι k p z))
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ × ℂ) (fun t => f t (ι (f.cutAnnulus ι k p z))) 0 (1 : ℝ))) := by
    have h5 : ∀ q, q = ι (f.cutAnnulus ι k p z) → HasMFDerivAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ρ q
        (show (ℂ × ℂ) →L[ℝ] ℝ from
          mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ρ (ι (f.cutAnnulus ι k p z))) := by
      rintro _ rfl
      exact (hρ.1.mdifferentiableAt (by simp)).hasMFDerivAt
    have h6 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ × ℂ)
        (fun t => f t (ι (f.cutAnnulus ι k p z))) 0 := by
      have : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ × ℂ) ∞ fun t => f t (ι (f.cutAnnulus ι k p z)) :=
        f.isRadialFlow.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)
      exact this.mdifferentiableAt (by simp)
    have h7 : HasFDerivAt (fun t => ρ (f t (ι (f.cutAnnulus ι k p z))))
        ((show (ℂ × ℂ) →L[ℝ] ℝ from
          mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ρ (ι (f.cutAnnulus ι k p z))).comp (show ℝ →L[ℝ] ℂ × ℂ from
            mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ × ℂ) (fun t => f t (ι (f.cutAnnulus ι k p z))) 0)) 0 :=
      (HasMFDerivAt.comp (g := ρ) (f := fun t => f t (ι (f.cutAnnulus ι k p z))) (0 : ℝ)
        (h5 (f 0 (ι (f.cutAnnulus ι k p z))) (f.isRadialFlow.map_zero _))
          h6.hasMFDerivAt).hasFDerivAt
    have h8 := f.isRadialFlow.deriv_pos _ (hι.apply_eq _)
      (apply_cutAnnulus hρ hF hι h hp hz hz').1
    rwa [h7.hasDerivAt.deriv] at h8
  by_contra hne
  set j : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))) :=
    finCongr finrank_euclideanSpace_fin.symm 2 with hj
  have h5 := hframe _ (b.unitsSMul (update 1 j (-1))) (by
    rw [b.orientation_neg_single, eq_comm, ← b.orientation_ne_iff_eq_neg]
    exact Ne.symm hne) _ h4
  have hb : ∀ i, i ≠ j → b.unitsSMul (update 1 j (-1)) i = b i := fun i hi => by
    rw [Basis.unitsSMul_apply, update_of_ne hi, Pi.one_apply, one_smul]
  have hbj : b.unitsSMul (update 1 j (-1)) j = -b j := by
    rw [Basis.unitsSMul_apply, update_self, Units.neg_smul, one_smul]
  refine not_isPositiveFrame_neg h3 ?_ ?_ ?_ ?_ h5
  · rfl
  · exact congrArg (mfderiv (𝓡 3) 𝓘(ℝ, ℂ × ℂ) ι (f.cutAnnulus ι k p z))
      (hb _ ((finCongr finrank_euclideanSpace_fin.symm).injective.ne
        (show (0 : Fin 3) ≠ 2 by decide)))
  · exact congrArg (mfderiv (𝓡 3) 𝓘(ℝ, ℂ × ℂ) ι (f.cutAnnulus ι k p z))
      (hb _ ((finCongr finrank_euclideanSpace_fin.symm).injective.ne
        (show (1 : Fin 3) ≠ 2 by decide)))
  · exact (congrArg (mfderiv (𝓡 3) 𝓘(ℝ, ℂ × ℂ) ι (f.cutAnnulus ι k p z)) hbj).trans
      (map_neg _ _)

end LefschetzFlow

end FurtherProofs.ContactClass
