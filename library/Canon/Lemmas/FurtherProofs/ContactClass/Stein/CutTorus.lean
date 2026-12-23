/-
The solid tori of the cut trivialisation.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.AdaptedCoordinate
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.CutAnnuli

/-!
# The solid tori of the cut trivialisation

The orbits of a Lefschetz flow that pass a critical point closely leave the domain through solid
tori in its boundary.

## Main results

* `FurtherProofs.ContactClass.LefschetzFlow.contMDiffOn_cutTorus`: the coordinates are smooth.
* `FurtherProofs.ContactClass.LefschetzFlow.injective_mfderiv_cutTorus`: they are immersions.
* `FurtherProofs.ContactClass.LefschetzFlow.cutTorus_eq_iff`: they are injective up to a period.
* `FurtherProofs.ContactClass.LefschetzFlow.apply_cutTorus`: the values of the function.
-/

open scoped Manifold ContDiff ComplexConjugate Topology
open Set Filter Function Manifold3

noncomputable section

namespace FurtherProofs.ContactClass

/-- The point of the circle with a given angle is a smooth function. -/
theorem contDiff_exp_fst : ContDiff ℝ ∞ fun q : ℝ × ℂ => (Circle.exp q.1 : ℂ) := by
  simp only [Circle.coe_exp]
  exact ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const).cexp

/-- The angle and a multiple of the second coordinate have independent differentials. -/
theorem injective_mfderiv_exp_prodMk {m : ℂ} (hm : m ≠ 0) (q : ℝ × ℂ) :
    Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ × ℂ)
      (fun q : ℝ × ℂ => ((Circle.exp q.1 : ℂ), m * q.2)) q) := by
  have h1 : HasDerivAt (fun a : ℝ => (Circle.exp a : ℂ)) (Circle.exp q.1 * Complex.I) q.1 := by
    simpa [Circle.coe_exp] using
      ((Complex.ofRealCLM.hasDerivAt (x := q.1)).mul_const Complex.I).cexp
  have h2 : HasFDerivAt (fun q : ℝ × ℂ => ((Circle.exp q.1 : ℂ), m * q.2))
      (((ContinuousLinearMap.toSpanSingleton ℝ (Circle.exp q.1 * Complex.I : ℂ)).comp
        (ContinuousLinearMap.fst ℝ ℝ ℂ)).prod (m • ContinuousLinearMap.snd ℝ ℝ ℂ)) q :=
    (h1.hasFDerivAt.comp q hasFDerivAt_fst).prodMk (hasFDerivAt_snd.const_mul m)
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, mfderiv_eq_fderiv, h2.fderiv]
  intro v w hvw
  have h3 : v.1 • (Circle.exp q.1 * Complex.I : ℂ) = w.1 • (Circle.exp q.1 * Complex.I : ℂ) :=
    congrArg Prod.fst hvw
  have h4 : m * v.2 = m * w.2 := congrArg Prod.snd hvw
  exact Prod.ext (smul_left_injective ℝ (mul_ne_zero (Circle.coe_ne_zero _) Complex.I_ne_zero) h3)
    (mul_left_cancel₀ hm h4)

namespace IsRadialFlow

variable {V : Type*} [TopologicalSpace V] [ChartedSpace (ℂ × ℂ) V] {ρ : V → ℝ} {c : ℝ}
  {F : V → ℂ} {C : Set V} {Θ : ℝ → V → V} {x : V} {t : ℝ}

/-- An orbit that meets a zero of `F` in the domain is constant. -/
theorem apply_ne_zero (h : IsRadialFlow ρ c F C Θ) (hFx : F x ≠ 0) (ht : ρ (Θ t x) ≤ c) :
    F (Θ t x) ≠ 0 := fun h0 => hFx <| by
  have h1 := h.fixed _ ht (Or.inr h0) (-t)
  rw [← h.map_add, neg_add_cancel, h.map_zero] at h1
  rwa [← h1] at h0

/-- An orbit leaves the domain after it has been in the interior. -/
theorem pos_of_apply_eq (h : IsRadialFlow ρ c F C Θ) (hρ : Continuous ρ) (hx : ρ x < c)
    (ht : ρ (Θ t x) = c) (hF : F (Θ t x) ≠ 0) : 0 < t := by
  by_contra! hle
  rcases hle.eq_or_lt with h0 | h0
  · rw [h0, h.map_zero] at ht
    exact hx.ne ht
  · obtain ⟨r, hr, hr'⟩ := (((h.eventually_sign ht hF).filter_mono
      (nhdsWithin_le_nhds : 𝓝[>] t ≤ 𝓝 t)).and (Ioc_mem_nhdsGT h0)).exists
    rw [sign_pos (sub_pos.2 hr'.1), sign_eq_one_iff, sub_pos] at hr
    exact hr.not_ge (h.apply_le hρ hx.le hr'.2)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {ι : M → V}
  {y : M} [Nonempty M] [IsManifold 𝓘(ℝ, ℂ × ℂ) ∞ V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {g : N → V} {a : N} {K : V → E'}

/-- A family of points of different orbits leaves the domain through different points: if a function
that is constant on orbits has an injective differential along the family, so has the exit map. -/
theorem injective_mfderiv_exitPoint (h : IsRadialFlow ρ c F C Θ)
    (hρ : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ ρ) (hFc : Continuous F) (hι : IsLevelMap ρ c ι)
    (hg : ContMDiffAt J 𝓘(ℝ, ℂ × ℂ) ∞ g a) (hK : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, E') ∞ K (g a))
    (hinv : ∀ᶠ q : ℝ × V in 𝓝 (0, g a), K (Θ q.1 q.2) = K q.2) (hy : Θ t (g a) = ι y)
    (hFy : F (ι y) ≠ 0) (hinj : Injective (mfderiv J 𝓘(ℝ, E') (fun b => K (g b)) a)) :
    Injective (mfderiv J (𝓡 3) (fun b => exitPoint Θ F ι (g b)) a) := by
  have hm : ContMDiffAt J (𝓡 3) ∞ (fun b => exitPoint Θ F ι (g b)) a :=
    (h.contMDiffAt_exitPoint hρ hFc hι hy hFy).comp a hg
  have hexit := h.exitPoint_eq hρ.continuous hι hy hFy
  have hback : Θ (-t) (ι y) = g a := by
    rw [← hy, ← h.map_add, neg_add_cancel, h.map_zero]
  have hΘt : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (Θ (-t)) :=
    h.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  have hh : ContMDiffAt (𝓡 3) 𝓘(ℝ, E') ∞ (fun y => K (Θ (-t) (ι y)))
      (exitPoint Θ F ι (g a)) := by
    rw [hexit]
    refine ContMDiffAt.comp (g := K) y (by rwa [hback])
      ((hΘt.comp hι.contMDiff).contMDiffAt)
  obtain ⟨τ, hτ, hτa, hev⟩ := h.eventually_exists_apply_eq_level hρ hFc hι hy hFy
  have hlim : Tendsto (fun b => (-t + τ (g b), g b)) (𝓝 a) (𝓝 (0, g a)) := by
    have h1 : ContinuousAt (fun b => (-t + τ (g b), g b)) a :=
      (continuousAt_const.add (hτ.continuousAt.comp hg.continuousAt)).prodMk hg.continuousAt
    have h2 := h1.tendsto
    rwa [hτa, neg_add_cancel] at h2
  have heq : (fun b => K (g b)) =ᶠ[𝓝 a] fun b => K (Θ (-t) (ι (exitPoint Θ F ι (g b)))) := by
    filter_upwards [hlim.eventually hinv, hg.continuousAt.eventually hev] with b hb hb'
    obtain ⟨y', hy', hFy'⟩ := hb'
    rw [h.exitPoint_eq hρ.continuous hι hy' hFy', ← hy', ← h.map_add, hb]
  have hd := mfderiv_comp a (hh.mdifferentiableAt (by simp)) (hm.mdifferentiableAt (by simp))
  rw [heq.mfderiv_eq] at hinj
  have h3 : Injective (mfderiv J 𝓘(ℝ, E')
    ((fun y => K (Θ (-t) (ι y))) ∘ fun b => exitPoint Θ F ι (g b)) a) := hinj
  rw [hd] at h3
  exact Injective.of_comp h3

end IsRadialFlow

namespace LefschetzFlow

variable {V : Type*} [TopologicalSpace V] [ChartedSpace (ℂ × ℂ) V] {ρ : V → ℝ} {c : ℝ}
  {F : V → ℂ} {C : Finset V} {f : LefschetzFlow ρ c F C} {k s δ : ℝ} {p : V} {u z : ℂ}

/-- The modulus up to which the flow stretches the discs about the zero fibre is at most that of the
critical values. -/
theorem depth_le_norm (hF : IsLefschetzFunction ρ c F C) (hp : p ∈ C) : f.depth ≤ ‖F p‖ := by
  by_contra! hlt
  have hpc := (hF.lt p hp).le
  have h1 := f.apply_eq_tube p hpc hlt (-1) (by norm_num)
  rw [f.isRadialFlow.fixed p hpc (Or.inl hp)] at h1
  have h2 := f.mem_domain p hpc hlt
  have h3 : ‖(Real.exp (-1) : ℂ) * F p‖ < f.tube.radius := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 (by norm_num))).trans_lt
      (f.tube.norm_lt p h2)
  have h4 := f.tube.apply_toFun _ (f.tube.centre_mem p h2) (f.tube.apply_centre p h2) _ h3
  rw [← h1] at h4
  have h5 := norm_pos_iff.2 (Complex.slitPlane_ne_zero (hF.mem_slitPlane p hp))
  have h6 := congrArg norm h4
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)] at h6
  have h7 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  nlinarith

/-- The argument of the function at a point of a bidisc. -/
theorem apply_saddlePoint_eq_norm_mul {x y : ℂ} (hp : p ∈ C) (hx : ‖x‖ < f.size)
    (hy : ‖y‖ < f.size) : F (saddlePoint (f.chart p) x y) =
      ‖F (saddlePoint (f.chart p) x y)‖ * (Circle.exp ((F p).arg + 2 * (conj x * y).re) : ℂ) := by
  rw [f.norm_apply_saddlePoint hp hx hy, f.apply_saddlePoint_eq hp hx hy, Circle.coe_exp]
  nth_rw 1 [← Complex.norm_mul_exp_arg_mul_I (F p)]
  push_cast
  rw [add_mul, Complex.exp_add]
  ring

/-- Near a point of a bidisc the flow stretches the one coordinate and shrinks the other one. -/
theorem eventually_saddleCoord_apply {x y : ℂ} (hp : p ∈ C) (hx : ‖x‖ < f.size)
    (hy : ‖y‖ < f.size) : ∀ᶠ q : ℝ × V in 𝓝 (0, saddlePoint (f.chart p) x y),
      saddleCoord (f.chart p) (f q.1 q.2) = (Real.exp q.1 * (saddleCoord (f.chart p) q.2).1,
        Real.exp (-q.1) * (saddleCoord (f.chart p) q.2).2) := by
  have hmem := f.mem_target p hp x y hx hy
  have hsrc := saddlePoint_mem_source hmem
  have hc := saddleCoord_saddlePoint hmem
  have hcont : ContinuousAt (fun q : ℝ × V => saddleCoord (f.chart p) q.2)
      (0, saddlePoint (f.chart p) x y) :=
    ContinuousAt.comp (g := saddleCoord (f.chart p)) (f := Prod.snd) (x := (0, _))
      (contMDiffAt_saddleCoord (f.chart_mem p hp) hsrc).continuousAt continuousAt_snd
  have h1 : ∀ᶠ q : ℝ × V in 𝓝 (0, saddlePoint (f.chart p) x y),
      ‖(saddleCoord (f.chart p) q.2).1‖ < f.size := by
    refine hcont.fst.norm.eventually (gt_mem_nhds ?_)
    simpa [hc] using hx
  have h2 : ∀ᶠ q : ℝ × V in 𝓝 (0, saddlePoint (f.chart p) x y),
      ‖(saddleCoord (f.chart p) q.2).2‖ < f.size := by
    refine hcont.snd.norm.eventually (gt_mem_nhds ?_)
    simpa [hc] using hy
  have h3 : ∀ᶠ q : ℝ × V in 𝓝 (0, saddlePoint (f.chart p) x y),
      Real.exp q.1 * ‖(saddleCoord (f.chart p) q.2).1‖ < f.size := by
    have h4 : ContinuousAt (fun q : ℝ × V => Real.exp q.1) (0, saddlePoint (f.chart p) x y) := by
      fun_prop
    refine (h4.mul hcont.fst.norm).eventually (gt_mem_nhds ?_)
    simpa [hc] using hx
  have h4 : ∀ᶠ q : ℝ × V in 𝓝 (0, saddlePoint (f.chart p) x y),
      Real.exp (-q.1) * ‖(saddleCoord (f.chart p) q.2).2‖ < f.size := by
    have h5 : ContinuousAt (fun q : ℝ × V => Real.exp (-q.1)) (0, saddlePoint (f.chart p) x y) := by
      fun_prop
    refine (h5.mul hcont.snd.norm).eventually (gt_mem_nhds ?_)
    simpa [hc] using hy
  have h5 : ∀ᶠ q : ℝ × V in 𝓝 (0, saddlePoint (f.chart p) x y), q.2 ∈ (f.chart p).source :=
    continuousAt_snd.eventually_mem ((f.chart p).open_source.mem_nhds hsrc)
  have hn : ∀ (t : ℝ) (z : ℂ), ‖(Real.exp t : ℂ) * z‖ = Real.exp t * ‖z‖ := fun t z => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg t)]
  filter_upwards [h1, h2, h3, h4, h5] with q hq1 hq2 hq3 hq4 hq5
  have h6 := f.apply_saddlePoint p hp _ _ q.1 hq1 hq2 hq3 hq4
  rw [saddlePoint_saddleCoord hq5] at h6
  rw [h6, saddleCoord_saddlePoint (f.mem_target p hp _ _ (by rwa [hn]) (by rwa [hn]))]

/-- The product of the conjugate of the stretched coordinate and the shrunk one is constant along
the flow. -/
theorem conj_exp_mul (t : ℝ) (x y : ℂ) :
    conj ((Real.exp t : ℂ) * x) * (Real.exp (-t) * y) = conj x * y := by
  have : (Real.exp t : ℂ) * Real.exp (-t) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
  rw [map_mul, Complex.conj_ofReal]
  linear_combination conj x * y * this

/-- The direction of a stretched coordinate is constant. -/
theorem exp_mul_div_norm (t : ℝ) (x : ℂ) :
    (Real.exp t : ℂ) * x / (‖(Real.exp t : ℂ) * x‖ : ℂ) = x / (‖x‖ : ℂ) := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg t), Complex.ofReal_mul,
    mul_div_mul_left _ _ (by exact_mod_cast (Real.exp_pos t).ne')]

/-- The invariant of a point where the orbits leave the bidisc. -/
theorem conj_out_mul (hu : ‖u‖ = 1) (z : ℂ) :
    conj ((f.size / 2 : ℂ) * u) * (z * u / (f.size / 2 : ℂ)) = z := by
  have hs0 : (f.size : ℂ) ≠ 0 := by exact_mod_cast f.size_pos.ne'
  have h1 : conj u * u = 1 := by
    rw [Complex.conj_mul', hu]
    simp
  have h2 : conj (f.size / 2 : ℂ) = f.size / 2 := by
    rw [map_div₀, Complex.conj_ofReal, Complex.conj_ofNat]
  rw [map_mul, h2]
  field_simp
  linear_combination z * h1

namespace IsCutScale

variable (h : f.IsCutScale k s δ)
include h

/-- The second coordinate of a point where the orbits leave the bidisc. -/
theorem norm_out_snd (hu : ‖u‖ = 1) (hz : ‖z‖ ≤ 2 * k) :
    ‖z * u / (f.size / 2 : ℂ)‖ < f.size / 2 := by
  have := f.size_pos
  rw [norm_div, norm_mul, hu, mul_one, norm_div, Complex.norm_real, Complex.norm_ofNat,
    Real.norm_of_nonneg this.le, div_lt_iff₀ (half_pos this)]
  linarith [h.lt_sq, sq (f.size / 2)]

/-- The invariants of the orbits in the solid tori are small. -/
theorem norm_mul_le {ζ : ℂ} (hζ : ζ ∈ cutBox δ) : ‖(k : ℂ) * ζ‖ ≤ 2 * k := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h.scale_pos.le, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ h.scale_pos.le
  linarith [Complex.norm_le_abs_re_add_abs_im ζ, hζ.1, hζ.2, h.width_lt_one]

/-- The orbits near the ones that come from a critical point leave the domain. -/
theorem exists_apply_outPoint {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {ι : M → V} (hρ : Continuous ρ)
    (hF : IsLefschetzFunction ρ c F C) (hι : IsLevelMap ρ c ι) (hp : p ∈ C) (hu : ‖u‖ = 1)
    (hz : ‖z‖ ≤ 2 * k) : ∃ t y, 0 < t ∧ f t (f.outPoint p u z) = ι y ∧ F (ι y) ≠ 0 := by
  obtain ⟨t, ht⟩ := h.exists_level_eq p hp u z hu hz
  have hs := f.size_pos
  have h1 : ‖(f.size / 2 : ℂ) * u‖ < f.size := by
    rw [norm_half_size_mul f hu]
    exact half_lt_self hs
  have h2 := (h.norm_out_snd hu hz).trans (half_lt_self hs)
  have h3 : F (f.outPoint p u z) ≠ 0 := by
    rw [← norm_pos_iff, outPoint, f.norm_apply_saddlePoint hp h1 h2]
    exact mul_pos (Real.exp_pos _)
      (norm_pos_iff.2 (Complex.slitPlane_ne_zero (hF.mem_slitPlane p hp)))
  obtain ⟨y, hy⟩ : f t (f.outPoint p u z) ∈ range ι := by
    rw [hι.range_eq]
    exact ht
  have h4 := f.isRadialFlow.apply_ne_zero h3 ht.le
  exact ⟨t, y, f.isRadialFlow.pos_of_apply_eq hρ (f.level_saddlePoint_lt p hp _ _ h1 h2) ht h4,
    hy.symm, by rwa [hy]⟩

end IsCutScale

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [Nonempty M]
  {ι : M → V}

/-- The points where the orbits leave the bidisc depend smoothly on their invariants. -/
theorem contMDiffAt_outPoint (h : f.IsCutScale k s δ) (hp : p ∈ C) {q : ℝ × ℂ}
    (hq : q.2 ∈ cutBox δ) : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ × ℂ) ∞
      (fun q : ℝ × ℂ => f.outPoint p (Circle.exp q.1) (k * q.2)) q := by
  have hs := f.size_pos
  have hu := Circle.norm_coe (Circle.exp q.1)
  have hg : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ × ℂ) ∞ fun q : ℝ × ℂ =>
      ((f.size / 2 : ℂ) * Circle.exp q.1, (k : ℂ) * q.2 * Circle.exp q.1 / (f.size / 2 : ℂ)) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff]
    have he := contDiff_exp_fst
    exact (contDiff_const.mul he).prodMk (((contDiff_const.mul contDiff_snd).mul he).div_const _)
  refine ContMDiffAt.comp (g := fun z : ℂ × ℂ => saddlePoint (f.chart p) z.1 z.2) q
    (contMDiffAt_saddlePoint (f.chart_mem p hp) (f.mem_target p hp _ _ ?_ ?_)) hg.contMDiffAt
  · rw [norm_half_size_mul f hu]
    exact half_lt_self hs
  · exact (h.norm_out_snd hu (h.norm_mul_le hq)).trans (half_lt_self hs)

section

variable [IsManifold 𝓘(ℝ, ℂ × ℂ) ∞ V]

/-- The coordinates of the solid tori are smooth. -/
theorem contMDiffOn_cutTorus (hρ : IsSteinFillable.IsSteinDomain ρ c)
    (hF : IsLefschetzFunction ρ c F C) (hι : IsLevelMap ρ c ι) (h : f.IsCutScale k s δ)
    (hp : p ∈ C) : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (f.cutTorus ι k p)
      (univ ×ˢ cutBox δ) := fun q hq => by
  obtain ⟨t, y, -, hy, hFy⟩ := h.exists_apply_outPoint hρ.1.continuous hF hι hp
    (Circle.norm_coe (Circle.exp q.1)) (h.norm_mul_le hq.2)
  exact ((f.isRadialFlow.contMDiffAt_exitPoint hρ.1 hF.contMDiff.continuous hι hy hFy).comp q
    (contMDiffAt_outPoint h hp hq.2)).contMDiffWithinAt

/-- The coordinates of the solid tori are immersions. -/
theorem injective_mfderiv_cutTorus (hρ : IsSteinFillable.IsSteinDomain ρ c)
    (hF : IsLefschetzFunction ρ c F C) (hι : IsLevelMap ρ c ι) (h : f.IsCutScale k s δ)
    (hp : p ∈ C) {q : ℝ × ℂ} (hq : q.2 ∈ cutBox δ) :
    Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (f.cutTorus ι k p) q) := by
  have hs := f.size_pos
  have hs0 : (f.size : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  obtain ⟨t, y, -, hy, hFy⟩ := h.exists_apply_outPoint hρ.1.continuous hF hι hp
    (Circle.norm_coe (Circle.exp q.1)) (h.norm_mul_le hq)
  -- the direction of the first coordinate and the product of the coordinates are invariants
  set K : V → ℂ × ℂ := fun x => ((saddleCoord (f.chart p) x).1 / ‖(saddleCoord (f.chart p) x).1‖,
    conj (saddleCoord (f.chart p) x).1 * (saddleCoord (f.chart p) x).2) with hK
  have hout : ∀ q : ℝ × ℂ, q.2 ∈ cutBox δ →
      ‖(f.size / 2 : ℂ) * Circle.exp q.1‖ < f.size ∧
        ‖(k : ℂ) * q.2 * Circle.exp q.1 / (f.size / 2 : ℂ)‖ < f.size := fun q hq => by
    refine ⟨?_, (h.norm_out_snd (Circle.norm_coe _) (h.norm_mul_le hq)).trans (half_lt_self hs)⟩
    rw [norm_half_size_mul f (Circle.norm_coe _)]
    exact half_lt_self hs
  have hcoord : ∀ q : ℝ × ℂ, q.2 ∈ cutBox δ →
      saddleCoord (f.chart p) (f.outPoint p (Circle.exp q.1) (k * q.2)) =
        ((f.size / 2 : ℂ) * Circle.exp q.1, (k : ℂ) * q.2 * Circle.exp q.1 / (f.size / 2 : ℂ)) :=
    fun q hq => saddleCoord_saddlePoint (f.mem_target p hp _ _ (hout q hq).1 (hout q hq).2)
  have hKq : ∀ q : ℝ × ℂ, q.2 ∈ cutBox δ →
      K (f.outPoint p (Circle.exp q.1) (k * q.2)) = ((Circle.exp q.1 : ℂ), (k : ℂ) * q.2) :=
    fun q hq => by
    simp only [hK, hcoord q hq]
    refine Prod.ext ?_ ?_
    · change (f.size / 2 : ℂ) * Circle.exp q.1 / (‖(f.size / 2 : ℂ) * Circle.exp q.1‖ : ℂ) = _
      rw [norm_half_size_mul f (Circle.norm_coe _)]
      push_cast
      field_simp
    · exact conj_out_mul (Circle.norm_coe _) _
  refine f.isRadialFlow.injective_mfderiv_exitPoint hρ.1 hF.contMDiff.continuous hι (K := K)
    (contMDiffAt_outPoint h hp hq) ?_ ?_ hy hFy ?_
  · have hne : ((f.size / 2 : ℂ) * Circle.exp q.1) ≠ 0 :=
      mul_ne_zero (div_ne_zero hs0 two_ne_zero) (Circle.coe_ne_zero _)
    have hc : ContDiff ℝ ∞ (conj : ℂ → ℂ) := Complex.conjCLE.contDiff
    refine ContMDiffAt.comp (g := fun z : ℂ × ℂ => (z.1 / ‖z.1‖, conj z.1 * z.2)) _
      (ContDiffAt.contMDiffAt ?_) (contMDiffAt_saddleCoord (f.chart_mem p hp)
        (saddlePoint_mem_source (f.mem_target p hp _ _ (hout q hq).1 (hout q hq).2)))
    rw [hcoord q hq]
    have h1 : ContDiffAt ℝ ∞ (fun z : ℂ × ℂ => z.1 / (‖z.1‖ : ℂ)) ((f.size / 2 : ℂ) *
        Circle.exp q.1, (k : ℂ) * q.2 * Circle.exp q.1 / (f.size / 2 : ℂ)) := by
      refine (((contDiffAt_fst.norm ℝ hne).inv (norm_ne_zero_iff.2 hne)).smul
        contDiffAt_fst).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
      simp [div_eq_inv_mul]
    exact h1.prodMk ((hc.comp contDiff_fst).mul contDiff_snd).contDiffAt
  · filter_upwards [eventually_saddleCoord_apply hp (hout q hq).1 (hout q hq).2] with x hx
    simp only [hK, hx, exp_mul_div_norm, conj_exp_mul]
  · have heq : (fun q : ℝ × ℂ => K (f.outPoint p (Circle.exp q.1) (k * q.2))) =ᶠ[𝓝 q]
        fun q : ℝ × ℂ => ((Circle.exp q.1 : ℂ), (k : ℂ) * q.2) := by
      filter_upwards [continuousAt_snd.eventually_mem ((isOpen_cutBox δ).mem_nhds hq)] with b hb
        using hKq b hb
    rw [heq.mfderiv_eq]
    exact injective_mfderiv_exp_prodMk (by exact_mod_cast h.scale_pos.ne') q

end

/-- The coordinates of the solid tori are injective up to the period of the angle. -/
theorem cutTorus_eq_iff (hρ : IsSteinFillable.IsSteinDomain ρ c)
    (hF : IsLefschetzFunction ρ c F C) (hι : IsLevelMap ρ c ι) (h : f.IsCutScale k s δ)
    (hp : p ∈ C) {a a' : ℝ} {ζ ζ' : ℂ} (hζ : ζ ∈ cutBox δ) (hζ' : ζ' ∈ cutBox δ) :
    f.cutTorus ι k p (a, ζ) = f.cutTorus ι k p (a', ζ') ↔
      ζ = ζ' ∧ ∃ j : ℤ, a' = a + j * (2 * Real.pi) := by
  have hs := f.size_pos
  have hs0 : (f.size : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hexp : (∃ j : ℤ, a' = a + j * (2 * Real.pi)) ↔ Circle.exp a' = Circle.exp a := by
    rw [Circle.exp_eq_exp]
  refine ⟨fun e => ?_, fun ⟨e1, e2⟩ => ?_⟩
  · obtain ⟨t, y, -, hy, hFy⟩ := h.exists_apply_outPoint hρ.1.continuous hF hι hp
      (Circle.norm_coe (Circle.exp a)) (h.norm_mul_le hζ)
    obtain ⟨t', y', -, hy', hFy'⟩ := h.exists_apply_outPoint hρ.1.continuous hF hι hp
      (Circle.norm_coe (Circle.exp a')) (h.norm_mul_le hζ')
    have e1 : y = y' := by
      rw [← f.isRadialFlow.exitPoint_eq hρ.1.continuous hι hy hFy,
        ← f.isRadialFlow.exitPoint_eq hρ.1.continuous hι hy' hFy']
      exact e
    have e2 : f (-t' + t) (f.outPoint p (Circle.exp a) (k * ζ)) =
        f.outPoint p (Circle.exp a') (k * ζ') := by
      rw [f.isRadialFlow.map_add, hy, e1, ← hy', ← f.isRadialFlow.map_add, neg_add_cancel,
        f.isRadialFlow.map_zero]
    have hout : ∀ a, ∀ ζ ∈ cutBox δ, ‖(f.size / 2 : ℂ) * Circle.exp a‖ < f.size ∧
        ‖(k : ℂ) * ζ * Circle.exp a / (f.size / 2 : ℂ)‖ < f.size := fun a ζ hζ => by
      refine ⟨?_, (h.norm_out_snd (Circle.norm_coe _) (h.norm_mul_le hζ)).trans (half_lt_self hs)⟩
      rw [norm_half_size_mul f (Circle.norm_coe _)]
      exact half_lt_self hs
    obtain ⟨e3, e4⟩ := f.eq_of_apply_saddlePoint_eq hρ.1.continuous hF hp (hout a ζ hζ).1
      (hout a ζ hζ).2 (hout a' ζ' hζ').1 (hout a' ζ' hζ').2 e2
    have e5 := congrArg norm e3
    rw [norm_half_size_mul f (Circle.norm_coe _), norm_mul,
      norm_half_size_mul f (Circle.norm_coe _), Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_nonneg _)] at e5
    have e6 : Real.exp (-t' + t) = 1 := by
      have := half_pos hs
      nlinarith
    have e7 : Circle.exp a' = Circle.exp a := by
      refine Subtype.ext (mul_left_cancel₀ (div_ne_zero hs0 two_ne_zero) ?_)
      rw [e3, e6, Complex.ofReal_one, one_mul]
    refine ⟨?_, hexp.2 e7⟩
    rw [Real.exp_neg, e6, e7, inv_one, Complex.ofReal_one, one_mul,
      div_left_inj' (div_ne_zero hs0 two_ne_zero), mul_left_inj' (Circle.coe_ne_zero _)] at e4
    exact (mul_left_cancel₀ (by exact_mod_cast h.scale_pos.ne') e4).symm
  · rw [cutTorus, cutTorus, e1, hexp.1 e2]

/-- The values of the function on the solid tori. -/
theorem apply_cutTorus (hρ : IsSteinFillable.IsSteinDomain ρ c)
    (hF : IsLefschetzFunction ρ c F C) (hι : IsLevelMap ρ c ι) (h : f.IsCutScale k s δ)
    (hp : p ∈ C) (a : ℝ) {ζ : ℂ} (hζ : ζ ∈ cutBox δ) :
    f.depth ≤ ‖F (ι (f.cutTorus ι k p (a, ζ)))‖ ∧ F (ι (f.cutTorus ι k p (a, ζ))) =
      ‖F (ι (f.cutTorus ι k p (a, ζ)))‖ * (Circle.exp ((F p).arg + 2 * k * ζ.re) : ℂ) := by
  have hs := f.size_pos
  have hs0 : (f.size : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hu := Circle.norm_coe (Circle.exp a)
  obtain ⟨t, y, ht, hy, hFy⟩ := h.exists_apply_outPoint hρ.1.continuous hF hι hp hu
    (h.norm_mul_le hζ)
  have hexit : f.cutTorus ι k p (a, ζ) = y :=
    f.isRadialFlow.exitPoint_eq hρ.1.continuous hι hy hFy
  have h1 : ‖(f.size / 2 : ℂ) * Circle.exp a‖ < f.size := by
    rw [norm_half_size_mul f hu]
    exact half_lt_self hs
  have h2 := h.norm_out_snd hu (h.norm_mul_le hζ)
  obtain ⟨b, hb, hFb, -⟩ := f.isRadialFlow.exists_mul hρ.1.continuous (hι.apply_eq y).le
    (neg_nonpos.2 ht.le)
  rw [← hy, ← f.isRadialFlow.map_add, neg_add_cancel, f.isRadialFlow.map_zero, hy] at hFb
  have h3 := apply_saddlePoint_eq_norm_mul hp h1 (h2.trans (half_lt_self hs))
  have h4 : (conj ((f.size / 2 : ℂ) * Circle.exp a) *
      ((k : ℂ) * ζ * Circle.exp a / (f.size / 2 : ℂ))).re = k * ζ.re := by
    rw [conj_out_mul hu, Complex.re_ofReal_mul]
  rw [h4, ← outPoint] at h3
  have hb0 := zero_lt_one.trans_le hb
  have h5 : ‖F (ι y)‖ = b * ‖F (f.outPoint p (Circle.exp a) (k * ζ))‖ := by
    rw [hFb, norm_mul, Complex.norm_real, Real.norm_of_nonneg hb0.le]
  rw [hexit, h5]
  refine ⟨(depth_le_norm hF hp).trans ?_, ?_⟩
  · refine le_trans ?_ (le_mul_of_one_le_left (norm_nonneg _) hb)
    rw [outPoint, f.norm_apply_saddlePoint hp h1 (h2.trans (half_lt_self hs)),
      norm_half_size_mul f hu]
    refine le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (sub_nonneg.2 ?_))
    exact pow_le_pow_left₀ (norm_nonneg _) h2.le 2
  · rw [mul_assoc 2 k, Complex.ofReal_mul, mul_assoc, ← h3, hFb]

end LefschetzFlow

end FurtherProofs.ContactClass
