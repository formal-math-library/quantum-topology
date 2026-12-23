/-
The turning field of a Lefschetz flow.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.CarrySmooth
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.CutBlocks
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.FamilyVelocity
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.SaddleOrbit

/-!
# The turning field of a Lefschetz flow

Off the curves that come from the critical points the orbits of a Lefschetz flow come from the zero
fibre.  Turning the discs there moves the points of the boundary, with the velocity `turnField`.

## Main results

* `FurtherProofs.ContactClass.LefschetzFlow.exists_norm_lt_depth`: where the orbits come from.
* `FurtherProofs.ContactClass.LefschetzFlow.contMDiffOn_turnField`: the turning field is smooth.
* `FurtherProofs.ContactClass.LefschetzFlow.mfderiv_angle_turnField`: it has unit angular speed.
* `FurtherProofs.ContactClass.LefschetzFlow.mfderiv_page_turnField`: the points of the page of
  angle `π` do not change along the field.
-/

open scoped Manifold ContDiff ComplexConjugate Topology
open Set Filter Manifold3

noncomputable section

namespace FurtherProofs.ContactClass.LefschetzFlow

variable {V : Type*} [TopologicalSpace V] [ChartedSpace (ℂ × ℂ) V] {ρ : V → ℝ} {c : ℝ}
  {F : V → ℂ} {C : Finset V} {f : LefschetzFlow ρ c F C} {k : ℝ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [Nonempty M]
  {ι : M → V} {y : M}

/-- Off the cuts the orbits come from the zero fibre. -/
theorem exists_norm_lt_depth (hρ : IsSteinFillable.IsSteinDomain ρ c)
    (hF : IsLefschetzFunction ρ c F C) (hι : IsLevelMap ρ c ι)
    (hy : y ∉ cuts fun p : C => f.cutTorus ι k p) :
    ∃ r ≤ 0, ‖F (f r (ι y))‖ < f.depth := by
  have hρc := hρ.1.continuous
  by_cases hFy : F (ι y) = 0
  · exact ⟨0, le_rfl, by rw [f.isRadialFlow.map_zero, hFy, norm_zero]; exact f.depth_pos⟩
  refine (f.exists_norm_lt_or_exists_eq_saddlePoint hρ hF (hι.apply_eq y).le
    fun hC => (hF.lt _ hC).ne (hι.apply_eq y)).resolve_right ?_
  rintro ⟨p, hp, s, -, a, ha, has, he⟩
  refine hy ⟨⟨p, hp⟩, a.arg, ?_⟩
  have ha0 := norm_pos_iff.2 ha
  have hR := half_pos f.size_pos
  -- follow the orbit to the points of the solid torus
  have h1 : Real.exp (Real.log (f.size / 2 / ‖a‖)) * ‖a‖ = f.size / 2 := by
    rw [Real.exp_log (div_pos hR ha0), div_mul_cancel₀ _ ha0.ne']
  have h2 := f.apply_saddlePoint p hp a 0 (Real.log (f.size / 2 / ‖a‖)) has
    (by simpa using f.size_pos) (by rw [h1]; exact half_lt_self f.size_pos)
    (by simpa using f.size_pos)
  have h3 : f.outPoint p (Circle.exp a.arg) (k * 0) =
      f (Real.log (f.size / 2 / ‖a‖) + s) (ι y) := by
    rw [f.isRadialFlow.map_add, he, h2, outPoint]
    congr 1
    · have h4 : (Real.exp (Real.log (f.size / 2 / ‖a‖)) : ℂ) * ‖a‖ = f.size / 2 := by
        exact_mod_cast h1
      rw [← h4, mul_assoc, Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
    · simp
  refine f.isRadialFlow.exitPoint_eq hρc hι (t := -(Real.log (f.size / 2 / ‖a‖) + s)) ?_ hFy
  rw [h3, ← f.isRadialFlow.map_add, neg_add_cancel, f.isRadialFlow.map_zero]

/-- The points of the page of angle `π` stay where they are. -/
theorem page_self (hρ : IsSteinFillable.IsSteinDomain ρ c) (hF : IsLefschetzFunction ρ c F C)
    (hι : IsLevelMap ρ c ι) (hFy : F (ι y) ≠ 0) (hy : F (ι y) = -(‖F (ι y)‖ : ℂ)) :
    f.page ι (ι y) = y := by
  have hρc := hρ.1.continuous
  have hyc := (hι.apply_eq y).le
  obtain ⟨s, hs, h⟩ : ∃ s ≤ 0, ‖F (f s (ι y))‖ < f.depth := by
    refine (f.exists_norm_lt_or_exists_eq_saddlePoint hρ hF hyc
      fun hC => (hF.lt _ hC).ne (hι.apply_eq y)).resolve_right ?_
    rintro ⟨p, hp, s, hs, a, -, ha, he⟩
    obtain ⟨b, hb, h1, -⟩ := f.isRadialFlow.exists_mul hρc hyc hs
    -- the critical value would be negative
    set r := b * Real.exp (‖a‖ ^ 2) with hr
    have hr0 : 0 < r := mul_pos (zero_lt_one.trans_le hb) (Real.exp_pos _)
    have h2 : F (ι y) = r * F p := by
      rw [h1, he, f.apply_saddlePoint_eq hp ha (by simpa using f.size_pos), hr]
      simp [mul_assoc]
    have h3 : F p = ((-‖F p‖ : ℝ) : ℂ) := by
      refine mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr0.ne') ?_
      rw [h2, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le] at hy
      push_cast at hy ⊢
      rw [hy]
      ring
    have h4 := hF.mem_slitPlane p hp
    rw [h3, Complex.ofReal_mem_slitPlane] at h4
    linarith [norm_nonneg (F p)]
  refine carry_eq hρc hι hyc hs h (norm_neg_div hFy).le (t := -s) ?_ hFy
  have h1 : -((‖F (ι y)‖ : ℂ) / F (ι y)) = 1 := by
    rw [← neg_div, ← hy, div_self hFy]
  rw [h1, turn_one (f.isRadialFlow.apply_le hρc hyc hs) h, ← f.isRadialFlow.map_add,
    neg_add_cancel, f.isRadialFlow.map_zero]

/-- The velocity in the tubes about the binding is that of the rotation. -/
theorem turnField_tube (hρ : IsSteinFillable.IsSteinDomain ρ c) (hι : IsLevelMap ρ c ι) {n : ℕ}
    {L : Knot.Link (𝓡 3) M n} (hL : L.carrier = {x | F (ι x) = 0}) {T : Knot.Tube L}
    (hT : ∀ i (q : ℝ × ℂ), ‖F (ι (T i q))‖ < f.depth ∧
      ∀ u : ℝ, ι (T i (q.1, (Circle.exp u : ℂ) * q.2)) = f.turn (Circle.exp u) (ι (T i q)))
    (i : Fin n) (q : ℝ × ℂ) :
    f.turnField ι (T i q) = FarFloer.Contact.turningVelocity T i q := by
  have hρc := hρ.1.continuous
  have hqc := (hι.apply_eq (T i q)).le
  obtain ⟨hq, hturn⟩ := hT i q
  by_cases h0 : F (ι (T i q)) = 0
  · -- on the binding both curves are constant
    have h1 : (fun u : ℝ => f.carry ι (Circle.exp u) (ι (T i q))) =
        fun _ => f.carry ι 1 (ι (T i q)) := funext fun u => by
      simp only [carry, turn, f.isRadialFlow.fixed _ hqc (Or.inr h0), h0, mul_zero]
    have h2 : q.2 = 0 := by
      by_contra h2
      refine FarFloer.Contact.notMem_iUnion_range_of_ne_zero T i q.1 h2 ?_
      change T i q ∈ L.carrier
      rw [hL]
      exact h0
    have h3 : FarFloer.Contact.turningCurve T i q = fun _ => T i (q.1, 0) := funext fun u => by
      rw [FarFloer.Contact.turningCurve, h2, mul_zero]
    rw [turnField, FarFloer.Contact.turningVelocity, h1, h3, mfderiv_const, mfderiv_const]
    rfl
  · have h1 : (fun u : ℝ => f.carry ι (Circle.exp u) (ι (T i q))) =
        FarFloer.Contact.turningCurve T i q := funext fun u => by
      refine carry_eq hρc hι hqc (s := 0) (t := 0) le_rfl ?_ (Circle.norm_coe _).le ?_ ?_
      · rwa [f.isRadialFlow.map_zero]
      · rw [f.isRadialFlow.map_zero, f.isRadialFlow.map_zero, ← hturn u]
        rfl
      · rw [FarFloer.Contact.turningCurve, hturn u, apply_turn hqc hq (Circle.norm_coe _).le]
        exact mul_ne_zero (Circle.coe_ne_zero _) h0
    rw [turnField, h1]
    rfl

/-- Two points of the domain on one orbit have values on one ray. -/
theorem apply_div_norm (hρ : Continuous ρ) {x : V} {t : ℝ} (hx : ρ x ≤ c) (hx' : ρ (f t x) ≤ c) :
    F (f t x) / (‖F (f t x)‖ : ℂ) = F x / (‖F x‖ : ℂ) := by
  have key : ∀ {x : V} {t : ℝ}, ρ x ≤ c → t ≤ 0 →
      F (f t x) / (‖F (f t x)‖ : ℂ) = F x / (‖F x‖ : ℂ) := fun {x t} hx ht => by
    obtain ⟨a, ha, h1, -⟩ := f.isRadialFlow.exists_mul hρ hx ht
    have ha0 := zero_lt_one.trans_le ha
    rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha0.le, Complex.ofReal_mul,
      mul_div_mul_left _ _ (Complex.ofReal_ne_zero.2 ha0.ne')]
  rcases le_total t 0 with ht | ht
  · exact key hx ht
  · have h1 := key hx' (neg_nonpos.2 ht)
    rwa [← f.isRadialFlow.map_add, neg_add_cancel, f.isRadialFlow.map_zero, eq_comm] at h1

/-- Turning by the angle zero does not move the points of the boundary. -/
theorem carry_one (hρ : Continuous ρ) (hι : IsLevelMap ρ c ι) {r : ℝ} (hr : r ≤ 0)
    (h : ‖F (f r (ι y))‖ < f.depth) (hFy : F (ι y) ≠ 0) : f.carry ι 1 (ι y) = y := by
  refine carry_eq hρ hι (hι.apply_eq y).le hr h norm_one.le (t := -r) ?_ hFy
  rw [turn_one (f.isRadialFlow.apply_le hρ (hι.apply_eq y).le hr) h, ← f.isRadialFlow.map_add,
    neg_add_cancel, f.isRadialFlow.map_zero]

section Smooth

variable [IsManifold 𝓘(ℂ, ℂ × ℂ) ω V]

/-- The points of the page of angle `π` depend smoothly on the point of the boundary. -/
theorem contMDiffAt_page_comp (hρ : IsSteinFillable.IsSteinDomain ρ c)
    (hF : IsLefschetzFunction ρ c F C) (hι : IsLevelMap ρ c ι) (hFy : F (ι y) ≠ 0)
    (hy : y ∉ cuts fun p : C => f.cutTorus ι k p) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ (fun y => f.page ι (ι y)) y := by
  obtain ⟨r, hr, h⟩ := exists_norm_lt_depth hρ hF hι hy
  exact contMDiffAt_page hρ hF hι hι.contMDiff.contMDiffAt
    (Eventually.of_forall fun z => (hι.apply_eq z).le) hFy hr h

/-- The turned points of the boundary depend smoothly on the angle and the point. -/
theorem contMDiffAt_carry_exp (hρ : IsSteinFillable.IsSteinDomain ρ c)
    (hF : IsLefschetzFunction ρ c F C) (hι : IsLevelMap ρ c ι) (hFy : F (ι y) ≠ 0)
    (hy : y ∉ cuts fun p : C => f.cutTorus ι k p) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
      (fun p : ℝ × M => f.carry ι (Circle.exp p.1) (ι p.2)) (0, y) := by
  obtain ⟨r, hr, h⟩ := exists_norm_lt_depth hρ hF hι hy
  refine contMDiffAt_carry (y := y) (l := fun p : ℝ × M => (Circle.exp p.1 : ℂ)) (t := -r) hρ.1
    hF.contMDiff hι (hι.contMDiff.comp contMDiff_snd).contMDiffAt ?_
    (Eventually.of_forall fun z => (hι.apply_eq z.2).le)
    (Eventually.of_forall fun z => (Circle.norm_coe _).le) hr h ?_ hFy
  · have h1 : ContDiff ℝ ∞ fun u : ℝ => (Circle.exp u : ℂ) := by
      simp only [Circle.coe_exp]
      exact (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp
    exact h1.contMDiff.contMDiffAt.comp (0, y) contMDiffAt_fst
  · simp only [Circle.exp_zero, Circle.coe_one]
    rw [turn_one (f.isRadialFlow.apply_le hρ.1.continuous (hι.apply_eq y).le hr) h,
      ← f.isRadialFlow.map_add, neg_add_cancel, f.isRadialFlow.map_zero]

/-- **The turning field is smooth** off the cuts. -/
theorem contMDiffOn_turnField [IsManifold (𝓡 3) ∞ M] (hρ : IsSteinFillable.IsSteinDomain ρ c)
    (hF : IsLefschetzFunction ρ c F C) (hι : IsLevelMap ρ c ι) {n : ℕ} {L : Knot.Link (𝓡 3) M n}
    (hL : L.carrier = {x | F (ι x) = 0}) {T : Knot.Tube L}
    (hT : ∀ i (q : ℝ × ℂ), ‖F (ι (T i q))‖ < f.depth ∧
      ∀ u : ℝ, ι (T i (q.1, (Circle.exp u : ℂ) * q.2)) = f.turn (Circle.exp u) (ι (T i q))) :
    ContMDiffOn (𝓡 3) (𝓡 3).tangent ∞
      (fun x => (⟨x, f.turnField ι x⟩ : TangentBundle (𝓡 3) M))
      (cuts fun p : C => f.cutTorus ι k p)ᶜ := by
  intro y hy
  refine ContMDiffAt.contMDiffWithinAt ?_
  by_cases hFy : F (ι y) = 0
  · obtain ⟨i, s, rfl⟩ : ∃ i s, L i s = y := by
      have h1 : y ∈ L.carrier := by rwa [hL]
      obtain ⟨i, s, hs⟩ := mem_iUnion.1 h1
      exact ⟨i, s, hs⟩
    rw [← T.core i s]
    obtain ⟨U, hU, g, -, hg, hsm⟩ := FarFloer.Contact.exists_local_turning T i (s, 0)
    refine (hsm.contMDiffAt hU).congr_of_eventuallyEq ?_
    filter_upwards [hU] with z hz
    have h1 := turnField_tube hρ hι hL hT i (g z)
    rw [hg z hz] at h1
    rw [h1]
  · obtain ⟨r, hr, h⟩ := exists_norm_lt_depth hρ hF hι hy
    refine contMDiffAt_velocity (contMDiffAt_carry_exp hρ hF hι hFy hy) ?_
    have hc : Continuous fun z => F (ι z) := hF.contMDiff.continuous.comp hι.contMDiff.continuous
    have hc' : Continuous fun z => ‖F (f r (ι z))‖ := (hF.contMDiff.continuous.comp
      (f.isRadialFlow.contMDiff.continuous.comp
        (continuous_const.prodMk hι.contMDiff.continuous))).norm
    filter_upwards [hc.continuousAt.eventually_ne hFy, hc'.continuousAt.eventually (gt_mem_nhds h)]
      with z hz hz'
    rw [Circle.exp_zero]
    exact carry_one hρ.1.continuous hι hr hz' hz

/-- The derivative of a function along the turning field. -/
theorem mfderiv_apply_turnField (hρ : IsSteinFillable.IsSteinDomain ρ c)
    (hF : IsLefschetzFunction ρ c F C) (hι : IsLevelMap ρ c ι) (hFy : F (ι y) ≠ 0)
    (hy : y ∉ cuts fun p : C => f.cutTorus ι k p) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {N : Type*}
    [TopologicalSpace N] [ChartedSpace H N] {φ : M → N} (hφ : MDifferentiableAt (𝓡 3) J φ y) :
    (show E from mfderiv (𝓡 3) J φ y (f.turnField ι y)) =
      mfderiv 𝓘(ℝ, ℝ) J (fun u : ℝ => φ (f.carry ι (Circle.exp u) (ι y))) 0 (1 : ℝ) := by
  obtain ⟨r, hr, h⟩ := exists_norm_lt_depth hρ hF hι hy
  have h0 : f.carry ι (Circle.exp (0 : ℝ)) (ι y) = y := by
    rw [Circle.exp_zero]
    exact carry_one hρ.1.continuous hι hr h hFy
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (fun u : ℝ => f.carry ι (Circle.exp u) (ι y)) 0 :=
    (ContMDiffAt.comp (g := fun p : ℝ × M => f.carry ι (Circle.exp p.1) (ι p.2)) (0 : ℝ)
      (contMDiffAt_carry_exp hρ hF hι hFy hy)
      (contMDiff_id.prodMk contMDiff_const).contMDiffAt).mdifferentiableAt (by simp)
  have h2 := mfderiv_comp_apply (g := φ) (0 : ℝ) (by rwa [h0]) h1 (1 : ℝ)
  rw [h0] at h2
  exact h2.symm

/-- Near the angle zero the turned points lie on the turned orbit. -/
theorem eventually_exists_apply_eq_carry (hρ : IsSteinFillable.IsSteinDomain ρ c)
    (hF : IsLefschetzFunction ρ c F C) (hι : IsLevelMap ρ c ι) (hFy : F (ι y) ≠ 0) {r : ℝ}
    (hr : r ≤ 0) (h : ‖F (f r (ι y))‖ < f.depth) :
    ∀ᶠ u in 𝓝 (0 : ℝ), ∃ t, f t (f.turn (Circle.exp u) (f r (ι y))) =
      ι (f.carry ι (Circle.exp u) (ι y)) := by
  have hyc := (hι.apply_eq y).le
  have h1 := turn_one (f.isRadialFlow.apply_le hρ.1.continuous hyc hr) h
  obtain ⟨τ, -, -, hev⟩ := f.isRadialFlow.eventually_exists_apply_eq_level hρ.1
    hF.contMDiff.continuous hι (x := f r (ι y)) (t := -r) (y := y)
    (by rw [← f.isRadialFlow.map_add, neg_add_cancel, f.isRadialFlow.map_zero]) hFy
  have hc : ContinuousAt (fun u : ℝ => f.turn (Circle.exp u) (f r (ι y))) 0 := by
    refine (f.tube.contMDiff_toFun.continuous.comp ?_).continuousAt
    fun_prop
  filter_upwards [hc.eventually (by simpa only [Circle.exp_zero, Circle.coe_one, h1] using hev)]
    with u hu
  obtain ⟨y', hy', hFy'⟩ := hu
  exact ⟨_, by rw [carry_eq hρ.1.continuous hι hyc hr h (Circle.norm_coe _).le hy' hFy', hy']⟩

/-- **The angle of the pages grows at unit speed** along the turning field. -/
theorem mfderiv_angle_turnField (hρ : IsSteinFillable.IsSteinDomain ρ c)
    (hF : IsLefschetzFunction ρ c F C) (hι : IsLevelMap ρ c ι) {π : M → ℂ}
    (hπ : ∀ x, π x = F (ι x) / (‖F (ι x)‖ : ℂ)) (hFy : F (ι y) ≠ 0)
    (hy : y ∉ cuts fun p : C => f.cutTorus ι k p) :
    (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π y (f.turnField ι y)) = Complex.I * π y := by
  have hρc := hρ.1.continuous
  have hyc := (hι.apply_eq y).le
  obtain ⟨r, hr, h⟩ := exists_norm_lt_depth hρ hF hι hy
  have hFr := f.isRadialFlow.apply_le hρc hyc hr
  have hFι := hF.contMDiff.comp hι.contMDiff
  have hπd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) π y := by
    have h0 : DifferentiableAt ℝ (fun z : ℂ => (‖z‖ : ℂ)) (F (ι y)) :=
      Complex.ofRealCLM.differentiableAt.comp _
        ((contDiffAt_norm (n := 1) ℝ hFy).differentiableAt one_ne_zero)
    have h1 : DifferentiableAt ℝ (fun z : ℂ => z / (‖z‖ : ℂ)) (F (ι y)) :=
      differentiableAt_fun_id.fun_mul
        (h0.fun_inv (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hFy)))
    rw [funext hπ]
    exact h1.mdifferentiableAt.comp y (hFι.mdifferentiableAt (by simp))
  rw [mfderiv_apply_turnField hρ hF hι hFy hy hπd]
  have h1 : (fun u : ℝ => π (f.carry ι (Circle.exp u) (ι y))) =ᶠ[𝓝 0]
      fun u => (Circle.exp u : ℂ) * π y := by
    filter_upwards [eventually_exists_apply_eq_carry hρ hF hι hFy hr h] with u hu
    obtain ⟨t, ht⟩ := hu
    have hl := (Circle.norm_coe (Circle.exp u)).le
    rw [hπ, hπ, ← ht, apply_div_norm hρc (level_turn hFr h hl) (by rw [ht, hι.apply_eq]),
      apply_turn hFr h hl, norm_mul, Circle.norm_coe, one_mul, mul_div_assoc,
      apply_div_norm hρc hyc hFr]
  rw [h1.mfderiv_eq, mfderiv_eq_fderiv]
  have h2 : HasDerivAt (fun u : ℝ => (Circle.exp u : ℂ) * π y) (Complex.I * π y) 0 := by
    simpa [Circle.coe_exp] using
      ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I).cexp.mul_const (π y)
  exact h2.deriv

/-- **The points of the page of angle `π` are constant** along the turning field. -/
theorem mfderiv_page_turnField (hρ : IsSteinFillable.IsSteinDomain ρ c)
    (hF : IsLefschetzFunction ρ c F C) (hι : IsLevelMap ρ c ι) (hFy : F (ι y) ≠ 0)
    (hy : y ∉ cuts fun p : C => f.cutTorus ι k p) :
    mfderiv (𝓡 3) (𝓡 3) (fun y => f.page ι (ι y)) y (f.turnField ι y) = 0 := by
  have hρc := hρ.1.continuous
  have hyc := (hι.apply_eq y).le
  obtain ⟨r, hr, h⟩ := exists_norm_lt_depth hρ hF hι hy
  have hFr := f.isRadialFlow.apply_le hρc hyc hr
  refine (mfderiv_apply_turnField hρ hF hι hFy hy
    ((contMDiffAt_page_comp hρ hF hι hFy hy).mdifferentiableAt (by simp))).trans ?_
  have h1 : (fun u : ℝ => f.page ι (ι (f.carry ι (Circle.exp u) (ι y)))) =ᶠ[𝓝 0]
      fun _ => f.page ι (ι y) := by
    filter_upwards [eventually_exists_apply_eq_carry hρ hF hι hFy hr h] with u hu
    obtain ⟨t, ht⟩ := hu
    have hl := Circle.norm_coe (Circle.exp u)
    have hq := norm_turn_lt hFr h hl.le
    have hFq : F (f.turn (Circle.exp u) (f r (ι y))) ≠ 0 := by
      rw [apply_turn hFr h hl.le]
      refine mul_ne_zero (Circle.coe_ne_zero _) fun h0 => hFy ?_
      obtain ⟨a, -, ha, -⟩ := f.isRadialFlow.exists_mul hρc hyc hr
      rw [ha, h0, mul_zero]
    rw [← ht, page_apply hρ hF hι (level_turn hFr h hl.le) hFq (s := 0) le_rfl
      (by rwa [f.isRadialFlow.map_zero]) (by rw [ht, hι.apply_eq])]
    exact page_eq_of_turn hρ hF hι hyc (level_turn hFr h hl.le) hFy hr le_rfl h hl
      (f.isRadialFlow.map_zero _)
  rw [h1.mfderiv_eq, mfderiv_const]
  rfl

end Smooth

end FurtherProofs.ContactClass.LefschetzFlow
