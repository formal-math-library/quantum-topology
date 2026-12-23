import Canon.Knot.Tube
import Canon.Lemmas.Knot.SeifertLinkComplement
import Canon.Lemmas.Knot.SphereTubeMap

/-!
# The exterior of the Seifert link as the exterior of a tube

The proof that the complement of the link `S(p, q | ∅)` is a Seifert manifold removes from the
3-sphere the open tubes over the discs of an annulus with holes,
`Knot.SeifertComplement.Data.exterior`.  These tubes are smooth: the set is the official exterior
`Knot.Tube.exterior` of a tube of the link.
-/

noncomputable section

open Set Metric Manifold3 Manifold3.AnnulusOuterFilling Knot.OpenBook
open scoped Manifold ContDiff

namespace Published3.Links.SeifertLinkTube

/-! ### The discs -/

/-- A chart of the disc of radius `5/4 r` about `c` that carries the unit disc onto the disc of
radius `r`. -/
def disc (c : ℂ) (r : ℝ) (w : ℂ) : ℂ :=
  c + (5 * r / √(9 + 16 * ‖w‖ ^ 2)) • w

/-- The inverse of the chart of the disc. -/
def undisc (c : ℂ) (r : ℝ) (z : ℂ) : ℂ :=
  (3 / √(25 * r ^ 2 - 16 * ‖z - c‖ ^ 2)) • (z - c)

variable {c : ℂ} {r : ℝ}

theorem norm_disc_sub_sq (w : ℂ) :
    ‖disc c r w - c‖ ^ 2 = 25 * r ^ 2 * ‖w‖ ^ 2 / (9 + 16 * ‖w‖ ^ 2) := by
  have h : (0 : ℝ) ≤ 9 + 16 * ‖w‖ ^ 2 := by positivity
  rw [disc, add_sub_cancel_left, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow,
    Real.sq_sqrt h]
  ring

theorem norm_disc_sub_lt (hr : 0 < r) (w : ℂ) : ‖disc c r w - c‖ < 5 / 4 * r := by
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
  rw [norm_disc_sub_sq, div_lt_iff₀ (by positivity)]
  nlinarith [sq_nonneg ‖w‖, mul_pos hr hr]

theorem norm_disc_sub_lt_iff (hr : 0 < r) (w : ℂ) : ‖disc c r w - c‖ < r ↔ ‖w‖ < 1 := by
  rw [← pow_lt_pow_iff_left₀ (norm_nonneg _) hr.le two_ne_zero, norm_disc_sub_sq,
    div_lt_iff₀ (by positivity), ← pow_lt_pow_iff_left₀ (norm_nonneg w) zero_le_one two_ne_zero]
  constructor <;> intro h <;> nlinarith [mul_pos hr hr]

theorem undisc_disc (hr : 0 < r) (w : ℂ) : undisc c r (disc c r w) = w := by
  have h : (0 : ℝ) < 9 + 16 * ‖w‖ ^ 2 := by positivity
  have h1 : 25 * r ^ 2 - 16 * ‖disc c r w - c‖ ^ 2 = (15 * r / √(9 + 16 * ‖w‖ ^ 2)) ^ 2 := by
    rw [norm_disc_sub_sq, div_pow, Real.sq_sqrt h.le]
    field_simp
    ring
  have h2 : 0 < √(9 + 16 * ‖w‖ ^ 2) := Real.sqrt_pos.2 h
  rw [undisc, h1, Real.sqrt_sq (by positivity), disc, add_sub_cancel_left, smul_smul]
  convert one_smul ℝ w using 2
  field_simp
  norm_num

/-- A point of the disc of radius `r` is in the image of the unit disc. -/
theorem exists_disc_eq {z : ℂ} (hr : 0 < r) (hz : ‖z - c‖ < r) : ∃ w, disc c r w = z := by
  have hs : 0 < 25 * r ^ 2 - 16 * ‖z - c‖ ^ 2 := by nlinarith [norm_nonneg (z - c)]
  refine ⟨undisc c r z, ?_⟩
  have h1 : 9 + 16 * ‖undisc c r z‖ ^ 2 = (15 * r / √(25 * r ^ 2 - 16 * ‖z - c‖ ^ 2)) ^ 2 := by
    rw [undisc, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow, div_pow, Real.sq_sqrt hs.le]
    field_simp
    ring
  have h2 : 0 < √(25 * r ^ 2 - 16 * ‖z - c‖ ^ 2) := Real.sqrt_pos.2 hs
  rw [disc, h1, Real.sqrt_sq (by positivity), undisc, smul_smul]
  convert add_sub_cancel c z using 2
  convert one_smul ℝ (z - c) using 2
  generalize √(25 * r ^ 2 - 16 * ‖z - c‖ ^ 2) = s at h2 ⊢
  field_simp
  norm_num

theorem contDiff_disc : ContDiff ℝ ∞ (disc c r) := by
  have h : ContDiff ℝ ∞ fun w : ℂ => √(9 + 16 * ‖w‖ ^ 2) :=
    (contDiff_const.add (contDiff_const.mul (contDiff_norm_sq ℝ))).sqrt fun w => by positivity
  exact contDiff_const.add ((contDiff_const.div h fun w => by positivity).smul contDiff_id)

theorem differentiableAt_undisc {z : ℂ} (hz : ‖z - c‖ < 5 / 4 * r) :
    DifferentiableAt ℝ (undisc c r) z := by
  have hs : 0 < 25 * r ^ 2 - 16 * ‖z - c‖ ^ 2 := by nlinarith [norm_nonneg (z - c)]
  have h1 : DifferentiableAt ℝ (fun z : ℂ => z - c) z := differentiableAt_id.sub_const c
  have h : DifferentiableAt ℝ (fun z : ℂ => √(25 * r ^ 2 - 16 * ‖z - c‖ ^ 2)) z :=
    (((h1.norm_sq ℝ).const_mul 16).const_sub _).sqrt hs.ne'
  have h0 : √(25 * r ^ 2 - 16 * ‖z - c‖ ^ 2) ≠ 0 := (Real.sqrt_pos.2 hs).ne'
  unfold undisc
  fun_prop (disch := assumption)

/-! ### The tubes -/

open Knot (conjPow)
open Knot.SeifertComplement

/-- The powers with conjugates are smooth. -/
theorem contDiff_conjPow (n : ℤ) : ContDiff ℝ ∞ fun z => conjPow z n := by
  unfold conjPow
  split_ifs
  · exact contDiff_id.pow _
  · exact Complex.conjCLE.contDiff.pow _

/-- A point of `ℝ⁴` depends smoothly on its two complex coordinates. -/
theorem contDiff_pt : ContDiff ℝ ∞ fun p : ℂ × ℂ => pt p.1 p.2 := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp [pt]
  · exact Complex.reCLM.contDiff.comp contDiff_fst
  · exact Complex.imCLM.contDiff.comp contDiff_fst
  · exact Complex.reCLM.contDiff.comp contDiff_snd
  · exact Complex.imCLM.contDiff.comp contDiff_snd

/-- The complex coordinates of a point of `ℝ⁴` are smooth. -/
theorem contDiff_z₁_z₂ : ContDiff ℝ ∞ z₁ ∧ ContDiff ℝ ∞ z₂ := by
  have h := fun i => Complex.ofRealCLM.contDiff.comp (contDiff_euclidean.1
    (contDiff_id (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 4)) (n := ∞)) i)
  exact ⟨(h 0).add ((h 1).mul contDiff_const), (h 2).add ((h 3).mul contDiff_const)⟩

variable (d : Data) (j : Fin d.g)

/-- The plane coordinate on the tube about the component over the centre with index `j`. -/
def plane (w : ℂ) : ℂ := disc (holeCentre d.g j) (HoledAnnulus.radius d.g) w

theorem plane_bounds (w : ℂ) : 1 / 4 < ‖plane d j w‖ ∧ ‖plane d j w‖ < 2 :=
  HoledAnnulus.norm_bounds_of_near (norm_disc_sub_lt (HoledAnnulus.radius_pos j) w).le

/-- The coordinates of the tube in the annulus times the circle. -/
def coords (p : ℝ × ℂ) : Ann × Circle :=
  (⟨plane d j p.2, Data.mem_ann (plane_bounds d j p.2).1.le (plane_bounds d j p.2).2.le⟩,
    Circle.exp p.1)

/-- The tube about the component over the centre with index `j`. -/
def tubeFun (p : ℝ × ℂ) : EuclideanSpace ℝ (Fin 4) := (d.shell (coords d j p)).1

theorem plane_ne_zero (w : ℂ) : plane d j w ≠ 0 :=
  norm_pos_iff.1 (by linarith [(plane_bounds d j w).1])

theorem tubeFun_eq (p : ℝ × ℂ) : tubeFun d j p =
    pt ((d.height ‖plane d j p.2‖ : ℂ) * (conjPow (plane d j p.2 / ‖plane d j p.2‖) d.m *
        conjPow (Complex.exp (p.1 * Complex.I)) (-d.q)))
      ((√(1 - d.height ‖plane d j p.2‖ ^ 2) : ℂ) *
        (conjPow (plane d j p.2 / ‖plane d j p.2‖) d.l *
        conjPow (Complex.exp (p.1 * Complex.I)) (-d.p))) := by
  have h1 := d.z₁_shell (coords d j p)
  have h2 := d.z₂_shell (coords d j p)
  rw [← coe_dir (plane_ne_zero d j p.2), ← Circle.coe_exp, conjPow_coe, conjPow_coe, conjPow_coe,
    conjPow_coe, ← Circle.coe_mul, ← Circle.coe_mul, tubeFun, ← pt_z₁_z₂ (d.shell _).1, h1, h2]
  rfl

theorem contDiff_tubeFun : ContDiff ℝ ∞ (tubeFun d j) := by
  have h0 : ContDiff ℝ ∞ fun p : ℝ × ℂ => plane d j p.2 := contDiff_disc.comp contDiff_snd
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℂ => ‖plane d j p.2‖ :=
    h0.norm ℝ fun p => plane_ne_zero d j p.2
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℂ => d.height ‖plane d j p.2‖ :=
    contDiff_const.add (contDiff_const.mul (h1.sub contDiff_const))
  have h3 : ContDiff ℝ ∞ fun p : ℝ × ℂ => √(1 - d.height ‖plane d j p.2‖ ^ 2) :=
    (contDiff_const.sub (h2.pow 2)).sqrt fun p => by
      have h := d.height_mem (norm_nonneg (plane d j p.2)) (plane_bounds d j p.2).2.le
      nlinarith
  have h4 : ContDiff ℝ ∞ fun p : ℝ × ℂ => plane d j p.2 / (‖plane d j p.2‖ : ℂ) := by
    simp only [div_eq_mul_inv]
    exact h0.mul (ContDiff.inv (Complex.ofRealCLM.contDiff.comp h1) fun p =>
      Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (plane_ne_zero d j p.2)))
  have h5 : ContDiff ℝ ∞ fun p : ℝ × ℂ => Complex.exp (p.1 * Complex.I) :=
    Knot.Tube.contDiff_cexp_mul_I.comp contDiff_fst
  have h6 : ∀ m q : ℤ, ContDiff ℝ ∞ fun p : ℝ × ℂ =>
      conjPow (plane d j p.2 / ‖plane d j p.2‖) m * conjPow (Complex.exp (p.1 * Complex.I)) q :=
    fun m q => ((contDiff_conjPow m).comp h4).mul ((contDiff_conjPow q).comp h5)
  have h7 := (Complex.ofRealCLM.contDiff.comp h2).mul (h6 d.m (-d.q))
  have h8 := (Complex.ofRealCLM.contDiff.comp h3).mul (h6 d.l (-d.p))
  rw [funext (tubeFun_eq d j)]
  exact contDiff_pt.comp (h7.prodMk h8)

/-- The coordinates of the tube, read off a point of `ℝ⁴`. -/
def untube (x : EuclideanSpace ℝ (Fin 4)) : ℂ × ℂ :=
  (undisc (holeCentre d.g j) (HoledAnnulus.radius d.g) ((d.radiusAt ‖z₁ x‖ : ℂ) *
      (conjPow (z₁ x / ‖z₁ x‖) d.p * conjPow (z₂ x / ‖z₂ x‖) (-d.q))),
    conjPow (z₁ x / ‖z₁ x‖) d.l * conjPow (z₂ x / ‖z₂ x‖) (-d.m))

/-- The complex coordinates do not vanish on the shell. -/
theorem z_shell_ne_zero (y : Ann × Circle) : z₁ (d.shell y).1 ≠ 0 ∧ z₂ (d.shell y).1 ≠ 0 := by
  have h := d.height_mem (norm_nonneg (y.1 : ℂ)) (norm_le y.1)
  have h1 := d.norm_z₁_shell y
  refine ⟨norm_pos_iff.1 (h1 ▸ h.1), fun h2 => ?_⟩
  have h3 := sq_add_sq_of_mem_sphere (d.shell y)
  rw [h1, h2, norm_zero] at h3
  nlinarith

theorem plane_eq (p : ℝ × ℂ) : (d.radiusAt ‖z₁ (tubeFun d j p)‖ : ℂ) *
    (conjPow (z₁ (tubeFun d j p) / ‖z₁ (tubeFun d j p)‖) d.p *
      conjPow (z₂ (tubeFun d j p) / ‖z₂ (tubeFun d j p)‖) (-d.q)) = plane d j p.2 ∧
    conjPow (z₁ (tubeFun d j p) / ‖z₁ (tubeFun d j p)‖) d.l *
      conjPow (z₂ (tubeFun d j p) / ‖z₂ (tubeFun d j p)‖) (-d.m) =
        Complex.exp (p.1 * Complex.I) := by
  obtain ⟨h1, h2⟩ := z_shell_ne_zero d (coords d j p)
  have h := d.coord_shell (coords d j p)
  rw [tubeFun, ← coe_dir h1, ← coe_dir h2, conjPow_coe, conjPow_coe, conjPow_coe, conjPow_coe,
    ← Circle.coe_mul, ← Circle.coe_mul, ← Circle.coe_exp]
  exact ⟨congrArg Subtype.val (congrArg Prod.fst h), congrArg Subtype.val (congrArg Prod.snd h)⟩

theorem untube_tubeFun (p : ℝ × ℂ) :
    untube d j (tubeFun d j p) = (p.2, Complex.exp (p.1 * Complex.I)) := by
  rw [untube, (plane_eq d j p).1, (plane_eq d j p).2, plane,
    undisc_disc (HoledAnnulus.radius_pos j)]

theorem differentiableAt_untube (p : ℝ × ℂ) :
    DifferentiableAt ℝ (untube d j) (tubeFun d j p) := by
  obtain ⟨hz1, hz2⟩ := z_shell_ne_zero d (coords d j p)
  have h1 : DifferentiableAt ℝ z₁ (tubeFun d j p) :=
    contDiff_z₁_z₂.1.differentiable (by simp) _
  have h2 : DifferentiableAt ℝ z₂ (tubeFun d j p) :=
    contDiff_z₁_z₂.2.differentiable (by simp) _
  have h3 : ∀ {f : EuclideanSpace ℝ (Fin 4) → ℂ}, DifferentiableAt ℝ f (tubeFun d j p) →
      f (tubeFun d j p) ≠ 0 → ∀ n : ℤ,
        DifferentiableAt ℝ (fun x => conjPow (f x / ‖f x‖) n) (tubeFun d j p) := by
    intro f hf h0 n
    have h4 : DifferentiableAt ℝ (fun x => (‖f x‖ : ℂ)) (tubeFun d j p) :=
      Complex.ofRealCLM.differentiableAt.comp _ (hf.norm ℝ h0)
    have h5 : DifferentiableAt ℝ (fun x => f x / (‖f x‖ : ℂ)) (tubeFun d j p) := by
      simp only [div_eq_mul_inv]
      exact hf.fun_mul (h4.fun_inv (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h0)))
    exact ((contDiff_conjPow n).differentiable (by simp) _).comp _ h5
  have h4 : DifferentiableAt ℝ (fun x => (d.radiusAt ‖z₁ x‖ : ℂ)) (tubeFun d j p) := by
    refine Complex.ofRealCLM.differentiableAt.comp (tubeFun d j p)
      (f := fun x => d.radiusAt ‖z₁ x‖) ?_
    have h5 := h1.norm ℝ hz1
    unfold Data.radiusAt
    fun_prop
  refine DifferentiableAt.prodMk ?_ ((h3 h1 hz1 _).fun_mul (h3 h2 hz2 _))
  refine DifferentiableAt.comp (tubeFun d j p)
    (g := undisc (holeCentre d.g j) (HoledAnnulus.radius d.g)) ?_
    (h4.fun_mul ((h3 h1 hz1 _).fun_mul (h3 h2 hz2 _)))
  rw [(plane_eq d j p).1]
  exact differentiableAt_undisc (norm_disc_sub_lt (HoledAnnulus.radius_pos j) _)

theorem fderiv_tubeFun_injective (p : ℝ × ℂ) : Function.Injective (fderiv ℝ (tubeFun d j) p) := by
  have hF : DifferentiableAt ℝ (tubeFun d j) p :=
    (contDiff_tubeFun d j).differentiable (by simp) p
  have h1 : HasFDerivAt (untube d j ∘ tubeFun d j) _ p :=
    (differentiableAt_untube d j p).hasFDerivAt.comp p hF.hasFDerivAt
  have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (p := p)).prodMk
    ((Knot.Tube.hasDerivAt_cexp_mul_I p.1).hasFDerivAt.comp p hasFDerivAt_fst)
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have h3 := congrArg (· v) ((h1.congr_of_eventuallyEq
    (.of_forall fun p => (untube_tubeFun d j p).symm)).unique h2)
  simp only [ContinuousLinearMap.comp_apply, hv, map_zero, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.toSpanSingleton_apply] at h3
  obtain ⟨h4, h5⟩ := Prod.ext_iff.1 h3
  exact Prod.ext ((smul_eq_zero.1 h5.symm).resolve_right
    (mul_ne_zero (Complex.exp_ne_zero _) Complex.I_ne_zero)) h4.symm

/-- The tube about the component over the centre with index `j`, in the 3-sphere. -/
def tubeMap (p : ℝ × ℂ) : S3 := d.shell (coords d j p)

theorem contMDiff_tubeMap : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (tubeMap d j) :=
  Knot.SphereTube.contMDiff_codRestrict (contDiff_tubeFun d j) fun p => (d.shell (coords d j p)).2

theorem mfderiv_tubeMap_injective (p : ℝ × ℂ) :
    Function.Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (tubeMap d j) p) :=
  Knot.SphereTube.mfderiv_codRestrict_injective (contDiff_tubeFun d j)
    (fun p => (d.shell (coords d j p)).2) p (fderiv_tubeFun_injective d j p)

theorem tubeMap_add_two_pi (t : ℝ) (w : ℂ) :
    tubeMap d j (t + 2 * Real.pi, w) = tubeMap d j (t, w) :=
  congrArg d.shell (Prod.ext rfl (Circle.periodic_exp t))

variable {d j} in
/-- Points of the tubes with the same image. -/
theorem tubeMap_injective {i : Fin d.g} {s t : ℝ} {w w' : ℂ}
    (h : tubeMap d i (s, w) = tubeMap d j (t, w')) :
    i = j ∧ w = w' ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have h1 := d.shell_injective h
  have h2 : plane d i w = plane d j w' := congrArg Subtype.val (congrArg Prod.fst h1)
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (congrArg Prod.snd h1)
  have hr := HoledAnnulus.radius_pos j
  obtain rfl : i = j := by
    by_contra hij
    have h3 := HoledAnnulus.five_halves_radius_lt hij
    have h4 : ‖plane d i w - holeCentre d.g i‖ < _ := norm_disc_sub_lt hr w
    have h5 : ‖plane d j w' - holeCentre d.g j‖ < _ := norm_disc_sub_lt hr w'
    rw [h2] at h4
    have h6 := norm_sub_le (plane d j w' - holeCentre d.g j) (plane d j w' - holeCentre d.g i)
    rw [sub_sub_sub_cancel_left] at h6
    linarith
  refine ⟨rfl, ?_, k, by linarith⟩
  rw [← undisc_disc (c := holeCentre d.g i) hr w, ← undisc_disc (c := holeCentre d.g i) hr w']
  exact congrArg _ h2

/-- The components over the centres of the holes form an official link. -/
def link : Knot.Link (𝓡 3) S3 d.g where
  toFun j t := tubeMap d j (t, 0)
  contMDiff' j := Knot.Tube.contMDiff_comp_curve (contMDiff_tubeMap d j) contDiff_id contDiff_const
  periodic' j t := tubeMap_add_two_pi d j t 0
  mfderiv_ne_zero' j t := Knot.Tube.mfderiv_comp_ne_zero (contMDiff_tubeMap d j) (hasDerivAt_id t)
    (hasDerivAt_const t (0 : ℂ)) (Or.inl one_ne_zero) (mfderiv_tubeMap_injective d j _)
  injective' _ _ _ _ h := ⟨(tubeMap_injective h).1, (tubeMap_injective h).2.2⟩

/-- The official tube of the link over the discs of the annulus with holes. -/
def tube : Knot.Tube (link d) where
  toFun := tubeMap d
  contMDiff' := contMDiff_tubeMap d
  periodic' := tubeMap_add_two_pi d
  mfderiv_injective' := mfderiv_tubeMap_injective d
  injective' _ _ _ _ _ _ := tubeMap_injective
  core' _ _ := rfl

/-- The link is `S(g p, g q | ∅)`. -/
theorem carrier_link : (link d).carrier = d.link := by
  have h0 : ∀ j, plane d j 0 = holeCentre d.g j := fun j => by simp [plane, disc]
  refine Subset.antisymm (iUnion_subset fun j => ?_) fun x hx => ?_
  · rintro _ ⟨t, rfl⟩
    exact (d.shell_mem_link_iff _).2 ⟨j, h0 j⟩
  · obtain ⟨y, rfl⟩ := d.exists_shell_eq (d.mem_shellSet_of_mem_link hx)
    obtain ⟨j, hj⟩ := (d.shell_mem_link_iff y).1 hx
    obtain ⟨t, ht⟩ := Circle.exp_surjective y.2
    exact mem_iUnion.2 ⟨j, t, congrArg d.shell (Prod.ext (Subtype.ext ((h0 j).trans hj.symm)) ht)⟩

/-- The exterior of the tube is the set over the annulus with holes. -/
theorem exterior_tube : (tube d).exterior = d.exterior := by
  refine compl_eq_comm.1 (Subset.antisymm (fun x hx => ?_) (iUnion_subset fun j => ?_))
  · have hx' : ¬ (x ∈ d.shellSet → d.planeCoord x ∈ holedAnnulus d.g) := hx
    obtain ⟨hM, hP⟩ := Classical.not_imp.1 hx'
    obtain ⟨y, rfl⟩ := d.exists_shell_eq hM
    rw [d.planeCoord_shell, HoledAnnulus.mem_iff] at hP
    obtain ⟨j, hj⟩ := not_forall.1 fun h => hP ⟨⟨le_norm y.1, norm_le y.1⟩, h⟩
    have hr := HoledAnnulus.radius_pos j
    obtain ⟨w, hw⟩ := exists_disc_eq hr (not_le.1 hj)
    obtain ⟨t, ht⟩ := Circle.exp_surjective y.2
    refine mem_iUnion.2 ⟨j, (t, w), ⟨mem_univ _, mem_ball_zero_iff.2 ?_⟩,
      congrArg d.shell (Prod.ext (Subtype.ext hw) ht)⟩
    rw [← norm_disc_sub_lt_iff (c := holeCentre d.g j) hr, hw]
    exact not_le.1 hj
  · rintro _ ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩ h
    have h1 : d.planeCoord (d.shell (coords d j (t, w))) ∈ holedAnnulus d.g := h (d.shell_mem _)
    rw [d.planeCoord_shell, HoledAnnulus.mem_iff] at h1
    exact (h1.2 j).not_gt ((norm_disc_sub_lt_iff (HoledAnnulus.radius_pos j) w).2
      (mem_ball_zero_iff.1 hw))

/-- **The exterior of the Seifert link.**  The set that the proof removes open tubes from is the
official exterior of a tube of a link, and the link is `S(g p, g q | ∅)`. -/
theorem exists_tube_exterior_eq : ∃ (L : Knot.Link (𝓡 3) S3 d.g) (T : Knot.Tube L),
    L.carrier = Knot.seifertLink (d.g * d.p) (d.g * d.q) ∅ ∧ T.exterior = d.exterior :=
  ⟨link d, tube d, carrier_link d, exterior_tube d⟩

end Published3.Links.SeifertLinkTube
