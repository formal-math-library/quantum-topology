/-
Disks in the Riemann sphere between a great circle and the unit circle: the Maslov index and the
multiplicities as turns of homogeneous coordinates along the boundary.
-/
import Canon.Lemmas.HeegaardFloer.FirstPower
import Canon.Lemmas.HeegaardFloer.MaslovUnique
import Canon.Lemmas.HeegaardFloer.MultiplicityUnique
import Canon.Lemmas.HeegaardFloer.SphereLift
import Canon.Lemmas.RiemannSurface.SphereCharts

/-!
# The Maslov index on the Riemann sphere

On the Riemann sphere the real line with `∞` and the unit circle cross at `1` and `-1` and cut
the sphere into four bigons, with the points `±i/2` and `±2i` in them.  The sphere is its own
first symmetric product.  A disk in it has homogeneous coordinates `L z`, and for a point `p` of
the plane off the two circles the turns of `v ↦ v.1 - p v.2` along the boundary of the disk
depend on the class of the disk only.  The tangent bundle of the sphere is trivialised along
the disk by the square of the homogeneous coordinates; in this trivialisation the boundary
angles turn as the product of the four functions of the points `±i/2`, `±2i` does.  So the
Maslov index of a disk is the sum of these four turns, and the multiplicity at a point is the
turn of its function.

## Main results

* `HeegaardFloer.SphereMaslov.Turns`: the turns of the function of a point along a disk.
* `HeegaardFloer.SphereMaslov.turns_of_homotopicWith`: they do not change along homotopies of
  Whitney disks.
* `HeegaardFloer.SphereMaslov.turns_of_hasMultiplicity`: the multiplicity is the turn.
* `HeegaardFloer.SphereMaslov.hasMaslovIndex_iff`: the Maslov index is the sum of the turns at
  the four points.
-/

open Set Metric Complex OnePoint
open Canon.Models.RiemannSphereOnePoint

open Filter (mem_of_superset)
open scoped Manifold ContDiff Topology Real ComplexConjugate

noncomputable section

namespace HeegaardFloer

namespace SphereMaslov

open ModelDisk PlaneModel SphereLift

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- The first power of the Riemann sphere as a manifold modelled on `ℂ^1`. -/
@[reducible] def powerCharted : ChartedSpace (Fin 1 → ℂ) (Fin 1 → OnePoint ℂ) :=
  FirstPower.chartedSpace (OnePoint ℂ)

attribute [local instance] powerCharted

/-- The first power of the Riemann sphere is a complex manifold. -/
theorem power_isManifold : IsManifold 𝓘(ℂ, Fin 1 → ℂ) ω (Fin 1 → OnePoint ℂ) :=
  FirstPower.isManifold

attribute [local instance] power_isManifold

/-- The identity of the first power, the quotient map of the model. -/
abbrev qS : (Fin 1 → OnePoint ℂ) → (Fin 1 → OnePoint ℂ) := fun p => p

/-! ### The two circles -/

/-- The real line with the point at infinity, as a family of one curve of the sphere. -/
def realCircle : Fin 1 → Set (OnePoint ℂ) := fun _ => {x | ∀ v : ℂ, x = v → v.im = 0}

/-- The unit circle, as a family of one curve of the sphere. -/
def unitCircle : Fin 1 → Set (OnePoint ℂ) := fun _ => (fun v : ℂ => (v : OnePoint ℂ)) '' sphere 0 1

/-- A point of the plane lies on the real circle exactly when it is real. -/
theorem coe_mem_realCircle {v : ℂ} {k : Fin 1} :
    (v : OnePoint ℂ) ∈ realCircle k ↔ v.im = 0 :=
  ⟨fun h => h v rfl, fun h w hw => by rwa [← OnePoint.coe_eq_coe.1 hw]⟩

/-- The point at infinity lies on the real circle. -/
theorem infty_mem_realCircle {k : Fin 1} : (∞ : OnePoint ℂ) ∈ realCircle k :=
  fun _ h => absurd h (OnePoint.infty_ne_coe _)

/-- A point of the plane lies on the unit circle exactly when it has modulus one. -/
theorem coe_mem_unitCircle {v : ℂ} {k : Fin 1} :
    (v : OnePoint ℂ) ∈ unitCircle k ↔ ‖v‖ = 1 := by
  constructor
  · rintro ⟨w, hw, h⟩
    rw [← OnePoint.coe_eq_coe.1 h]
    exact mem_sphere_zero_iff_norm.1 hw
  · exact fun h => ⟨v, mem_sphere_zero_iff_norm.2 h, rfl⟩

/-- The point at infinity is off the unit circle. -/
theorem infty_notMem_unitCircle {k : Fin 1} : (∞ : OnePoint ℂ) ∉ unitCircle k := by
  rintro ⟨w, -, h⟩
  exact OnePoint.coe_ne_infty w h

/-- The inversion preserves the real circle. -/
theorem sphereInv_mem_realCircle {x : OnePoint ℂ} {k : Fin 1} (h : x ∈ realCircle k) :
    sphereInv x ∈ realCircle k := by
  induction x using OnePoint.rec with
  | infty => simp [coe_mem_realCircle]
  | coe z =>
    rcases eq_or_ne z 0 with rfl | hz
    · simp [infty_mem_realCircle]
    · rw [sphereInv_coe_of_ne hz, coe_mem_realCircle, Complex.inv_im, coe_mem_realCircle.1 h]
      simp

/-- The chart at a point of the plane is the coordinate `z`. -/
theorem chartAt_coe (z : ℂ) : chartAt ℂ (z : OnePoint ℂ) = chartZero := rfl

/-- The chart at infinity is the coordinate `1 / z`. -/
theorem chartAt_infty : chartAt ℂ (∞ : OnePoint ℂ) = chartInfty := rfl

/-- The union of the family of the unit circle is the circle. -/
theorem iUnion_unitCircle : (⋃ j, unitCircle j) = unitCircle 0 :=
  (iSup_unique (f := unitCircle)).trans rfl

/-- The two circles cross at `1` and `-1` only. -/
theorem mem_both_iff {x : OnePoint ℂ} :
    x ∈ realCircle 0 ∧ x ∈ unitCircle 0 ↔
      x = ((1 : ℂ) : OnePoint ℂ) ∨ x = ((-1 : ℂ) : OnePoint ℂ) := by
  constructor
  · rintro ⟨hr, w, hw, rfl⟩
    have him : w.im = 0 := coe_mem_realCircle.1 hr
    have hn : ‖w‖ = 1 := mem_sphere_zero_iff_norm.1 hw
    have h1 : |w.re| = 1 := by rwa [Complex.norm_def, Complex.normSq_apply, him, mul_zero,
      add_zero, Real.sqrt_mul_self_eq_abs] at hn
    rcases abs_eq zero_le_one |>.1 h1 with h | h
    · exact Or.inl (congrArg OnePoint.some (Complex.ext h him))
    · exact Or.inr (congrArg OnePoint.some (Complex.ext h (by simpa using him)))
  · rintro (rfl | rfl) <;> simp [coe_mem_realCircle, coe_mem_unitCircle]

/-! ### Tangent lines -/

/-- A coordinate of a point of the real circle is real. -/
theorem im_chartAt_eq_zero {p x : OnePoint ℂ} (hx : x ∈ realCircle 0)
    (hsrc : x ∈ (chartAt ℂ p).source) : (chartAt ℂ p x).im = 0 := by
  induction p using OnePoint.rec with
  | infty =>
    rw [chartAt_infty] at hsrc ⊢
    obtain ⟨v, hv⟩ := (chartInfty_source ▸ hsrc :)
    rw [chartInfty_apply, ← hv, chartZero_coe]
    exact (coe_mem_realCircle (k := (0 : Fin 1))).1 (hv ▸ sphereInv_mem_realCircle hx)
  | coe z =>
    rw [chartAt_coe] at hsrc ⊢
    obtain ⟨v, rfl⟩ := (chartZero_source ▸ hsrc :)
    rw [chartZero_coe]
    exact coe_mem_realCircle.1 hx

/-- A point with a real coordinate lies on the real circle. -/
theorem chartAt_symm_mem_realCircle (p : OnePoint ℂ) {e : ℂ} (he : e.im = 0) :
    (chartAt ℂ p).symm e ∈ realCircle 0 := by
  induction p using OnePoint.rec with
  | infty =>
    rw [chartAt_infty, chartInfty_symm_apply]
    exact sphereInv_mem_realCircle (coe_mem_realCircle.2 he)
  | coe z =>
    rw [chartAt_coe, chartZero_symm_apply]
    exact coe_mem_realCircle.2 he

/-- The coordinate of every chart takes every value. -/
theorem chartAt_target (p : OnePoint ℂ) : (chartAt ℂ p).target = univ := by
  induction p using OnePoint.rec with
  | infty => exact chartInfty_target
  | coe z => exact chartZero_target

/-- The tangent vectors of the real circle are the real numbers. -/
theorem isTangentVector_realCircle_iff {p : OnePoint ℂ} (hp : p ∈ realCircle 0) {τ : ℂ} :
    IsTangentVector (realCircle 0) p τ ↔ τ.im = 0 := by
  constructor
  · rintro ⟨γ, h0, hγ, hc, hd⟩
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ (chartAt ℂ p).source :=
      hc.eventually ((chartAt ℂ p).open_source.mem_nhds (h0.symm ▸ mem_chart_source ℂ p))
    have h1 : HasDerivAt (fun t => (chartAt ℂ p (γ t)).im) τ.im 0 := by
      exact imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd
    have h2 : HasDerivAt (fun t => (chartAt ℂ p (γ t)).im) 0 0 := by
      refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [hev] with t ht
      exact im_chartAt_eq_zero (hγ t) ht
    exact h1.unique h2
  · intro hτ
    set c := chartAt ℂ p p with hc
    have hcim : c.im = 0 := im_chartAt_eq_zero hp (mem_chart_source ℂ p)
    have hcont : Continuous fun t : ℝ => (chartAt ℂ p).symm (c + t * τ) :=
      ((chartAt ℂ p).continuousOn_symm.comp_continuous (by fun_prop)
        fun t => by rw [chartAt_target]; trivial)
    refine ⟨fun t => (chartAt ℂ p).symm (c + t * τ), ?_, fun t => ?_, hcont.continuousAt, ?_⟩
    · simp [hc, (chartAt ℂ p).left_inv (mem_chart_source ℂ p)]
    · exact chartAt_symm_mem_realCircle p (by simp [hcim, hτ])
    · have h : (fun t : ℝ => chartAt ℂ p ((chartAt ℂ p).symm (c + t * τ))) =
          fun t : ℝ => c + t * τ :=
        funext fun t => (chartAt ℂ p).right_inv (by rw [chartAt_target]; trivial)
      rw [h]
      simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const τ).const_add c

/-- The tangent vectors of the unit circle at a point `e` are the real multiples of `i e`. -/
theorem isTangentVector_unitCircle_iff {e : ℂ} (he : ‖e‖ = 1) {τ : ℂ} :
    IsTangentVector (unitCircle 0) (e : OnePoint ℂ) τ ↔ ∃ r : ℝ, τ = r * (I * e) := by
  rw [← isTangentVector_sphere_iff he, isTangentVector_plane_iff]
  constructor
  · rintro ⟨γ, h0, hγ, hc, hd⟩
    choose g hg hgγ using hγ
    have hg' : g = fun t => chartAt ℂ (e : OnePoint ℂ) (γ t) := by
      funext t
      rw [← hgγ t, chartAt_coe]
      exact (chartZero_coe _).symm
    refine ⟨g, ?_, hg, ?_, ?_⟩
    · exact OnePoint.coe_eq_coe.1 ((hgγ 0).trans h0)
    · rw [hg']
      exact hd.continuousAt
    · rwa [hg']
  · rintro ⟨g, h0, hg, hc, hd⟩
    refine ⟨fun t => (g t : OnePoint ℂ), congrArg OnePoint.some h0,
      fun t => ⟨g t, hg t, rfl⟩, OnePoint.continuous_coe.continuousAt.comp hc, ?_⟩
    simpa only [chartAt_coe, chartZero_coe] using hd

/-! ### Functions of homogeneous coordinates -/

/-- The function `v ↦ v.1 - p v.2` of homogeneous coordinates: it vanishes on the line of the
point `p`. -/
def pointValue (p : ℂ) (v : ℂ × ℂ) : ℂ := v.1 - p * v.2

/-- The function of a point is continuous. -/
theorem continuous_pointValue (p : ℂ) : Continuous (pointValue p) := by
  unfold pointValue
  fun_prop

/-- The function of `p` vanishes on a non-zero pair exactly when the pair gives `p`. -/
theorem pointValue_eq_zero_iff {p : ℂ} {v : ℂ × ℂ} (hv : v ≠ 0) :
    pointValue p v = 0 ↔ toSphere v = (p : OnePoint ℂ) := by
  rw [toSphere_eq_coe_iff hv, pointValue, sub_eq_zero]

/-- Multiplying a pair multiplies the value. -/
theorem pointValue_smul (p c : ℂ) (v : ℂ × ℂ) : pointValue p (c • v) = c * pointValue p v := by
  simp [pointValue]
  ring

/-- The four reference points, one in each bigon. -/
def regionPoint : Fin 4 → ℂ := ![I / 2, -(I / 2), 2 * I, -(2 * I)]

/-- The product of the functions of the four reference points. -/
def fourValue (v : ℂ × ℂ) : ℂ := ∏ i, pointValue (regionPoint i) v

/-- The product of the four functions is `v.1 ^ 4 + 17/4 v.1 ^ 2 v.2 ^ 2 + v.2 ^ 4`. -/
theorem fourValue_eq (v : ℂ × ℂ) :
    fourValue v = v.1 ^ 4 + 17 / 4 * v.1 ^ 2 * v.2 ^ 2 + v.2 ^ 4 := by
  simp only [fourValue, Fin.prod_univ_four, pointValue, regionPoint, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons,
    Matrix.head_cons]
  linear_combination (-(17 / 4) * v.1 ^ 2 * v.2 ^ 2 + (I ^ 2 - 1) * v.2 ^ 4) * Complex.I_sq

/-- A reference point is off the real circle. -/
theorem im_regionPoint_ne_zero (i : Fin 4) : (regionPoint i).im ≠ 0 := by
  fin_cases i <;> simp [regionPoint]

/-- A reference point is off the unit circle. -/
theorem norm_regionPoint_ne_one (i : Fin 4) : ‖regionPoint i‖ ≠ 1 := by
  fin_cases i <;> simp [regionPoint]

/-! ### Lifts and turns -/

/-- The function `L` gives homogeneous coordinates of the disk `u`. -/
def IsLift (u : C(closedBall (0 : ℂ) 1, Fin 1 → OnePoint ℂ)) (L : ℂ → ℂ × ℂ) : Prop :=
  ContinuousOn L (closedBall 0 1) ∧
    ∀ z ∈ closedBall (0 : ℂ) 1, L z ≠ 0 ∧ toSphere (L z) = diskExtension u z 0

/-- The function of the point `p` turns `n` times along the boundary of the disk `u`. -/
def Turns (p : ℂ) (u : C(closedBall (0 : ℂ) 1, Fin 1 → OnePoint ℂ)) (n : ℤ) : Prop :=
  ∃ L, IsLift u L ∧ HasWinding (fun z => pointValue p (L z)) n

/-- Every disk has homogeneous coordinates. -/
theorem exists_isLift (u : C(closedBall (0 : ℂ) 1, Fin 1 → OnePoint ℂ)) : ∃ L, IsLift u L := by
  obtain ⟨L, hLc, hL⟩ := exists_lift_of_homotopy
    ⟨fun q : unitInterval × closedBall (0 : ℂ) 1 => u q.2 0,
      (continuous_apply 0).comp (u.continuous.comp continuous_snd)⟩
  refine ⟨L 0, hLc.comp (f := fun z : ℂ => ((0 : ℝ), z)) (by fun_prop)
    fun z hz => ⟨left_mem_Icc.2 zero_le_one, hz⟩, fun z hz => ?_⟩
  obtain ⟨h1, h2⟩ := hL 0 ⟨z, hz⟩
  exact ⟨h1, h2.trans (by simp [diskExtension, hz])⟩

/-- Two systems of homogeneous coordinates of a disk differ by a continuous factor without
zeros. -/
theorem exists_factor {u : C(closedBall (0 : ℂ) 1, Fin 1 → OnePoint ℂ)} {L L' : ℂ → ℂ × ℂ}
    (h : IsLift u L) (h' : IsLift u L') :
    ∃ c : ℂ → ℂ, ContinuousOn c (closedBall 0 1) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, c z ≠ 0 ∧ L' z = c z • L z := by
  set den : ℂ × ℂ → ℂ := fun v => conj v.1 * v.1 + conj v.2 * v.2 with hden
  have hden0 : ∀ v : ℂ × ℂ, v ≠ 0 → den v ≠ 0 := by
    intro v hv h0
    simp only [hden, ← Complex.normSq_eq_conj_mul_self] at h0
    have h1 : normSq v.1 + normSq v.2 = 0 := by exact_mod_cast h0
    obtain ⟨e1, e2⟩ := (add_eq_zero_iff_of_nonneg (normSq_nonneg _) (normSq_nonneg _)).1 h1
    exact hv (Prod.ext (normSq_eq_zero.1 e1) (normSq_eq_zero.1 e2))
  set c : ℂ → ℂ := fun z => (conj (L z).1 * (L' z).1 + conj (L z).2 * (L' z).2) / den (L z)
  have hc : ∀ z ∈ closedBall (0 : ℂ) 1, c z ≠ 0 ∧ L' z = c z • L z := by
    intro z hz
    obtain ⟨hv, hx⟩ := h.2 z hz
    obtain ⟨hv', hx'⟩ := h'.2 z hz
    obtain ⟨m, hm⟩ := exists_lineProj_eq_smul hv (L' z)
    have hxx : toSphere (L z) = toSphere (L' z) := hx.trans hx'.symm
    rw [hxx, lineProj_toSphere] at hm
    have hd := hden0 _ hv
    have hcm : c z = m := by
      simp only [c, hden] at hd ⊢
      rw [hm, div_eq_iff hd, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul]
      ring
    rw [hcm]
    exact ⟨fun h0 => hv' (by rw [hm, h0, zero_smul]), hm⟩
  refine ⟨c, ?_, hc⟩
  have h1 : ContinuousOn (fun z => (L z).1) (closedBall 0 1) := continuous_fst.comp_continuousOn h.1
  have h2 : ContinuousOn (fun z => (L z).2) (closedBall 0 1) := continuous_snd.comp_continuousOn h.1
  have h1' : ContinuousOn (fun z => (L' z).1) (closedBall 0 1) :=
    continuous_fst.comp_continuousOn h'.1
  have h2' : ContinuousOn (fun z => (L' z).2) (closedBall 0 1) :=
    continuous_snd.comp_continuousOn h'.1
  exact (((continuous_conj.comp_continuousOn h1).mul h1').add
    ((continuous_conj.comp_continuousOn h2).mul h2')).div
    (((continuous_conj.comp_continuousOn h1).mul h1).add
      ((continuous_conj.comp_continuousOn h2).mul h2)) fun z hz => hden0 _ (h.2 z hz).1

/-- The turns do not depend on the homogeneous coordinates. -/
theorem Turns.hasWinding {p : ℂ} {u : C(closedBall (0 : ℂ) 1, Fin 1 → OnePoint ℂ)} {n : ℤ}
    (hn : Turns p u n) {L : ℂ → ℂ × ℂ} (hL : IsLift u L) :
    HasWinding (fun z => pointValue p (L z)) n := by
  obtain ⟨L₀, hL₀, hw⟩ := hn
  obtain ⟨c, hc, hcL⟩ := exists_factor hL₀ hL
  have h := (hasWinding_zero_of_forall_ne_zero hc fun z hz => (hcL z hz).1).mul hw
  rw [zero_add] at h
  refine h.congr fun z hz => ?_
  rw [(hcL z (mem_closedBall_zero_iff.2 hz.le)).2, pointValue_smul]

/-- A function turns one number of times along a disk at most. -/
theorem Turns.unique {p : ℂ} {u : C(closedBall (0 : ℂ) 1, Fin 1 → OnePoint ℂ)} {n m : ℤ}
    (hn : Turns p u n) (hm : Turns p u m) : n = m := by
  obtain ⟨L, hL⟩ := exists_isLift u
  exact (hn.hasWinding hL).unique (hm.hasWinding hL)

/-- Along the boundary of a Whitney disk the function of a point off the circles has no zero. -/
theorem pointValue_ne_zero {p : ℂ} (hr : p.im ≠ 0) (hn : ‖p‖ ≠ 1)
    {x y : Fin 1 → OnePoint ℂ} {u : C(closedBall (0 : ℂ) 1, Fin 1 → OnePoint ℂ)}
    (hu : IsWhitneyDisk (torus.model qS realCircle) (torus.model qS unitCircle) x y u)
    {z : closedBall (0 : ℂ) 1} (hz : ‖(z : ℂ)‖ = 1) {v : ℂ × ℂ} (hv : v ≠ 0)
    (hvu : toSphere v = u z 0) : pointValue p v ≠ 0 := by
  rw [Ne, pointValue_eq_zero_iff hv, hvu]
  intro h
  rcases le_total 0 (z : ℂ).re with hre | hre
  · exact hr (coe_mem_realCircle.1 (h ▸ FirstPower.mem_torus_model_iff.1 (hu.2.2.1 z hz hre)))
  · exact hn (coe_mem_unitCircle.1 (h ▸ FirstPower.mem_torus_model_iff.1 (hu.2.2.2 z hz hre)))

/-- The function of a point off the circles turns some number of times along a Whitney disk. -/
theorem exists_turns {p : ℂ} (hr : p.im ≠ 0) (hn : ‖p‖ ≠ 1) {x y : Fin 1 → OnePoint ℂ}
    {u : C(closedBall (0 : ℂ) 1, Fin 1 → OnePoint ℂ)}
    (hu : IsWhitneyDisk (torus.model qS realCircle) (torus.model qS unitCircle) x y u) :
    ∃ n, Turns p u n := by
  obtain ⟨L, hL⟩ := exists_isLift u
  obtain ⟨n, h⟩ := exists_hasWinding (g := fun z => pointValue p (L z))
    ((continuous_pointValue p).comp_continuousOn (hL.1.mono sphere_subset_closedBall))
    fun z hz => by
      have hz' : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz.le
      obtain ⟨hv, hvu⟩ := hL.2 z hz'
      exact pointValue_ne_zero hr hn hu (z := ⟨z, hz'⟩) hz hv
        (hvu.trans (by simp [diskExtension, hz']))
  exact ⟨n, L, hL, h⟩

/-- The turns do not change along a homotopy of Whitney disks. -/
theorem turns_of_homotopicWith {p : ℂ} (hr : p.im ≠ 0) (hn : ‖p‖ ≠ 1)
    {x y : Fin 1 → OnePoint ℂ} {u v : C(closedBall (0 : ℂ) 1, Fin 1 → OnePoint ℂ)}
    (huv : ContinuousMap.HomotopicWith u v
      (IsWhitneyDisk (torus.model qS realCircle) (torus.model qS unitCircle) x y)) {n : ℤ}
    (h : Turns p u n) : Turns p v n := by
  obtain ⟨H⟩ := huv
  obtain ⟨L, hLc, hL⟩ := exists_lift_of_homotopy
    ⟨fun q : unitInterval × closedBall (0 : ℂ) 1 => H q 0, (continuous_apply 0).comp H.continuous⟩
  have hslice : ∀ s : unitInterval, ContinuousOn (L s) (closedBall 0 1) := fun s =>
    hLc.comp (f := fun z : ℂ => ((s : ℝ), z)) (by fun_prop) fun z hz => ⟨s.2, hz⟩
  have h0 : IsLift u (L 0) := ⟨hslice 0, fun z hz => by
    obtain ⟨h1, h2⟩ := hL 0 ⟨z, hz⟩
    exact ⟨h1, h2.trans (by simp [diskExtension, hz])⟩⟩
  have h1 : IsLift v (L 1) := ⟨hslice 1, fun z hz => by
    obtain ⟨h1, h2⟩ := hL 1 ⟨z, hz⟩
    exact ⟨h1, h2.trans (by simp [diskExtension, hz])⟩⟩
  refine ⟨L 1, h1, MultiplicityUnique.hasWinding_of_homotopy
    (F := fun s z => pointValue p (L s z)) ?_ ?_ (h.hasWinding h0)⟩
  · exact (continuous_pointValue p).comp_continuousOn
      (hLc.mono (prod_mono le_rfl sphere_subset_closedBall))
  · intro s hs z hz
    have hz' : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz.le
    obtain ⟨h1, h2⟩ := hL ⟨s, hs⟩ ⟨z, hz'⟩
    exact pointValue_ne_zero hr hn (H.prop ⟨s, hs⟩) (z := ⟨z, hz'⟩) hz h1 h2

/-- The turns of the function of a point are the multiplicity of the disk there. -/
theorem turns_of_hasMultiplicity {p : ℂ} {u : C(closedBall (0 : ℂ) 1, Fin 1 → OnePoint ℂ)}
    {n : ℤ} (h : HasMultiplicity qS (p : OnePoint ℂ) u n) : Turns p u n := by
  obtain ⟨Z, ε, hZ, hcr, rfl⟩ := h
  obtain ⟨L, hL⟩ := exists_isLift u
  refine ⟨L, hL, hasWinding_sum_of_transverse
    ((continuous_pointValue p).comp_continuousOn hL.1) (fun z hz => ?_) fun z₀ hz₀ => ?_⟩
  · obtain ⟨hv, hvu⟩ := hL.2 z hz
    rw [Function.comp_apply, pointValue_eq_zero_iff hv, hvu, ← hZ z hz]
    exact ⟨fun h => ⟨_, rfl, 0, h⟩, fun ⟨P, hP, k, hk⟩ => by
      rw [← hP, Subsingleton.elim (0 : Fin 1) k]; exact hk⟩
  · obtain ⟨hlt, -, r, M, hr0, -, hev, hM, hε, hdet⟩ := hcr z₀ hz₀
    refine ⟨hlt, ?_⟩
    have hnhds : closedBall (0 : ℂ) 1 ∈ 𝓝 z₀ :=
      mem_of_superset (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hlt)) ball_subset_closedBall
    have hzero : diskExtension u z₀ 0 = (p : OnePoint ℂ) := by
      obtain ⟨P, hP, k, hk⟩ := (hZ z₀ (mem_closedBall_zero_iff.2 hlt.le)).2 hz₀
      rw [← hP, Subsingleton.elim (0 : Fin 1) k]
      exact hk
    obtain ⟨hv₀, hvu₀⟩ := hL.2 z₀ (mem_closedBall_zero_iff.2 hlt.le)
    have h2 : (L z₀).2 ≠ 0 := fun h => OnePoint.infty_ne_coe p
      ((toSphere_of_snd_eq_zero h).symm.trans (hvu₀.trans hzero))
    have hL2 : ContinuousAt (fun z => (L z).2) z₀ :=
      (continuous_snd.comp_continuousOn hL.1).continuousAt hnhds
    set f : ℂ → ℂ := fun z => chartZero (r z) - p with hfdef
    have hf : HasFDerivAt f M z₀ := hM.sub_const p
    have hf0 : f z₀ = 0 := by simp [hfdef, hr0]
    have heq : (fun z => pointValue p (L z)) =ᶠ[𝓝 z₀] fun z => f z * (L z).2 := by
      filter_upwards [hnhds, hev, hL2.eventually_ne h2] with z hz hz' hz2
      obtain ⟨P, hP, k, hk⟩ := hz'
      have hrz : r z = diskExtension u z 0 := by
        rw [← hP, Subsingleton.elim (0 : Fin 1) k]
        exact hk.symm
      rw [hfdef]
      simp only
      rw [hrz, ← (hL.2 z hz).2, toSphere_of_snd_ne_zero hz2, chartZero_coe, pointValue, sub_mul,
        div_mul_cancel₀ _ hz2]
    refine ⟨(L z₀).2 • M, (MultiplicityUnique.hasFDerivAt_mul_of_eq_zero hf hf0
      hL2).congr_of_eventuallyEq heq, hε, ?_⟩
    rw [clm_det_smul]
    have : (ε z₀ : ℝ) * (normSq (L z₀).2 * M.det) = normSq (L z₀).2 * (ε z₀ * M.det) := by ring
    rw [this]
    exact mul_pos (normSq_pos.2 h2) hdet

/-! ### The trivialisation -/

/-- The factor of the trivialisation at homogeneous coordinates `v`: the square of `v.2` in the
coordinate `z`, minus the square of `v.1` in the coordinate `1 / z`. -/
def scale (v : ℂ × ℂ) : ℂ := if v.2 = 0 then -v.1 ^ 2 else v.2 ^ 2

/-- The factor does not vanish on non-zero pairs. -/
theorem scale_ne_zero {v : ℂ × ℂ} (hv : v ≠ 0) : scale v ≠ 0 := by
  unfold scale
  split_ifs with h
  · simpa using fun h1 : v.1 = 0 => hv (Prod.ext h1 h)
  · simpa using h

/-- The factor by which the derivative of the inverse of the chart at `x₀` multiplies at a point
`x` of its domain: `-z²` from the coordinate `1 / z` at `x = z`, and `1` otherwise. -/
def transitionFactor (x₀ x : OnePoint ℂ) : ℂ :=
  x₀.elim (x.elim 1 fun z => -z ^ 2) fun _ => 1

/-- The derivative of the inverse of a chart of the first power of the sphere. -/
theorem mfderiv_chartAt_symm (x₀ : Fin 1 → OnePoint ℂ) {x : Fin 1 → OnePoint ℂ}
    (hx : x ∈ (chartAt (Fin 1 → ℂ) x₀).source) :
    mfderiv 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ, Fin 1 → ℂ) (chartAt (Fin 1 → ℂ) x₀).symm
      (chartAt (Fin 1 → ℂ) x₀ x) =
      transitionFactor (x₀ 0) (x 0) • ContinuousLinearMap.id ℂ (Fin 1 → ℂ) := by
  have hx0 : x 0 ∈ (chartAt ℂ (x₀ 0)).source := hx 0 (mem_univ 0)
  have hleft : (chartAt (Fin 1 → ℂ) x₀).symm (chartAt (Fin 1 → ℂ) x₀ x) = x :=
    (chartAt (Fin 1 → ℂ) x₀).left_inv hx
  -- the change of coordinates in one variable
  have hg : HasDerivAt (fun e => chartAt ℂ (x 0) ((chartAt ℂ (x₀ 0)).symm e))
      (transitionFactor (x₀ 0) (x 0)) (chartAt ℂ (x₀ 0) (x 0)) := by
    generalize x₀ 0 = a at hx0 ⊢
    generalize x 0 = b at hx0 ⊢
    induction a using OnePoint.rec with
    | infty =>
      induction b using OnePoint.rec with
      | infty =>
        refine (hasDerivAt_id _).congr_of_eventuallyEq (Filter.Eventually.of_forall fun e => ?_)
        exact (chartInfty.right_inv (by rw [chartInfty_target]; trivial))
      | coe z =>
        have hz : z ≠ 0 := by
          rintro rfl
          rw [chartAt_infty, chartInfty_source] at hx0
          obtain ⟨v, hv⟩ := hx0
          simp at hv
        simp only [chartAt_infty, chartAt_coe, chartInfty_apply, sphereInv_coe_of_ne hz,
          chartZero_coe, chartInfty_symm_apply]
        have h : HasDerivAt (fun e : ℂ => e⁻¹) (-z ^ 2) z⁻¹ := by
          simpa using hasDerivAt_inv (inv_ne_zero hz)
        refine (h.congr_of_eventuallyEq ?_)
        filter_upwards [isOpen_ne.mem_nhds (inv_ne_zero hz)] with e he
        rw [sphereInv_coe_of_ne he, chartZero_coe]
    | coe w =>
      rw [chartAt_coe] at hx0
      obtain ⟨z, rfl⟩ := (chartZero_source ▸ hx0 :)
      refine (hasDerivAt_id _).congr_of_eventuallyEq (Filter.Eventually.of_forall fun e => ?_)
      simp [chartAt_coe]
  have h : HasMFDerivAt 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ, Fin 1 → ℂ) (chartAt (Fin 1 → ℂ) x₀).symm
      (chartAt (Fin 1 → ℂ) x₀ x)
      (transitionFactor (x₀ 0) (x 0) • ContinuousLinearMap.id ℂ (Fin 1 → ℂ)) := by
    refine ⟨(chartAt (Fin 1 → ℂ) x₀).continuousAt_symm
      ((chartAt (Fin 1 → ℂ) x₀).map_source hx), ?_⟩
    have hfun : writtenInExtChartAt 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ, Fin 1 → ℂ)
        (chartAt (Fin 1 → ℂ) x₀ x) (chartAt (Fin 1 → ℂ) x₀).symm =
        fun e _ => chartAt ℂ (x 0) ((chartAt ℂ (x₀ 0)).symm (e 0)) := by
      funext e i
      obtain rfl : i = 0 := Subsingleton.elim i 0
      simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend_coe,
        modelWithCornersSelf_coe, Function.comp_apply, id_eq, hleft,
        OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe_symm, chartAt_self_eq,
        OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_apply]
      rfl
    have hd : HasFDerivAt (fun (e : Fin 1 → ℂ) (_ : Fin 1) =>
        chartAt ℂ (x 0) ((chartAt ℂ (x₀ 0)).symm (e 0)))
        (transitionFactor (x₀ 0) (x 0) • ContinuousLinearMap.id ℂ (Fin 1 → ℂ))
        (chartAt (Fin 1 → ℂ) x₀ x) := by
      rw [hasFDerivAt_pi']
      intro i
      obtain rfl : i = 0 := Subsingleton.elim i 0
      have hp : HasFDerivAt (fun e : Fin 1 → ℂ => e 0)
          (ContinuousLinearMap.proj 0 : (Fin 1 → ℂ) →L[ℂ] ℂ) (chartAt (Fin 1 → ℂ) x₀ x) :=
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).hasFDerivAt
      refine (hg.comp_hasFDerivAt (chartAt (Fin 1 → ℂ) x₀ x) hp).congr_fderiv ?_
      ext v
      simp
    rw [hfun]
    exact hd.hasFDerivWithinAt
  exact h.mfderiv

/-- Along a disk with the homogeneous coordinates `L`, the factor `scale` gives a trivialisation
of the tangent bundle. -/
theorem isTrivialization_scale {u : C(closedBall (0 : ℂ) 1, Fin 1 → OnePoint ℂ)}
    {L : ℂ → ℂ × ℂ} (hL : IsLift u L) :
    IsTrivialization u fun z => scale (L z) • ContinuousLinearMap.id ℂ (Fin 1 → ℂ) := by
  intro z₀ hz₀
  have hne := scale_ne_zero (hL.2 z₀ hz₀).1
  refine ⟨⟨(scale (L z₀))⁻¹ • ContinuousLinearMap.id ℂ _, ?_⟩, ?_⟩
  · ext v k
    simp [hne]
  set x₀ := diskExtension u z₀ with hx₀
  have hsrc : ∀ᶠ z in 𝓝[closedBall (0 : ℂ) 1] z₀,
      diskExtension u z ∈ (chartAt (Fin 1 → ℂ) x₀).source :=
    (MultiplicityUnique.continuousOn_diskExtension u z₀ hz₀).eventually
      ((chartAt (Fin 1 → ℂ) x₀).open_source.mem_nhds (mem_chart_source _ _))
  -- in the chart at `u z₀` the trivialisation is a square of a coordinate
  set F : ℂ → ℂ := fun z => (x₀ 0).elim (-(L z).1 ^ 2) fun _ => (L z).2 ^ 2 with hF
  have key : ∀ z, z ∈ closedBall (0 : ℂ) 1 →
      diskExtension u z ∈ (chartAt (Fin 1 → ℂ) x₀).source →
      (scale (L z) • ContinuousLinearMap.id ℂ (Fin 1 → ℂ)).comp
        (mfderiv 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ, Fin 1 → ℂ) (chartAt (Fin 1 → ℂ) x₀).symm
          (chartAt (Fin 1 → ℂ) x₀ (diskExtension u z))) =
        F z • ContinuousLinearMap.id ℂ (Fin 1 → ℂ) := by
    intro z hz hzs
    rw [mfderiv_chartAt_symm x₀ hzs]
    have hscal : scale (L z) * transitionFactor (x₀ 0) (diskExtension u z 0) = F z := by
      obtain ⟨hv, hvu⟩ := hL.2 z hz
      have hzs0 : diskExtension u z 0 ∈ (chartAt ℂ (x₀ 0)).source := hzs 0 (mem_univ 0)
      rw [← hvu] at hzs0 ⊢
      simp only [hF]
      generalize x₀ 0 = a at hzs0 ⊢
      induction a using OnePoint.rec with
      | infty =>
        by_cases h : (L z).2 = 0
        · rw [toSphere_of_snd_eq_zero h]
          simp [scale, h, transitionFactor]
        · rw [toSphere_of_snd_ne_zero h]
          simp only [scale, h, if_false, transitionFactor]
          change (L z).2 ^ 2 * -((L z).1 / (L z).2) ^ 2 = -(L z).1 ^ 2
          field_simp
      | coe w =>
        by_cases h : (L z).2 = 0
        · rw [chartAt_coe, chartZero_source, toSphere_of_snd_eq_zero h] at hzs0
          obtain ⟨v, hv⟩ := hzs0
          exact absurd hv (OnePoint.coe_ne_infty v)
        · simp only [scale, h, if_false, transitionFactor]
          change (L z).2 ^ 2 * 1 = (L z).2 ^ 2
          ring
    rw [← hscal]
    refine ContinuousLinearMap.ext fun v => funext fun k => ?_
    exact (mul_assoc _ _ _).symm
  have hFc : ContinuousWithinAt F (closedBall 0 1) z₀ := by
    rw [hF]
    generalize x₀ 0 = a
    induction a using OnePoint.rec with
    | infty => exact (((continuous_fst.comp_continuousOn hL.1) z₀ hz₀).pow 2).neg
    | coe w => exact ((continuous_snd.comp_continuousOn hL.1) z₀ hz₀).pow 2
  have hFid : ContinuousWithinAt (fun z => F z • ContinuousLinearMap.id ℂ (Fin 1 → ℂ))
      (closedBall 0 1) z₀ := hFc.smul continuousWithinAt_const
  refine hFid.congr_of_eventuallyEq ?_ (key z₀ hz₀ (mem_chart_source _ _))
  filter_upwards [hsrc, self_mem_nhdsWithin] with z h1 h2
  exact key z h2 h1

/-! ### The boundary phases and the corners -/

/-- If `D²` is a positive multiple of `F`, the phase of `D²` is that of `F`. -/
theorem sq_eq_norm_sq_mul {D F : ℂ} {c ϑ : ℝ} (hc : 0 < c) (hF : F ≠ 0) (hDF : D ^ 2 = c * F)
    (hϑ : Complex.exp (ϑ * I) = F / ‖F‖) :
    D ≠ 0 ∧ D ^ 2 = (‖D‖ ^ 2 : ℝ) * Complex.exp (ϑ * I) := by
  have hcF : (c : ℂ) * F ≠ 0 := mul_ne_zero (by exact_mod_cast hc.ne') hF
  refine ⟨fun h => hcF (by rw [← hDF, h]; simp), ?_⟩
  have hn : ‖D‖ ^ 2 = c * ‖F‖ := by
    rw [← norm_pow, hDF, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le]
  have hF' : ((‖F‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hF
  rw [hn, hϑ, hDF]
  push_cast
  field_simp

/-- Over the real circle the square of the factor is a positive multiple of the product of the
four functions. -/
theorem scale_sq_real {v : ℂ × ℂ} (h : toSphere v ∈ realCircle 0) :
    ∃ c : ℝ, 0 < c ∧ scale v ^ 2 = c * fourValue v := by
  by_cases h2 : v.2 = 0
  · exact ⟨1, one_pos, by simp [scale, h2, fourValue_eq]; ring⟩
  · rw [toSphere_of_snd_ne_zero h2, coe_mem_realCircle] at h
    set r : ℝ := (v.1 / v.2).re with hrdef
    have hr : v.1 = r * v.2 := by
      rw [← div_eq_iff h2]
      exact Complex.ext (by simp [hrdef]) (by simp [h])
    have hP : 0 < r ^ 4 + 17 / 4 * r ^ 2 + 1 := by positivity
    refine ⟨(r ^ 4 + 17 / 4 * r ^ 2 + 1)⁻¹, inv_pos.2 hP, ?_⟩
    have hP' : ((r ^ 4 + 17 / 4 * r ^ 2 + 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hP.ne'
    rw [scale, if_neg h2, fourValue_eq, hr, Complex.ofReal_inv, eq_inv_mul_iff_mul_eq₀ hP']
    push_cast
    ring

/-- Over the unit circle, with the tangent vector `i e`, the square of the determinant is a
negative multiple of the product of the four functions. -/
theorem scale_sq_unit {v : ℂ × ℂ} {e : ℂ} (he : ‖e‖ = 1) (h2 : v.2 ≠ 0) (h1 : v.1 = e * v.2) :
    ∃ c : ℝ, 0 < c ∧ (I * e * scale v) ^ 2 = c * -fourValue v := by
  have hee : e * conj e = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, he]
    norm_num
  set P : ℝ := 17 / 4 + 2 * (e ^ 2).re with hPdef
  have hPc : (P : ℂ) = 17 / 4 + (e ^ 2 + conj (e ^ 2)) := by
    rw [Complex.add_conj, hPdef]
    push_cast
    ring
  have hP : 0 < P := by
    have h3 : |(e ^ 2).re| ≤ 1 :=
      (Complex.abs_re_le_norm (e ^ 2)).trans_eq (by rw [norm_pow, he, one_pow])
    have := (abs_le.1 h3).1
    linarith
  refine ⟨P⁻¹, inv_pos.2 hP, ?_⟩
  rw [scale, if_neg h2, fourValue_eq, h1, Complex.ofReal_inv,
    eq_inv_mul_iff_mul_eq₀ (by exact_mod_cast hP.ne'), hPc, map_pow]
  linear_combination
    (v.2 ^ 4 * (e ^ 2 * (17 / 4 + e ^ 2 + conj e ^ 2))) * Complex.I_sq
      - v.2 ^ 4 * (e * conj e + 1) * hee

/-- The determinant of the boundary angle in the model. -/
theorem det_scale (c : ℂ) (P : Fin 1 → OnePoint ℂ) (τ : Fin 1 → ℂ) :
    (Matrix.of fun i k : Fin 1 => (c • ContinuousLinearMap.id ℂ (Fin 1 → ℂ))
      (mfderiv (ModelWithCorners.pi fun _ : Fin 1 => 𝓘(ℂ)) 𝓘(ℂ, Fin 1 → ℂ) qS P
        (Pi.single k (τ k))) i).det = τ 0 * c := by
  rw [Matrix.det_fin_one, Matrix.of_apply, FirstPower.mfderiv_pi_id]
  change c * (Pi.single 0 (τ 0) : Fin 1 → ℂ) 0 = _
  rw [Pi.single_eq_same, mul_comm]

/-- At a crossing the two circles meet at a right angle. -/
theorem isCornerAngle_crossing {x : Fin 1 → OnePoint ℂ} (hr : x 0 ∈ realCircle 0)
    (hu : x 0 ∈ unitCircle 0) : IsCornerAngle qS realCircle unitCircle x (π / 2) := by
  obtain ⟨e, he, hxe⟩ : ∃ e : ℂ, (e = 1 ∨ e = -1) ∧ x 0 = (e : OnePoint ℂ) := by
    rcases mem_both_iff.1 ⟨hr, hu⟩ with h | h
    · exact ⟨1, Or.inl rfl, h⟩
    · exact ⟨-1, Or.inr rfl, h⟩
  refine ⟨x, fun _ => 1, fun _ => I * e, rfl, fun k => ?_, ?_⟩
  · obtain rfl : k = 0 := Subsingleton.elim k 0
    refine ⟨hr, (isTangentVector_realCircle_iff hr).2 one_im, one_ne_zero, ?_, ?_⟩
    · rw [iUnion_unitCircle, hxe]
      exact (isTangentVector_unitCircle_iff (by rcases he with rfl | rfl <;> simp)).2 ⟨1, by simp⟩
    · rcases he with rfl | rfl <;> simp
  · rcases he with rfl | rfl <;> simp [lineAngle]

/-- The Maslov index of a Whitney disk on the sphere is the sum of the turns of the functions of
the four reference points, and there is no other. -/
theorem hasMaslovIndex_iff {x y : Fin 1 → OnePoint ℂ}
    {u : C(closedBall (0 : ℂ) 1, Fin 1 → OnePoint ℂ)}
    (hu : IsWhitneyDisk (torus.model qS realCircle) (torus.model qS unitCircle) x y u)
    {n : Fin 4 → ℤ} (hn : ∀ i, Turns (regionPoint i) u (n i)) (μ : ℤ) :
    HasMaslovIndex qS realCircle unitCircle x y u μ ↔ μ = ∑ i, n i := by
  obtain ⟨L, hL⟩ := exists_isLift u
  have hw : HasWinding (fun z => fourValue (L z)) (∑ i, n i) := by
    have h := ((((hn 0).hasWinding hL).mul ((hn 1).hasWinding hL)).mul
      ((hn 2).hasWinding hL)).mul ((hn 3).hasWinding hL)
    rw [Fin.sum_univ_four]
    exact h.congr fun z _ => by rw [fourValue, Fin.prod_univ_four]
  have hxy : ∀ (c : ℂ) (hc : c ∈ closedBall (0 : ℂ) 1), ‖c‖ = 1 → c.re = 0 →
      u ⟨c, hc⟩ 0 ∈ realCircle 0 ∧ u ⟨c, hc⟩ 0 ∈ unitCircle 0 := fun c hc h1 h2 =>
    ⟨FirstPower.mem_torus_model_iff.1 (hu.2.2.1 _ h1 h2.ge),
      FirstPower.mem_torus_model_iff.1 (hu.2.2.2 _ h1 h2.le)⟩
  have hxs : x 0 ∈ realCircle 0 ∧ x 0 ∈ unitCircle 0 := by
    rw [← hu.1 ⟨-I, by simp⟩ rfl]
    exact hxy _ _ (by simp) (by simp)
  have hys : y 0 ∈ realCircle 0 ∧ y 0 ∈ unitCircle 0 := by
    rw [← hu.2.1 ⟨I, by simp⟩ rfl]
    exact hxy _ _ (by simp) (by simp)
  -- existence
  have hex : HasMaslovIndex qS realCircle unitCircle x y u (∑ i, n i) := by
    obtain ⟨ϑ₁, ϑ₂, c₁, c₂, h₁, h₂, he⟩ := hw
    refine ⟨fun z => scale (L z) • ContinuousLinearMap.id ℂ (Fin 1 → ℂ), ϑ₁,
      fun t => ϑ₂ t + π, π / 2, π / 2, isTrivialization_scale hL, ?_, ?_,
      isCornerAngle_crossing hxs.1 hxs.2, isCornerAngle_crossing hys.1 hys.2, by linarith⟩
    · refine ⟨c₁, fun t => diskExtension u (Complex.exp (t * I)), fun _ _ => 1,
        fun t => scale (L (Complex.exp (t * I))), fun t ht => ?_⟩
      have hmem : Complex.exp (t * I) ∈ closedBall (0 : ℂ) 1 :=
        mem_closedBall_zero_iff.2 (Complex.norm_exp_ofReal_mul_I t).le
      obtain ⟨hv, hvu⟩ := hL.2 _ hmem
      have hon : diskExtension u (Complex.exp (t * I)) 0 ∈ realCircle 0 := by
        rw [diskExtension, dif_pos hmem]
        refine FirstPower.mem_torus_model_iff.1 (hu.2.2.1 _ (Complex.norm_exp_ofReal_mul_I t) ?_)
        exact (Complex.exp_ofReal_mul_I_re t).symm ▸ cos_nonneg_of_mem ht
      refine ⟨rfl, fun k => ?_, ?_, ?_⟩
      · obtain rfl : k = 0 := Subsingleton.elim k 0
        exact ⟨hon, (isTangentVector_realCircle_iff hon).2 one_im⟩
      · exact ((det_scale _ _ fun _ => 1).trans (one_mul _)).symm
      · obtain ⟨c, hc, hDF⟩ := scale_sq_real (hvu ▸ hon)
        have hF : fourValue (L (Complex.exp (t * I))) ≠ 0 := fun h =>
          pow_ne_zero 2 (scale_ne_zero hv) (by rw [hDF, h, mul_zero])
        exact sq_eq_norm_sq_mul hc hF hDF (h₁ t ht)
    · refine ⟨c₂.add continuousOn_const, fun t => diskExtension u (Complex.exp (t * I)),
        fun t _ => I * ((L (Complex.exp (t * I))).1 / (L (Complex.exp (t * I))).2),
        fun t => I * ((L (Complex.exp (t * I))).1 / (L (Complex.exp (t * I))).2) *
          scale (L (Complex.exp (t * I))), fun t ht => ?_⟩
      have hmem : Complex.exp (t * I) ∈ closedBall (0 : ℂ) 1 :=
        mem_closedBall_zero_iff.2 (Complex.norm_exp_ofReal_mul_I t).le
      obtain ⟨hv, hvu⟩ := hL.2 _ hmem
      have hon : diskExtension u (Complex.exp (t * I)) 0 ∈ unitCircle 0 := by
        rw [diskExtension, dif_pos hmem]
        refine FirstPower.mem_torus_model_iff.1 (hu.2.2.2 _ (Complex.norm_exp_ofReal_mul_I t) ?_)
        exact (Complex.exp_ofReal_mul_I_re t).symm ▸ cos_nonpos_of_mem ht
      have h2 : (L (Complex.exp (t * I))).2 ≠ 0 := fun h =>
        infty_notMem_unitCircle (k := 0) ((toSphere_of_snd_eq_zero h) ▸ hvu.symm ▸ hon)
      have hpt : diskExtension u (Complex.exp (t * I)) 0 =
          (((L (Complex.exp (t * I))).1 / (L (Complex.exp (t * I))).2 : ℂ) : OnePoint ℂ) :=
        hvu.symm.trans (toSphere_of_snd_ne_zero h2)
      have hnorm : ‖(L (Complex.exp (t * I))).1 / (L (Complex.exp (t * I))).2‖ = 1 :=
        coe_mem_unitCircle.1 (hpt ▸ hon)
      refine ⟨rfl, fun k => ?_, ?_, ?_⟩
      · obtain rfl : k = 0 := Subsingleton.elim k 0
        refine ⟨hon, ?_⟩
        change IsTangentVector _ (diskExtension u (Complex.exp (t * I)) 0)
          (I * ((L (Complex.exp (t * I))).1 / (L (Complex.exp (t * I))).2))
        rw [hpt]
        exact (isTangentVector_unitCircle_iff hnorm).2 ⟨1, by simp⟩
      · exact (det_scale _ _ fun _ => I * ((L (Complex.exp (t * I))).1 /
          (L (Complex.exp (t * I))).2)).symm
      · obtain ⟨c, hc, hDF⟩ := scale_sq_unit hnorm h2 (div_mul_cancel₀ _ h2).symm
        have hF : -fourValue (L (Complex.exp (t * I))) ≠ 0 := fun h => by
          rw [h, mul_zero] at hDF
          refine mul_ne_zero (mul_ne_zero I_ne_zero fun h0 => ?_) (scale_ne_zero hv)
            (eq_zero_of_pow_eq_zero hDF)
          rw [h0, norm_zero] at hnorm
          exact zero_ne_one hnorm
        refine sq_eq_norm_sq_mul hc hF hDF ?_
        rw [norm_neg, neg_div, ← h₂ t ht]
        push_cast
        rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
  -- uniqueness
  refine ⟨fun h => ?_, fun h => h ▸ hex⟩
  have : IsManifold 𝓘(ℂ, Fin 1 → ℂ) 1 (Fin 1 → OnePoint ℂ) := IsManifold.of_le (n := ω) le_top
  refine MaslovUnique.hasMaslovIndex_unique_of_fibres (q := qS)
    (fun p p' h => ⟨1, by simpa using h.symm⟩) ?_ ?_ ?_ ?_ ?_ h hex
  · exact fun i j hij => absurd (Subsingleton.elim i j) hij
  · exact fun i j hij => absurd (Subsingleton.elim i j) hij
  · intro k p τ τ' h1 h2 h0
    obtain rfl : k = 0 := Subsingleton.elim k 0
    obtain ⟨γ, hγ0, hγ, -, -⟩ := id h1
    have hp : p ∈ realCircle 0 := hγ0 ▸ hγ 0
    have e1 := (isTangentVector_realCircle_iff hp).1 h1
    have e2 := (isTangentVector_realCircle_iff hp).1 h2
    have hre : τ.re ≠ 0 := fun h => h0 (Complex.ext h e1)
    exact ⟨τ'.re / τ.re, Complex.ext (by simp [e1, hre]) (by simp [e1, e2])⟩
  · intro p τ τ' h1 h2 h0
    rw [iUnion_unitCircle] at h1 h2
    obtain ⟨γ, hγ0, hγ, -, -⟩ := id h1
    obtain ⟨e, he, rfl⟩ : p ∈ unitCircle 0 := hγ0 ▸ hγ 0
    have he1 : ‖e‖ = 1 := mem_sphere_zero_iff_norm.1 he
    obtain ⟨r, rfl⟩ := (isTangentVector_unitCircle_iff he1).1 h1
    obtain ⟨r', rfl⟩ := (isTangentVector_unitCircle_iff he1).1 h2
    have hr : r ≠ 0 := fun h => h0 (by simp [h])
    refine ⟨r' / r, ?_⟩
    rw [← mul_assoc (↑(r' / r) : ℂ) (↑r), ← Complex.ofReal_mul, div_mul_cancel₀ r' hr]
  · intro k p τ τ' h1 h2 h0 h0'
    obtain rfl : k = 0 := Subsingleton.elim k 0
    rw [iUnion_unitCircle] at h2
    obtain ⟨γ, hγ0, hγ, -, -⟩ := id h1
    obtain ⟨γ', hγ0', hγ', -, -⟩ := id h2
    have hp : p ∈ realCircle 0 := hγ0 ▸ hγ 0
    have hp' : p ∈ unitCircle 0 := hγ0' ▸ hγ' 0
    have e1 := (isTangentVector_realCircle_iff hp).1 h1
    have hre : τ.re ≠ 0 := fun h => h0 (Complex.ext h e1)
    rcases mem_both_iff.1 ⟨hp, hp'⟩ with rfl | rfl <;>
      obtain ⟨r, rfl⟩ := (isTangentVector_unitCircle_iff (by simp)).1 h2 <;>
      have hr : r ≠ 0 := fun h => h0' (by simp [h]) <;>
      simp [Complex.div_im, e1, hre, hr, h0]

end SphereMaslov

end HeegaardFloer
