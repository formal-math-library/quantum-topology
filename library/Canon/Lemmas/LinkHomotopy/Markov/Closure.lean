/-
Closures of configurations in the 3-sphere.
-/
import Canon.Knot.DiscStringLink.Markov
import Canon.Lemmas.LinkHomotopy.Decide.Avoid
import Canon.Lemmas.LinkHomotopy.Decide.Relation
import Canon.Lemmas.LinkHomotopy.Markov.FreeLoop
import Canon.Lemmas.LinkHomotopy.Markov.Route

/-!
# Closures of configurations

A configuration closes to curves in the 3-sphere as a string link does.  Link-homotopic
configurations have link-homotopic closures, and so have the two stacks of two configurations.
A loop that runs along the circle over the start of an arc to the unit circle shrinks over that
arc: along it to the torus and then across the disc of the complementary solid torus.

## Main definitions and results

* `LinkHomotopy.shadow`: the radial projection of the 3-sphere to the disc, inverse to `toSphere`.
* `LinkHomotopy.Config.closure`, `LinkHomotopy.Config.linkHomotopic_closure`,
  `LinkHomotopy.Config.linkHomotopic_closure_stack`.
* `LinkHomotopy.wallLoop_homotopicIn`: the shrinking.
-/

open Set Real
open scoped unitInterval

noncomputable section

namespace LinkHomotopy

open DiscStringLink (toSphere cylinder openDisc centres)

/-- The standard map of the cylinder to the 3-sphere is continuous. -/
theorem continuous_toSphere : Continuous fun w : ℂ × ℝ => toSphere w.1 w.2 := by
  refine Continuous.subtype_mk (Continuous.smul (Continuous.inv₀ (by fun_prop)
    fun w => (Real.sqrt_pos.2 (by positivity)).ne') ?_) _
  fun_prop

/-- The coordinates of a point of the standard solid torus. -/
theorem coe_toSphere (z : ℂ) (h : ℝ) :
    ((toSphere z h : SphereSpace) 0 = (Real.sqrt (‖z‖ ^ 2 + 1))⁻¹ • z) ∧
      (toSphere z h : SphereSpace) 1 =
        (Real.sqrt (‖z‖ ^ 2 + 1))⁻¹ • (Circle.exp (2 * π * h) : ℂ) := by
  simp [toSphere]

/-- The standard map identifies exactly the heights that differ by integers. -/
theorem toSphere_eq_iff {z z' : ℂ} {h h' : ℝ} :
    toSphere z h = toSphere z' h' ↔ z = z' ∧ ∃ m : ℤ, h = h' + m := by
  constructor
  · intro e
    have k0 : ∀ w : ℂ, 0 < (Real.sqrt (‖w‖ ^ 2 + 1))⁻¹ := fun w => by positivity
    have e' : (toSphere z h : SphereSpace) = toSphere z' h' := congrArg Subtype.val e
    have e0 := congrArg (fun v : SphereSpace => v 0) e'
    have e1 := congrArg (fun v : SphereSpace => v 1) e'
    simp only [(coe_toSphere _ _).1, (coe_toSphere _ _).2] at e0 e1
    have hk : (Real.sqrt (‖z‖ ^ 2 + 1))⁻¹ = (Real.sqrt (‖z'‖ ^ 2 + 1))⁻¹ := by
      have h := congrArg norm e1
      rwa [norm_smul, norm_smul, Circle.norm_coe, Circle.norm_coe, mul_one, mul_one,
        Real.norm_of_nonneg (k0 z).le, Real.norm_of_nonneg (k0 z').le] at h
    rw [hk] at e0 e1
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.coe_injective
      (smul_right_injective ℂ (k0 z').ne' e1))
    refine ⟨smul_right_injective ℂ (k0 z').ne' e0, m, ?_⟩
    have : 0 < 2 * π := by positivity
    nlinarith
  · rintro ⟨rfl, m, rfl⟩
    refine Subtype.ext ?_
    simp only [toSphere]
    rw [show 2 * π * (h' + m) = 2 * π * h' + m * (2 * π) by ring,
      Circle.exp_eq_exp.2 ⟨m, rfl⟩]

/-- The point of the disc under a point of the 3-sphere: its first coordinate over the larger of
the two norms. -/
def shadow (x : ThreeSphere) : ℂ :=
  (max ‖(x : SphereSpace) 0‖ ‖(x : SphereSpace) 1‖)⁻¹ • (x : SphereSpace) 0

/-- Over the disc the shadow inverts the standard map. -/
theorem shadow_toSphere {z : ℂ} (hz : ‖z‖ ≤ 1) (h : ℝ) : shadow (toSphere z h) = z := by
  have h0 : 0 < (Real.sqrt (‖z‖ ^ 2 + 1))⁻¹ := by positivity
  have hm : max ‖(toSphere z h : SphereSpace) 0‖ ‖(toSphere z h : SphereSpace) 1‖ =
      (Real.sqrt (‖z‖ ^ 2 + 1))⁻¹ := by
    rw [(coe_toSphere z h).1, (coe_toSphere z h).2, norm_smul, norm_smul, Real.norm_eq_abs,
      abs_of_pos h0, Circle.norm_coe, mul_one]
    exact max_eq_right (mul_le_of_le_one_right h0.le hz)
  rw [shadow, hm, (coe_toSphere z h).1, smul_smul, inv_mul_cancel₀ h0.ne', one_smul]

/-- A loop along the circle over the start of an arc to the unit circle is null homotopic over
the arc. -/
theorem wallLoop_homotopicIn {α : C(I, ℂ)} (h1 : ‖α 1‖ = 1) (hle : ∀ s, ‖α s‖ ≤ 1)
    {x : ThreeSphere} (γ : Path x x) (η : C(I, ℝ)) (h : ∀ t, γ t = toSphere (α 0) (η t)) :
    γ.HomotopicIn {y | shadow y ∈ range α} (Path.refl x) := by
  let v : ℂ → SphereSpace := fun ζ =>
    !₂[α (projIcc 0 1 zero_le_one (2 - ‖ζ‖)), (max 1 ‖ζ‖)⁻¹ • ζ]
  have hM : ∀ ζ : ℂ, (0 : ℝ) < max 1 ‖ζ‖ := fun ζ => zero_lt_one.trans_le (le_max_left _ _)
  have hv1 : ∀ ζ : ℂ, ‖(max 1 ‖ζ‖)⁻¹ • ζ‖ ≤ 1 ∧ (1 ≤ ‖ζ‖ → ‖(max 1 ‖ζ‖)⁻¹ • ζ‖ = 1) := fun ζ => by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (hM ζ), inv_mul_eq_div]
    exact ⟨(div_le_one (hM ζ)).2 (le_max_right _ _), fun h => by
      rw [max_eq_right h, div_self (by linarith : ‖ζ‖ ≠ 0)]⟩
  have hmax : ∀ ζ, max ‖v ζ 0‖ ‖v ζ 1‖ = 1 := fun ζ => by
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one]
    rcases le_or_gt 1 ‖ζ‖ with hζ | hζ
    · rw [(hv1 ζ).2 hζ]
      exact max_eq_right (hle _)
    · rw [projIcc_of_right_le _ (by linarith), show (⟨1, right_mem_Icc.2 zero_le_one⟩ : I) = 1
        from rfl, h1]
      exact max_eq_left (hv1 ζ).1
  have hv0 : ∀ ζ, v ζ ≠ 0 := fun ζ e => by simpa [e] using hmax ζ
  let Φ : C(ℂ, ThreeSphere) := ⟨fun ζ => radial (v ζ) (hv0 ζ), continuous_radial (by
    have := fun ζ => (hM ζ).ne'
    fun_prop (disch := assumption)) _⟩
  have hΦ : ∀ ζ, shadow (Φ ζ) = α (projIcc 0 1 zero_le_one (2 - ‖ζ‖)) := fun ζ => by
    have hn : 0 < ‖v ζ‖⁻¹ := inv_pos.2 (norm_pos_iff.2 (hv0 ζ))
    show shadow (radial (v ζ) (hv0 ζ)) = _
    simp only [shadow, radial, PiLp.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hn]
    rw [← mul_max_of_nonneg _ _ hn.le, hmax, mul_one, smul_smul, inv_mul_cancel₀ hn.ne', one_smul]
    simp [v]
  let ζ : I → ℂ := fun t => (2 : ℝ) • (Circle.exp (2 * π * η t) : ℂ)
  have hζ : ∀ t, Φ (ζ t) = γ t := fun t => by
    rw [h t]
    refine Subtype.ext ?_
    have e : v (ζ t) = !₂[α 0, (Circle.exp (2 * π * η t) : ℂ)] := by
      have hn : ‖ζ t‖ = 2 := by
        simp only [ζ, norm_smul, Circle.norm_coe, Real.norm_eq_abs, abs_two, mul_one]
      simp only [v, hn]
      rw [max_eq_right one_le_two, sub_self, projIcc_left]
      simp [ζ]
    show ‖v (ζ t)‖⁻¹ • v (ζ t) = _
    rw [e]
    simp [toSphere, EuclideanSpace.norm_eq, Fin.sum_univ_two, -Circle.coe_exp, Circle.norm_coe]
  have hend : ζ 1 = ζ 0 := by
    have e : toSphere (α 0) (η 1) = toSphere (α 0) (η 0) := by rw [← h, ← h, γ.target, γ.source]
    obtain ⟨-, m, hm⟩ := toSphere_eq_iff.1 e
    simp only [ζ, hm]
    rw [show 2 * π * (η 0 + m) = 2 * π * η 0 + m * (2 * π) by ring, Circle.exp_eq_exp.2 ⟨m, rfl⟩]
  let L : Path (ζ 0) (ζ 0) :=
    { toFun := ζ, continuous_toFun := by fun_prop, source' := rfl, target' := hend }
  exact homotopicIn_of_convex_lift convex_univ Φ
    (fun z _ => show Φ z ∈ {y | shadow y ∈ range α} from ⟨_, (hΦ z).symm⟩) L (Path.refl _)
    (fun _ => trivial) (fun _ => trivial) (fun t => (hζ t).symm)
    fun t => by rw [Path.refl_apply, Path.refl_apply, hζ 0, γ.source]

namespace Config

variable {n : ℕ} {p : Fin n → ℂ}

/-- The `i`-th strand in the solid torus of the 3-sphere, as a loop. -/
def closurePath (c : Config p) (i : Fin n) : Path (toSphere (p i) 0) (toSphere (p i) 0) :=
  ((c.path i).map continuous_toSphere).cast rfl (toSphere_eq_iff.2 ⟨rfl, -1, by simp⟩)

/-- The closure of a configuration. -/
def closure (c : Config p) (i : Fin n) : ℝ → ThreeSphere :=
  loopCurve (closurePath c i)

/-- A value of the closure. -/
theorem closure_apply (c : Config p) (i : Fin n) (θ : ℝ) :
    c.closure i θ = toSphere (c.curve i (Int.fract (θ / (2 * π)))).1
      (c.curve i (Int.fract (θ / (2 * π)))).2 := by
  have h := unitInterval.fract_mem (θ / (2 * π))
  rw [closure, loopCurve, curve, Path.extend_apply _ h, Path.extend_apply _ h]
  rfl

/-- The closure of the configuration of a string link is the closure of the string link. -/
theorem closure_ofDisc {q : Fin n ↪ openDisc} (γ : DiscStringLink q) :
    (ofDisc γ).closure = γ.closure := by
  funext i θ
  rw [closure_apply, curve, Path.extend_apply _ (unitInterval.fract_mem _)]
  rfl

/-- Points of a configuration that agree in the solid torus lie on one strand. -/
theorem eq_of_toSphere_eq (c : Config p) {i j : Fin n} {s t : I}
    (e : toSphere (c.path i s).1 (c.path i s).2 = toSphere (c.path j t).1 (c.path j t).2) :
    i = j := by
  by_contra hij
  obtain ⟨ez, m, em⟩ := toSphere_eq_iff.1 e
  obtain ⟨-, a0, a1⟩ := c.mem i s
  obtain ⟨-, b0, b1⟩ := c.mem j t
  rcases eq_or_ne m 0 with rfl | hm
  · exact c.path_ne i j hij s t (Prod.ext ez (by simpa using em))
  have key : ∀ (k : Fin n) (u : I), (c.path k u).2 = 0 ∨ (c.path k u).2 = 1 →
      (c.path k u).1 = p k := fun k u h => by
    rcases eq_or_ne u 0 with rfl | h0
    · simp
    rcases eq_or_ne u 1 with rfl | h1
    · simp
    have := c.height_mem k u h0 h1
    rcases h with h | h <;> simp [h] at this
  have hm' : m = 1 ∨ m = -1 := by
    have h1 : (m : ℝ) ≤ 1 := by linarith
    have h2 : (-1 : ℝ) ≤ m := by linarith
    have h3 : m ≤ 1 := by exact_mod_cast h1
    have h4 : -1 ≤ m := by exact_mod_cast h2
    omega
  have hz : (c.path i s).1 = p i ∧ (c.path j t).1 = p j := by
    rcases hm' with rfl | rfl <;> push_cast at em
    · exact ⟨key i s (Or.inr (by linarith)), key j t (Or.inl (by linarith))⟩
    · exact ⟨key i s (Or.inl (by linarith)), key j t (Or.inr (by linarith))⟩
  exact c.path_ne i j hij 0 0 (by simp [← hz.1, ← hz.2, ez])

/-- The closure of a configuration is continuous, periodic and has disjoint components. -/
theorem closure_props (c : Config p) :
    (∀ i, Continuous (c.closure i)) ∧ (∀ i, Function.Periodic (c.closure i) (2 * π)) ∧
      ∀ i j, i ≠ j → ∀ s t, c.closure i s ≠ c.closure j t :=
  ⟨fun _ => continuous_loopCurve _, fun _ => periodic_loopCurve _, fun i j hij s t e => by
    rw [closure_apply, closure_apply, curve, curve, Path.extend_apply _ (unitInterval.fract_mem _),
      Path.extend_apply _ (unitInterval.fract_mem _)] at e
    exact hij (eq_of_toSphere_eq c e)⟩

/-- A value of the loop of a strand in the solid torus. -/
theorem closurePath_apply (c : Config p) (i : Fin n) (t : I) :
    c.closurePath i t = toSphere (c.path i t).1 (c.path i t).2 :=
  rfl

/-- Link-homotopic configurations have link-homotopic closures. -/
theorem linkHomotopic_closure {c d : Config p} (h : c.Homotopic d) :
    Knot.LinkHomotopic c.closure d.closure := by
  obtain ⟨C, hC, rfl, rfl⟩ := h.exists_family
  let P : ℝ → I := projIcc 0 1 zero_le_one
  have hcont : ∀ i, Continuous fun w : ℝ × ℝ => (C (P w.1)).closure i w.2 := fun i => by
    have h : Continuous fun w : ℝ × I => (C (P w.1)).path i w.2 :=
      (hC i).comp (f := fun w : ℝ × I => (P w.1, w.2)) (by fun_prop)
    have h' : Continuous fun w : ℝ × I => (C (P w.1)).closurePath i w.2 := by
      simp only [closurePath_apply]
      exact continuous_toSphere.comp h
    exact continuous_loopCurve_family (a := fun _ : ℝ => toSphere (p i) 0)
      (fun u : ℝ => (C (P u)).closurePath i) h'
  refine ⟨fun i w => (C (P w.1)).closure i w.2, hcont,
    fun i u t => (C (P u)).closure_props.2.1 i t, fun i t => ?_, fun i t => ?_,
    fun u _ => (C (P u)).closure_props.2.2⟩
  · simp [P]
  · simp [P]

/-- The strands of a stack as functions of a real parameter. -/
theorem curve_stack (c d : Config p) (i : Fin n) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (s ≤ 1 / 2 → (c.stack d).curve i s = lower (c.curve i (2 * s))) ∧
      (1 / 2 ≤ s → (c.stack d).curve i s = upper (d.curve i (2 * s - 1))) := by
  show (s ≤ 1 / 2 → (stackPath c d i).extend s = _) ∧
    (1 / 2 ≤ s → (stackPath c d i).extend s = _)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h' : 2 * s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith⟩
    rw [stackPath, Path.extend_trans_of_le_half _ _ h, curve, Path.extend_apply _ h',
      Path.extend_apply _ h']
    rfl
  · have h' : 2 * s - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hs.2]⟩
    rw [stackPath, Path.extend_trans_of_half_le _ _ h, curve, Path.extend_apply _ h',
      Path.extend_apply _ h']
    rfl

/-- The closures of the two stacks of two configurations are link-homotopic: turn the solid torus
half way round. -/
theorem linkHomotopic_closure_stack (c d : Config p) :
    Knot.LinkHomotopic (c.stack d).closure (d.stack c).closure := by
  let e := c.stack d
  obtain ⟨f, hfe⟩ : ∃ f : Fin n → ℝ → ℝ → ThreeSphere,
      ∀ i u s, f i u s = toSphere (e.curve i s).1 ((e.curve i s).2 - u / 2) :=
    ⟨_, fun _ _ _ => rfl⟩
  have hcur : ∀ i, Continuous (e.curve i) := fun i => Path.continuous_extend _
  have hf : ∀ i, Continuous fun w : ℝ × ℝ => f i w.1 w.2 := fun i => by
    have := hcur i
    have h : Continuous fun w : ℝ × ℝ => ((e.curve i w.2).1, (e.curve i w.2).2 - w.1 / 2) := by
      fun_prop
    simp only [hfe]
    exact continuous_toSphere.comp h
  have hper : ∀ i u, f i u 0 = f i u 1 := fun i u => by
    simp only [hfe]
    exact toSphere_eq_iff.2 ⟨by simp [curve], -1, by simp [curve]; ring⟩
  refine ⟨fun i w => f i w.1 (Int.fract ((w.2 + w.1 * π) / (2 * π))), fun i => ?_, fun i u t => ?_,
    fun i t => ?_, fun i t => ?_, fun u _ i j hij s t heq => ?_⟩
  · have h : Continuous fun w : ℝ × ℝ => (w.1, (w.2 + w.1 * π) / (2 * π)) := by fun_prop
    have h' : Continuous fun w : ℝ × ℝ => f i w.1 (Int.fract w.2) :=
      ContinuousOn.comp_fract' (f := f i) (hf i).continuousOn (hper i)
    exact h'.comp h
  · simp only
    rw [add_right_comm, add_div _ (2 * π), div_self (by positivity), Int.fract_add_one]
  · simp [hfe, e, closure_apply]
  · simp only [hfe, e, closure_apply, one_mul]
    rw [add_div, show π / (2 * π) = 1 / 2 by field_simp]
    set s := Int.fract (t / (2 * π))
    have h0 : 0 ≤ s := Int.fract_nonneg _
    have h1 : s < 1 := Int.fract_lt_one _
    have hfl : t / (2 * π) = s + ⌊t / (2 * π)⌋ := (Int.fract_add_floor _).symm
    rcases lt_or_ge s (1 / 2) with h | h
    · rw [show Int.fract (t / (2 * π) + 1 / 2) = s + 1 / 2 from
          Int.fract_eq_iff.2 ⟨by linarith, by linarith, ⌊t / (2 * π)⌋, by linarith⟩,
        (curve_stack c d i ⟨by linarith, by linarith⟩).2 (by linarith),
        (curve_stack d c i ⟨h0, h1.le⟩).1 h.le, show 2 * (s + 1 / 2) - 1 = 2 * s by ring]
      exact toSphere_eq_iff.2 ⟨rfl, 0, by simp [lower, upper]⟩
    · rw [show Int.fract (t / (2 * π) + 1 / 2) = s - 1 / 2 from
          Int.fract_eq_iff.2 ⟨by linarith, by linarith, ⌊t / (2 * π)⌋ + 1, by push_cast; linarith⟩,
        (curve_stack c d i ⟨by linarith, by linarith⟩).1 (by linarith),
        (curve_stack d c i ⟨h0, h1.le⟩).2 h, show 2 * (s - 1 / 2) = 2 * s - 1 by ring]
      exact toSphere_eq_iff.2 ⟨rfl, -1, by simp [lower, upper]; ring⟩
  · simp only [hfe] at heq
    obtain ⟨ez, m, em⟩ := toSphere_eq_iff.1 heq
    refine hij (eq_of_toSphere_eq e (s := ⟨_, unitInterval.fract_mem ((s + u * π) / (2 * π))⟩)
      (t := ⟨_, unitInterval.fract_mem ((t + u * π) / (2 * π))⟩) ?_)
    rw [← curve_coe, ← curve_coe]
    exact toSphere_eq_iff.2 ⟨ez, m, by linarith⟩

end Config

end LinkHomotopy

end
