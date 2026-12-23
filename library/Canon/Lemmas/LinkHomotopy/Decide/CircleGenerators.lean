/-
Generators of the classes of configurations over points of a circle.
-/
import Canon.Lemmas.LinkHomotopy.Decide.Restrict
import Canon.Lemmas.LinkHomotopy.Plane.Straight

/-!
# Generators over points of a circle

Over points of the circle of radius one half every point has the radial arc as escape arc and
the chord to every other point.  The class `gen p j k` moves the `j`-th strand along the chord,
once around the `k`-th point and back.  Restrictions and retractions send these classes to such
classes or to one.

## Main definitions and results

* `LinkHomotopy.OnCircle`, `LinkHomotopy.radialArc`, `LinkHomotopy.gen`.
* `LinkHomotopy.restrictHom_gen`, `LinkHomotopy.restrictHom_gen_eq_one`.
* `LinkHomotopy.retract_gen`, `LinkHomotopy.retract_gen_eq_one`.
-/

open Set Function Metric
open scoped unitInterval
open DiscStringLink (openDisc centres puncturedDisc IsArcSystem IsEscapeArc meridianCurve)
open LinkHomotopy.Plane (straightArc straightArc_apply meridianPath meridianCurve_mem)

noncomputable section

namespace LinkHomotopy

variable {n m : ℕ} {p : Fin n ↪ openDisc} {i j k l : Fin n}

/-- All points lie on the circle of radius one half. -/
def OnCircle (p : Fin n ↪ openDisc) : Prop := ∀ i, ‖centres p i‖ = 1 / 2

/-- Points on the circle stay there when some are left out. -/
theorem OnCircle.trans (hp : OnCircle p) (f : Fin m ↪ Fin n) : OnCircle (f.trans p) :=
  fun i => hp (f i)

/-- The radial segment from a point of the circle of radius one half to the unit circle. -/
def radialArc (c : ℂ) : C(I, ℂ) := ⟨fun t => (1 + (t : ℝ)) • c, by fun_prop⟩

/-- The values of a radial segment. -/
theorem radialArc_apply (c : ℂ) (t : I) : radialArc c t = (1 + (t : ℝ)) • c := rfl

/-- A radial segment moves away from the points of its circle. -/
theorem norm_sub_le_norm_radialArc_sub {c d : ℂ} (h : ‖c‖ = ‖d‖) (t : I) :
    ‖c - d‖ ≤ ‖radialArc c t - d‖ := by
  have h1 : c.re * c.re + c.im * c.im = d.re * d.re + d.im * d.im := by
    have := congrArg (· ^ 2) h
    simpa [Complex.sq_norm, Complex.normSq_apply] using this
  have hkey : 2 * (c.re * d.re + c.im * d.im) ≤ 2 * (c.re * c.re + c.im * c.im) := by
    nlinarith [sq_nonneg (c.re - d.re), sq_nonneg (c.im - d.im)]
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, Complex.sq_norm,
    Complex.sq_norm, radialArc_apply, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  have ht := t.2.1
  nlinarith [mul_nonneg ht (sub_nonneg.2 hkey), mul_nonneg (mul_nonneg ht ht)
    (add_nonneg (mul_self_nonneg c.re) (mul_self_nonneg c.im))]

/-- The centres of a family are distinct. -/
theorem centres_ne (p : Fin n ↪ openDisc) (h : i ≠ j) : centres p i ≠ centres p j :=
  (centres_injective p).ne h

namespace OnCircle

variable (hp : OnCircle p)
include hp

/-- The radial segment is an escape arc. -/
theorem isEscapeArc_radialArc (i : Fin n) : IsEscapeArc p i (radialArc (centres p i)) := by
  have hn : ∀ t : I, ‖radialArc (centres p i) t‖ = (1 + (t : ℝ)) / 2 := fun t => by
    rw [radialArc_apply, norm_smul, hp, Real.norm_of_nonneg (by linarith [t.2.1])]
    ring
  have hi : centres p i ≠ 0 := fun e => by simpa [e] using hp i
  refine ⟨by simp [radialArc_apply, DiscStringLink.centres], by rw [hn]; norm_num,
    fun t ht => ?_, fun s t e => ?_, fun j hj t e => ?_⟩
  · have : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 fun h => ht (Subtype.ext h)
    rw [hn]
    linarith
  · exact Subtype.ext (add_left_cancel (smul_left_injective ℝ hi e))
  · have h := norm_sub_le_norm_radialArc_sub ((hp i).trans (hp j).symm) t
    rw [e] at h
    exact centres_ne p hj.symm (sub_eq_zero.1 (norm_le_zero_iff.1 (h.trans_eq (by
      simp [DiscStringLink.centres]))))

/-- A chord stays inside the circle. -/
theorem norm_chord_le (j k : Fin n) (t : I) :
    ‖straightArc (centres p j) (centres p k) t‖ ≤ 1 / 2 := by
  have e : straightArc (centres p j) (centres p k) t =
      (1 - (t : ℝ)) • centres p j + (t : ℝ) • centres p k := by
    rw [straightArc_apply, sub_smul, one_smul, smul_sub]; abel
  rw [e]
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_smul, norm_smul, hp, hp, Real.norm_of_nonneg (sub_nonneg.2 t.2.2),
    Real.norm_of_nonneg t.2.1]
  ring

/-- Inner points of a chord lie strictly inside the circle. -/
theorem norm_chord_lt (hjk : j ≠ k) {t : I} (h0 : t ≠ 0) (h1 : t ≠ 1) :
    ‖straightArc (centres p j) (centres p k) t‖ < 1 / 2 := by
  have ht0 : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 fun h => h0 (Subtype.ext h.symm)
  have ht1 : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 fun h => h1 (Subtype.ext h)
  have hne : 0 < Complex.normSq (centres p k - centres p j) :=
    Complex.normSq_pos.2 (sub_ne_zero.2 (centres_ne p hjk.symm))
  have hj := congrArg (· ^ 2) (hp j)
  have hk := congrArg (· ^ 2) (hp k)
  simp only [Complex.sq_norm, Complex.normSq_apply] at hj hk
  rw [← pow_lt_pow_iff_left₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 2) two_ne_zero,
    Complex.sq_norm, straightArc_apply, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, Complex.sub_re,
    Complex.sub_im, smul_eq_mul]
  rw [Complex.normSq_apply] at hne
  simp only [Complex.sub_re, Complex.sub_im] at hne
  nlinarith [mul_pos (mul_pos ht0 (sub_pos.2 ht1)) hne]

/-- A chord passes only through its ends. -/
theorem chord_ne (hjk : j ≠ k) {t : I} (h0 : t ≠ 0) (h1 : t ≠ 1) (l : Fin n) :
    straightArc (centres p j) (centres p k) t ≠ centres p l := fun e =>
  (hp.norm_chord_lt hjk h0 h1).ne (e ▸ hp l)

/-- A chord stops short of every other point before its end. -/
theorem chord_ne_of_ne_one (hjk : j ≠ k) {t : I} (h1 : t ≠ 1) (hl : l ≠ j) :
    straightArc (centres p j) (centres p k) t ≠ centres p l := by
  rcases eq_or_ne t 0 with rfl | h0
  · simpa [straightArc_apply] using (centres_ne p hl).symm
  · exact hp.chord_ne hjk h0 h1 l

end OnCircle

/-- The parameter `τ` cuts the chord close enough to its end: the circle around the end stays
off the other points and inside the disc. -/
def IsLassoAt (p : Fin n ↪ openDisc) (j k : Fin n) (τ : I) : Prop :=
  j ≠ k ∧ τ ≠ 1 ∧ ‖straightArc (centres p j) (centres p k) τ - centres p k‖ < 1 / 2 ∧
    ∀ l, l ≠ k →
      ‖straightArc (centres p j) (centres p k) τ - centres p k‖ < ‖centres p l - centres p k‖

/-- The distance from a point of a segment to its end. -/
theorem norm_straightArc_sub (b c : ℂ) (t : I) :
    ‖straightArc b c t - c‖ = (1 - (t : ℝ)) * ‖c - b‖ := by
  rw [straightArc_apply, show b + (t : ℝ) • (c - b) - c = ((t : ℝ) - 1) • (c - b) by
    rw [sub_smul, one_smul]; abel, norm_smul, Real.norm_of_nonpos (by linarith [t.2.2]), neg_sub]

/-- A later parameter is admissible too. -/
theorem IsLassoAt.mono {τ τ' : I} (h : IsLassoAt p j k τ) (hle : τ ≤ τ') (h1 : τ' ≠ 1) :
    IsLassoAt p j k τ' := by
  have hle' : (τ : ℝ) ≤ τ' := hle
  have hr : ‖straightArc (centres p j) (centres p k) τ' - centres p k‖ ≤
      ‖straightArc (centres p j) (centres p k) τ - centres p k‖ := by
    rw [norm_straightArc_sub, norm_straightArc_sub]
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  exact ⟨h.1, h1, hr.trans_lt h.2.2.1, fun l hl => hr.trans_lt (h.2.2.2 l hl)⟩

/-- The chord to a circle around its end, around it and back. -/
def lassoPath (p : Fin n ↪ openDisc) (j k : Fin n) (τ : I) :
    Path (centres p j) (centres p j) :=
  meridianPath (straightArc (centres p j) (centres p k)) (centres p k) τ
    (by simp [straightArc_apply])

/-- A lasso stays in a closed ball around the origin that holds the circle, off the other
points. -/
theorem IsLassoAt.lassoPath_mem {τ : I} (hp : OnCircle p) (h : IsLassoAt p j k τ) (t : I) :
    ‖lassoPath p j k τ t‖ < 1 ∧ lassoPath p j k τ t ∈ otherFree p j := by
  have hcirc : ∀ z ∈ sphere (centres p k)
      ‖straightArc (centres p j) (centres p k) τ - centres p k‖,
      ‖z‖ < 1 ∧ z ∈ otherFree p j := fun z hz => by
    rw [mem_sphere_iff_norm] at hz
    have hlt : ‖z‖ < 1 := by
      linarith [norm_le_norm_add_norm_sub' z (centres p k), hp k, h.2.2.1]
    refine ⟨hlt, mem_closedBall_zero_iff.2 hlt.le, ?_⟩
    rintro ⟨l, -, rfl⟩
    rcases eq_or_ne l k with rfl | hl
    · rw [sub_self, norm_zero, norm_straightArc_sub, zero_eq_mul, norm_eq_zero, sub_eq_zero,
        sub_eq_zero] at hz
      exact hz.elim (fun e => h.2.1 (Subtype.ext e.symm)) fun e => centres_ne p h.1.symm e
    · exact (h.2.2.2 l hl).ne hz.symm
  refine meridianCurve_mem (S := {z | ‖z‖ < 1 ∧ z ∈ otherFree p j}) (fun s hs => ?_) hcirc t.2
  have hlt := lt_of_le_of_lt (hp.norm_chord_le j k s) (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨hlt, mem_closedBall_zero_iff.2 hlt.le, ?_⟩
  rintro ⟨l, hl, e⟩
  exact hp.chord_ne_of_ne_one h.1 (fun e1 => h.2.1 (le_antisymm le_top (e1 ▸ hs))) hl e.symm

/-- Admissible parameters exist. -/
theorem exists_isLassoAt (p : Fin n ↪ openDisc) (hjk : j ≠ k) : ∃ τ, IsLassoAt p j k τ := by
  have h0 : Filter.Tendsto (fun x : ℝ => (1 - x) * ‖centres p k - centres p j‖)
      (nhdsWithin 1 (Iio 1)) (nhds 0) := by
    refine ((continuous_const.sub continuous_id).mul continuous_const).tendsto' _ _ ?_ |>.mono_left
      nhdsWithin_le_nhds
    simp
  have h1 : ∀ l, l ≠ k → ∀ᶠ x in nhdsWithin (1 : ℝ) (Iio 1),
      (1 - x) * ‖centres p k - centres p j‖ < ‖centres p l - centres p k‖ := fun l hl =>
    h0.eventually (eventually_lt_nhds (norm_pos_iff.2 (sub_ne_zero.2 (centres_ne p hl))))
  have h1' : ∀ᶠ x in nhdsWithin (1 : ℝ) (Iio 1), ∀ l, l ≠ k →
      (1 - x) * ‖centres p k - centres p j‖ < ‖centres p l - centres p k‖ :=
    Filter.eventually_all.2 fun l => by
      rcases eq_or_ne l k with rfl | hl
      · exact Filter.Eventually.of_forall fun _ h => absurd rfl h
      · exact (h1 l hl).mono fun _ h _ => h
  obtain ⟨x, ⟨⟨hx0, hx1⟩, hx2⟩, hx3⟩ := (((show ∀ᶠ x in nhdsWithin (1 : ℝ) (Iio 1), 0 ≤ x ∧ x < 1
      from (eventually_ge_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds |>.and
        eventually_mem_nhdsWithin).and
      (h0.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)))).and h1').exists
  refine ⟨⟨x, hx0, hx1.le⟩, hjk, fun e => hx1.ne (congrArg Subtype.val e), ?_, fun l hl => ?_⟩
  · rw [norm_straightArc_sub]; exact hx2
  · rw [norm_straightArc_sub]; exact hx3 l hl

/-- Lassos with admissible parameters are homotopic. -/
theorem IsLassoAt.lassoPath_homotopicIn {τ τ' : I} (hp : OnCircle p) (h : IsLassoAt p j k τ)
    (hle : τ ≤ τ') (h1 : τ' ≠ 1) :
    (lassoPath p j k τ).HomotopicIn (otherFree p j) (lassoPath p j k τ') := by
  let ρ : C(I, I) := ⟨fun u => Icc.convexComb τ τ' u, by fun_prop⟩
  have hρ : ∀ u, τ ≤ ρ u ∧ ρ u ≤ τ' := fun u => by
    have hle' : (τ : ℝ) ≤ τ' := hle
    constructor <;> rw [← Subtype.coe_le_coe] <;>
      simp only [ρ, ContinuousMap.coe_mk, Icc.coe_convexComb] <;> nlinarith [u.2.1, u.2.2]
  have := Plane.meridianPath_homotopicIn (b := centres p j) (S := otherFree p j)
    (fun _ => straightArc (centres p j) (centres p k))
    ((straightArc (centres p j) (centres p k)).continuous.comp continuous_snd)
    (ContinuousMap.const I (centres p k)) ρ (fun _ => by simp [straightArc_apply])
    fun u t => ((h.mono (hρ u).1 fun e =>
      h1 (le_antisymm le_top (e ▸ (hρ u).2))).lassoPath_mem hp t).2
  simpa [ρ, lassoPath] using this

/-- A meridian is null-homotopic in a set that holds the arc and the disc around its end. -/
theorem meridianPath_homotopicIn_refl {b : ℂ} {S : Set ℂ} {a : C(I, ℂ)} {τ : I} (ha : a 0 = b)
    (harc : ∀ s, a s ∈ S) (hball : closedBall (a 1) ‖a τ - a 1‖ ⊆ S)
    (hrest : ∀ s, τ ≤ s → ‖a s - a 1‖ ≤ ‖a τ - a 1‖) :
    (meridianPath a (a 1) τ ha).HomotopicIn S (Path.refl b) := by
  let ρ : C(I, I) := ⟨fun u => Icc.convexComb τ 1 u, by fun_prop⟩
  have hρ : ∀ u, τ ≤ ρ u := fun u => by
    rw [← Subtype.coe_le_coe]
    simp only [ρ, ContinuousMap.coe_mk, Icc.coe_convexComb, Icc.coe_one]
    nlinarith [u.2.1, τ.2.2]
  have h1 := Plane.meridianPath_homotopicIn (S := S) (fun _ => a)
    (a.continuous.comp continuous_snd) (ContinuousMap.const I (a 1)) ρ (fun _ => ha) fun u t =>
      meridianCurve_mem (fun s _ => harc s) (fun z hz => hball (by
        rw [mem_sphere_iff_norm] at hz
        exact mem_closedBall_iff_norm.2 (hz.trans_le (hrest _ (hρ u))))) t.2
  let A : I → C(I, ℂ) := fun u => a.comp ⟨fun s => s * unitInterval.symm u, by fun_prop⟩
  have hA : ∀ u, A u 0 = b := fun u => by simp [A, ha]
  have h2 := Plane.meridianPath_homotopicIn (S := S) A
    (a.continuous.comp (by fun_prop : Continuous fun w : I × I => w.2 * unitInterval.symm w.1))
    ⟨fun u => a (unitInterval.symm u), by fun_prop⟩ (ContinuousMap.const I 1) hA fun u t => by
      refine meridianCurve_mem (a := A u) (fun s _ => harc _) (fun z hz => ?_) t.2
      have h : z = a (unitInterval.symm u) := by simpa [A, sub_eq_zero] using hz
      exact h ▸ harc _
  have e1 : meridianPath a (a 1) (ρ 1) ha =
      meridianPath (A 0) (a (unitInterval.symm 0)) 1 (hA 0) := by
    have e : A 0 = a := ContinuousMap.ext fun s => by simp [A]
    exact Path.ext (funext fun t => by simp [Plane.meridianPath_apply, e, ρ])
  have e2 : meridianPath (A 1) (a (unitInterval.symm 1)) 1 (hA 1) = Path.refl b :=
    Path.ext (funext fun t => by simp [Plane.meridianPath_apply, meridianCurve, A, ha])
  rw [← e2]
  refine Path.HomotopicIn.trans ?_ h2
  show Path.HomotopicIn _ _ (meridianPath (A 0) (a (unitInterval.symm 0)) 1 (hA 0))
  rw [← e1]
  simpa [ρ] using h1

open scoped Classical in
/-- The class in which the `j`-th strand runs along the chord, once around the `k`-th point and
back; it is one off the circle and for `j = k`. -/
def gen (p : Fin n ↪ openDisc) (j k : Fin n) : ConfigClass p :=
  if h : OnCircle p ∧ ∃ τ, IsLassoAt p j k τ then
    loopConfigClass j (lassoPath p j k h.2.choose)
      fun t => (h.2.choose_spec.lassoPath_mem h.1 t).2
  else 1

/-- The class does not depend on the admissible parameter. -/
theorem gen_eq (hp : OnCircle p) {τ : I} (h : IsLassoAt p j k τ) :
    gen p j k = loopConfigClass j (lassoPath p j k τ) fun t => (h.lassoPath_mem hp t).2 := by
  have hh : OnCircle p ∧ ∃ τ, IsLassoAt p j k τ := ⟨hp, τ, h⟩
  rw [gen, dif_pos hh]
  rcases le_total hh.2.choose τ with hle | hle
  · exact loopConfigClass_congr (hh.2.choose_spec.lassoPath_homotopicIn hp hle h.2.1)
  · exact (loopConfigClass_congr (h.lassoPath_homotopicIn hp hle hh.2.choose_spec.2.1)).symm

/-- Restriction carries a generator to the generator of the kept indices. -/
theorem restrictHom_gen (hp : OnCircle p) (f : Fin m ↪ Fin n) {j k : Fin m} (hjk : j ≠ k) :
    restrictHom f (gen p (f j) (f k)) = gen (f.trans p) j k := by
  obtain ⟨τ, h⟩ := exists_isLassoAt p (f.injective.ne hjk)
  have h' : IsLassoAt (f.trans p) j k τ :=
    ⟨hjk, h.2.1, h.2.2.1, fun l hl => h.2.2.2 (f l) (f.injective.ne hl)⟩
  rw [gen_eq hp h, gen_eq (hp.trans f) h']
  exact restrictHom_loopConfigClass f rfl _ _ _ _ fun _ => rfl

/-- Restriction kills a generator whose strand or point is left out. -/
theorem restrictHom_gen_eq_one (hp : OnCircle p) (f : Fin m ↪ Fin n) (hjk : j ≠ k)
    (h : j ∉ range f ∨ k ∉ range f) : restrictHom f (gen p j k) = 1 := by
  obtain ⟨τ, hτ⟩ := exists_isLassoAt p hjk
  rw [gen_eq hp hτ]
  by_cases hj : j ∈ range f
  swap
  · exact restrictHom_loopConfigClass_eq_one f hj _ _
  obtain ⟨j', rfl⟩ := hj
  have hk : k ∉ range f := h.resolve_left (not_not.2 ⟨j', rfl⟩)
  have hfl : ∀ l, f l ≠ k := fun l e => hk ⟨l, e⟩
  set a := straightArc (centres p (f j')) (centres p k) with ha
  have ha1 : a 1 = centres p k := by simp [ha, straightArc_apply]
  have harc : ∀ s, a s ∈ otherFree (f.trans p) j' := fun s => by
    refine ⟨mem_closedBall_zero_iff.2 ((hp.norm_chord_le _ _ s).trans (by norm_num)), ?_⟩
    rintro ⟨l, hl, e⟩
    replace e : centres p (f l) = a s := e
    rcases eq_or_ne s 1 with rfl | hs
    · exact centres_ne p (hfl l) (e.trans ha1)
    · exact hp.chord_ne_of_ne_one hjk hs (f.injective.ne hl) e.symm
  have hball : closedBall (a 1) ‖a τ - a 1‖ ⊆ otherFree (f.trans p) j' := fun z hz => by
    rw [mem_closedBall_iff_norm, ha1] at hz
    refine ⟨mem_closedBall_zero_iff.2 ?_, ?_⟩
    · linarith [norm_le_norm_add_norm_sub' z (centres p k), hp k, hτ.2.2.1]
    · rintro ⟨l, -, rfl⟩
      exact (hτ.2.2.2 _ (hfl l)).not_ge hz
  have hrest : ∀ s, τ ≤ s → ‖a s - a 1‖ ≤ ‖a τ - a 1‖ := fun s hs => by
    rw [ha1, norm_straightArc_sub, norm_straightArc_sub]
    exact mul_le_mul_of_nonneg_right (sub_le_sub_left (Subtype.coe_le_coe.2 hs) 1) (norm_nonneg _)
  have h3 : (lassoPath p (f j') k τ).HomotopicIn (otherFree (f.trans p) j')
      (Path.refl (centres p (f j'))) := by
    simpa [lassoPath, ha, straightArc_apply] using
      meridianPath_homotopicIn_refl (by simp [ha, straightArc_apply]) harc hball hrest
  exact (restrictHom_loopConfigClass f rfl _ _ (lassoPath p (f j') k τ) h3.mem_left
    fun t => rfl).trans ((loopConfigClass_congr h3).trans (loopConfigClass_refl j' _))

/-- Restriction to the other strands kills the generators through a strand. -/
theorem notMem_range_succAboveEmb (i : Fin (n + 1)) : i ∉ range i.succAboveEmb :=
  fun ⟨l, hl⟩ => Fin.succAbove_ne i l hl

section Retract

variable {p : Fin (n + 1) ↪ openDisc} {i j k : Fin (n + 1)}

/-- The radial retraction fixes the generators away from its strand. -/
theorem retract_gen (hp : OnCircle p) (hjk : j ≠ k) (hij : i ≠ j) (hik : i ≠ k) :
    retract (hp.isEscapeArc_radialArc i) (gen p j k) = gen p j k := by
  obtain ⟨τ, h⟩ := exists_isLassoAt p hjk
  rw [gen_eq hp h]
  refine retract_loopConfigClass _ hij.symm _ _ fun t => ⟨(h.lassoPath_mem hp t).1, ?_⟩
  refine meridianCurve_mem (S := (range (radialArc (centres p i)))ᶜ) (fun s hs => ?_)
    (fun z hz => ?_) t.2
  · rintro ⟨u, hu⟩
    rcases eq_or_ne s 0 with rfl | h0
    · have := norm_sub_le_norm_radialArc_sub ((hp i).trans (hp j).symm) u
      rw [hu] at this
      simp [straightArc_apply] at this
      exact centres_ne p hij (sub_eq_zero.1 this)
    · have := hp.norm_chord_lt hjk h0 fun e => h.2.1 (le_antisymm le_top (e ▸ hs))
      rw [← hu, radialArc_apply, norm_smul, hp, Real.norm_of_nonneg (by linarith [u.2.1])] at this
      nlinarith [u.2.1]
  · rintro ⟨u, rfl⟩
    rw [mem_sphere_iff_norm] at hz
    exact (h.2.2.2 i hik).not_ge
      (hz ▸ norm_sub_le_norm_radialArc_sub ((hp i).trans (hp k).symm) u)

/-- The radial retraction kills the generators through its strand. -/
theorem retract_gen_eq_one (hp : OnCircle p) (hjk : j ≠ k) (h : i = j ∨ i = k) :
    retract (hp.isEscapeArc_radialArc i) (gen p j k) = 1 := by
  rw [retract, MonoidHom.comp_apply, restrictHom_gen_eq_one hp _ hjk, map_one]
  rcases h with rfl | rfl
  · exact Or.inl (notMem_range_succAboveEmb i)
  · exact Or.inr (notMem_range_succAboveEmb i)

end Retract

end LinkHomotopy

end
