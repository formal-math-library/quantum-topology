/-
The sides of a face of a bent surface follow one another.
-/
import Canon.Lemmas.Hyperbolic.IsometryExtension
import Canon.Lemmas.Hyperbolic.Reflection.PlanesAtPoint
import Canon.Lemmas.Kleinian.Gluing.Pairing.CellComparable
import Canon.Lemmas.Kleinian.Gluing.Pairing.Flags

/-!
# The sides of a face in a row

On a face with a centre, a segment between interior points of two sides that misses the centre is
pushed away from the centre until it leaves the face.  Where it leaves it meets a side, two sides
at a time only at their common corner, and nearby points leave through the same sides.  So any two
sides are joined by a row of sides in which neighbours meet.

## Main definitions and results

* `Kleinian.Gluing.Pairing.OnFace`, `Kleinian.Gluing.Pairing.Meets`: points of a face, sides
  that meet.
* `Kleinian.Gluing.Pairing.eventually_pos_near_corner`: near a corner only its two sides are close.
* `Kleinian.Gluing.Pairing.IsFrame.reflTransGen_meets`: the sides of a face follow one another.
-/

open Set Filter Topology
open Hyperbolic Hyperbolic.UpperHalfSpace

noncomputable section

namespace Kleinian.Gluing.Pairing

variable {ι : Type*} {P : RightAngledWalls ι} {A : Set ι} {C : ι → Fin 4 → ℝ}

/-- A future causal vector of the chamber on the plane of `n`. -/
def OnFace (P : RightAngledWalls ι) (n : ι) (p : Fin 4 → ℝ) : Prop :=
  0 < p 0 ∧ lorentz p p ≤ 0 ∧ (∀ i, 0 ≤ lorentz (P.wall i).normalVector p) ∧
    lorentz (P.wall n).normalVector p = 0

/-- Two sides of the face of `n` have a point in common. -/
def Meets (P : RightAngledWalls ι) (n a b : ι) : Prop :=
  IsOrth P n a ∧ IsOrth P n b ∧ ∃ p, OnFace P n p ∧ lorentz (P.wall a).normalVector p = 0 ∧
    lorentz (P.wall b).normalVector p = 0

/-- At a corner at infinity, where two neighbours `a`, `b` of `n` are tangent, no third
neighbour of `n` comes near: its product with the vectors of the plane of `n` close to the corner
is positive. -/
theorem eventually_pos_near_corner {n a b : ι} (hna : IsOrth P n a)
    (hab : (P.wall a).inner (P.wall b) = -1) {p : Fin 4 → ℝ} (hp : lorentz p p = 0)
    (hp0 : 0 < p 0) (hn : lorentz (P.wall n).normalVector p = 0)
    (ha : lorentz (P.wall a).normalVector p = 0) (hb : lorentz (P.wall b).normalVector p = 0) :
    ∀ᶠ X in 𝓝 p, lorentz (P.wall n).normalVector X = 0 → ∀ x, IsOrth P n x → x ≠ a → x ≠ b →
      0 < lorentz (P.wall x).normalVector X := by
  set ν := fun i => (P.wall i).normalVector
  have hin : ∀ i j, lorentz (ν i) (ν j) = (P.wall i).inner (P.wall j) := fun i j =>
    (Wall.inner_eq_lorentz _ _).symm
  have h1 : ∀ i, lorentz (ν i) (ν i) = 1 := fun i => Wall.lorentz_normalVector_self _
  have hna' : lorentz (ν n) (ν a) = 0 := (hin n a).trans hna
  -- a timelike direction on the line of `n` and `a`
  set o := toHyperboloid P.base
  set Z := o - lorentz (ν n) o • ν n - lorentz (ν a) o • ν a with hZ
  have hZn : lorentz (ν n) Z = 0 := by simp [hZ, h1, hna']
  have hZa : lorentz (ν a) Z = 0 := by simp [hZ, h1, lorentz_comm (ν a) (ν n), hna']
  have hZp : lorentz Z p < 0 := by
    simpa [hZ, show lorentz (ν n) p = 0 from hn, show lorentz (ν a) p = 0 from ha] using
      lorentz_toHyperboloid_neg (x := P.base) hp hp0
  have hli : LinearIndependent ℝ ![ν n, ν a, p, Z] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hg
    have e₁ : g 0 = 0 := by
      have := congrArg (lorentz (ν n)) hg
      simpa [ν, hna', h1, hn, hZn] using this
    have e₂ : g 1 = 0 := by
      have := congrArg (lorentz (ν a)) hg
      simpa [ν, lorentz_comm (ν a) (ν n), hna', h1, ha, hZa] using this
    have e₄ : g 3 = 0 := by
      have := congrArg (lorentz p) hg
      simp only [map_add, map_smul, map_zero, smul_eq_mul, e₁, e₂, hp, zero_mul, mul_zero,
        zero_add, lorentz_comm p Z] at this
      exact (mul_eq_zero.1 this).resolve_right hZp.ne
    have e₃ : g 2 = 0 := by
      have := congrFun hg 0
      simp [e₁, e₂, e₄] at this
      exact this.resolve_right hp0.ne'
    intro i
    fin_cases i <;> assumption
  -- the sum of the normals of the tangent planes is a negative multiple of the corner
  set u := ν a + ν b
  have hu : lorentz u u = 0 := by
    simp only [u, map_add, LinearMap.add_apply, hin, Wall.inner_self,
      Wall.inner_comm (P.wall b) (P.wall a), hab]
    norm_num
  have hup : lorentz u p = 0 := by simp [u, ν, ha, hb]
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, u = μ • p := ⟨_,
    eq_smul_of_lorentz_eq_zero hp.le hp0 hu.le (by rw [lorentz_comm]; exact hup)⟩
  have hμ0 : μ < 0 := by
    have hq := add_pos (P.value_base_pos a) (P.value_base_pos b)
    rw [Wall.value_eq_lorentz, Wall.value_eq_lorentz] at hq
    have e := congrArg (fun v => lorentz v (toHyperboloid P.base)) hμ
    simp only [u, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      ν] at e
    have h : lorentz p (toHyperboloid P.base) < 0 := by
      have h := lorentz_toHyperboloid_neg (x := P.base) hp hp0
      first | exact h | rwa [lorentz_comm]
    exact ((pos_and_pos_or_neg_and_neg_of_mul_pos
      (show 0 < μ * lorentz p (toHyperboloid P.base) by linarith)).resolve_left
        fun h' => h'.2.not_gt h).1
  set m := -μ with hm_def
  have hm : 0 < m := neg_pos.2 hμ0
  set K := (2 * m ^ 2 + |lorentz Z Z| / lorentz Z p ^ 2) / 2 with hK
  -- near the corner
  have hev : ∀ᶠ X in 𝓝 p, m * |lorentz (ν a) X| + K * |lorentz p X| +
      |lorentz Z X / lorentz Z p - 1| < 1 := by
    refine ContinuousAt.eventually_lt ?_ continuousAt_const (by simp [ν, ha, hp, hZp.ne])
    have hc : ∀ w, Continuous fun X => lorentz w X := fun w =>
      LinearMap.continuous_of_finiteDimensional _
    fun_prop
  filter_upwards [hev] with X hX hXn x hnx hxa hxb
  have hle : ∀ {i}, x ≠ i → lorentz (ν x) (ν i) = 0 ∨ lorentz (ν x) (ν i) ≤ -1 := fun h => by
    rw [hin]
    exact P.inner_eq_zero_or_le _ _ h
  have hxn : lorentz (ν x) (ν n) = 0 := (hin x n).trans hnx.symm
  set y := lorentz (ν x) (ν a) with hy
  set δ := lorentz (ν x) p / lorentz Z p with hδ_def
  have hδ : δ * lorentz Z p = lorentz (ν x) p := div_mul_cancel₀ _ hZp.ne
  -- the coordinates of `x`
  set w := ν x - y • ν a - δ • Z with hw
  set γ := lorentz w Z / lorentz p Z
  have hwγ : γ * lorentz p Z = lorentz w Z :=
    div_mul_cancel₀ _ (by rw [lorentz_comm]; exact hZp.ne)
  have hx : ν x = y • ν a + γ • p + δ • Z := by
    have : w - γ • p = 0 := eq_zero_of_lorentz_eq_zero hli fun i => by
      simp only [hw, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Fin.reduceFinMk]
      · rw [hxn, lorentz_comm (ν a) (ν n), hna', lorentz_comm Z (ν n), hZn, lorentz_comm p (ν n),
          hn]
        ring
      · rw [← hy, h1, lorentz_comm Z (ν a), hZa, lorentz_comm p (ν a), ha]
        ring
      · rw [show lorentz (ν a) p = 0 from ha, hp]
        linarith
      · rw [show lorentz (ν a) Z = 0 from hZa]
        simp only [hw, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
          show lorentz (ν a) Z = 0 from hZa] at hwγ
        linarith
    rw [sub_eq_zero] at this
    rw [add_assoc, add_comm (γ • p), ← this, hw]
    abel
  have hnorm : 1 = y ^ 2 + 2 * γ * lorentz (ν x) p + δ ^ 2 * lorentz Z Z := by
    have := congrArg (fun v => lorentz v v) hx
    simp only [h1, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hp, show lorentz (ν a) p = 0 from ha, show lorentz (ν a) Z = 0 from hZa,
      lorentz_comm p (ν a), lorentz_comm Z (ν a), lorentz_comm p Z] at this
    linear_combination this + 2 * γ * hδ
  set E := lorentz (ν x) p
  have hxp : m * E = -(y + lorentz (ν x) (ν b)) := by
    have := congrArg (lorentz (ν x)) hμ
    simp only [u, map_add, map_smul, smul_eq_mul] at this
    rw [hy, this, hm_def, neg_mul]
  -- a third neighbour is orthogonal to at most one of `a`, `b`
  have hsum : y + lorentz (ν x) (ν b) ≤ -1 := by
    rcases hle hxa with e₁ | e₁ <;> rcases hle hxb with e₂ | e₂
    · exfalso
      rw [hy, e₁, e₂, add_zero, neg_zero, mul_eq_zero] at hxp
      have hE := hxp.resolve_left hm.ne'
      rw [show y = 0 from e₁, show δ = 0 by rw [hδ_def, hE, zero_div], hE] at hnorm
      norm_num at hnorm
    all_goals linarith
  have hyb : y ≤ 0 ∧ lorentz (ν x) (ν b) ≤ 0 :=
    ⟨(hle hxa).elim le_of_eq fun h => h.trans (by norm_num),
      (hle hxb).elim le_of_eq fun h => h.trans (by norm_num)⟩
  have hmE : 1 ≤ m * E := by linarith
  have hE : 0 < E := pos_of_mul_pos_right (lt_of_lt_of_le one_pos hmE) hm.le
  have hy2 : |y| ≤ m * E := abs_le.2 ⟨by linarith [hyb.2], by linarith [hyb.1]⟩
  have hγ : |γ| ≤ K * E := by
    have hk : 2 * |γ| * E ≤ 2 * (m * E) ^ 2 + E ^ 2 * (|lorentz Z Z| / lorentz Z p ^ 2) := by
      have e : 2 * |γ| * E = |1 - y ^ 2 - δ ^ 2 * lorentz Z Z| := by
        rw [show 1 - y ^ 2 - δ ^ 2 * lorentz Z Z = 2 * γ * E by linarith, abs_mul, abs_mul,
          abs_two, abs_of_pos hE]
      rw [e]
      refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans ?_) (le_of_eq ?_))
      · rw [abs_one, abs_of_nonneg (sq_nonneg y), ← sq_abs y]
        linarith [pow_le_pow_left₀ (abs_nonneg y) hy2 2, one_le_pow₀ hmE (n := 2)]
      · rw [abs_mul, abs_of_nonneg (sq_nonneg δ), hδ_def, div_pow]
        ring
    refine le_of_mul_le_mul_right ?_ (mul_pos two_pos hE)
    rw [hK]
    linarith
  have hXx : lorentz (ν x) X =
      y * lorentz (ν a) X + γ * lorentz p X + E * (lorentz Z X / lorentz Z p) := by
    have := congrArg (fun v => lorentz v X) hx
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at this
    rw [this, hδ_def]
    ring
  have hb₁ : |y * lorentz (ν a) X| ≤ E * (m * |lorentz (ν a) X|) := by
    rw [abs_mul, ← mul_assoc, mul_comm E]
    exact mul_le_mul_of_nonneg_right hy2 (abs_nonneg _)
  have hb₂ : |γ * lorentz p X| ≤ E * (K * |lorentz p X|) := by
    rw [abs_mul, ← mul_assoc, mul_comm E]
    exact mul_le_mul_of_nonneg_right hγ (abs_nonneg _)
  show 0 < lorentz (ν x) X
  rw [hXx]
  linarith [(abs_le.1 hb₁).1, (abs_le.1 hb₂).1, mul_lt_mul_of_pos_left hX hE,
    mul_le_mul_of_nonneg_left (abs_le.1 (le_refl |lorentz Z X / lorentz Z p - 1|)).1 hE.le]

/-- Near a timelike point of a face that is on no side every vector of its plane is on the
face. -/
theorem eventually_onFace (hP : P.IsLocallyFinite) {n : ι} {p : Fin 4 → ℝ} (hp : lorentz p p < 0)
    (hp0 : 0 < p 0) (hpos : ∀ i, i ≠ n → 0 < lorentz (P.wall i).normalVector p) :
    ∀ᶠ X in 𝓝 p, lorentz (P.wall n).normalVector X = 0 → OnFace P n X := by
  obtain ⟨U, hU, hfin⟩ := RightAngledWalls.exists_finite_nonpos hP hp hp0
  have hc : ∀ i, Continuous fun X => lorentz (P.wall i).normalVector X := fun i =>
    LinearMap.continuous_of_finiteDimensional _
  have hl : Continuous fun X : Fin 4 → ℝ => lorentz X X := by
    simp only [lorentz_apply]; fun_prop
  filter_upwards [hU, (hfin.sdiff (t := {n})).eventually_all.2 fun i hi =>
      (hc i).continuousAt.eventually_const_lt (hpos i hi.2),
    (continuous_apply 0).continuousAt.eventually_const_lt hp0,
    hl.continuousAt.eventually_lt_const hp] with X hX hS h0 hXX hn
  refine ⟨h0, hXX.le, fun i => ?_, hn⟩
  rcases eq_or_ne i n with rfl | hi
  · exact hn.ge
  by_contra h
  exact h (hS i ⟨⟨X, hX, (not_le.1 h).le⟩, hi⟩).le

namespace IsFrame

variable (h : IsFrame P A C) {n : ι} (hn : n ∈ A)
include h hn

/-- A point of a face pushed away from the centre gets no further than a side. -/
theorem le_of_onFace_of_eq_zero {v : Fin 4 → ℝ} {s t : ℝ} {a : ι} (ha : IsOrth P n a)
    (hs : OnFace P n (v - s • C n))
    (ht : lorentz (P.wall a).normalVector (v - t • C n) = 0) : s ≤ t := by
  have h₁ := hs.2.2.1 a
  simp only [map_sub, map_smul, smul_eq_mul] at h₁ ht
  nlinarith [h.centre_pos n hn a ha]

/-- **The exit.** A point of a face other than its centre, pushed away from the centre, leaves the
face through a side. -/
theorem exists_exit {v : Fin 4 → ℝ} (hv : OnFace P n v) (hne : ∀ c : ℝ, v ≠ c • C n) :
    ∃ t : ℝ, 0 ≤ t ∧ OnFace P n (v - t • C n) ∧
      ∃ a, IsOrth P n a ∧ lorentz (P.wall a).normalVector (v - t • C n) = 0 := by
  set T := {t : ℝ | 0 ≤ t ∧ 0 ≤ (v - t • C n) 0 ∧ lorentz (v - t • C n) (v - t • C n) ≤ 0 ∧
    ∀ i, 0 ≤ lorentz (P.wall i).normalVector (v - t • C n)}
  have h0 : (0 : ℝ) ∈ T := ⟨le_rfl, by simpa using hv.1.le, by simpa using hv.2.1,
    by simpa using hv.2.2.1⟩
  have hC := (h.centre_future n hn).1
  have hbdd : BddAbove T := ⟨v 0 / C n 0, fun t ht => by
    have := ht.2.1
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [le_div_iff₀ hC]
    linarith⟩
  have hclosed : IsClosed T := by
    have hc : Continuous fun t : ℝ => v - t • C n := by fun_prop
    have hl : Continuous fun X : Fin 4 → ℝ => lorentz X X := by
      simp only [lorentz_apply]; fun_prop
    refine (isClosed_le continuous_const continuous_id).inter
      ((isClosed_le continuous_const ((continuous_apply 0).comp hc)).inter
        ((isClosed_le (hl.comp hc) continuous_const).inter ?_))
    show IsClosed {t : ℝ | ∀ i, 0 ≤ lorentz (P.wall i).normalVector (v - t • C n)}
    simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const
      ((LinearMap.continuous_of_finiteDimensional _).comp hc)
  obtain ⟨ht, hp0, hpp, hpi⟩ := hclosed.csSup_mem ⟨0, h0⟩ hbdd
  set t := sSup T
  set p := v - t • C n
  have hp0' : 0 < p 0 := by
    refine hp0.lt_of_ne' fun he => hne t (sub_eq_zero.1 (show p = 0 from ?_))
    rw [lorentz_apply, he] at hpp
    funext i
    fin_cases i
    · exact he
    all_goals simp; nlinarith [sq_nonneg (p 1), sq_nonneg (p 2), sq_nonneg (p 3)]
  have hpn : lorentz (P.wall n).normalVector p = 0 := by
    simp [p, hv.2.2.2, h.centre_eq_zero n hn]
  refine ⟨t, ht, ⟨hp0', hpp, hpi, hpn⟩, ?_⟩
  rcases hpp.eq_or_lt with hnull | htime
  · obtain ⟨c, hc, hpc⟩ := exists_smul_nullLift hnull hp0'
    have hq : ∀ i, lorentz (P.wall i).normalVector p =
        c / 2 * (P.wall i).idealValue (nullPoint p) := fun i => by
      conv_lhs => rw [hpc]
      rw [Wall.idealValue_eq_lorentz, map_smul, smul_eq_mul]
      ring
    rcases h.ideal_cases n hn (nullPoint p) (fun i => by
      have := hpi i
      rw [hq] at this
      exact (mul_nonneg_iff_of_pos_left (by positivity)).1 this) (by
      have := hpn
      rw [hq] at this
      exact (mul_eq_zero.1 this).resolve_left (by positivity)) with
      ⟨a, -, ha, -, -, ha', -⟩ | ⟨d, -, hd⟩
    · exact ⟨a, ha, by rw [hq, ha', mul_zero]⟩
    · refine absurd ?_ (hne (t + c * d))
      rw [hd, smul_smul] at hpc
      rw [add_smul, ← hpc]
      simp [p]
  · by_contra hno
    have hpos : ∀ i, i ≠ n → 0 < lorentz (P.wall i).normalVector p := fun i hi =>
      (hpi i).lt_of_ne' fun hz => hno ⟨i, inner_eq_zero_of_feet htime hp0' hi.symm hpn hz, hz⟩
    have hc : ContinuousAt (fun s : ℝ => v - s • C n) t := by fun_prop
    have hev := hc.eventually (eventually_onFace h.locallyFinite htime hp0' hpos)
    obtain ⟨s, hs, hts⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi t))).exists
    have := hs (by simp [hv.2.2.2, h.centre_eq_zero n hn])
    exact (le_csSup hbdd ⟨ht.trans (le_of_lt hts), this.1.le, this.2.1, this.2.2.1⟩).not_gt hts

/-- **The sides of a face follow one another.** Two sides with interior points whose segment
misses the centre are joined by sides meeting one another. -/
theorem reflTransGen_meets {a b : ι} (ha : IsOrth P n a) (hb : IsOrth P n b) {v w : Fin 4 → ℝ}
    (hv : OnFace P n v) (hvv : lorentz v v < 0) (hva : lorentz (P.wall a).normalVector v = 0)
    (hw : OnFace P n w) (hww : lorentz w w < 0) (hwb : lorentz (P.wall b).normalVector w = 0)
    (hne : ∀ x y : ℝ, C n ≠ x • v + y • w) : Relation.ReflTransGen (Meets P n) a b := by
  set f : unitInterval → Fin 4 → ℝ := fun r => (1 - (r : ℝ)) • v + (r : ℝ) • w
  have hf : ∀ r : unitInterval, OnFace P n (f r) ∧ lorentz (f r) (f r) < 0 ∧
      ∀ c : ℝ, f r ≠ c • C n := by
    intro r
    have hr0 : (0 : ℝ) ≤ r := r.2.1
    have hr1 : (r : ℝ) ≤ 1 := r.2.2
    have hvw := lorentz_nonpos_of_future hv.2.1 hv.1.le hw.2.1 hw.1.le
    have hlt : lorentz (f r) (f r) < 0 := by
      simp only [f, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        lorentz_comm w v]
      rcases hr1.eq_or_lt with e | hr
      · simp [e, hww]
      · nlinarith [mul_pos (sub_pos.2 hr) (sub_pos.2 hr), mul_nonneg (sub_nonneg.2 hr1) hr0,
          mul_nonneg hr0 hr0]
    refine ⟨⟨?_, hlt.le, fun i => ?_, by simp [f, hv.2.2.2, hw.2.2.2]⟩, hlt, fun c hc => ?_⟩
    · simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rcases hr1.eq_or_lt with e | hr
      · simpa [e] using hw.1
      · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 hr) hv.1) (mul_nonneg hr0 hw.1.le)
    · simp only [f, map_add, map_smul, smul_eq_mul]
      exact add_nonneg (mul_nonneg (sub_nonneg.2 hr1) (hv.2.2.1 i))
        (mul_nonneg hr0 (hw.2.2.1 i))
    · rcases eq_or_ne c 0 with rfl | hc0
      · rw [zero_smul] at hc
        simp [hc] at hlt
      · refine hne (c⁻¹ * (1 - r)) (c⁻¹ * r) ?_
        rw [mul_smul, mul_smul, ← smul_add,
          show (1 - (r : ℝ)) • v + (r : ℝ) • w = c • C n from hc, inv_smul_smul₀ hc0]
  choose t ht0 htf a' ha' hza' using fun r : unitInterval =>
    h.exists_exit hn (hf r).1 (hf r).2.2
  have hcf : Continuous fun r : unitInterval => f r := by fun_prop
  have hclin : ∀ i, Continuous fun X => lorentz (P.wall i).normalVector X := fun i =>
    LinearMap.continuous_of_finiteDimensional _
  -- the exit moves continuously
  have ht : Continuous t := by
    refine continuous_iff_continuousAt.2 fun r => tendsto_order.2 ⟨fun s hs => ?_, fun s hs => ?_⟩
    · rcases lt_or_ge s 0 with hs0 | hs0
      · exact Eventually.of_forall fun r' => hs0.trans_le (ht0 r')
      obtain ⟨s', hss', hs'⟩ := exists_between hs
      have hs'0 : 0 < s' := hs0.trans_lt hss'
      have htpos : 0 < t r := hs'0.trans hs'
      have hq : ∀ i, lorentz (P.wall i).normalVector (f r - s' • C n) =
          (1 - s' / t r) * lorentz (P.wall i).normalVector (f r) +
            s' / t r * lorentz (P.wall i).normalVector (f r - t r • C n) := fun i => by
        simp only [map_sub, map_smul, smul_eq_mul]
        field_simp
        ring
      have hk : 0 < 1 - s' / t r := sub_pos.2 ((div_lt_one htpos).2 hs')
      have hk' : 0 < s' / t r := div_pos hs'0 htpos
      have hq' : f r - s' • C n = (1 - s' / t r) • f r + (s' / t r) • (f r - t r • C n) := by
        rw [smul_sub, smul_smul, div_mul_cancel₀ _ htpos.ne', ← add_sub_assoc, ← add_smul,
          sub_add_cancel, one_smul]
      have htime : lorentz (f r - s' • C n) (f r - s' • C n) < 0 := by
        rw [hq']
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          lorentz_comm (f r - t r • C n) (f r)]
        have h₁ := lorentz_nonpos_of_future (hf r).1.2.1 (hf r).1.1.le (htf r).2.1 (htf r).1.le
        nlinarith [mul_neg_of_pos_of_neg (mul_pos hk hk) (hf r).2.1,
          mul_nonpos_of_nonneg_of_nonpos (mul_pos hk hk').le h₁,
          mul_nonpos_of_nonneg_of_nonpos (mul_pos hk' hk').le (htf r).2.1]
      have hpos : ∀ i, i ≠ n → 0 < lorentz (P.wall i).normalVector (f r - s' • C n) := by
        intro i hi
        rw [hq]
        rcases ((hf r).1.2.2.1 i).eq_or_lt with hz | hz
        · have hin := inner_eq_zero_of_feet (hf r).2.1 (hf r).1.1 hi.symm (hf r).1.2.2.2 hz.symm
          have hzC := h.centre_pos n hn i hin
          have := (htf r).2.2.1 i
          rw [map_sub, map_smul, ← hz, smul_eq_mul] at this
          nlinarith
        · exact add_pos_of_pos_of_nonneg (mul_pos hk hz) (mul_nonneg hk'.le ((htf r).2.2.1 i))
      have h0' : 0 < (f r - s' • C n) 0 := by
        rw [hq']
        exact add_pos (mul_pos hk (hf r).1.1) (mul_pos hk' (htf r).1)
      have hev := (hcf.sub continuous_const (g := fun _ => s' • C n)).continuousAt.eventually
        (eventually_onFace h.locallyFinite htime h0' hpos)
      filter_upwards [hev] with r' hr'
      exact hss'.trans_le (h.le_of_onFace_of_eq_zero hn (ha' r')
        (hr' (by simp [(hf r').1.2.2.2, h.centre_eq_zero n hn])) (hza' r'))
    · have hz := h.centre_pos n hn _ (ha' r)
      have hev : ∀ᶠ r' in 𝓝 r, lorentz (P.wall (a' r)).normalVector (f r' - s • C n) < 0 := by
        refine ((hclin _).comp (hcf.sub continuous_const)).continuousAt.eventually_lt_const ?_
        have := hza' r
        show lorentz (P.wall (a' r)).normalVector (f r - s • C n) < 0
        simp only [map_sub, map_smul, smul_eq_mul] at this ⊢
        nlinarith
      filter_upwards [hev] with r' hr'
      by_contra hle
      have := (htf r').2.2.1 (a' r)
      simp only [map_sub, map_smul, smul_eq_mul] at this hr'
      nlinarith
  -- the sides through the exit are locally among those through the exit
  have hnear : ∀ r, ∀ᶠ r' in 𝓝 r, lorentz (P.wall (a' r')).normalVector
      (f r - t r • C n) = 0 := by
    intro r
    set p := f r - t r • C n
    have hp := htf r
    have hcp : ContinuousAt (fun r' : unitInterval => f r' - t r' • C n) r := by fun_prop
    rcases hp.2.1.eq_or_lt with hnull | htime
    · obtain ⟨c, hc, hpc⟩ := exists_smul_nullLift hnull hp.1
      have hq : ∀ i, lorentz (P.wall i).normalVector p =
          c / 2 * (P.wall i).idealValue (nullPoint p) := fun i => by
        conv_lhs => rw [show p = c • nullLift (nullPoint p) from hpc]
        rw [Wall.idealValue_eq_lorentz, map_smul, smul_eq_mul]
        ring
      rcases h.ideal_cases n hn (nullPoint p) (fun i => by
        have := hp.2.2.1 i
        rw [hq] at this
        exact (mul_nonneg_iff_of_pos_left (by positivity)).1 this) (by
        have := hp.2.2.2
        rw [hq] at this
        exact (mul_eq_zero.1 this).resolve_left (by positivity)) with
        ⟨x, y, hx, -, hxy, hxq, hyq⟩ | ⟨d, -, hd⟩
      · have hx0 : lorentz (P.wall x).normalVector p = 0 := by rw [hq, hxq, mul_zero]
        have hy0 : lorentz (P.wall y).normalVector p = 0 := by rw [hq, hyq, mul_zero]
        filter_upwards [hcp.eventually
          (eventually_pos_near_corner hx hxy hnull hp.1 hp.2.2.2 hx0 hy0)] with r' hr'
        by_contra hne'
        exact (hr' (htf r').2.2.2 _ (ha' r') (fun e => hne' (e ▸ hx0))
          (fun e => hne' (e ▸ hy0))).ne' (hza' r')
      · refine absurd ?_ ((hf r).2.2 (t r + c * d))
        rw [hd, smul_smul] at hpc
        rw [add_smul, ← hpc]
        simp
    · obtain ⟨U, hU, hfin⟩ := RightAngledWalls.exists_finite_nonpos h.locallyFinite htime hp.1
      have hS := (hfin.sdiff (t := {i | lorentz (P.wall i).normalVector p = 0})).eventually_all.2
        fun i hi => (hclin i).continuousAt.eventually_const_lt
          ((hp.2.2.1 i).lt_of_ne' hi.2)
      filter_upwards [hcp.eventually hU, hcp.eventually hS] with r' hr' hS'
      by_contra hne'
      exact (hS' _ ⟨⟨_, hr', (hza' r').le⟩, hne'⟩).ne' (hza' r')
  -- one class along the segment
  have hconst : ∀ r, ∀ᶠ r' in 𝓝 r,
      (Relation.ReflTransGen (Meets P n) a (a' r') ↔
        Relation.ReflTransGen (Meets P n) a (a' r)) := by
    intro r
    filter_upwards [hnear r] with r' hr'
    exact ⟨fun g => g.tail ⟨ha' r', ha' r, _, htf r, hr', hza' r⟩,
      fun g => g.tail ⟨ha' r, ha' r', _, htf r, hza' r, hr'⟩⟩
  have hclopen : IsClopen {r | Relation.ReflTransGen (Meets P n) a (a' r)} := by
    refine ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun r hr => ?_),
      isOpen_iff_mem_nhds.2 fun r hr => ?_⟩
    · filter_upwards [hconst r] with r' hr' using fun g => hr (hr'.1 g)
    · filter_upwards [hconst r] with r' hr' using hr'.2 hr
  have hends : ∀ (r : unitInterval) x, IsOrth P n x →
      lorentz (P.wall x).normalVector (f r) = 0 → Meets P n x (a' r) := fun r x hx hx0 => by
    have htr : t r ≤ 0 := h.le_of_onFace_of_eq_zero hn hx (htf r) (by simpa using hx0)
    refine ⟨hx, ha' r, _, htf r, ?_, hza' r⟩
    simp [le_antisymm htr (ht0 r), hx0]
  have h₀ : Relation.ReflTransGen (Meets P n) a (a' 0) :=
    .single (hends 0 a ha (by simp [f, hva]))
  have hall := hclopen.eq_univ ⟨0, h₀⟩
  have h₁ : Relation.ReflTransGen (Meets P n) a (a' 1) := (Set.eq_univ_iff_forall.1 hall) 1
  obtain ⟨e₁, e₂, p, hp, hp₁, hp₂⟩ := hends 1 b hb (by simp [f, hwb])
  exact h₁.tail ⟨e₂, e₁, p, hp, hp₂, hp₁⟩

end IsFrame

end Kleinian.Gluing.Pairing
