/-
A clock in the 3-sphere that begins in each ball of a cube with the last change there.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.LastLevels
import Canon.Lemmas.FurtherProofs.SingularCube.Realization

/-!
# The clock of the last changes of a cube

## Main definition

* `FurtherProofs.SingularCube.SaddleCube.IsBaseClock X β`: the function `β` is a time on the
  product of the line with the 3-sphere which begins in each ball with the last change there.

## Main result

* `FurtherProofs.SingularCube.SaddleCube.exists_isBaseClock`
-/

open Metric Set Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.SingularCube

private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {N : ℕ}

/-- **The clock of the last changes** of a cube.  In each ball it begins with the last change, which
takes one unit of time.  Between the links whose pictures are `0` and `1` it is slow otherwise. -/
structure SaddleCube.IsBaseClock (X : SaddleCube N) (β : ℝ × S3 → ℝ) : Prop where
  contMDiff : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ β
  deriv_pos (p : ℝ × S3) : 0 < deriv (fun t => β (t, p.2)) p.1
  /-- In the balls it is the time of the last change. -/
  eventually_eq (k : Fin N) {p : ℝ × S3} : p.2 ∈ X.ball k '' closedBall 0 (3 / 2) →
    p.1 ∈ Icc (eventTime k (0 : Fin 5)) (eventTime k (0 : Fin 5) + 1) →
      ∀ᶠ q in 𝓝 p, β q = q.1 - eventTime k (0 : Fin 5)
  /-- Before it has the speed one. -/
  deriv_eq_one (k : Fin N) {p : ℝ × S3} : p.2 ∈ X.ball k '' closedBall 0 (3 / 2) →
    p.1 ≤ innerLevel (1 : Fin N → Fin 6) k - 3 → deriv (fun t => β (t, p.2)) p.1 = 1
  /-- Later it depends on the time alone, in each ball and off the balls. -/
  eventually_eq_left (k : Fin N) {p : ℝ × S3} : p.2 ∈ X.ball k '' closedBall 0 (3 / 2) →
    innerLevel (1 : Fin N → Fin 6) k - 2 ≤ p.1 → ∀ᶠ q in 𝓝 p, β q = β (q.1, p.2)
  eventually_eq_right {p : ℝ × S3} : (∀ k, p.2 ∉ X.ball k '' Metric.ball 0 (3 / 2)) →
    outerLevel (1 : Fin N → Fin 6) - 2 ≤ p.1 → ∀ᶠ q in 𝓝 p, β q = β (q.1, p.2)
  /-- Between the links it is slow. -/
  mem_left (k : Fin N) {p : ℝ × S3} : p.2 ∈ X.ball k '' closedBall 0 (3 / 2) →
    p.1 ∈ Icc (innerLevel (1 : Fin N → Fin 6) k - 2) (outerLevel (0 : Fin N → Fin 6) + 2) →
      β p ∈ Ioo (-1 / 20) (21 / 20)
  mem_right {p : ℝ × S3} : (∀ k, p.2 ∉ X.ball k '' Metric.ball 0 (3 / 2)) →
    p.1 ∈ Icc (outerLevel (1 : Fin N → Fin 6) - 2) (outerLevel (0 : Fin N → Fin 6) + 2) →
      β p ∈ Ioo (1 : ℝ) (21 / 20)

/-- Off the balls the link with the pictures `1` lies after all last changes. -/
private theorem eventTime_zero_add_ten_le (k : Fin N) :
    eventTime k (0 : Fin 5) + 10 ≤ outerLevel (1 : Fin N → Fin 6) := by
  have h1 : eventTime k (0 : Fin 5) =
      3 * ((20 * N + 20) * 2 ^ (k : ℕ)) - (35 * N + 30) + 10 * (k : ℕ) - 1 / 2 := by
    simp [eventTime, period]
    ring
  have h2 : ∑ k, ((1 : Fin N → Fin 6) k : ℝ) = N := by simp
  have h3 : (2 : ℝ) ^ (k : ℕ) * 2 ^ 3 ≤ 2 ^ (N + 2) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ one_le_two (by omega)
  have h4 : (1 : ℝ) ≤ 2 ^ (k : ℕ) := one_le_pow₀ one_le_two
  have h5 : ((k : ℕ) : ℝ) ≤ N := by exact_mod_cast k.2.le
  rw [outerLevel_eq fun _ => le_rfl, h1, h2]
  push_cast
  nlinarith

/-- The function `f` up to the time `u` and the function `g` from the time `u + 1 / c` on. -/
private def join (u c : ℝ) (f g : ℝ → ℝ) (t : ℝ) : ℝ :=
  f t + Real.smoothTransition (c * (t - u)) * (g t - f t)

section join

variable {u c t : ℝ} {f g : ℝ → ℝ}

private theorem join_of_le (hc : 0 ≤ c) (h : t ≤ u) : join u c f g t = f t := by
  rw [join, Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hc
    (sub_nonpos.2 h)), zero_mul, add_zero]

private theorem join_of_ge (h : 1 ≤ c * (t - u)) : join u c f g t = g t := by
  rw [join, Real.smoothTransition.one_of_one_le h, one_mul, add_sub_cancel]

private theorem join_mem {s : Set ℝ} (hs : Convex ℝ s) (hf : f t ∈ s) (hg : g t ∈ s) :
    join u c f g t ∈ s :=
  hs.add_smul_sub_mem hf hg ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private theorem differentiable_join (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    Differentiable ℝ (join u c f g) := by
  have h : Differentiable ℝ fun t => Real.smoothTransition (c * (t - u)) :=
    (Real.smoothTransition.contDiff.differentiable one_ne_zero).comp (by fun_prop)
  exact hf.add (h.mul (hg.sub hf))

/-- A function that changes to a greater one still increases. -/
private theorem deriv_join_pos (hc : 0 < c) (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hf' : ∀ t, 0 < deriv f t) (hg' : ∀ t, 0 < deriv g t)
    (h : ∀ t, u ≤ t → c * (t - u) ≤ 1 → f t ≤ g t) (t : ℝ) : 0 < deriv (join u c f g) t := by
  rcases lt_or_ge t u with h1 | h1
  · rw [Filter.EventuallyEq.deriv_eq ((gt_mem_nhds h1).mono fun s hs => join_of_le hc.le hs.le)]
    exact hf' t
  rcases lt_or_ge 1 (c * (t - u)) with h2 | h2
  · rw [Filter.EventuallyEq.deriv_eq (f := g)
      (((by fun_prop : Continuous fun s => c * (s - u)).continuousAt.eventually_const_lt h2).mono
        fun s hs => join_of_ge hs.le)]
    exact hg' t
  · have h3 : Differentiable ℝ fun t => Real.smoothTransition (c * (t - u)) :=
      (Real.smoothTransition.contDiff.differentiable one_ne_zero).comp (by fun_prop)
    have h4 : 0 ≤ deriv (fun t => Real.smoothTransition (c * (t - u))) t :=
      Monotone.deriv_nonneg fun a b hab => Real.smoothTransition.monotone
        (mul_le_mul_of_nonneg_left (sub_le_sub_right hab u) hc.le)
    have h5 := (hf t).hasDerivAt.add ((h3 t).hasDerivAt.mul ((hg t).hasDerivAt.fun_sub
      (hf t).hasDerivAt))
    have h6 := (convex_Ioi (0 : ℝ)).add_smul_sub_mem (hf' t) (hg' t)
      ⟨Real.smoothTransition.nonneg (c * (t - u)), Real.smoothTransition.le_one _⟩
    rw [show deriv (join u c f g) t = _ from h5.deriv]
    rw [smul_eq_mul, mem_Ioi] at h6
    linarith [mul_nonneg h4 (sub_nonneg.2 (h t h1 h2))]

end join

/-- The time in a ball whose last change begins at `q.1`. -/
private def clock (q : ℝ × ℝ) : ℝ → ℝ :=
  join (q.2 - 11 / 4) 2 (fun t => t - q.2) <|
    join (q.1 - 1 / 100) 200 (fun t => Real.arctan t / 400 - 1 / 40) <|
      join (q.1 + 201 / 200) 200 (fun t => t - q.1) fun t => Real.arctan t / 400 + 41 / 40

private theorem contDiff_clock : ContDiff ℝ ∞ fun x : (ℝ × ℝ) × ℝ => clock x.1 x.2 := by
  have h (f : (ℝ × ℝ) × ℝ → ℝ) (hf : ContDiff ℝ ∞ f) :
      ContDiff ℝ ∞ fun x => Real.smoothTransition (f x) := Real.smoothTransition.contDiff.comp hf
  have h' (f : (ℝ × ℝ) × ℝ → ℝ) (hf : ContDiff ℝ ∞ f) :
      ContDiff ℝ ∞ fun x => Real.arctan (f x) := hf.arctan
  unfold clock join
  fun_prop

section clock

variable {e i t : ℝ}

private theorem arctan_mem (t : ℝ) : Real.arctan t / 400 ∈ Ioo (-1 / 200) (1 / 200 : ℝ) := by
  constructor <;> linarith [Real.neg_pi_div_two_lt_arctan t, Real.arctan_lt_pi_div_two t,
    Real.pi_lt_four]

private theorem clock_of_le (h : t ≤ i - 11 / 4) : clock (e, i) t = t - i :=
  join_of_le two_pos.le h

private theorem clock_of_ge (h : i + 9 ≤ e) (h' : e + 2 ≤ t) :
    clock (e, i) t = Real.arctan t / 400 + 41 / 40 := by
  rw [clock, join_of_ge, join_of_ge, join_of_ge] <;> linarith

private theorem clock_eq_sub (h : i + 9 ≤ e) (ht : t ∈ Icc (e - 1 / 200) (e + 201 / 200)) :
    clock (e, i) t = t - e := by
  rw [clock, join_of_ge (by linarith [ht.1]), join_of_ge (by linarith [ht.1]),
    join_of_le (by norm_num) ht.2]

private theorem clock_mem (ht : i - 2 ≤ t) : clock (e, i) t ∈ Ioo (-1 / 20) (21 / 20 : ℝ) := by
  have h1 := arctan_mem t
  have h2 : Real.arctan t / 400 - 1 / 40 ∈ Ioo (-1 / 20) (21 / 20 : ℝ) := by
    constructor <;> linarith [h1.1, h1.2]
  have h3 : Real.arctan t / 400 + 41 / 40 ∈ Ioo (-1 / 20) (21 / 20 : ℝ) := by
    constructor <;> linarith [h1.1, h1.2]
  rw [clock, join_of_ge (by linarith)]
  rcases lt_or_ge t (e - 1 / 100) with h4 | h4
  · rwa [join_of_le (by norm_num) h4.le]
  refine join_mem (convex_Ioo _ _) h2 ?_
  rcases lt_or_ge (e + 101 / 100) t with h5 | h5
  · rwa [join_of_ge (by linarith)]
  · refine join_mem (convex_Ioo _ _) ?_ h3
    constructor <;> linarith

private theorem deriv_clock_pos (h : i + 9 ≤ e) (t : ℝ) : 0 < deriv (clock (e, i)) t := by
  have h1 (a t : ℝ) : 0 < deriv (fun t => Real.arctan t / 400 + a) t := by
    rw [(((Real.hasDerivAt_arctan t).div_const 400).add_const a).deriv]
    positivity
  have h2 (a t : ℝ) : 0 < deriv (fun t => t - a) t := by simp
  have h3 (a : ℝ) : Differentiable ℝ fun t => Real.arctan t / 400 + a :=
    (Real.differentiable_arctan.div_const 400).add_const a
  have h4 (a : ℝ) : Differentiable ℝ fun t => t - a := by fun_prop
  have h5 := differentiable_join (u := e + 201 / 200) (c := 200) (h4 e) (h3 (41 / 40))
  refine deriv_join_pos two_pos (h4 i) (differentiable_join (h3 (-(1 / 40))) h5) (h2 i)
    (deriv_join_pos (by norm_num) (h3 _) h5 (h1 _) (deriv_join_pos (by norm_num) (h4 e) (h3 _)
      (h2 e) (h1 _) fun t ht ht' => ?_) fun t ht ht' => ?_) (fun t ht ht' => ?_) t
  · linarith [(arctan_mem t).1]
  · rw [join_of_le (by norm_num) (by linarith)]
    linarith [(arctan_mem t).2]
  · rw [join_of_le (by norm_num) (by linarith)]
    linarith [(arctan_mem t).1]

end clock

/-- The beginning of the last change in a ball and the level there of the link with the pictures
`1`. -/
private abbrev times (k : Fin N) : ℝ × ℝ :=
  (eventTime k (0 : Fin 5), innerLevel (1 : Fin N → Fin 6) k)

private theorem SaddleCube.exists_times (X : SaddleCube N) :
    ∃ q : C^∞⟮𝓡 3, S3; 𝓘(ℝ, ℝ × ℝ), ℝ × ℝ⟯, ∀ y, (q y).2 + 9 ≤ (q y).1 ∧
      (q y).1 + 10 ≤ outerLevel (1 : Fin N → Fin 6) ∧
        ∀ k, y ∈ X.ball k '' closedBall 0 2 → q y = times k := by
  have h1 (y : S3) : ∀ᶠ z in 𝓝 y, ∀ k, z ∈ X.ball k '' closedBall 0 2 →
      y ∈ X.ball k '' closedBall 0 2 := Filter.eventually_all.2 fun k => by
    by_cases h : y ∈ X.ball k '' closedBall 0 2
    · exact .of_forall fun _ _ => h
    · filter_upwards [((isCompact_closedBall _ _).image
        (X.isOrientedBall k).1.continuous).isClosed.isOpen_compl.mem_nhds h] with z hz hz'
      exact (hz hz').elim
  refine exists_contMDiffMap_forall_mem_convex_of_local_const (𝓡 3) (t := fun y => {q : ℝ × ℝ |
    q.2 + 9 ≤ q.1 ∧ q.1 + 10 ≤ outerLevel (1 : Fin N → Fin 6) ∧
      ∀ k, y ∈ X.ball k '' closedBall 0 2 → q = times k})
    (fun y a ha b hb s t hs ht hst => ⟨?_, ?_, fun k hk => ?_⟩) fun y => ?_
  · change s * a.2 + t * b.2 + 9 ≤ s * a.1 + t * b.1
    nlinarith [ha.1, hb.1]
  · change s * a.1 + t * b.1 + 10 ≤ _
    obtain rfl := eq_sub_of_add_eq' hst
    linarith [mul_le_mul_of_nonneg_left ha.2.1 hs, mul_le_mul_of_nonneg_left hb.2.1 ht]
  · rw [ha.2.2 k hk, hb.2.2 k hk, ← add_smul, hst, one_smul]
  by_cases h : ∃ k, y ∈ X.ball k '' closedBall 0 2
  · obtain ⟨k, hk⟩ := h
    refine ⟨times k, (h1 y).mono fun z hz => ⟨innerLevel_add_nine_le (by simp),
      eventTime_zero_add_ten_le k, fun j hj => ?_⟩⟩
    rw [X.disjoint.eq (not_disjoint_iff.2 ⟨y, hk, hz j hj⟩)]
  · exact ⟨(outerLevel (1 : Fin N → Fin 6) - 10, outerLevel (1 : Fin N → Fin 6) - 19), (h1 y).mono
      fun z hz => ⟨by linarith, by linarith, fun j hj => (h ⟨j, hz j hj⟩).elim⟩⟩

/-- **The clock exists.** -/
theorem SaddleCube.exists_isBaseClock (X : SaddleCube N) : ∃ β, X.IsBaseClock β := by
  obtain ⟨q, hq⟩ := X.exists_times
  have h1 (k : Fin N) {p : ℝ × S3} (hp : p.2 ∈ X.ball k '' closedBall 0 (3 / 2)) :
      ∀ᶠ z in 𝓝 p, q z.2 = times k := by
    have h2 := (X.isSaddleCube.isLocalDiffeomorph k).isOpenMap _ (isOpen_ball (x := 0) (ε := 2))
    filter_upwards [continuousAt_snd.preimage_mem_nhds (h2.mem_nhds (image_mono
      (closedBall_subset_ball (by norm_num)) hp))] with z hz
    exact (hq z.2).2.2 k (image_mono ball_subset_closedBall hz)
  have h3 (k : Fin N) : innerLevel (1 : Fin N → Fin 6) k + 9 ≤ eventTime k (0 : Fin 5) :=
    innerLevel_add_nine_le (by simp)
  have h4 {p : ℝ × S3} (hp : outerLevel (1 : Fin N → Fin 6) - 8 ≤ p.1) :
      clock (q p.2) p.1 = Real.arctan p.1 / 400 + 41 / 40 :=
    clock_of_ge (hq p.2).1 (show (q p.2).1 + 2 ≤ p.1 by linarith [(hq p.2).2.1])
  refine ⟨fun p => clock (q p.2) p.1, contDiff_clock.contMDiff.comp
    ((q.contMDiff.comp contMDiff_snd).prodMk_space contMDiff_fst), fun p =>
      deriv_clock_pos (hq p.2).1 p.1, fun k p hp ht => ?_, fun k p hp ht => ?_, fun k p hp _ => ?_,
      fun {p} _ ht => ?_, fun k p hp ht => ?_, fun {p} _ ht => ?_⟩
  · filter_upwards [h1 k hp, continuousAt_fst.preimage_mem_nhds (Ioo_mem_nhds
      (show eventTime k (0 : Fin 5) - 1 / 200 < p.1 by linarith [ht.1])
      (show p.1 < eventTime k (0 : Fin 5) + 201 / 200 by linarith [ht.2]))] with z hz hz'
    rw [hz, clock_eq_sub (h3 k) (Ioo_subset_Icc_self hz')]
  · have h5 : (fun t => clock (q p.2) t) =ᶠ[𝓝 p.1] fun t => t - innerLevel (1 : Fin N → Fin 6) k :=
      (gt_mem_nhds (show p.1 < innerLevel (1 : Fin N → Fin 6) k - 11 / 4 by linarith)).mono
        fun t ht => by
          rw [(h1 k hp).self_of_nhds]
          exact clock_of_le (le_of_lt ht)
    rw [h5.deriv_eq, deriv_sub_const, deriv_id'']
  · filter_upwards [h1 k hp] with z hz
    rw [hz, (h1 k hp).self_of_nhds]
  · filter_upwards [continuousAt_fst.eventually_const_lt
      (show outerLevel (1 : Fin N → Fin 6) - 8 < p.1 by linarith)] with z hz
    rw [h4 hz.le, h4 (p := (z.1, p.2)) hz.le]
  · rw [(h1 k hp).self_of_nhds]
    exact clock_mem ht.1
  · rw [h4 (by linarith [ht.1])]
    constructor <;> linarith [(arctan_mem p.1).1, (arctan_mem p.1).2]

end FurtherProofs.SingularCube
