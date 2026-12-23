/-
The metric near a point with weight at an interior element is a product.
-/
import Canon.Lemmas.Geometry.CATZero.Midpoint
import Canon.Lemmas.Geometry.Metric.PiecewiseLipschitz
import Canon.Lemmas.Geometry.OrthoschemeCone.Star
import Mathlib.Data.Fintype.Powerset

/-!
# The product metric in a star

Near a point `y` with positive weight at an interior element `v` the cone is isometric to the
product of the two cones of the intervals at `v`, provided these are geodesic. In particular
small balls about `y` are CAT(0) when both cones are.

## Main results

* `Geometry.OrthoschemeCone.sq_dist_eq_down_up`: the distance near `y` is that of the product.
* `Geometry.OrthoschemeCone.isCATZeroSet_closedBall_of_pos`: small balls about `y` are CAT(0).
-/

open Set Function Metric

namespace Geometry.OrthoschemeCone

variable {P : Type*} [PartialOrder P] [Fintype P] {N : ℕ} {r : P → ℕ} {a b v : P}

/-- The length of a sum of two pairs is at most the sum of the lengths. -/
theorem sqrt_sq_add_sq_triangle (x₁ x₂ y₁ y₂ : ℝ) :
    √((x₁ + y₁) ^ 2 + (x₂ + y₂) ^ 2) ≤ √(x₁ ^ 2 + x₂ ^ 2) + √(y₁ ^ 2 + y₂ ^ 2) := by
  have h₁ := Real.sq_sqrt (add_nonneg (sq_nonneg x₁) (sq_nonneg x₂))
  have h₂ := Real.sq_sqrt (add_nonneg (sq_nonneg y₁) (sq_nonneg y₂))
  have h : x₁ * y₁ + x₂ * y₂ ≤ √(x₁ ^ 2 + x₂ ^ 2) * √(y₁ ^ 2 + y₂ ^ 2) := by
    rw [← Real.sqrt_mul (add_nonneg (sq_nonneg x₁) (sq_nonneg x₂))]
    exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (x₁ * y₂ - x₂ * y₁)])
  rw [Real.sqrt_le_iff]
  exact ⟨by positivity, by nlinarith⟩

/-- The weights of a point of the upper cone add up to its first tail. -/
theorem sum_weight_eq_tail (hr : StrictMono r) (q : OrthoschemeCone N r v b) :
    ∑ z, q.weight z = tail r (r v) q.weight :=
  Finset.sum_congr rfl fun z _ => by
    by_cases hz : q.weight z = 0
    · simp [hz]
    · rw [if_pos (hr (q.mem z hz).1)]

/-- Below the weight at `v` lies the weight above it. -/
theorem down_weight_self (hav : a < v) (hvb : v ≤ b) (p : OrthoschemeCone N r a b) :
    (down hav p hvb).weight v = p.weight v + ∑ z, (up v p).weight z := by
  classical
  have e : ∀ z, (if v ≤ z then p.weight z else 0) =
      (if z = v then p.weight v else 0) + (up v p).weight z := fun z => by
    rcases eq_or_ne z v with rfl | hz
    · simp [up]
    · simp [up, hz, lt_iff_le_and_ne, hz.symm]
  simp only [down, upSum, e, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

/-- A point with weight at `v` is glued from its parts. -/
theorem glue_down_up (hav : a < v) (hvb : v < b) {p : OrthoschemeCone N r a b}
    (hp : 0 < p.weight v) :
    glue hav hvb (down hav p hvb.le) (up v p)
      (by rw [down_weight_self]; linarith) = p := by
  classical
  refine OrthoschemeCone.ext (funext fun z => ?_)
  show (if z = v then _ else _) = _
  split_ifs with h
  · rw [down_weight_self, h]; ring
  by_cases hz : p.weight z = 0
  · simp [down, up, h, hz]
  rcases le_or_lt_of_weight_ne_zero hp.ne' hz with h' | h'
  · simp [down, up, h, lt_of_le_of_ne h' h, (lt_of_le_of_ne h' h).not_gt]
  · simp [down, up, h, h', h'.not_gt]

/-- The coordinates of two points with weight at `v` differ as their parts do. -/
theorem sq_norm_vec_sub (hr : StrictMono r) (hav : a < v) (hvb : v ≤ b)
    {p q : OrthoschemeCone N r a b} (hp : p.weight v ≠ 0) (hq : q.weight v ≠ 0) :
    ‖vec p - vec q‖ ^ 2 = ‖vec (down hav p hvb) - vec (down hav q hvb)‖ ^ 2 +
      ‖vec (up v p) - vec (up v q)‖ ^ 2 := by
  rw [vec_eq_down_add_up hr hav hvb hp, vec_eq_down_add_up hr hav hvb hq,
    add_sub_add_comm, norm_add_sq_real, inner_vec_sub_eq_zero hr]
  ring

section Near

variable (hr : StrictMono r) (hN : ∀ z, r z ≤ N) (hav : a < v) (hvb : v < b)
  {y : OrthoschemeCone N r a b} {ε : ℝ} (hε : 0 < ε) (hy : 24 * ε ≤ y.weight v)
include hr hN hav hvb hε hy

/-- Near `y` the parts of two points are at most as far apart, together, as the points. -/
theorem sqrt_sq_dist_down_up_le {p q : OrthoschemeCone N r a b} (hp : dist p y ≤ 2 * ε)
    (hq : dist q y ≤ 2 * ε) :
    √(dist (down hav p hvb.le) (down hav q hvb.le) ^ 2 + dist (up v p) (up v q) ^ 2) ≤
      dist p q := by
  have hpos : ∀ o, dist o y ≤ 8 * ε → 0 < o.weight v := fun o ho => by
    have := abs_le.1 (abs_weight_sub_le_dist hr hN o y v)
    linarith
  have key : ∀ o L, Broken p o L → L ≤ 6 * ε →
      √(dist (down hav p hvb.le) (down hav o hvb.le) ^ 2 + dist (up v p) (up v o) ^ 2) ≤ L := by
    intro o L h
    induction h with
    | refl => simp
    | @step x x' L h hj ih =>
      intro hL
      have hn := norm_nonneg (vec x - vec x')
      have hx : 0 < x.weight v :=
        hpos x (by linarith [dist_triangle x p y, dist_comm x p, dist_le_of_broken h])
      have hx' : 0 < x'.weight v := hpos x' (by
        linarith [dist_triangle x' p y, dist_comm x' p, dist_le_of_broken (h.step hj)])
      obtain ⟨hd, hu⟩ := (joined_iff hav hvb.le hx.ne' hx'.ne').1 hj
      have e := sq_norm_vec_sub hr hav hvb.le hx.ne' hx'.ne'
      rw [← dist_eq_of_joined hd, ← dist_eq_of_joined hu] at e
      refine le_trans ?_ (add_le_add (ih (by linarith))
        ((congrArg Real.sqrt e).ge.trans (Real.sqrt_sq hn).le))
      refine le_trans (Real.sqrt_le_sqrt (add_le_add ?_ ?_)) (sqrt_sq_add_sq_triangle _ _ _ _) <;>
        exact pow_le_pow_left₀ dist_nonneg (dist_triangle _ _ _) 2
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨L, hL, hB⟩ := exists_broken_lt
    (lt_add_of_pos_right (dist p q) (lt_min hδ hε))
  have hd : dist p q ≤ 4 * ε := (dist_triangle_right p q y).trans (by linarith)
  have h₁ := min_le_left δ ε
  have h₂ := min_le_right δ ε
  exact (key q L hB (by linarith)).trans (by linarith)

/-- Near the parts of `y` there is room to glue, and the glued point has weight at `v`. -/
theorem sum_lt_of_dist_le {p₁ : OrthoschemeCone N r a v} {p₂ : OrthoschemeCone N r v b}
    (h₁ : dist p₁ (down hav y hvb.le) ≤ 6 * ε) (h₂ : dist p₂ (up v y) ≤ 6 * ε) :
    ∑ z, p₂.weight z < p₁.weight v := by
  have e₁ := abs_le.1 (abs_weight_sub_le_dist hr hN p₁ (down hav y hvb.le) v)
  have e₂ := abs_le.1 ((abs_tail_sub_tail_le hN p₂ (up v y) le_rfl).trans
    (norm_vec_sub_le_dist p₂ (up v y)))
  rw [← sum_weight_eq_tail hr, ← sum_weight_eq_tail hr] at e₂
  rw [down_weight_self] at e₁
  linarith

/-- Gluing near `y` is no longer than the product distance. -/
theorem dist_glue_le (hA : HasGeodesics (OrthoschemeCone N r a v))
    (hB : HasGeodesics (OrthoschemeCone N r v b)) {p₁ q₁ : OrthoschemeCone N r a v}
    {p₂ q₂ : OrthoschemeCone N r v b} (hp₁ : dist p₁ (down hav y hvb.le) ≤ 2 * ε)
    (hq₁ : dist q₁ (down hav y hvb.le) ≤ 2 * ε) (hp₂ : dist p₂ (up v y) ≤ 2 * ε)
    (hq₂ : dist q₂ (up v y) ≤ 2 * ε) (hp : ∑ z, p₂.weight z ≤ p₁.weight v)
    (hq : ∑ z, q₂.weight z ≤ q₁.weight v) :
    dist (glue hav hvb p₁ p₂ hp) (glue hav hvb q₁ q₂ hq) ≤
      √(dist p₁ q₁ ^ 2 + dist p₂ q₂ ^ 2) := by
  classical
  obtain ⟨γ, hγ0, hγ1, hγ⟩ := hA p₁ q₁
  obtain ⟨η, hη0, hη1, hη⟩ := hB p₂ q₂
  set D := dist p₁ q₁ with hD
  set U := dist p₂ q₂ with hU
  have hroom : ∀ t ∈ Icc (0 : ℝ) 1, ∑ z, (η t).weight z < (γ t).weight v := fun t ht => by
    refine sum_lt_of_dist_le hr hN hav hvb hε hy ?_ ?_
    · have h := hγ t ht 0 ⟨le_rfl, zero_le_one⟩
      rw [hγ0, sub_zero, abs_of_nonneg ht.1] at h
      have h' := dist_triangle (γ t) p₁ (down hav y hvb.le)
      have h'' := dist_triangle_right p₁ q₁ (down hav y hvb.le)
      nlinarith [ht.2, dist_nonneg (x := p₁) (y := q₁)]
    · have h := hη t ht 0 ⟨le_rfl, zero_le_one⟩
      rw [hη0, sub_zero, abs_of_nonneg ht.1] at h
      have h' := dist_triangle (η t) p₂ (up v y)
      have h'' := dist_triangle_right p₂ q₂ (up v y)
      nlinarith [ht.2, dist_nonneg (x := p₂) (y := q₂)]
  set H : ℝ → OrthoschemeCone N r a b := fun t =>
    if h : ∑ z, (η t).weight z ≤ (γ t).weight v then glue hav hvb _ _ h else y with hH
  have hHt : ∀ t ∈ Icc (0 : ℝ) 1, ∃ h, H t = glue hav hvb (γ t) (η t) h := fun t ht =>
    ⟨(hroom t ht).le, by simp only [hH, dif_pos (hroom t ht).le]⟩
  have e0 : H 0 = glue hav hvb p₁ p₂ hp := by
    obtain ⟨h, e⟩ := hHt 0 ⟨le_rfl, zero_le_one⟩
    simp only [e, hγ0, hη0]
  have e1 : H 1 = glue hav hvb q₁ q₂ hq := by
    obtain ⟨h, e⟩ := hHt 1 ⟨zero_le_one, le_rfl⟩
    simp only [e, hγ1, hη1]
  rw [← e0, ← e1]
  set A : Finset P × Finset P → Set ℝ := fun T =>
    {t | t ∈ Icc (0 : ℝ) 1 ∧ (∀ z ∉ T.1, (γ t).weight z = 0) ∧ ∀ z ∉ T.2, (η t).weight z = 0}
  have hcont : ∀ {c : P} (ζ : ℝ → OrthoschemeCone N r c v) (L : ℝ) (_ : 0 ≤ L)
      (_ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ w ∈ Icc (0 : ℝ) 1, dist (ζ u) (ζ w) = L * |u - w|) (z : P),
      ContinuousOn (fun t => (ζ t).weight z) (Icc 0 1) := fun ζ L hL hζ z =>
    (continuous_weight hr hN z).comp_continuousOn
      (LipschitzOnWith.of_dist_le_mul (K := ⟨L, hL⟩) fun u hu w hw => by
        rw [hζ u hu w hw, Real.dist_eq]; rfl).continuousOn
  have hcont' : ∀ z, ContinuousOn (fun t => (η t).weight z) (Icc 0 1) := fun z =>
    (continuous_weight hr hN z).comp_continuousOn
      (LipschitzOnWith.of_dist_le_mul (K := ⟨U, dist_nonneg⟩) fun u hu w hw => by
        rw [hη u hu w hw, Real.dist_eq]; rfl).continuousOn
  have hz0 : ∀ {f : ℝ → ℝ} (_ : ContinuousOn f (Icc 0 1)) (S : Prop),
      IsClosed {t | t ∈ Icc (0 : ℝ) 1 ∧ (¬ S → f t = 0)} := fun {f} hf S => by
    by_cases hS : S
    · simpa [hS, Icc_def] using isClosed_Icc (a := (0 : ℝ)) (b := 1)
    · simpa [hS, inter_def] using hf.preimage_isClosed_of_isClosed isClosed_Icc
        (isClosed_singleton (x := (0 : ℝ)))
  set good : Finset (Finset P × Finset P) := Finset.univ.filter fun T =>
    IsChain (· ≤ ·) (T.1 : Set P) ∧ IsChain (· ≤ ·) (T.2 : Set P)
  have := dist_le_of_finite_closed_cover (γ := H) (v := √(D ^ 2 + U ^ 2)) good A ?_ ?_
    zero_le_one ?_
  · simpa using this
  · intro T _
    have : A T = (⋂ z, {t | t ∈ Icc (0 : ℝ) 1 ∧ (¬ z ∈ T.1 → (γ t).weight z = 0)}) ∩
        (⋂ z, {t | t ∈ Icc (0 : ℝ) 1 ∧ (¬ z ∈ T.2 → (η t).weight z = 0)}) := by
      ext t
      simp only [A, mem_ofPred_eq, mem_inter_iff, mem_iInter]
      exact ⟨fun h => ⟨fun z => ⟨h.1, h.2.1 z⟩, fun z => ⟨h.1, h.2.2 z⟩⟩,
        fun h => ⟨(h.1 v).1, fun z => (h.1 z).2, fun z => (h.2 z).2⟩⟩
    rw [this]
    exact (isClosed_iInter fun z => hz0 (hcont γ D dist_nonneg hγ z) _).inter
      (isClosed_iInter fun z => hz0 (hcont' z) _)
  · intro T hT u hu t ht hut
    obtain ⟨hu0, eu⟩ := hHt u hu.1
    obtain ⟨ht0, et⟩ := hHt t ht.1
    have hwu : (glue hav hvb (γ u) (η u) hu0).weight v ≠ 0 := by
      simp [glue, sub_ne_zero, (hroom u hu.1).ne']
    have hwt : (glue hav hvb (γ t) (η t) ht0).weight v ≠ 0 := by
      simp [glue, sub_ne_zero, (hroom t ht.1).ne']
    simp only [good, Finset.mem_filter] at hT
    have hjd : Joined (γ u) (γ t) := hT.2.1.mono (union_subset
      (fun z hz => by_contra fun h => hz (hu.2.1 z h))
      (fun z hz => by_contra fun h => hz (ht.2.1 z h)))
    have hju : Joined (η u) (η t) := hT.2.2.mono (union_subset
      (fun z hz => by_contra fun h => hz (hu.2.2 z h))
      (fun z hz => by_contra fun h => hz (ht.2.2 z h)))
    have hj : Joined (glue hav hvb (γ u) (η u) hu0) (glue hav hvb (γ t) (η t) ht0) :=
      (joined_iff hav hvb.le hwu hwt).2 (by rw [down_glue, down_glue, up_glue, up_glue]
                                            exact ⟨hjd, hju⟩)
    have e := sq_norm_vec_sub hr hav hvb.le hwu hwt
    rw [down_glue, down_glue, up_glue, up_glue, ← dist_eq_of_joined hjd,
      ← dist_eq_of_joined hju, ← dist_eq_of_joined hj, hγ u hu.1 t ht.1, hη u hu.1 t ht.1] at e
    rw [eu, et, ← Real.sqrt_sq (dist_nonneg (x := glue hav hvb (γ u) (η u) hu0)), e,
      show (D * |u - t|) ^ 2 + (U * |u - t|) ^ 2 = (D ^ 2 + U ^ 2) * (u - t) ^ 2 by
        rw [mul_pow, mul_pow, sq_abs]; ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq_eq_abs, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.2 hut)]
  · intro t ht
    refine ⟨(Finset.univ.filter fun z => (γ t).weight z ≠ 0,
      Finset.univ.filter fun z => (η t).weight z ≠ 0), ?_, ht, by simp, by simp⟩
    simp only [good, Finset.mem_filter, Finset.mem_univ, true_and, Finset.coe_filter]
    exact ⟨(γ t).chain, (η t).chain⟩

/-- **Near `y` the cone is the product of the two cones at `v`.** -/
theorem sq_dist_eq_down_up (hA : HasGeodesics (OrthoschemeCone N r a v))
    (hB : HasGeodesics (OrthoschemeCone N r v b)) {p q : OrthoschemeCone N r a b}
    (hp : dist p y ≤ 2 * ε) (hq : dist q y ≤ 2 * ε) :
    dist p q ^ 2 =
      dist (down hav p hvb.le) (down hav q hvb.le) ^ 2 + dist (up v p) (up v q) ^ 2 := by
  have hparts : ∀ o, dist o y ≤ 2 * ε → dist (down hav o hvb.le) (down hav y hvb.le) ≤ 2 * ε ∧
      dist (up v o) (up v y) ≤ 2 * ε ∧ 0 < o.weight v := fun o ho => by
    have h := (sqrt_sq_dist_down_up_le hr hN hav hvb hε hy ho
      (by rw [dist_self]; positivity : dist y y ≤ 2 * ε)).trans ho
    have := abs_le.1 (abs_weight_sub_le_dist hr hN o y v)
    refine ⟨le_trans ?_ h, le_trans ?_ h, by linarith⟩ <;>
      exact Real.le_sqrt_of_sq_le (by simp)
  obtain ⟨hp₁, hp₂, hpv⟩ := hparts p hp
  obtain ⟨hq₁, hq₂, hqv⟩ := hparts q hq
  have hle := dist_glue_le hr hN hav hvb hε hy hA hB hp₁ hq₁ hp₂ hq₂
    (by rw [down_weight_self]; linarith) (by rw [down_weight_self]; linarith)
  rw [glue_down_up hav hvb hpv, glue_down_up hav hvb hqv] at hle
  rw [le_antisymm hle (sqrt_sq_dist_down_up_le hr hN hav hvb hε hy hp hq),
    Real.sq_sqrt (by positivity)]

/-- **If the two cones at `v` are CAT(0), so is the small ball about `y`.** -/
theorem isCATZeroSet_closedBall_of_pos (hA : HasGeodesics (OrthoschemeCone N r a v))
    (hB : HasGeodesics (OrthoschemeCone N r v b))
    (hA' : IsCATZeroSet (univ : Set (OrthoschemeCone N r a v)))
    (hB' : IsCATZeroSet (univ : Set (OrthoschemeCone N r v b))) :
    IsCATZeroSet (closedBall y ε) := by
  have hyy : dist y y ≤ 2 * ε := by rw [dist_self]; positivity
  have hd : ∀ o ∈ closedBall y ε, dist o y ≤ 2 * ε := fun o ho => by
    linarith [mem_closedBall.1 ho]
  refine ⟨fun p hp q hq => ?_, fun x hx p hp q hq m hm h => ?_⟩
  · obtain ⟨m₁, -, h₁⟩ := hA'.exists_midpoint (down hav p hvb.le) trivial
      (down hav q hvb.le) trivial
    obtain ⟨m₂, -, h₂⟩ := hB'.exists_midpoint (up v p) trivial (up v q) trivial
    have c₁ := hA'.sq_dist_le (down hav y hvb.le) trivial _ trivial _ trivial m₁ trivial h₁
    have c₂ := hB'.sq_dist_le (up v y) trivial _ trivial _ trivial m₂ trivial h₂
    have ep := sq_dist_eq_down_up hr hN hav hvb hε hy hA hB hyy (hd p hp)
    have eq' := sq_dist_eq_down_up hr hN hav hvb hε hy hA hB hyy (hd q hq)
    have hpy : dist y p ≤ ε := by rw [dist_comm]; exact hp
    have hqy : dist y q ≤ ε := by rw [dist_comm]; exact hq
    have hb : dist (down hav y hvb.le) m₁ ^ 2 + dist (up v y) m₂ ^ 2 ≤ ε ^ 2 := by
      nlinarith [sq_nonneg (dist (down hav p hvb.le) (down hav q hvb.le)),
        sq_nonneg (dist (up v p) (up v q)), dist_nonneg (x := y) (y := p),
        dist_nonneg (x := y) (y := q)]
    have hm₁ : dist m₁ (down hav y hvb.le) ≤ 2 * ε := by
      rw [dist_comm]; nlinarith [dist_nonneg (x := down hav y hvb.le) (y := m₁)]
    have hm₂ : dist m₂ (up v y) ≤ 2 * ε := by
      rw [dist_comm]; nlinarith [dist_nonneg (x := up v y) (y := m₂)]
    have hsum := (sum_lt_of_dist_le hr hN hav hvb hε hy (hm₁.trans (by linarith))
      (hm₂.trans (by linarith))).le
    set m := glue hav hvb m₁ m₂ hsum with hmdef
    have hbound : ∀ o, dist o y ≤ 2 * ε →
        dist o m ≤ √(dist (down hav o hvb.le) m₁ ^ 2 + dist (up v o) m₂ ^ 2) := fun o ho => by
      have hov : 0 < o.weight v := by
        have := abs_le.1 (abs_weight_sub_le_dist hr hN o y v)
        linarith
      have e := sq_dist_eq_down_up hr hN hav hvb hε hy hA hB ho hyy
      have ho₁ : dist (down hav o hvb.le) (down hav y hvb.le) ≤ 2 * ε := by
        nlinarith [dist_nonneg (x := o) (y := y), sq_nonneg (dist (up v o) (up v y))]
      have ho₂ : dist (up v o) (up v y) ≤ 2 * ε := by
        nlinarith [dist_nonneg (x := o) (y := y),
          sq_nonneg (dist (down hav o hvb.le) (down hav y hvb.le))]
      have := dist_glue_le hr hN hav hvb hε hy hA hB ho₁ hm₁ ho₂ hm₂
        (by rw [down_weight_self]; linarith) hsum
      rwa [glue_down_up hav hvb hov] at this
    have e := sq_dist_eq_down_up hr hN hav hvb hε hy hA hB (hd p hp) (hd q hq)
    have hpm := hbound p (hd p hp)
    have hqm := hbound q (hd q hq)
    rw [h₁.1, h₂.1, div_pow, div_pow, ← add_div, ← e,
      show dist p q ^ 2 / 2 ^ 2 = (dist p q / 2) ^ 2 by ring,
      Real.sqrt_sq (by positivity)] at hpm
    rw [dist_comm _ m₁, dist_comm _ m₂, h₁.2, h₂.2, div_pow, div_pow, ← add_div, ← e,
      show dist p q ^ 2 / 2 ^ 2 = (dist p q / 2) ^ 2 by ring,
      Real.sqrt_sq (by positivity), dist_comm] at hqm
    have := dist_triangle p m q
    refine ⟨m, ?_, le_antisymm hpm (by linarith), le_antisymm hqm (by linarith)⟩
    rw [mem_closedBall, dist_comm]
    exact (hbound y hyy).trans ((Real.sqrt_le_sqrt hb).trans (Real.sqrt_sq hε.le).le)
  · have e := fun {o o'} ho ho' =>
      sq_dist_eq_down_up hr hN hav hvb hε hy hA hB (hd o ho) (hd o' ho')
    have e₁ := e hp hm
    have e₂ := e hm hq
    have e₃ := e hp hq
    rw [h.1, div_pow] at e₁
    rw [h.2, div_pow] at e₂
    set a₁ := dist (down hav p hvb.le) (down hav m hvb.le)
    set b₁ := dist (down hav m hvb.le) (down hav q hvb.le)
    set a₂ := dist (up v p) (up v m)
    set b₂ := dist (up v m) (up v q)
    set D₁ := dist (down hav p hvb.le) (down hav q hvb.le)
    set D₂ := dist (up v p) (up v q)
    have t₁ : D₁ ≤ a₁ + b₁ := dist_triangle _ _ _
    have t₂ : D₂ ≤ a₂ + b₂ := dist_triangle _ _ _
    have s₁ := pow_le_pow_left₀ dist_nonneg t₁ 2
    have s₂ := pow_le_pow_left₀ dist_nonneg t₂ 2
    have d₁ : a₁ = b₁ := by nlinarith [sq_nonneg (a₂ - b₂), sq_nonneg (a₁ - b₁)]
    have d₂ : a₂ = b₂ := by nlinarith [sq_nonneg (a₂ - b₂), sq_nonneg (a₁ - b₁)]
    have f₁ : D₁ = a₁ + b₁ := by
      refine le_antisymm t₁ ?_
      nlinarith [dist_nonneg (x := down hav p hvb.le) (y := down hav m hvb.le),
        dist_nonneg (x := down hav p hvb.le) (y := down hav q hvb.le),
        dist_nonneg (x := down hav m hvb.le) (y := down hav q hvb.le)]
    have f₂ : D₂ = a₂ + b₂ := by
      refine le_antisymm t₂ ?_
      nlinarith [dist_nonneg (x := up v p) (y := up v m), dist_nonneg (x := up v p) (y := up v q),
        dist_nonneg (x := up v m) (y := up v q)]
    have c₁ := hA'.sq_dist_le (down hav x hvb.le) trivial _ trivial _ trivial
      (down hav m hvb.le) trivial ⟨(by linarith : a₁ = D₁ / 2), (by linarith : b₁ = D₁ / 2)⟩
    have c₂ := hB'.sq_dist_le (up v x) trivial _ trivial _ trivial
      (up v m) trivial ⟨(by linarith : a₂ = D₂ / 2), (by linarith : b₂ = D₂ / 2)⟩
    rw [e hx hp, e hx hq, e hx hm, e₃]
    linarith

end Near

end Geometry.OrthoschemeCone
