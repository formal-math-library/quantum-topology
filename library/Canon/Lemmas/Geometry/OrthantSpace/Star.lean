/-
The metric of an orthant space near a point with weight at a vertex.
-/
import Canon.Lemmas.Geometry.CATZero.Ball
import Canon.Lemmas.Geometry.OrthantSpace.Proper

/-!
# Stars in orthant spaces

Where the weight at `v` is positive all other vertices with weight are neighbours of `v`. So there
the orthant space is the product of a half-line and the orthant space of the neighbours.

## Main definitions

* `Geometry.OrthantSpace.restrict T p`: the weights of `p` at the vertices in `T`.

## Main results

* `Geometry.OrthantSpace.dist_restrict_le`: leaving out weights does not increase distances.
* `Geometry.OrthantSpace.sq_dist_eq_restrict`: near a point with weight at `v` the distance is that
  of the product.
* `Geometry.OrthantSpace.exists_isCATZeroSet_ball`: if the orthant space of the neighbours is
  CAT(0), so is a small ball about the point.
-/

noncomputable section

open Set Function Metric Metric.Glued

namespace Geometry.OrthantSpace

variable {V : Type*} {G : SimpleGraph V} {S : Set V} {v : V}

/-- The point with the weights of `p` at the vertices in `T`. -/
def restrict (T : Set V) (p : OrthantSpace G S) : OrthantSpace G T where
  weight := T.indicator p.weight
  finite := p.finite.subset (by rw [support_indicator]; exact inter_subset_right)
  subset := by rw [support_indicator]; exact inter_subset_left
  isClique := p.isClique.subset (by rw [support_indicator]; exact inter_subset_right)
  nonneg u := indicator_nonneg (fun u _ => p.nonneg u) u

theorem support_restrict_subset (T : Set V) (p : OrthantSpace G S) :
    support (restrict T p).weight ⊆ support p.weight :=
  support_indicator.subset.trans inter_subset_right

/-- Points in one orthant stay so when weights are left out. -/
theorem Joined.restrict {p q : OrthantSpace G S} (h : Joined p q) (T : Set V) :
    Joined (restrict T p) (OrthantSpace.restrict T q) :=
  SimpleGraph.IsClique.subset (union_subset_union (support_restrict_subset T p)
    (support_restrict_subset T q)) h

/-- A difference of weights at some of the vertices is no longer than that at all. -/
theorem norm_vec_restrict_sub_le (T : Set V) (p q : OrthantSpace G S) :
    ‖vec (restrict T p) - vec (restrict T q)‖ ≤ ‖vec p - vec q‖ :=
  lp.norm_mono two_ne_zero fun u => by
    by_cases hu : u ∈ T <;> simp [restrict, hu]

/-- Leaving out weights does not increase distances. -/
theorem dist_restrict_le (T : Set V) (p q : OrthantSpace G S) :
    dist (restrict T p) (restrict T q) ≤ dist p q :=
  le_dist_of_forall_broken fun L h => by
    induction h using Broken.induction with
    | refl => simp
    | step x y L _ hj ih => exact (dist_triangle _ (restrict T x) _).trans (add_le_add ih
        ((dist_eq_of_joined (hj.restrict T)).trans_le (norm_vec_restrict_sub_le T x y)))

theorem restrict_restrict {T : Set V} {p : OrthantSpace G S} (h : support p.weight ⊆ T) :
    restrict S (restrict T p) = p :=
  OrthantSpace.ext <| funext fun u => by
    by_cases hu : p.weight u = 0
    · simp [restrict, indicator, hu]
    · simp [restrict, h hu, p.subset hu]

/-- The square of the length of a vector is that of one coordinate and of the others. -/
theorem sq_norm_eq_add {f g : lp (fun _ : V => ℝ) 2} (hg : g v = 0) (h : ∀ u ≠ v, f u = g u) :
    ‖f‖ ^ 2 = f v ^ 2 + ‖g‖ ^ 2 := by
  classical
  have e : f = g + lp.single 2 v (f v) := by
    ext u
    rcases eq_or_ne u v with rfl | hu
    · simp [hg]
    · rw [lp.coeFn_add, Pi.add_apply, lp.single_apply_ne _ _ _ hu, add_zero, h u hu]
  rw [e, norm_add_sq_real, lp.inner_single_right, lp.norm_single two_pos]
  simp [hg, add_comm]

open Classical in
/-- A weight put at one more vertex. -/
theorem support_ite_subset (w : V → ℝ) (v : V) (t : ℝ) :
    support (fun u => if u = v then t else w u) ⊆ insert v (support w) := fun u hu => by
  by_cases h : u = v
  · exact .inl h
  · exact .inr (by simpa [h] using hu)

open Classical in
/-- The point with the weights of `p` at the neighbours of `v` and the weight `t` at `v`. -/
def cone (hv : v ∈ S) (t : ℝ) (p : OrthantSpace G (S ∩ G.neighborSet v)) : OrthantSpace G S where
  weight u := if u = v then max t 0 else p.weight u
  finite := (p.finite.insert v).subset (support_ite_subset _ _ _)
  subset := (support_ite_subset _ _ _).trans
    (insert_subset hv (p.subset.trans inter_subset_left))
  isClique := (p.isClique.insert fun u hu _ => (p.subset hu).2).subset (support_ite_subset _ _ _)
  nonneg u := by
    by_cases h : u = v
    · simp [h]
    · simpa [h] using p.nonneg u

variable {hv : v ∈ S}

theorem weight_eq_zero (p : OrthantSpace G (S ∩ G.neighborSet v)) : p.weight v = 0 :=
  by_contra fun h => G.loopless.irrefl v (p.subset h).2

/-- The product distance of two points with weight at `v` in one orthant. -/
theorem sq_norm_vec_cone_sub {t t' : ℝ} (ht : 0 ≤ t) (ht' : 0 ≤ t')
    (p q : OrthantSpace G (S ∩ G.neighborSet v)) :
    ‖vec (cone hv t p) - vec (cone hv t' q)‖ ^ 2 = (t - t') ^ 2 + ‖vec p - vec q‖ ^ 2 := by
  rw [sq_norm_eq_add (v := v) (g := vec p - vec q) (by simp [weight_eq_zero]) fun u hu => by
    simp [cone, hu]]
  simp [cone, ht, ht']

/-- Points in one orthant stay so with weights at `v`. -/
theorem Joined.cone {p q : OrthantSpace G (S ∩ G.neighborSet v)} (h : Joined p q) (t t' : ℝ) :
    Joined (cone hv t p) (OrthantSpace.cone hv t' q) := by
  have hi : G.IsClique (insert v (support p.weight ∪ support q.weight)) :=
    SimpleGraph.IsClique.insert h fun u hu _ => (union_subset p.subset q.subset hu).2
  rw [insert_union_distrib] at hi
  exact hi.subset (union_subset_union (support_ite_subset _ _ _) (support_ite_subset _ _ _))

/-- The distance with weights at `v` is at most that of the product. -/
theorem sq_dist_cone_le {t t' : ℝ} (ht : 0 ≤ t) (ht' : 0 ≤ t')
    (p q : OrthantSpace G (S ∩ G.neighborSet v)) :
    dist (cone hv t p) (cone hv t' q) ^ 2 ≤ (t - t') ^ 2 + dist p q ^ 2 := by
  rcases (dist_nonneg (x := p) (y := q)).eq_or_lt with h0 | h0
  · obtain rfl := dist_eq_zero.1 h0.symm
    rw [dist_eq_of_joined ((joined_self p).cone t t'), sq_norm_vec_cone_sub ht ht']
    simp
  have key : ∀ L, Broken p q L →
      dist (cone hv t p) (cone hv t' q) ^ 2 ≤ (t - t') ^ 2 + L ^ 2 := fun L hL => by
    have hL0 : 0 < L := h0.trans_le (dist_le_of_broken hL)
    set s := (t' - t) / L
    have hs : t + s * L = t' := by rw [div_mul_cancel₀ _ hL0.ne']; ring
    have := Broken.induction (motive := fun x l _ => l ≤ L →
        dist (cone hv t p) (cone hv (t + s * l) x) ≤ √(1 + s ^ 2) * l) (by simp) ?_ hL le_rfl
    · rw [hs] at this
      refine (pow_le_pow_left₀ dist_nonneg this 2).trans_eq ?_
      rw [mul_pow, Real.sq_sqrt (by positivity), ← hs]
      ring
    · intro x x' l hl hj ih hle
      have hn := norm_nonneg (vec x - vec x')
      have hpos : ∀ r, 0 ≤ r → r ≤ L → 0 ≤ t + s * r := fun r hr hr' => by
        rcases le_total 0 s with h | h
        · positivity
        · nlinarith
      refine (dist_triangle _ (cone hv (t + s * l) x) _).trans ((add_le_add (ih (by linarith))
        (le_of_eq ?_)).trans_eq (mul_add _ _ _).symm)
      rw [dist_eq_of_joined (hj.cone _ _), ← sq_eq_sq₀ (norm_nonneg _) (by positivity),
        sq_norm_vec_cone_sub (hpos _ hl.nonneg (by linarith))
          (hpos _ (by linarith [hl.nonneg]) hle), mul_pow, Real.sq_sqrt (by positivity)]
      ring
  by_contra! hlt
  obtain ⟨L, hL, hC⟩ := exists_broken_lt (p := p) (q := q)
    (c := √(dist (cone hv t p) (cone hv t' q) ^ 2 - (t - t') ^ 2))
    (Real.lt_sqrt_of_sq_lt (by linarith))
  linarith [key L hC, (Real.lt_sqrt hC.nonneg).1 hL]

/-- Where the weight at `v` is positive a point is the cone of its other weights. -/
theorem cone_restrict {p : OrthantSpace G S} (hp : 0 < p.weight v) :
    cone (p.subset hp.ne') (p.weight v) (restrict _ p) = p :=
  OrthantSpace.ext <| funext fun u => by
    by_cases h : u = v
    · simp [cone, h, hp.le]
    · by_cases hu : p.weight u = 0
      · simp [cone, h, restrict, indicator, hu]
      · have : G.Adj v u := p.isClique hp.ne' hu (Ne.symm h)
        simp [cone, h, restrict, p.subset hu, this]

/-- The product distance of the parts is at most the distance near a point with weight at `v`. -/
theorem sq_add_sq_dist_restrict_le {p q : OrthantSpace G S} (h : dist p q < p.weight v) :
    (p.weight v - q.weight v) ^ 2 +
      dist (restrict (S ∩ G.neighborSet v) p) (restrict (S ∩ G.neighborSet v) q) ^ 2 ≤
        dist p q ^ 2 := by
  have key : ∀ L, Broken p q L → L < p.weight v →
      (p.weight v - q.weight v) ^ 2 + dist (restrict (S ∩ G.neighborSet v) p)
        (restrict (S ∩ G.neighborSet v) q) ^ 2 ≤ L ^ 2 := fun L hL => by
    refine Broken.induction (motive := fun q L _ => L < p.weight v →
      (p.weight v - q.weight v) ^ 2 + dist (restrict (S ∩ G.neighborSet v) p)
        (restrict (S ∩ G.neighborSet v) q) ^ 2 ≤ L ^ 2) (by simp) ?_ hL
    intro x x' l hl hj ih hlt
    have hn := norm_nonneg (vec x - vec x')
    have hpos : ∀ o, dist p o < p.weight v → 0 < o.weight v := fun o ho => by
      linarith [(abs_le.1 (abs_weight_sub_le_dist p o v)).2]
    have hx := hpos x ((dist_le_of_broken hl).trans_lt (by linarith))
    have hx' := hpos x' (((dist_triangle p x x').trans (add_le_add (dist_le_of_broken hl)
      (dist_eq_of_joined hj).le)).trans_lt hlt)
    have e := sq_norm_vec_cone_sub (hv := x.subset hx.ne') (x.nonneg v) (x'.nonneg v)
      (restrict _ x) (restrict _ x')
    rw [cone_restrict hx, cone_restrict hx', ← dist_eq_of_joined (hj.restrict _)] at e
    have ih := ih (by linarith)
    set A := p.weight v - x.weight v
    set B := x.weight v - x'.weight v
    set d := dist (restrict (S ∩ G.neighborSet v) p) (restrict (S ∩ G.neighborSet v) x)
    set d' := dist (restrict (S ∩ G.neighborSet v) x) (restrict (S ∩ G.neighborSet v) x')
    have ht := pow_le_pow_left₀ dist_nonneg (dist_triangle (restrict (S ∩ G.neighborSet v) p)
      (restrict (S ∩ G.neighborSet v) x) (restrict (S ∩ G.neighborSet v) x')) 2
    have hcs : A * B + d * d' ≤ l * ‖vec x - vec x'‖ := by
      refine (abs_le_of_sq_le_sq' ?_ (mul_nonneg hl.nonneg hn)).2
      rw [mul_pow, e]
      nlinarith [sq_nonneg (A * d' - B * d), mul_nonneg (sub_nonneg.2 ih)
        (add_nonneg (sq_nonneg B) (sq_nonneg d'))]
    rw [show p.weight v - x'.weight v = A + B by simp [A, B]]
    nlinarith
  by_contra! hlt
  obtain ⟨L, hL, hC⟩ := exists_broken_lt (p := p) (q := q)
    (lt_min h (Real.lt_sqrt_of_sq_lt hlt))
  have h1 := key L hC (hL.trans_le (min_le_left _ _))
  have h2 := (Real.lt_sqrt hC.nonneg).1 (hL.trans_le (min_le_right _ _))
  linarith

/-- **Near a point with weight at `v` the distance is that of the product.** -/
theorem sq_dist_eq_restrict {p q : OrthantSpace G S} (h : dist p q < p.weight v) :
    dist p q ^ 2 = (p.weight v - q.weight v) ^ 2 +
      dist (restrict (S ∩ G.neighborSet v) p) (restrict (S ∩ G.neighborSet v) q) ^ 2 := by
  have hp : 0 < p.weight v := dist_nonneg.trans_lt h
  have hq : 0 < q.weight v := by linarith [(abs_le.1 (abs_weight_sub_le_dist p q v)).2]
  refine le_antisymm ?_ (sq_add_sq_dist_restrict_le h)
  have := sq_dist_cone_le (hv := p.subset hp.ne') (p.nonneg v) (q.nonneg v) (restrict _ p)
    (restrict _ q)
  rwa [cone_restrict hp, cone_restrict hq] at this

theorem restrict_cone {t : ℝ} (p : OrthantSpace G (S ∩ G.neighborSet v)) :
    restrict (S ∩ G.neighborSet v) (cone hv t p) = p :=
  OrthantSpace.ext <| funext fun u => by
    by_cases hu : u ∈ S ∩ G.neighborSet v
    · have : u ≠ v := fun h => G.loopless.irrefl v (h ▸ hu.2)
      simp only [restrict, indicator_of_mem hu]
      simp [cone, this]
    · simp only [restrict, indicator_of_notMem hu]
      exact (by_contra fun h => hu (p.subset (Ne.symm h)))

/-- **If the orthant space of the neighbours of `v` is CAT(0), so is a small ball about a point
with weight at `v`.** -/
theorem exists_isCATZeroSet_ball {y : OrthantSpace G S} (hy : 0 < y.weight v)
    (h : IsCATZeroSet (univ : Set (OrthantSpace G (S ∩ G.neighborSet v)))) :
    ∃ r > 0, IsCATZeroSet (ball y r) := by
  have hR : IsCATZeroSet (univ : Set ℝ) :=
    ⟨fun y _ z _ => ⟨(y + z) / 2, trivial, by
      constructor <;> rw [Real.dist_eq, Real.dist_eq] <;>
        rw [show ∀ x : ℝ, |y - z| / 2 = |(y - z) / 2| from fun _ => by rw [abs_div, abs_two]] <;>
        congr 1 <;> ring⟩,
    fun x _ y _ z _ m _ hm => by
      have h₁ := congrArg (· ^ 2) hm.1
      have h₂ := congrArg (· ^ 2) hm.2
      simp only [Real.dist_eq, div_pow, sq_abs] at h₁ h₂ ⊢
      nlinarith [sq_nonneg (y + z - 2 * m)]⟩
  set ρ := y.weight v / 5 with hρ
  have hρ0 : 0 < ρ := by positivity
  set N := S ∩ G.neighborSet v
  have hA := hR.inter_closedBall (mem_univ (y.weight v)) ρ
  have hB := h.inter_closedBall (mem_univ (restrict N y)) ρ
  rw [univ_inter] at hA hB
  have hU : IsCATZeroSet {p : OrthantSpace G S |
      p.weight v ∈ closedBall (y.weight v) ρ ∧ restrict N p ∈ closedBall (restrict N y) ρ} := by
    refine hA.of_sq_dist_eq hB (f := fun p => p.weight v) (g := restrict N) ?_ (fun p hp => hp) ?_
    · intro p hp q hq
      have hp1 := abs_le.1 (Real.dist_eq _ _ ▸ mem_closedBall.1 hp.1)
      have hq1 := abs_le.1 (Real.dist_eq _ _ ▸ mem_closedBall.1 hq.1)
      have hp0 : 0 < p.weight v := by linarith
      have hq0 : 0 < q.weight v := by linarith
      have e := sq_dist_cone_le (hv := p.subset hp0.ne') (p.nonneg v) (q.nonneg v) (restrict _ p)
        (restrict _ q)
      rw [cone_restrict hp0, cone_restrict hq0] at e
      have hd : dist (restrict N p) (restrict N q) ≤ 2 * ρ :=
        (dist_triangle_right _ _ (restrict N y)).trans
          (by linarith [mem_closedBall.1 hp.2, mem_closedBall.1 hq.2])
      rw [Real.dist_eq, sq_abs]
      refine sq_dist_eq_restrict (lt_of_le_of_lt (b := 3 * ρ) ?_ (by linarith))
      refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (e.trans ?_)
      nlinarith [dist_nonneg (x := restrict N p) (y := restrict N q)]
    · intro a ha b hb
      have ha1 := abs_le.1 (Real.dist_eq _ _ ▸ mem_closedBall.1 ha)
      have ha0 : 0 ≤ a := by linarith
      have e1 : (cone (y.subset hy.ne') a b).weight v = a := by simp [cone, ha0]
      have e2 : restrict N (cone (y.subset hy.ne') a b) = b := restrict_cone b
      exact ⟨_, ⟨by rw [e1]; exact ha, by rw [e2]; exact hb⟩, e1, e2⟩
  exact ⟨ρ, hρ0, hU.ball_of_subset fun p hp => ⟨mem_closedBall.2 ((Real.dist_eq _ _).trans_le
    ((abs_weight_sub_le_dist p y v).trans (mem_ball.1 hp).le)),
    mem_closedBall.2 ((dist_restrict_le N p y).trans (mem_ball.1 hp).le)⟩⟩

end Geometry.OrthantSpace
