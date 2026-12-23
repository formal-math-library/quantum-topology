import Canon.Lemmas.FurtherTheorems.SpectralFlow.DecayFunction

/-!
# Weights on pairs of sites and functions of the distance

Lieb–Robinson bounds measure the decay of an interaction on a lattice by a weight on the pairs of
sites, `LatticeDynamics.IsSummableWeight`, or by a function of the distance of two sites,
`FurtherTheorems.AutomorphicEquivalence.IsDecayFunction`. A positive non-increasing function with
uniformly bounded sums is of the second kind exactly when it gives a weight of the first kind. In
the other direction, a positive weight with uniformly bounded sums comes from a function of the
second kind for some distance of the sites, up to constant factors.

## Main results

* `Published.Links.SummableWeight.exists_isDecayFunction_iff`: the decay functions of the distance
  among the weights.
* `Published.Links.SummableWeight.exists_isDecayFunction_iff_of_homogeneous`: on a homogeneous
  lattice the sums are uniformly bounded for every such weight.
* `Published.Links.SummableWeight.exists_isSummableWeight_and_not_isDecayFunction`: on other
  lattices they need not be.
* `Published.Links.SummableWeight.exists_isDecayFunction_dist`: the weights as functions of a
  distance.
-/

open Set

namespace Published.Links.SummableWeight

open LatticeDynamics FurtherTheorems.AutomorphicEquivalence

variable {V : Type*} [MetricSpace V] {F : ℝ → ℝ}

/-- **`FurtherTheorems.AutomorphicEquivalence.IsDecayFunction` in terms of
`LatticeDynamics.IsSummableWeight`.** A function `F` is a decay function on a metric space of sites
exactly when it is positive, non-increasing and uniformly summable and the weight `F (dist x y)` on
the pairs of sites is a summable weight. -/
theorem exists_isDecayFunction_iff : (∃ C, IsDecayFunction V F C) ↔ (∀ r, 0 ≤ r → 0 < F r) ∧
    AntitoneOn F (Ici 0) ∧ (∃ C, ∀ (x : V) (S : Finset V), ∑ y ∈ S, F (dist x y) ≤ C) ∧
      IsSummableWeight fun x y : V => F (dist x y) := by
  refine ⟨fun ⟨_, h⟩ => ⟨h.1, h.2, h.3, FurtherTheorems.SpectralFlow.isSummableWeight h⟩,
    fun ⟨h1, h2, h3, h4⟩ => ?_⟩
  obtain ⟨C, hC, h⟩ := h4.convolution
  exact ⟨C, h1, h2, h3, hC, h⟩

/-- On a lattice such as `ℤ ^ ν`, where an isometry moves any site to any other, a positive and
non-increasing function `F` is a decay function exactly when the weight `F (dist x y)` satisfies
`LatticeDynamics.IsSummableWeight`. -/
theorem exists_isDecayFunction_iff_of_homogeneous (hV : ∀ x y : V, ∃ e : V ≃ᵢ V, e x = y)
    (hpos : ∀ r, 0 ≤ r → 0 < F r) (hF : AntitoneOn F (Ici 0)) :
    (∃ C, IsDecayFunction V F C) ↔ IsSummableWeight fun x y : V => F (dist x y) := by
  refine exists_isDecayFunction_iff.trans ⟨fun h => h.2.2.2, fun h => ⟨hpos, hF, ?_, h⟩⟩
  rcases isEmpty_or_nonempty V with _ | ⟨⟨a⟩⟩
  · exact ⟨0, fun x => isEmptyElim x⟩
  refine ⟨∑' y, F (dist a y), fun x S => ?_⟩
  obtain ⟨e, he⟩ := hV x a
  have : ∑ y ∈ S, F (dist x y) = ∑ y ∈ S.map e.toEquiv.toEmbedding, F (dist a y) := by
    simp [← he, e.dist_eq]
  exact this.trans_le ((h.summable a).sum_le_tsum _ fun y _ => h.nonneg a y)

/-- **`LatticeDynamics.IsSummableWeight` in terms of
`FurtherTheorems.AutomorphicEquivalence.IsDecayFunction`.** Let `G` be a summable weight that is
positive, bounded below on the diagonal and has uniformly bounded sums over the second site, as
every decay function of a distance. Then there are a distance of the sites and a decay function `F`
for it such that `F (dist x y)` is, up to constant factors, the smaller one of the weights `G x y`
and `G y x`. -/
theorem exists_isDecayFunction_dist {V : Type*} {G : V → V → ℝ} (hG : IsSummableWeight G)
    (hpos : ∀ x y, 0 < G x y) {c C : ℝ} (hc : 0 < c) (hdiag : ∀ x, c ≤ G x x)
    (hsum : ∀ (x : V) (S : Finset V), ∑ y ∈ S, G x y ≤ C) :
    ∃ (_ : MetricSpace V) (F : ℝ → ℝ), (∃ C, IsDecayFunction V F C) ∧ ∃ K, 0 ≤ K ∧ ∀ x y : V,
      min (G x y) (G y x) ≤ F (dist x y) ∧ F (dist x y) ≤ K * min (G x y) (G y x) := by
  classical
  obtain ⟨B, hB, hconv⟩ := hG.convolution
  -- the smaller weight `g` is closed under convolution and bounded by `B`
  let g (x y : V) : ℝ := min (G x y) (G y x)
  have hg (x y : V) : 0 < g x y := lt_min (hpos x y) (hpos y x)
  have hsymm (x y : V) : g x y = g y x := min_comm _ _
  have hgconv (x y : V) (W : Finset V) : ∑ z ∈ W, g x z * g z y ≤ B * g x y := by
    rw [mul_min_of_nonneg _ _ hB.le]
    refine le_min ((Finset.sum_le_sum fun z _ => mul_le_mul (min_le_left _ _) (min_le_left _ _)
      (hg z y).le (hpos x z).le).trans (hconv x y W)) ((Finset.sum_le_sum fun z _ => ?_).trans
        (hconv y x W))
    rw [mul_comm]
    exact mul_le_mul (min_le_right _ _) (min_le_right _ _) (hg x z).le (hpos y z).le
  have hmul (x y z : V) : g x z * g z y ≤ B * g x y := by simpa using hgconv x y {z}
  have hgB (x y : V) : g x y ≤ B := by
    have h1 : g x x ≤ B := le_of_mul_le_mul_right (hmul x x x) (hg x x)
    have h2 := hmul x x y
    rw [hsymm y x] at h2
    nlinarith [hg x y]
  -- so `log (2 * B / g x y)` is a distance
  have hlog (x y : V) : Real.log 2 ≤ Real.log (2 * B) - Real.log (g x y) := by
    rw [← Real.log_div (by positivity) (hg x y).ne']
    refine Real.log_le_log two_pos ((le_div_iff₀ (hg x y)).2 ?_)
    linarith [hgB x y]
  have htri (x y z : V) : Real.log (g x y) + Real.log (g y z) ≤
      Real.log (2 * B) + Real.log (g x z) := by
    rw [← Real.log_mul (hg x y).ne' (hg y z).ne', ← Real.log_mul (by positivity) (hg x z).ne']
    refine Real.log_le_log (mul_pos (hg x y) (hg y z)) ?_
    linarith [hmul x z y, mul_pos hB (hg x z)]
  have h2 := Real.log_pos one_lt_two
  let m : MetricSpace V :=
    { dist x y := if x = y then 0 else Real.log (2 * B) - Real.log (g x y)
      dist_self x := if_pos rfl
      dist_comm x y := by rw [hsymm x y]; simp only [eq_comm]
      dist_triangle x y z := by
        have h3 := hlog x y
        have h4 := hlog y z
        have h5 := htri x y z
        split_ifs <;> first | linarith | simp_all
      eq_of_dist_eq_zero {x y} h := by
        by_contra hne
        rw [if_neg hne] at h
        linarith [hlog x y] }
  -- the function `2 * B * exp (-r)` of the distance is `g`, with `2 * B` on the diagonal
  let h (x y : V) : ℝ := if x = y then 2 * B else g x y
  have hh (x y : V) : 2 * B * Real.exp (-dist x y) = h x y := by
    change 2 * B * Real.exp (-if x = y then 0 else Real.log (2 * B) - Real.log (g x y)) = ite ..
    split_ifs
    · simp
    · rw [neg_sub, Real.exp_sub, Real.exp_log (hg x y), Real.exp_log (by positivity)]
      field_simp
  have hgh (x y : V) : g x y ≤ h x y := by
    dsimp only [h]
    split_ifs <;> linarith [hgB x y]
  have hh0 (x y : V) : 0 ≤ h x y := (hg x y).le.trans (hgh x y)
  have hhsum (x : V) (S : Finset V) : ∑ y ∈ S, h x y ≤ C + 2 * B := by
    refine (Finset.sum_le_sum (g := fun y => G x y + if x = y then 2 * B else 0)
      fun y _ => ?_).trans ?_
    · have : g x y ≤ G x y := min_le_left _ _
      dsimp only [h]
      split_ifs <;> linarith [hpos x y]
    · rw [Finset.sum_add_distrib, Finset.sum_ite_eq]
      refine add_le_add (hsum x S) ?_
      split_ifs <;> linarith
  have hhconv (x y : V) (W : Finset V) : ∑ z ∈ W, h x z * h z y ≤ 5 * B * h x y := by
    have h1 := mul_nonneg hB.le (hh0 x y)
    refine (Finset.sum_le_sum (g := fun z => g x z * g z y + (if x = z then 2 * B * h x y else 0) +
      if y = z then 2 * B * h x y else 0) fun z _ => ?_).trans ?_
    · have h2 := mul_pos (hg x z) (hg z y)
      rcases eq_or_ne x z with rfl | hx
      · rw [if_pos rfl, show h x x = 2 * B from if_pos rfl]
        split_ifs <;> linarith
      rcases eq_or_ne y z with rfl | hy
      · rw [if_pos rfl, if_neg hx, show h y y = 2 * B from if_pos rfl]
        linarith
      · simp [h, hx, hy, hy.symm]
    · rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
      have h2 := mul_le_mul_of_nonneg_left (hgh x y) hB.le
      split_ifs <;> linarith [hgconv x y W]
  refine ⟨m, fun r => 2 * B * Real.exp (-r), exists_isDecayFunction_iff.2 ⟨fun r _ => by positivity,
    fun r _ s _ hrs => mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg hrs))
      (by positivity), ⟨C + 2 * B, ?_⟩, fun x y => by positivity, ⟨5 * B, by positivity, ?_⟩, ?_⟩,
    max 1 (2 * B / c), by positivity, fun x y => ?_⟩ <;> simp only [hh]
  · exact hhsum
  · exact hhconv
  · exact fun x => summable_of_sum_le (hh0 x) (hhsum x)
  · refine ⟨hgh x y, ?_⟩
    dsimp only [h]
    split_ifs with hxy
    · subst hxy
      calc 2 * B = 2 * B / c * c := (div_mul_cancel₀ _ hc.ne').symm
        _ ≤ max 1 (2 * B / c) * min (G x x) (G x x) :=
          mul_le_mul (le_max_right _ _) (by rw [min_self]; exact hdiag x) hc.le (by positivity)
    · exact le_mul_of_one_le_left (hg x y).le (le_max_left _ _)

/-! ### An inhomogeneous lattice -/

namespace StarOfStars

/-- The vertices of a star with `4 ^ (n + 1)` rays for every `n`; the vertex `0` is the centre. -/
abbrev Vertex : Type := Σ n : ℕ, Fin (4 ^ (n + 1) + 1)

/-- The distance of a vertex from the centre of its star. -/
def height (x : Vertex) : ℕ := if x.2 = 0 then 0 else x.1 + 1

/-- The distance of two vertices, when the centres of all stars are joined to one further point. -/
def distance (x y : Vertex) : ℕ :=
  if x = y then 0 else
    height x + height y + if x.1 = y.1 then 0 else 4 * (x.1 + 1) + 4 * (y.1 + 1)

/-- The distance is symmetric. -/
theorem distance_comm (x y : Vertex) : distance x y = distance y x := by
  unfold distance
  simp only [eq_comm (a := x), eq_comm (a := x.1)]
  split_ifs <;> omega

/-- The distance of a vertex from itself is zero. -/
theorem distance_self (x : Vertex) : distance x x = 0 := if_pos rfl

/-- Two centres of one star are equal. -/
theorem eq_of_height {x y : Vertex} (h : x.1 = y.1) (hx : height x = 0) (hy : height y = 0) :
    x = y := by
  obtain ⟨n, i⟩ := x
  obtain ⟨m, j⟩ := y
  obtain rfl : n = m := h
  simp only [height, ite_eq_left_iff, Nat.add_eq_zero_iff, one_ne_zero, and_false, imp_false,
    not_not] at hx hy
  rw [hx, hy]

/-- The distance through a third vertex `z` is longer, by the way to `z` and back. -/
theorem distance_add_le {x y z : Vertex} (hx : z ≠ x) (hy : z ≠ y) :
    distance x y + 2 * height z + (if z.1 = x.1 ∨ z.1 = y.1 then 0 else z.1) ≤
      distance x z + distance z y := by
  unfold distance
  rw [if_neg hx.symm, if_neg hy]
  split_ifs <;> omega

/-- The metric space of the vertices. -/
@[reducible]
noncomputable def metric : MetricSpace Vertex where
  dist x y := distance x y
  dist_self x := by simp [distance]
  dist_comm x y := by rw [distance_comm]
  dist_triangle x y z := by
    norm_cast
    rcases eq_or_ne y x with rfl | hx
    · simp
    rcases eq_or_ne y z with rfl | hz
    · simp
    have := distance_add_le hx hz
    omega
  eq_of_dist_eq_zero {x y} h := by
    by_contra hne
    have h : distance x y = 0 := by exact_mod_cast h
    rw [distance, if_neg hne] at h
    split_ifs at h with h1
    exact hne (eq_of_height h1 (by omega) (by omega))

/-- Sums over finite sets of vertices are bounded by sums over stars. -/
theorem sum_le {φ : Vertex → ℝ} (hφ : 0 ≤ φ) {C : ℝ}
    (h : ∀ N, ∑ n ∈ Finset.range N, ∑ i, φ ⟨n, i⟩ ≤ C) (W : Finset Vertex) : ∑ z ∈ W, φ z ≤ C := by
  refine le_trans ?_ (h (W.sup Sigma.fst + 1))
  rw [Finset.sum_sigma' (Finset.range (W.sup Sigma.fst + 1)) (fun _ => Finset.univ)
    fun n i => φ ⟨n, i⟩]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => ?_) fun z _ _ => hφ z
  simpa [Nat.lt_succ_iff] using Finset.le_sup (f := Sigma.fst) hz

/-- The sum of the squares of the weights of one star, seen from its centre. -/
theorem sum_height (n : ℕ) : ∑ i, (1 / 4 : ℝ) ^ height ⟨n, i⟩ = 2 := by
  rw [Fin.sum_univ_succ]
  simp [height, Fin.succ_ne_zero]
  norm_num

/-- The weight is closed under convolution. -/
theorem sum_mul_le (x y : Vertex) (W : Finset Vertex) :
    ∑ z ∈ W, (1 / 2 : ℝ) ^ distance x z * (1 / 2) ^ distance z y ≤
      10 * (1 / 2) ^ distance x y := by
  let b : ℕ → ℝ := fun n => (if n = x.1 then 1 else 0) + (if n = y.1 then 1 else 0) + (1 / 2) ^ n
  have hb (n) : 0 ≤ b n := by positivity
  have h1 (z : Vertex) : (1 / 2 : ℝ) ^ distance x z * (1 / 2) ^ distance z y ≤
      (1 / 2) ^ distance x y *
        ((if z = x then 1 else 0) + (if z = y then 1 else 0) + (1 / 4) ^ height z * b z.1) := by
    have h0 : 0 ≤ (1 / 4 : ℝ) ^ height z * b z.1 := mul_nonneg (by positivity) (hb _)
    have h0' := mul_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) ^ distance x y) h0
    rcases eq_or_ne z x with rfl | hx
    · rw [if_pos rfl, distance_self, pow_zero, one_mul, mul_add]
      have : 0 ≤ (if z = y then 1 else 0 : ℝ) := by positivity
      nlinarith [this, h0', (by positivity : 0 ≤ (1 / 2 : ℝ) ^ distance z y)]
    rcases eq_or_ne z y with rfl | hy
    · rw [if_pos rfl, if_neg hx, distance_self, pow_zero, mul_one, mul_add]
      nlinarith [h0', (by positivity : 0 ≤ (1 / 2 : ℝ) ^ distance z z)]
    rw [if_neg hx, if_neg hy, zero_add, zero_add, ← pow_add]
    refine (pow_le_pow_of_le_one (by norm_num) (by norm_num) (distance_add_le hx hy)).trans ?_
    rw [pow_add, pow_add, mul_assoc, pow_mul]
    gcongr ?_ * (?_ * ?_)
    · norm_num
    · dsimp only [b]
      have := (by positivity : 0 ≤ (1 / 2 : ℝ) ^ z.1)
      split_ifs <;> first | linarith | simp_all
  have h2 : ∑ z ∈ W, (1 / 4 : ℝ) ^ height z * b z.1 ≤ 8 := by
    refine sum_le (fun z => mul_nonneg (by positivity) (hb _)) (fun N => ?_) W
    simp only [← Finset.sum_mul, sum_height, ← Finset.mul_sum, b, Finset.sum_add_distrib]
    have h3 := sum_geometric_two_le N
    have h4 (k : ℕ) : ∑ n ∈ Finset.range N, (if n = k then 1 else 0 : ℝ) ≤ 1 := by
      rw [Finset.sum_ite_eq']
      split_ifs <;> norm_num
    linarith [h4 x.1, h4 y.1]
  refine (Finset.sum_le_sum fun z _ => h1 z).trans ?_
  rw [← Finset.mul_sum, mul_comm (10 : ℝ)]
  gcongr
  have h4 (v : Vertex) : ∑ z ∈ W, (if z = v then 1 else 0 : ℝ) ≤ 1 := by
    rw [Finset.sum_ite_eq']
    split_ifs <;> norm_num
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  linarith [h4 x, h4 y]

/-- The weight is summable at every vertex. -/
theorem summable_pow_distance (x : Vertex) : Summable fun z => (1 / 2 : ℝ) ^ distance x z := by
  let b : ℕ → ℝ := fun n => (if n = x.1 then 1 else 0) + (1 / 16) ^ (n + 1)
  have h1 (z : Vertex) : (1 / 2 : ℝ) ^ distance x z ≤ b z.1 := by
    by_cases h : z.1 = x.1
    · rw [show b z.1 = 1 + (1 / 16) ^ (z.1 + 1) from congrArg (· + _) (if_pos h)]
      exact (pow_le_one₀ (by norm_num) (by norm_num)).trans (le_add_of_nonneg_right (by positivity))
    · rw [show b z.1 = (1 / 2) ^ (4 * (z.1 + 1)) by simp [b, h, pow_mul]; norm_num]
      refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
      rw [distance, if_neg fun e : x = z => h (congrArg Sigma.fst e).symm,
        if_neg fun e => h e.symm]
      omega
  refine summable_of_sum_le (c := 4 ^ (x.1 + 1) + 1 + 2) (fun z => by positivity) fun W =>
    (Finset.sum_le_sum fun z _ => h1 z).trans (sum_le (fun z => by positivity) (fun N => ?_) W)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h2 (n : ℕ) : ((4 ^ (n + 1) + 1 : ℕ) : ℝ) * b n ≤
      (if n = x.1 then 4 ^ (x.1 + 1) + 1 else 0) + (1 / 2) ^ n := by
    have h3 : ((4 ^ (n + 1) + 1 : ℕ) : ℝ) * (1 / 16) ^ (n + 1) ≤ (1 / 2) ^ n := by
      have h4 : (1 : ℝ) ≤ 4 ^ (n + 1) := one_le_pow₀ (by norm_num)
      calc
        _ ≤ (2 * 4 ^ (n + 1) : ℝ) * (1 / 16) ^ (n + 1) := by
          gcongr
          push_cast
          linarith
        _ = 1 / 2 * (1 / 4) ^ n := by
          rw [mul_assoc, ← mul_pow]
          norm_num [pow_succ]
          ring
        _ ≤ _ := by
          have h5 : (1 / 4 : ℝ) ^ n ≤ (1 / 2) ^ n :=
            pow_le_pow_left₀ (by norm_num) (by norm_num) n
          linarith [(by positivity : 0 ≤ (1 / 4 : ℝ) ^ n)]
    simp only [b, mul_add]
    refine add_le_add (le_of_eq ?_) h3
    split_ifs with h
    · simp [h]
    · simp
  refine (Finset.sum_le_sum fun n _ => h2 n).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
  refine add_le_add ?_ (sum_geometric_two_le N)
  split_ifs
  · exact le_rfl
  · positivity

/-- The sums of the weight are not bounded. -/
theorem exists_lt_sum (C : ℝ) :
    ∃ (x : Vertex) (W : Finset Vertex), C < ∑ z ∈ W, (1 / 2 : ℝ) ^ distance x z := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C (by norm_num : (1 : ℝ) < 2)
  refine ⟨⟨n, 0⟩, Finset.univ.map ((Fin.succEmb (4 ^ (n + 1))).trans
    (.sigmaMk (β := fun n => Fin (4 ^ (n + 1) + 1)) n)), ?_⟩
  have h (i : Fin (4 ^ (n + 1))) : distance ⟨n, 0⟩ ⟨n, i.succ⟩ = n + 1 := by
    simp [distance, height, Fin.succ_ne_zero, (Fin.succ_ne_zero i).symm]
  have h2 : (4 : ℝ) ^ (n + 1) * (1 / 2) ^ (n + 1) = 2 ^ n * 2 := by
    rw [← mul_pow, ← pow_succ]
    norm_num
  rw [Finset.sum_map]
  refine hn.trans_le (le_of_le_of_eq ?_ (Finset.sum_congr rfl fun i _ =>
    congrArg ((1 / 2 : ℝ) ^ ·) (h i).symm))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat, h2]
  linarith [(by positivity : 0 ≤ (2 : ℝ) ^ n)]

end StarOfStars

open StarOfStars in
/-- On an inhomogeneous metric space of sites a positive and non-increasing function `F` need not
be a decay function when the weight `F (dist x y)` satisfies
`LatticeDynamics.IsSummableWeight`: the sums of `F (dist x y)` over the sites `y` are finite, but
they may grow without bound with the site `x`. -/
theorem exists_isSummableWeight_and_not_isDecayFunction :
    ∃ (V : Type) (_ : MetricSpace V) (F : ℝ → ℝ), (∀ r, 0 ≤ r → 0 < F r) ∧ AntitoneOn F (Ici 0) ∧
      IsSummableWeight (fun x y : V => F (dist x y)) ∧ ∀ C, ¬ IsDecayFunction V F C := by
  let _ := metric
  have h (x y : Vertex) : (1 / 2 : ℝ) ^ (dist x y) = (1 / 2) ^ distance x y :=
    Real.rpow_natCast _ _
  refine ⟨Vertex, inferInstance, fun r => (1 / 2) ^ r, fun r _ => by positivity, fun r _ s _ hrs =>
    Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hrs, ?_, fun _ hF => ?_⟩
  · simp only [h]
    exact ⟨fun x y => by positivity, ⟨10, by norm_num, sum_mul_le⟩, summable_pow_distance⟩
  · obtain ⟨C, hC⟩ := hF.exists_sum_le
    obtain ⟨x, W, hW⟩ := exists_lt_sum C
    simp only [h] at hC
    exact hW.not_ge (hC x W)

end Published.Links.SummableWeight
