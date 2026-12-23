/-
The orthoscheme cone as the product of its slice and a line.
-/
import Canon.Lemmas.Geometry.CATZero.Segments
import Canon.Lemmas.Geometry.OrthoschemeCone.Slice
import Canon.Lemmas.Geometry.OrthoschemeCone.StarMetric

/-!
# The splitting of an orthoscheme cone

Adding weight at the top of the interval moves each point along a line orthogonal to the slice of
coordinate sum zero, so the cone is the product of the slice with a line. The slice is geodesic
with compact balls, and away from the origin it is locally CAT(0) when the cones of the proper
intervals at the interior elements are CAT(0).

## Main results

* `Geometry.OrthoschemeCone.sq_dist_eq_proj`: the distance is that of the product.
* `Geometry.OrthoschemeCone.hasGeodesics`, `Geometry.OrthoschemeCone.Slice.hasGeodesics`: the
  cone and the slice have geodesics.
* `Geometry.OrthoschemeCone.isCATZeroSet_univ_of_slice`: a CAT(0) slice gives a CAT(0) cone.
* `Geometry.OrthoschemeCone.Slice.exists_isCATZeroSet_ball`: small balls away from the origin.
-/

open Set Function Metric

namespace Geometry.OrthoschemeCone

variable {P : Type*} [PartialOrder P] {N : ℕ} {r : P → ℕ} {a b : P}

open Classical in
/-- The point with the weight at `b` raised by `c`. -/
noncomputable def translate (hab : a < b) (c : ℝ) (p : OrthoschemeCone N r a b) :
    OrthoschemeCone N r a b where
  weight z := p.weight z + if z = b then c else 0
  mem z hz := by
    by_cases h : z = b
    · exact ⟨h ▸ hab, h.le⟩
    · exact p.mem z (by simpa [h] using hz)
  chain := (p.chain.insert fun z hz _ => .inr (p.mem z hz).2).mono fun z hz => by
    by_cases h : z = b
    · exact .inl h
    · exact .inr (by simpa [h] using hz)
  nonneg z hz := by simpa [hz] using p.nonneg z hz

theorem translate_zero (hab : a < b) (p : OrthoschemeCone N r a b) : translate hab 0 p = p := by
  ext z
  simp [translate]

theorem translate_translate (hab : a < b) (c c' : ℝ) (p : OrthoschemeCone N r a b) :
    translate hab c (translate hab c' p) = translate hab (c' + c) p := by
  ext z
  simp only [translate]
  split_ifs <;> ring

/-- Translations keep points in one chamber. -/
theorem Joined.translate {p q : OrthoschemeCone N r a b} (h : Joined p q) (hab : a < b)
    (c c' : ℝ) : Joined (translate hab c p) (OrthoschemeCone.translate hab c' q) := by
  refine (h.insert (a := b) fun z hz _ => .inr ?_).mono fun z hz => ?_
  · exact hz.elim (fun hz => (p.mem z hz).2) (fun hz => (q.mem z hz).2)
  · by_cases hb : z = b
    · exact .inl hb
    · exact .inr (hz.imp (fun hz => by simpa [OrthoschemeCone.translate, hb] using hz)
        (fun hz => by simpa [OrthoschemeCone.translate, hb] using hz))

variable [Fintype P]

variable (N r a b) in
/-- The coordinates of the weight `1` at `b`. -/
noncomputable def topVec : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun i => if r a ≤ i ∧ (i : ℕ) < r b then 1 else 0

theorem vec_translate (hab : a < b) (c : ℝ) (p : OrthoschemeCone N r a b) :
    vec (translate hab c p) = vec p + c • topVec N r a b := by
  classical
  ext i
  simp only [vec, topVec, tail, translate, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  by_cases hi : r a ≤ i
  · have e : ∀ z, (if (i : ℕ) < r z then p.weight z + (if z = b then c else 0) else 0) =
        (if (i : ℕ) < r z then p.weight z else 0) +
          (if z = b then (if (i : ℕ) < r b then c else 0) else 0) := fun z => by
      split_ifs <;> simp_all
    simp only [hi, if_true, true_and, e, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, mul_ite, mul_one, mul_zero]
  · simp [hi]

omit [Fintype P] in
/-- The interval has positive length. -/
theorem topLength_pos (hr : StrictMono r) (hab : a < b) : (0 : ℝ) < r b - r a :=
  sub_pos.2 (Nat.cast_lt.2 (hr hab))

omit [Fintype P] in
theorem sum_topVec (hr : StrictMono r) (hN : ∀ z, r z ≤ N) (hab : a < b) :
    ∑ i, topVec N r a b i = (r b : ℝ) - r a := by
  simp only [topVec, Finset.sum_boole]
  rw [show (Finset.univ.filter fun i : Fin N => r a ≤ i ∧ (i : ℕ) < r b).card = r b - r a from ?_,
    Nat.cast_sub (hr hab).le]
  rw [← Finset.card_map Fin.valEmbedding, ← Nat.card_Ico]
  congr 1
  ext i
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
    Finset.mem_Ico]
  exact ⟨fun ⟨j, hj, e⟩ => e ▸ hj, fun h => ⟨⟨i, h.2.trans_le (hN b)⟩, h, rfl⟩⟩

variable (hr : StrictMono r) (hN : ∀ z, r z ≤ N) (hab : a < b)
include hr hN hab

omit [Fintype P] in
theorem inner_topVec_self : inner ℝ (topVec N r a b) (topVec N r a b) = (r b : ℝ) - r a := by
  rw [← sum_topVec hr hN hab, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ => by simp [topVec]

omit hN hab in
theorem inner_vec_topVec (p : OrthoschemeCone N r a b) :
    inner ℝ (vec p) (topVec N r a b) = ∑ i, vec p i := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases ha : r a ≤ (i : ℕ)
  · by_cases hb : (i : ℕ) < r b
    · simp [topVec, ha, hb]
    · have : tail r i p.weight = 0 := Finset.sum_eq_zero fun z _ => by
        by_cases hz : p.weight z = 0
        · simp [hz]
        · have := hr.monotone (p.mem z hz).2
          rw [if_neg (by omega)]
      simp [vec, ha, this]
  · simp [vec, ha]

theorem sum_vec_translate (c : ℝ) (p : OrthoschemeCone N r a b) :
    ∑ i, vec (translate hab c p) i = ∑ i, vec p i + c * ((r b : ℝ) - r a) := by
  simp only [vec_translate, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, sum_topVec hr hN hab]

/-- The point of the slice on the line through a point. -/
noncomputable def proj (p : OrthoschemeCone N r a b) : Slice N r a b :=
  ⟨translate hab (-(∑ i, vec p i) / ((r b : ℝ) - r a)) p, by
    rw [sum_vec_translate hr hN hab, div_mul_cancel₀ _ (topLength_pos hr hab).ne',
      add_neg_cancel]⟩

theorem proj_translate (c : ℝ) (P₀ : Slice N r a b) :
    proj hr hN hab (translate hab c P₀.1) = P₀ := by
  refine Subtype.ext ?_
  simp only [proj]
  rw [sum_vec_translate hr hN hab, P₀.2, zero_add, translate_translate, neg_div,
    mul_div_cancel_right₀ _ (topLength_pos hr hab).ne', add_neg_cancel, translate_zero]

theorem proj_coe (P₀ : Slice N r a b) : proj hr hN hab P₀.1 = P₀ := by
  simpa [translate_zero] using proj_translate hr hN hab 0 P₀

theorem translate_proj (p : OrthoschemeCone N r a b) :
    translate hab ((∑ i, vec p i) / ((r b : ℝ) - r a)) (proj hr hN hab p).1 = p := by
  rw [proj, translate_translate, neg_div, neg_add_cancel, translate_zero]

/-- In a chamber the distance is that of the product. -/
theorem sq_norm_vec_sub_eq_proj (p q : OrthoschemeCone N r a b) :
    ‖vec p - vec q‖ ^ 2 = ‖vec (proj hr hN hab p).1 - vec (proj hr hN hab q).1‖ ^ 2 +
      (∑ i, vec p i - ∑ i, vec q i) ^ 2 / ((r b : ℝ) - r a) := by
  have hk := topLength_pos hr hab
  simp only [proj, vec_translate]
  rw [show vec p + (-(∑ i, vec p i) / ((r b : ℝ) - r a)) • topVec N r a b -
      (vec q + (-(∑ i, vec q i) / ((r b : ℝ) - r a)) • topVec N r a b) =
      vec p - vec q -
        ((∑ i, vec p i - ∑ i, vec q i) / ((r b : ℝ) - r a)) • topVec N r a b by module,
    norm_sub_sq_real (vec p - vec q) (_ • _), real_inner_smul_right, inner_sub_left,
    inner_vec_topVec hr,
    inner_vec_topVec hr, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    ← real_inner_self_eq_norm_sq (topVec N r a b), inner_topVec_self hr hN hab]
  field_simp
  ring

omit hr hN in
theorem dist_translate_le (c : ℝ) (p q : OrthoschemeCone N r a b) :
    dist (translate hab c p) (translate hab c q) ≤ dist p q :=
  le_dist_of_forall_broken fun L hL => dist_le_of_broken <| by
    induction hL with
    | refl => exact .refl
    | @step x y L _ hj ih =>
      have := ih.step (hj.translate hab c c)
      rwa [vec_translate, vec_translate, add_sub_add_right_eq_sub] at this

omit hr hN in
theorem dist_translate_translate (c : ℝ) (p q : OrthoschemeCone N r a b) :
    dist (translate hab c p) (translate hab c q) = dist p q := by
  refine le_antisymm (dist_translate_le hab c p q) ?_
  have := dist_translate_le hab (-c) (translate hab c p) (translate hab c q)
  rwa [translate_translate, translate_translate, add_neg_cancel, translate_zero,
    translate_zero] at this

/-- The product distance is at most the distance. -/
theorem sqrt_sq_dist_proj_le (p q : OrthoschemeCone N r a b) :
    √(dist (proj hr hN hab p) (proj hr hN hab q) ^ 2 +
      ((∑ i, vec p i - ∑ i, vec q i) / √((r b : ℝ) - r a)) ^ 2) ≤ dist p q := by
  refine le_dist_of_forall_broken fun L hL => ?_
  induction hL with
  | refl => simp
  | @step x y L _ hj ih =>
    refine le_trans ?_ (add_le_add ih ((congrArg Real.sqrt
      (sq_norm_vec_sub_eq_proj hr hN hab x y)).ge.trans (Real.sqrt_sq (norm_nonneg _)).le))
    have e : dist (proj hr hN hab x) (proj hr hN hab y) =
        ‖vec (proj hr hN hab x).1 - vec (proj hr hN hab y).1‖ :=
      dist_eq_of_joined (hj.translate hab _ _)
    rw [← e, ← Real.sq_sqrt (topLength_pos hr hab).le,
      ← div_pow, Real.sq_sqrt (topLength_pos hr hab).le]
    refine le_trans (Real.sqrt_le_sqrt (add_le_add ?_ (le_of_eq ?_)))
      (sqrt_sq_add_sq_triangle _ _ _ _)
    · exact pow_le_pow_left₀ dist_nonneg (dist_triangle _ _ _) 2
    · rw [← add_div, sub_add_sub_cancel]

/-- A broken line gives one in the slice, no longer, and its tilts along the line. -/
theorem Broken.exists_tilt {p q : OrthoschemeCone N r a b} {L : ℝ} (h : Broken p q L) :
    ∃ L' ≤ L, 0 ≤ L' ∧ ∀ c : ℝ, Broken (proj hr hN hab p).1
      (translate hab (c * L') (proj hr hN hab q).1)
      (L' * √(1 + c ^ 2 * ((r b : ℝ) - r a))) := by
  induction h with
  | refl => exact ⟨0, le_rfl, le_rfl, fun c => by simpa [translate_zero] using Broken.refl⟩
  | @step x y L _ hj ih =>
    obtain ⟨L', hle, h0, htilt⟩ := ih
    set l := ‖vec (proj hr hN hab x).1 - vec (proj hr hN hab y).1‖ with hl
    have hll : l ≤ ‖vec x - vec y‖ := by
      refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
      rw [sq_norm_vec_sub_eq_proj hr hN hab x y]
      exact le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (topLength_pos hr hab).le)
    refine ⟨L' + l, add_le_add hle hll, add_nonneg h0 (norm_nonneg _), fun c => ?_⟩
    have hj' : Joined (translate hab (c * L') (proj hr hN hab x).1)
        (translate hab (c * (L' + l)) (proj hr hN hab y).1) :=
      (hj.translate hab _ _).translate hab _ _
    have e : ‖vec (translate hab (c * L') (proj hr hN hab x).1) -
        vec (translate hab (c * (L' + l)) (proj hr hN hab y).1)‖ =
        l * √(1 + c ^ 2 * ((r b : ℝ) - r a)) := by
      have hk := topLength_pos hr hab
      refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))).1 ?_
      rw [sq_norm_vec_sub_eq_proj hr hN hab, proj_translate, proj_translate,
        sum_vec_translate hr hN hab, sum_vec_translate hr hN hab, (proj hr hN hab x).2,
        (proj hr hN hab y).2, ← hl, mul_pow, Real.sq_sqrt (by positivity)]
      field_simp
      ring
    have := (htilt c).step hj'
    rwa [e, ← add_mul] at this

/-- From the slice a translated point is no further than in the product. -/
theorem dist_translate_right_le (P₀ Q₀ : Slice N r a b) (c : ℝ) :
    dist P₀.1 (translate hab c Q₀.1) ≤ √(dist P₀ Q₀ ^ 2 + c ^ 2 * ((r b : ℝ) - r a)) := by
  have hk := topLength_pos hr hab
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨L, hL, hB⟩ := exists_broken_lt
    (lt_add_of_pos_right (dist P₀.1 Q₀.1) hη)
  obtain ⟨L', hle, h0, htilt⟩ := hB.exists_tilt hr hN hab
  rw [proj_coe hr hN hab, proj_coe hr hN hab] at htilt
  have hmono : √(dist P₀ Q₀ ^ 2 + c ^ 2 * ((r b : ℝ) - r a)) + η ≥
      √((dist P₀ Q₀ + η) ^ 2 + c ^ 2 * ((r b : ℝ) - r a)) := by
    have := sqrt_sq_add_sq_triangle (dist P₀ Q₀) (c * √((r b : ℝ) - r a)) η 0
    simpa [mul_pow, Real.sq_sqrt hk.le, Real.sqrt_sq hη.le] using this
  rcases h0.eq_or_lt with h | h
  · have hd := dist_le_of_broken (htilt 0)
    rw [← h, mul_zero, zero_mul, translate_zero] at hd
    have hs : dist Q₀.1 (translate hab c Q₀.1) = |c| * √((r b : ℝ) - r a) := by
      rw [dist_eq_of_joined (by simpa [translate_zero] using (joined_self Q₀.1).translate hab 0 c),
        vec_translate, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
        norm_eq_sqrt_real_inner, inner_topVec_self hr hN hab]
    refine ((dist_triangle _ Q₀.1 _).trans (add_le_add hd hs.le)).trans ?_
    refine le_add_of_le_of_nonneg ?_ hη.le
    rw [zero_add, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg c)]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
  · have hd := dist_le_of_broken (htilt (c / L'))
    rw [div_mul_cancel₀ _ h.ne'] at hd
    refine hd.trans ((le_of_eq ?_).trans ((Real.sqrt_le_sqrt (add_le_add_left
      (pow_le_pow_left₀ h0 (hle.trans hL.le) 2) _)).trans hmono))
    rw [← Real.sqrt_sq h0, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h0]
    congr 1
    field_simp

/-- **The cone is the product of the slice and a line.** -/
theorem sq_dist_eq_proj (p q : OrthoschemeCone N r a b) :
    dist p q ^ 2 = dist (proj hr hN hab p) (proj hr hN hab q) ^ 2 +
      (∑ i, vec p i - ∑ i, vec q i) ^ 2 / ((r b : ℝ) - r a) := by
  have hk := topLength_pos hr hab
  have h₁ := sqrt_sq_dist_proj_le hr hN hab p q
  have h₂ := dist_translate_right_le hr hN hab (proj hr hN hab p) (proj hr hN hab q)
    (∑ i, vec q i / ((r b : ℝ) - r a) - ∑ i, vec p i / ((r b : ℝ) - r a))
  rw [← dist_translate_translate hab (∑ i, vec p i / ((r b : ℝ) - r a)) _
    (translate hab _ _), translate_translate, sub_add_cancel] at h₂
  simp only [← Finset.sum_div, translate_proj] at h₂
  have e : ((∑ i, vec q i) / ((r b : ℝ) - r a) - (∑ i, vec p i) / ((r b : ℝ) - r a)) ^ 2 *
      ((r b : ℝ) - r a) = (∑ i, vec p i - ∑ i, vec q i) ^ 2 / ((r b : ℝ) - r a) := by
    field_simp
    ring
  rw [div_pow, Real.sq_sqrt hk.le] at h₁
  rw [e] at h₂
  rw [le_antisymm h₂ h₁, Real.sq_sqrt (by positivity)]

omit hab in
/-- The cone has geodesics. -/
theorem hasGeodesics : HasGeodesics (OrthoschemeCone N r a b) := by
  have := properSpace (a := a) (b := b) hr hN
  refine hasGeodesics_of_approx fun y z ε hε => ?_
  obtain ⟨m, hm, hm'⟩ := exists_dist_le_dist_le y z (div_nonneg dist_nonneg zero_le_two)
    (half_le_self dist_nonneg) hε
  exact ⟨m, by linarith, by linarith⟩

omit hab in
/-- The slice has compact balls. -/
theorem Slice.properSpace : ProperSpace (Slice N r a b) := by
  have := OrthoschemeCone.properSpace (a := a) (b := b) hr hN
  refine .of_isClosed (isClosed_eq ?_ continuous_const)
  have hv : Continuous (vec (N := N) (r := r) (a := a) (b := b)) :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun p q => by
      rw [dist_eq_norm, NNReal.coe_one, one_mul]
      exact norm_vec_sub_le_dist p q).continuous
  exact continuous_finsetSum _ fun i _ => (PiLp.continuous_apply 2 _ i).comp hv

/-- The projection to the slice does not increase distances. -/
theorem dist_proj_le (P₀ : Slice N r a b) (m : OrthoschemeCone N r a b) :
    dist P₀ (proj hr hN hab m) ≤ dist P₀.1 m := by
  have := sq_dist_eq_proj hr hN hab P₀.1 m
  rw [proj_coe] at this
  refine le_of_pow_le_pow_left₀ two_ne_zero dist_nonneg (this ▸ ?_)
  exact le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (topLength_pos hr hab).le)

/-- The slice has geodesics. -/
theorem Slice.hasGeodesics : HasGeodesics (Slice N r a b) := by
  have := Slice.properSpace (a := a) (b := b) hr hN
  refine hasGeodesics_of_approx fun y z ε hε => ?_
  obtain ⟨m, hm, hm'⟩ := exists_dist_le_dist_le y.1 z.1 (div_nonneg dist_nonneg zero_le_two)
    (half_le_self dist_nonneg) hε
  refine ⟨proj hr hN hab m, (dist_proj_le hr hN hab y m).trans ?_, ?_⟩
  · rw [Subtype.dist_eq]; linarith
  · rw [dist_comm, Subtype.dist_eq y z]
    refine (dist_proj_le hr hN hab z m).trans ?_
    rw [dist_comm]; linarith

omit hab in
/-- Points of the slice at distance `0` are equal. -/
theorem Slice.eq_of_dist_eq_zero {P₀ Q₀ : Slice N r a b} (h : dist P₀ Q₀ = 0) : P₀ = Q₀ :=
  Subtype.ext (OrthoschemeCone.eq_of_dist_eq_zero hr hN h)

/-- **A CAT(0) slice gives a CAT(0) cone.** -/
theorem isCATZeroSet_univ_of_slice (h : IsCATZeroSet (univ : Set (Slice N r a b))) :
    IsCATZeroSet (univ : Set (OrthoschemeCone N r a b)) := by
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
  have hk := topLength_pos hr hab
  refine h.of_sq_dist_eq hR (f := proj hr hN hab)
    (g := fun p => (∑ i, vec p i) / √((r b : ℝ) - r a))
    (fun p _ q _ => ?_) (fun p _ => ⟨trivial, trivial⟩) fun P₀ _ x _ => ?_
  · rw [sq_dist_eq_proj hr hN hab p q, Real.dist_eq, sq_abs, ← sub_div, div_pow,
      Real.sq_sqrt hk.le]
  · refine ⟨translate hab (x / √((r b : ℝ) - r a)) P₀.1, trivial, proj_translate hr hN hab _ _, ?_⟩
    simp only [sum_vec_translate hr hN hab, P₀.2, zero_add]
    rw [div_mul_eq_mul_div, div_div, Real.mul_self_sqrt hk.le, mul_div_assoc, div_self hk.ne',
      mul_one]

/-- A point of the slice away from the origin has weight at an interior element. -/
theorem Slice.exists_weight_pos {P₀ : Slice N r a b}
    (h : P₀ ≠ (sliceRadial hr hN).origin) : ∃ v, a < v ∧ v < b ∧ 0 < P₀.1.weight v := by
  by_contra! hc
  have hz : ∀ z, z ≠ b → P₀.1.weight z = 0 := fun z hz => by
    by_contra hne
    have hm := P₀.1.mem z hne
    exact hne (le_antisymm (hc z hm.1 (lt_of_le_of_ne hm.2 hz)) (P₀.1.nonneg z hz))
  set o := (sliceRadial (a := a) (b := b) hr hN).origin
  have e : P₀.1 = translate hab (P₀.1.weight b) o.1 := by
    ext z
    rcases eq_or_ne z b with rfl | hzb
    · simp [o, sliceRadial, translate]
    · simp [o, sliceRadial, translate, hz z hzb, hzb]
  have hs := P₀.2
  rw [e, sum_vec_translate hr hN hab, o.2, zero_add, mul_eq_zero,
    or_iff_left (topLength_pos hr hab).ne'] at hs
  exact h (Subtype.ext (by rw [e, hs, translate_zero]))

/-- **Away from the origin the slice is locally CAT(0)**, when the cones of the proper intervals
at interior elements are CAT(0). -/
theorem Slice.exists_isCATZeroSet_ball
    (hI : ∀ v, a < v → v < b → IsCATZeroSet (univ : Set (OrthoschemeCone N r a v)) ∧
      IsCATZeroSet (univ : Set (OrthoschemeCone N r v b)))
    {P₀ : Slice N r a b} (h : P₀ ≠ (sliceRadial hr hN).origin) :
    ∃ ρ > 0, IsCATZeroSet (ball P₀ ρ) := by
  obtain ⟨v, hav, hvb, hv⟩ := Slice.exists_weight_pos hr hN hab h
  have hC := isCATZeroSet_closedBall_of_pos hr hN hav hvb (y := P₀.1)
    (ε := P₀.1.weight v / 24) (by positivity) (by linarith) (OrthoschemeCone.hasGeodesics hr hN)
    (OrthoschemeCone.hasGeodesics hr hN) (hI v hav hvb).1 (hI v hav hvb).2
  refine ⟨P₀.1.weight v / 24, by positivity, fun y hy z hz => ?_,
    fun x hx y hy z hz m hm hmid => ?_⟩
  · obtain ⟨m, hm, hmid⟩ := hC.exists_midpoint y.1 (ball_subset_closedBall hy) z.1
      (ball_subset_closedBall hz)
    have h₁ := hmid.1 ▸ dist_proj_le hr hN hab y m
    have h₂ := (dist_comm z.1 m).trans hmid.2 ▸ dist_proj_le hr hN hab z m
    have ht := dist_triangle y (proj hr hN hab m) z
    rw [← Subtype.dist_eq] at h₁ h₂
    rw [dist_comm z] at h₂
    refine ⟨proj hr hN hab m, mem_ball'.2 (lt_of_le_of_lt (dist_proj_le hr hN hab P₀ m) ?_),
      le_antisymm h₁ (by linarith), le_antisymm h₂ (by linarith)⟩
    have hq := hC.sq_dist_le P₀.1 (mem_closedBall_self (by positivity)) y.1
      (ball_subset_closedBall hy) z.1 (ball_subset_closedBall hz) m hm hmid
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    have hy' := pow_lt_pow_left₀ (mem_ball'.1 hy) dist_nonneg two_ne_zero
    have hz' := pow_lt_pow_left₀ (mem_ball'.1 hz) dist_nonneg two_ne_zero
    rw [Subtype.dist_eq] at hy' hz'
    linarith [sq_nonneg (dist y.1 z.1)]
  · simp only [Subtype.dist_eq] at hmid ⊢
    exact hC.sq_dist_le x.1 (ball_subset_closedBall hx) y.1 (ball_subset_closedBall hy) z.1
      (ball_subset_closedBall hz) m.1 (ball_subset_closedBall hm) hmid

end Geometry.OrthoschemeCone
