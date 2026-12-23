/-
Quasiconformal homeomorphisms of hyperbolic space change small distances by a bounded amount.
-/
import Canon.Lemmas.Analysis.Quasiconformal.Interior
import Canon.Lemmas.Hyperbolic.HalfSpaceModelProper
import Canon.Lemmas.Hyperbolic.Rigidity.Morse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Quasiconformal homeomorphisms of the upper half-space in Euclidean coordinates

A homeomorphism of hyperbolic space whose linear dilatation for the hyperbolic distance is bounded
has bounded Euclidean eccentricity in the coordinates of the upper half-space. The Euclidean balls
used have centre `x` and radius a tenth of the height of `x`. By quasisymmetry on such a ball its
image contains a ball about the image of `x` which cannot reach the boundary hyperplane, so the
image of the ball has bounded hyperbolic diameter.

## Main results

* `Hyperbolic.HalfSpaceModel.exists_distortionAt_euclidMap`: eccentricity in coordinates.
* `Hyperbolic.HalfSpaceModel.exists_dist_le_of_distortion`: the bound on small distances.
* `Hyperbolic.HalfSpaceModel.exists_distortionAt_symm`: the inverse satisfies the same hypothesis.
-/

open Real Metric Set Filter MeasureTheory Module Quasiconformal
open scoped Topology

noncomputable section

namespace Hyperbolic.HalfSpaceModel

variable {n : ℕ}

/-- A self map of the upper half-space in Euclidean coordinates, zero below the hyperplane. -/
def euclidMap (φ : HalfSpaceModel n → HalfSpaceModel n) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  if h : 0 < x (Fin.last n) then (φ ⟨x, h⟩).1 else 0

/-- In coordinates the map takes the coordinates of a point to those of its image. -/
theorem euclidMap_val (φ : HalfSpaceModel n → HalfSpaceModel n) (x : HalfSpaceModel n) :
    euclidMap φ x.1 = (φ x).1 := by
  rw [euclidMap, dif_pos x.2]
  rfl

/-- The point of the upper half-space with given coordinates. -/
theorem exists_val_eq {w : EuclideanSpace ℝ (Fin (n + 1))} (h : 0 < w (Fin.last n)) :
    ∃ p : HalfSpaceModel n, p.1 = w :=
  ⟨⟨w, h⟩, rfl⟩

/-- A Euclidean ball of radius at most the height lies in the upper half-space. -/
theorem closedBall_subset_upper (x : HalfSpaceModel n) {r : ℝ} (hr : r < x.height) :
    closedBall x.1 r ⊆ {y | 0 < y (Fin.last n)} := fun y hy => by
  have h1 := PiLp.norm_apply_le (x.1 - y) (Fin.last n)
  rw [PiLp.sub_apply, Real.norm_eq_abs] at h1
  rw [mem_closedBall', dist_eq_norm] at hy
  have h2 := le_abs_self (x.1 (Fin.last n) - y (Fin.last n))
  have h3 : x.height = x.1 (Fin.last n) := rfl
  simp only [mem_ofPred_eq]
  linarith

/-- The radius of a Euclidean ball inside the upper half-space is at most the height of its
centre. -/
theorem radius_le_height (x : HalfSpaceModel n) {ρ : ℝ}
    (h : ball x.1 ρ ⊆ {y | 0 < y (Fin.last n)}) : ρ ≤ x.height := by
  by_contra hcon
  push Not at hcon
  have hmem : x.1 - EuclideanSpace.single (Fin.last n) x.height ∈ ball x.1 ρ := by
    rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, PiLp.norm_single, Real.norm_eq_abs,
      abs_of_pos (show 0 < x.height from x.2)]
    exact hcon
  have := h hmem
  simp only [mem_ofPred_eq, PiLp.sub_apply, PiLp.single_apply, if_true] at this
  exact lt_irrefl _ (this.trans_le (le_of_eq (sub_self x.height)))

/-- The squared Euclidean distance from the hyperbolic distance and the two heights. -/
theorem norm_sub_sq_eq_cosh (x y : HalfSpaceModel n) :
    ‖x.1 - y.1‖ ^ 2 = 2 * x.height * y.height * (Real.cosh (dist x y) - 1) := by
  have hx : 0 < x.height := x.2
  have hy : 0 < y.height := y.2
  rw [cosh_dist]
  field_simp
  ring

/-- Of two points near `x`, the one much closer in coordinates is closer hyperbolically. -/
theorem dist_lt_dist_of_norm_lt (x y z : HalfSpaceModel n)
    (h : ‖x.1 - y.1‖ ^ 2 * z.height < ‖x.1 - z.1‖ ^ 2 * y.height) : dist x y < dist x z := by
  have hx : 0 < x.height := x.2
  have hy : 0 < y.height := y.2
  have hz : 0 < z.height := z.2
  by_contra hcon
  push Not at hcon
  have h1 : Real.cosh (dist x z) ≤ Real.cosh (dist x y) :=
    Real.cosh_strictMonoOn.monotoneOn (mem_Ici.2 dist_nonneg) (mem_Ici.2 dist_nonneg) hcon
  rw [norm_sub_sq_eq_cosh, norm_sub_sq_eq_cosh] at h
  nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * x.height * y.height * z.height)]

/-- For a small hyperbolic distance the Euclidean distance is comparable to it times the
height. -/
theorem norm_sub_bounds {x y : HalfSpaceModel n} (h : dist x y ≤ 1 / 2) :
    ‖x.1 - y.1‖ ≤ 2 * x.height * dist x y ∧ x.height * dist x y ≤ 2 * ‖x.1 - y.1‖ := by
  have hx : 0 < x.height := x.2
  have hd : 0 ≤ dist x y := dist_nonneg
  have hsq := norm_sub_sq_eq_cosh x y
  have hlow : dist x y ^ 2 / 2 ≤ Real.cosh (dist x y) - 1 := by
    have := sq_div_two_le_cosh_sub_one (dist x y)
    linarith
  have hup : Real.cosh (dist x y) - 1 ≤ dist x y ^ 2 := by
    have h1 := Real.cosh_le_exp_half_sq (dist x y)
    have h2 : dist x y ^ 2 / 2 < 1 := by nlinarith
    have h3 := Real.exp_bound_div_one_sub_of_interval (x := dist x y ^ 2 / 2) (by positivity) h2
    have h4 : 1 / (1 - dist x y ^ 2 / 2) ≤ 1 + dist x y ^ 2 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [mul_nonneg (sq_nonneg (dist x y)) hd]
    linarith
  have hexp : Real.exp (dist x y) ≤ 2 := by
    have h3 := Real.exp_bound_div_one_sub_of_interval (x := dist x y) hd (by linarith)
    refine h3.trans ?_
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hneg : 1 / 2 ≤ Real.exp (-dist x y) := by
    linarith [Real.add_one_le_exp (-dist x y)]
  have hy1 : x.height / 2 ≤ y.height := by
    have := height_mul_exp_neg_dist_le x y
    nlinarith
  have hy2 : y.height ≤ 2 * x.height := by
    have := height_mul_exp_neg_dist_le y x
    rw [dist_comm] at this
    nlinarith [show 0 < y.height from y.2]
  constructor
  · refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    rw [hsq]
    nlinarith [mul_le_mul hy2 hup (by linarith [Real.one_le_cosh (dist x y)]) (by positivity)]
  · refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    rw [mul_pow 2 (‖x.1 - y.1‖), hsq]
    nlinarith [mul_le_mul hy1 hlow (by positivity) (show 0 ≤ y.height from y.2.le)]

/-- A homeomorphism of the upper half-space is in coordinates an embedding on a Euclidean ball
well inside, given bounded eccentricity. -/
theorem isEmbeddingOn_euclidMap (φ : HalfSpaceModel n ≃ₜ HalfSpaceModel n) {M : ℝ}
    (h : ∀ x : HalfSpaceModel n, DistortionAt (euclidMap φ) M x.1) (x₀ : HalfSpaceModel n) :
    IsEmbeddingOn (euclidMap φ) (ball x₀.1 (9 / 10 * x₀.height)) := by
  have hh : 0 < x₀.height := x₀.2
  have hup := closedBall_subset_upper x₀ (show 9 / 10 * x₀.height < x₀.height by linarith)
  have hrange : ∀ y ∈ closedBall x₀.1 (9 / 10 * x₀.height), ∃ p : HalfSpaceModel n, p.1 = y :=
    fun y hy => exists_val_eq (hup hy)
  have hcomp : IsCompact (Subtype.val ⁻¹' closedBall x₀.1 (9 / 10 * x₀.height) :
      Set (HalfSpaceModel n)) :=
    (isOpenEmbedding_val.isInducing.isCompact_preimage_iff fun y hy => hrange y hy).2
      (isCompact_closedBall _ _)
  have hopen : ∀ V ⊆ ball x₀.1 (9 / 10 * x₀.height),
      euclidMap φ '' V = Subtype.val '' (φ '' (Subtype.val ⁻¹' V)) := fun V hV => by
    ext w
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨p, rfl⟩ := hrange _ (ball_subset_closedBall (hV hy))
      exact ⟨φ p, ⟨p, hy, rfl⟩, (euclidMap_val _ p).symm⟩
    · rintro ⟨-, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨p.1, hp, euclidMap_val _ p⟩
  refine ⟨isOpen_ball, ?_, ?_, ?_, ?_, M, ?_⟩
  · intro y hy
    obtain ⟨p, rfl⟩ := hrange _ (ball_subset_closedBall hy)
    refine ContinuousAt.continuousWithinAt (isOpenEmbedding_val.continuousAt_iff.1 ?_)
    refine (continuous_subtype_val.comp φ.continuous).continuousAt.congr ?_
    exact Eventually.of_forall fun q => (euclidMap_val _ q).symm
  · intro a ha b hb hab
    obtain ⟨p, rfl⟩ := hrange _ (ball_subset_closedBall ha)
    obtain ⟨q, rfl⟩ := hrange _ (ball_subset_closedBall hb)
    rw [euclidMap_val, euclidMap_val] at hab
    rw [φ.injective (Subtype.ext hab)]
  · intro V hV hVo
    rw [hopen V hV]
    exact isOpenEmbedding_val.isOpenMap _
      (φ.isOpenMap _ (hVo.preimage continuous_subtype_val))
  · refine (((hcomp.image φ.continuous).image continuous_subtype_val).isBounded).subset ?_
    rw [hopen _ subset_rfl]
    exact image_mono (image_mono (preimage_mono ball_subset_closedBall))
  · intro y hy
    obtain ⟨p, rfl⟩ := hrange _ (ball_subset_closedBall hy)
    exact h p

/-- **The dilatation in coordinates**: if the images of small hyperbolic spheres have bounded
eccentricity for the hyperbolic distance, then so do those of small Euclidean spheres in the
coordinates of the upper half-space. -/
theorem exists_distortionAt_euclidMap (φ : HalfSpaceModel n ≃ₜ HalfSpaceModel n) {M : ℝ}
    (hφ : ∀ x, ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ y z, dist y x = s → dist z x = s →
      dist (φ y) (φ x) ≤ M * dist (φ z) (φ x)) (x : HalfSpaceModel n) :
    DistortionAt (euclidMap φ) (4 * max M 0) x.1 := by
  intro c hc
  have hx : 0 < x.height := x.2
  have hv := isOpenEmbedding_val (n := n)
  obtain ⟨s₀, hs₀, hs₀'⟩ := Metric.mem_nhdsWithin_iff.1 (hφ x)
  obtain ⟨δ, hδ, hδφ⟩ := Metric.continuousAt_iff.1 φ.continuous.continuousAt (1 / 2) (by norm_num)
  set σ := min s₀ δ
  have hσ : 0 < σ := lt_min hs₀ hδ
  have hN : ∀ᶠ w in 𝓝 x.1, ∀ q : HalfSpaceModel n, q.1 = w →
      dist q x < σ ∧ q.height < c * x.height ∧ x.height / c < q.height := by
    have h1 : Tendsto (Subtype.val : HalfSpaceModel n → EuclideanSpace ℝ (Fin (n + 1))) (𝓝 x)
        (𝓝 x.1) := continuous_subtype_val.tendsto x
    have hcx : x.height / c < x.height ∧ x.height < c * x.height :=
      ⟨div_lt_self hx hc, lt_mul_of_one_lt_left hx hc⟩
    have h2 : ∀ᶠ q in 𝓝 x, dist q x < σ ∧ q.height < c * x.height ∧ x.height / c < q.height :=
      (Metric.eventually_nhds_iff.2 ⟨σ, hσ, fun {q} hq => hq⟩).and
        (((continuous_apply (Fin.last n)).comp
          ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)).continuousAt.eventually
          (Ioo_mem_nhds hcx.1 hcx.2) |>.mono fun q hq => ⟨hq.2, hq.1⟩)
    have h3 : ∀ᶠ w in map (Subtype.val : HalfSpaceModel n → EuclideanSpace ℝ (Fin (n + 1))) (𝓝 x),
        ∀ q : HalfSpaceModel n, q.1 = w → dist q x < σ ∧ q.height < c * x.height ∧
          x.height / c < q.height :=
      eventually_map.2 (h2.mono fun q hq q' hq' => by rwa [Subtype.ext hq'])
    rwa [hv.map_nhds_eq x] at h3
  obtain ⟨ε, hε, hεN⟩ := Metric.eventually_nhds_iff.1 hN
  have hlim : 0 < min ε (x.height / 2) / c := div_pos (lt_min hε (half_pos hx))
    (zero_lt_one.trans hc)
  filter_upwards [Ioo_mem_nhdsGT hlim] with r ⟨hr0, hr⟩ y z hy hz
  rw [lt_div_iff₀ (zero_lt_one.trans hc), lt_min_iff] at hr
  have hup := closedBall_subset_upper x (show x.height / 2 < x.height by linarith)
  have hyB : y ∈ closedBall x.1 (x.height / 2) := mem_closedBall.2 (by
    rw [hy]; nlinarith)
  have hzB : z ∈ closedBall x.1 (x.height / 2) := mem_closedBall.2 (by
    rw [hz]; nlinarith)
  obtain ⟨p, rfl⟩ := exists_val_eq (hup hyB)
  obtain ⟨q, rfl⟩ := exists_val_eq (hup hzB)
  obtain ⟨-, -, hp2⟩ := hεN (show dist p.1 x.1 < ε by rw [hy]; nlinarith) p rfl
  obtain ⟨hq0, hq1, -⟩ := hεN (show dist q.1 x.1 < ε by rw [hz]; nlinarith) q rfl
  have hlt : dist p x < dist q x := by
    rw [dist_comm p, dist_comm q]
    refine dist_lt_dist_of_norm_lt x p q ?_
    rw [← dist_eq_norm, ← dist_eq_norm, dist_comm x.1, dist_comm x.1]
    rw [hy, hz]
    rw [div_lt_iff₀ (zero_lt_one.trans hc)] at hp2
    calc r ^ 2 * q.height < r ^ 2 * (c * x.height) :=
          mul_lt_mul_of_pos_left hq1 (by positivity)
      _ ≤ r ^ 2 * (c * (p.height * c)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp2.le (by linarith))
            (by positivity)
      _ = (c * r) ^ 2 * p.height := by ring
  set s := dist q x
  have hs : 0 < s := dist_nonneg.trans_lt hlt
  have hsσ : s < σ := hq0
  have hsφ := hs₀' ⟨by simpa [abs_of_pos hs] using hsσ.trans_le (min_le_left _ _), hs⟩
  have hnear : ∀ w : HalfSpaceModel n, dist w x ≤ s → dist (φ x) (φ w) ≤ 1 / 2 := fun w hw => by
    rw [dist_comm]
    exact (hδφ (hw.trans_lt (hsσ.trans_le (min_le_right _ _)))).le
  have hqq := norm_sub_bounds (hnear q le_rfl)
  simp only [euclidMap_val]
  rw [dist_eq_norm, dist_eq_norm, norm_sub_rev (φ p).1, norm_sub_rev (φ q).1]
  set R := 4 * max M 0 * ‖(φ x).1 - (φ q).1‖
  have hbd : ∀ w : HalfSpaceModel n, dist w x = s → ‖(φ x).1 - (φ w).1‖ ≤ R := fun w hw => by
    have h1 := norm_sub_bounds (hnear w hw.le)
    have h2 : dist (φ x) (φ w) ≤ max M 0 * dist (φ x) (φ q) := by
      rw [dist_comm (φ x), dist_comm (φ x)]
      exact (hsφ w q hw rfl).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
    calc ‖(φ x).1 - (φ w).1‖ ≤ 2 * (φ x).height * dist (φ x) (φ w) := h1.1
      _ ≤ 2 * (φ x).height * (max M 0 * dist (φ x) (φ q)) :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg zero_le_two (φ x).2.le)
      _ = 2 * max M 0 * ((φ x).height * dist (φ x) (φ q)) := by ring
      _ ≤ 2 * max M 0 * (2 * ‖(φ x).1 - (φ q).1‖) :=
          mul_le_mul_of_nonneg_left hqq.2 (mul_nonneg zero_le_two (le_max_right _ _))
      _ = R := by ring
  by_contra hcon
  push Not at hcon
  -- the image of the hyperbolic ball lies in the Euclidean ball of radius `R`
  set O : Set (HalfSpaceModel n) := ball x s
  have hR : 0 ≤ R := by positivity
  have hout : IsPreconnected ((fun t : ℝ => (φ x).1 + t • ((φ p).1 - (φ x).1)) '' Ici 1) :=
    (convex_Ici (1 : ℝ)).isPreconnected.image _ (by fun_prop)
  have hp0 : 0 < ‖(φ x).1 - (φ p).1‖ := hR.trans_lt hcon
  set C : Set (EuclideanSpace ℝ (Fin (n + 1))) := Subtype.val '' (φ '' closedBall x s)
  set V : Set (EuclideanSpace ℝ (Fin (n + 1))) := Subtype.val '' (φ '' O)
  have hC : IsCompact C :=
    ((isCompact_closedBall x s).image φ.continuous).image continuous_subtype_val
  have hV : IsOpen V := hv.isOpenMap _ (φ.isOpenMap _ isOpen_ball)
  have hsub : (fun t : ℝ => (φ x).1 + t • ((φ p).1 - (φ x).1)) '' Ici 1 ⊆ V := by
    refine IsPreconnected.subset_left_of_subset_union hV hC.isClosed.isOpen_compl
      (disjoint_compl_right_iff_subset.2 (image_mono (image_mono ball_subset_closedBall))) ?_
      ⟨(φ p).1, ⟨1, self_mem_Ici, by simp⟩, φ p, ⟨p, mem_ball.2 hlt, rfl⟩, rfl⟩
      hout
    rintro _ ⟨t, ht, rfl⟩
    by_cases htC : (φ x).1 + t • ((φ p).1 - (φ x).1) ∈ C
    · obtain ⟨-, ⟨w, hw, rfl⟩, hwt⟩ := htC
      rcases (mem_closedBall.1 hw).lt_or_eq with hlt' | heq
      · exact Or.inl ⟨φ w, ⟨w, mem_ball.2 hlt', rfl⟩, hwt⟩
      · exfalso
        have h1 := hbd w heq
        rw [hwt, sub_add_cancel_left, norm_neg, norm_smul, norm_sub_rev (φ p).1,
          Real.norm_of_nonneg (zero_le_one.trans ht)] at h1
        nlinarith [mem_Ici.1 ht]
    · exact Or.inr htC
  obtain ⟨B, hB⟩ := hC.isBounded.subset_closedBall (φ x).1
  have := hB (image_mono (image_mono ball_subset_closedBall)
    (hsub ⟨|B| / ‖(φ x).1 - (φ p).1‖ + 1,
      mem_Ici.2 (le_add_of_nonneg_left (div_nonneg (abs_nonneg B) (norm_nonneg _))), rfl⟩))
  rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_sub_rev (φ p).1,
    Real.norm_of_nonneg (by positivity), add_mul, one_mul, div_mul_cancel₀ _ hp0.ne'] at this
  linarith [le_abs_self B]

/-- **Small distances stay bounded**: a bound on the hyperbolic distance of the images of two
points at distance at most `1/20`, from the dimension and the eccentricity bound alone. -/
theorem exists_dist_le_of_distortion (hn : 1 ≤ n) (M : ℝ) :
    ∃ C : ℝ, ∀ φ : HalfSpaceModel n ≃ₜ HalfSpaceModel n,
      (∀ x : HalfSpaceModel n, DistortionAt (euclidMap φ) M x.1) →
      ∀ p q, dist p q ≤ 1 / 20 → dist (φ p) (φ q) ≤ C := by
  obtain ⟨H, hH, h3⟩ := exists_threePoint_bound
    (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) (by simp; omega) M le_rfl
  refine ⟨2 * H ^ 2 + 1, fun φ hφ p q hpq => ?_⟩
  rcases eq_or_ne p q with rfl | hne
  · rw [dist_self]; positivity
  have hp : 0 < p.height := p.2
  set r := ‖p.1 - q.1‖ with hr
  have hr0 : 0 < r := norm_pos_iff.2 (sub_ne_zero.2 fun h => hne (Subtype.ext h))
  have hrp : r ≤ p.height / 10 := by
    have h := (norm_sub_bounds (x := p) (y := q) (by linarith)).1
    nlinarith
  have key : ∀ a b : HalfSpaceModel n, dist b.1 a.1 = r → 4 * r < 9 / 10 * p.height →
      dist a.1 p.1 ≤ r → ‖(φ a).1 - (φ b).1‖ ≤ H * (φ a).height := by
    intro a b hab h4 hap
    have hf := isEmbeddingOn_euclidMap φ hφ p
    set U := ball p.1 (9 / 10 * p.height)
    have hsub3 : closedBall a.1 (3 * 1 * r) ⊆ U := fun w hw => by
      rw [mem_ball]
      have := dist_triangle w a.1 p.1
      rw [mem_closedBall] at hw
      linarith
    have hcl : closedBall a.1 r ⊆ U :=
      (closedBall_subset_closedBall (by linarith)).trans hsub3
    have hball := hf.ball_subset_image (y := b.1) hr0 (zero_lt_one.trans_le hH) hcl fun z hz =>
      h3 hf (ae_of_all _ fun w hw => by
        have hw' : 0 < w (Fin.last n) := closedBall_subset_upper p
          (show 9 / 10 * p.height < p.height by linarith) (ball_subset_closedBall hw)
        exact hφ ⟨w, hw'⟩)
        (x₀ := a.1) (x := b.1) (z := z) (by rw [hab, one_mul, hz]) (by rwa [hz])
    rw [euclidMap_val, euclidMap_val] at hball
    have hle := radius_le_height (φ a) (hball.trans ?_)
    · rw [div_le_iff₀ (zero_lt_one.trans_le hH), dist_eq_norm, norm_sub_rev] at hle
      linarith
    · rintro _ ⟨w, hw, rfl⟩
      have hw' : 0 < w (Fin.last n) := closedBall_subset_upper p
        (show 9 / 10 * p.height < p.height by linarith) (ball_subset_closedBall (hcl hw))
      simp only [mem_ofPred_eq, euclidMap, dif_pos hw']
      exact (φ ⟨w, hw'⟩).2
  have h4 : 4 * r < 9 / 10 * p.height := by linarith
  have hL1 := key p q (by rw [dist_eq_norm, norm_sub_rev]) h4 (by simpa using hr0.le)
  have hL2 := key q p (by rw [dist_eq_norm]) h4 (by rw [dist_eq_norm, norm_sub_rev])
  rw [norm_sub_rev] at hL2
  have hP : 0 < (φ p).height := (φ p).2
  have hQ : 0 < (φ q).height := (φ q).2
  have hsq := norm_sub_sq_eq_cosh (φ p) (φ q)
  have hcosh : Real.cosh (dist (φ p) (φ q)) - 1 ≤ H ^ 2 := by
    refine le_of_mul_le_mul_left ?_ (show 0 < 2 * (φ p).height * (φ q).height by positivity)
    rw [← hsq]
    nlinarith [mul_le_mul hL1 hL2 (norm_nonneg _) (by positivity), mul_pos hP hQ,
      mul_nonneg (mul_nonneg hP.le hQ.le) (sq_nonneg H)]
  have hd : dist (φ p) (φ q) ≤ 2 * Real.cosh (dist (φ p) (φ q)) - 1 := by
    nlinarith [sq_div_two_le_cosh_sub_one (dist (φ p) (φ q)),
      sq_nonneg (dist (φ p) (φ q) - 1)]
  linarith

/-- **The inverse**: its eccentricity in coordinates is bounded by a constant that depends only on
the dimension and the bound for the map. -/
theorem exists_distortionAt_symm (hn : 1 ≤ n) (M : ℝ) :
    ∃ M' : ℝ, ∀ φ : HalfSpaceModel n ≃ₜ HalfSpaceModel n,
      (∀ x : HalfSpaceModel n, DistortionAt (euclidMap φ) M x.1) →
      ∀ y : HalfSpaceModel n, DistortionAt (euclidMap φ.symm) M' y.1 := by
  obtain ⟨H, -, hinv⟩ := exists_inverse_isEmbeddingOn
    (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) (by simp; omega) M
  refine ⟨H, fun φ hφ y => ?_⟩
  set p := φ.symm y
  have hp : 0 < p.height := p.2
  have hf := isEmbeddingOn_euclidMap φ hφ p
  set U := ball p.1 (9 / 10 * p.height)
  have hup : ∀ w ∈ U, 0 < w (Fin.last n) := fun w hw => closedBall_subset_upper p
    (show 9 / 10 * p.height < p.height by linarith) (ball_subset_closedBall hw)
  obtain ⟨hg, hd⟩ := hinv hf (ae_of_all _ fun w hw => hφ ⟨w, hup w hw⟩) isBounded_ball
  have hyU : y.1 ∈ euclidMap φ '' U :=
    ⟨p.1, mem_ball_self (by positivity), by rw [euclidMap_val, φ.apply_symm_apply]⟩
  have heq : ∀ w ∈ euclidMap φ '' U, euclidMap φ.symm w = inverseOn (euclidMap φ) U w := by
    rintro _ ⟨a, ha, rfl⟩
    rw [hf.inverseOn_apply ha]
    obtain ⟨q, rfl⟩ := exists_val_eq (hup a ha)
    rw [euclidMap_val, euclidMap_val, φ.symm_apply_apply]
  intro c hc
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 hg.isOpen y.1 hyU
  have hlim : 0 < ε / c := div_pos hε (zero_lt_one.trans hc)
  filter_upwards [hd y.1 hyU c hc, Ioo_mem_nhdsGT hlim] with r hr ⟨hr0, hrε⟩ a b ha hb
  rw [lt_div_iff₀ (zero_lt_one.trans hc)] at hrε
  have h := hr a b ha hb
  rwa [← heq a (hsub (mem_ball.2 (by rw [ha]; nlinarith))),
    ← heq b (hsub (mem_ball.2 (by rw [hb]; nlinarith))), ← heq y.1 hyU] at h

end Hyperbolic.HalfSpaceModel

end
