/-
The lift of a piece of a tetrahedron through a branched developing map.
-/
import Canon.Lemmas.Hyperbolic.Branched.Centre
import Canon.Lemmas.Hyperbolic.Branched.Radial

/-!
# Lifting around a centre

Around a centre of some ends the developing map has one continuous inverse on the ball of radius
`1000` about the image of the centre, the images of the ends, and the radial segments from these
that reach level `1/20` in the ball.  This is where a tetrahedron of the model develops.

## Main definitions

* `Hyperbolic.Branched.liftRegion`, `Hyperbolic.Branched.IsPieceLift`.

## Main results

* `Hyperbolic.Branched.IsEndSystem.exists_lift`.
-/

open Real Set Metric HypConvex Filter
open scoped Topology

noncomputable section

namespace Hyperbolic.Branched

variable {X ι : Type*} [MetricSpace X]

/-- The points on radial segments of the end `i` to points at level `1/20` within `1000` of `o`. -/
def radialRegion (D : X → UpperHalfSpace) (E : ι → EndData X) (o : UpperHalfSpace) (i : ι) :
    Set UpperHalfSpace :=
  {u | ∃ w ∈ closedBall o 1000, infDist w (D '' (E i).carrier) = (E i).radius (1 / 20) ∧
    dist u w + infDist u (D '' (E i).carrier) = (E i).radius (1 / 20)}

/-- The ball about `o`, the images of the ends in `s`, and their radial segments into the ball. -/
def liftRegion (D : X → UpperHalfSpace) (E : ι → EndData X) (o : UpperHalfSpace) (s : Finset ι) :
    Set UpperHalfSpace :=
  closedBall o 1000 ∪ ⋃ i ∈ s, (D '' (E i).carrier ∪ radialRegion D E o i)

/-- A point upstairs over the region: in the ball about `x₀`, on an end, or on a radial segment to
a point at level `1/20` in the ball. -/
def IsPieceLift (E : ι → EndData X) (x₀ : X) (s : Finset ι) (y : X) : Prop :=
  dist x₀ y ≤ 1000 ∨ ∃ i ∈ s, y ∈ (E i).carrier ∨
    ∃ w, dist x₀ w ≤ 1000 ∧ infDist w (E i).carrier = (E i).radius (1 / 20) ∧
      dist y w + infDist y (E i).carrier = (E i).radius (1 / 20)

namespace IsEndSystem

variable [CompleteSpace X] {D : X → UpperHalfSpace} {Sing : Set X} {E : ι → EndData X} {t₁ : ℝ}
  (hS : IsEndSystem D Sing E t₁) (hX : ∀ (x : X) (r : ℝ), 0 < r → IsHypBall x r)
  {s : Finset ι} (hs₂ : ∀ i ∈ s, ∃ j ∈ s, j ≠ i) (hne : s.Nonempty) {x₀ : X}
  (hx₀ : ∀ i ∈ s, infDist x₀ (E i).carrier ≤ (E i).radius (1 / 20) + 140)
include hS hX hs₂ hne hx₀

/-- The ball of radius `8000` about the centre develops isometrically. -/
theorem centre_ball :
    (∀ p ∈ ball x₀ 8000, ∀ q ∈ ball x₀ 8000, dist (D p) (D q) = dist p q) ∧
      D '' ball x₀ 8000 = ball (D x₀) 8000 := by
  obtain ⟨i, hi⟩ := hne
  obtain ⟨j, hj, hji⟩ := hs₂ i hi
  exact hS.ball_of_near hX hji (hx₀ j hj) (hx₀ i hi) (by norm_num)
    fun k => by linarith [hS.ten_thousand_lt_radius k]

omit hne in
/-- The centre is not deep in a tube of one of the ends. -/
theorem centre_lower {i : ι} (hi : i ∈ s) :
    (E i).radius (1 / 20) - 140 ≤ infDist x₀ (E i).carrier := by
  obtain ⟨j, hj, hji⟩ := hs₂ i hi
  exact hS.radius_sub_le_infDist hX hji (hx₀ j hj) (hx₀ i hi) i

omit hs₂ hne in
/-- A point in two tubes downstairs is near the image of the centre. -/
theorem near_of_two_tubes {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) {u : UpperHalfSpace}
    (hui : infDist u (D '' (E i).carrier) ≤ (E i).radius (1 / 20))
    (huj : infDist u (D '' (E j).carrier) ≤ (E j).radius (1 / 20)) : dist u (D x₀) ≤ 430 := by
  linarith [hS.dist_map_le_of_near hX hij (hx₀ i hi) (hx₀ j hj) le_rfl (C₁ := 0)
    (p := u) (by linarith) (by linarith)]

omit hs₂ hne in
/-- A point near the centre keeps its distance from the ends. -/
theorem infDist_map_of_mem_ball {i : ι} (hi : i ∈ s) {y : X} (hy : dist x₀ y ≤ 3000) :
    infDist (D y) (D '' (E i).carrier) = infDist y (E i).carrier ∧
      dist y ((E i).mer y) = dist (D y) ((E i).hol • D y) := by
  have hfree := hS.free hX (i := i) (x := y) (by
    linarith [infDist_le_infDist_add_dist (x := y) (y := x₀) (s := (E i).carrier),
      hx₀ i hi, dist_comm x₀ y])
  exact ⟨IsEnd.infDist_map hX hS.developing (hS.isEnd i) hfree,
    IsEnd.dist_mer hX hS.developing (hS.isEnd i) hfree (by linarith [hS.outer_le_forty i])⟩

omit hne in
/-- The image of a point near the centre is not deep in a tube downstairs. -/
theorem lower_map {i : ι} (hi : i ∈ s) {u : UpperHalfSpace} (hu : dist u (D x₀) ≤ 3000) :
    (E i).radius (1 / 20) - 3140 ≤ infDist u (D '' (E i).carrier) := by
  have h := infDist_le_infDist_add_dist (x := D x₀) (y := u) (s := D '' (E i).carrier)
  rw [(hS.infDist_map_of_mem_ball hX hx₀ hi (y := x₀) (by simp)).1] at h
  linarith [hS.centre_lower hX hs₂ hx₀ hi, dist_comm u (D x₀)]

omit [CompleteSpace X] hX hs₂ hne hx₀ hS in
/-- The upstairs form of a point of the region: in the ball, on an end, or radial. -/
theorem lift_cases {y : X} {P : Prop} (h : IsPieceLift E x₀ s y)
    (hball : dist x₀ y ≤ 1000 → P)
    (hend : ∀ i ∈ s, infDist y (E i).carrier ≤ (E i).radius (1 / 20) →
      (y ∈ (E i).carrier ∨ ∃ w, dist x₀ w ≤ 1000 ∧
        infDist w (E i).carrier = (E i).radius (1 / 20) ∧
        dist y w + infDist y (E i).carrier = (E i).radius (1 / 20)) → P)
    (hR : ∀ i ∈ s, 0 ≤ (E i).radius (1 / 20)) : P := by
  rcases h with h | ⟨i, hi, h⟩
  · exact hball h
  · refine hend i hi ?_ h
    rcases h with h | ⟨w, -, -, h⟩
    · rw [infDist_zero_of_mem h]; exact hR i hi
    · linarith [dist_nonneg (x := y) (y := w)]

omit hs₂ hne hx₀ in
/-- A point upstairs over the region is near the centre or deep in the tube of one end. -/
theorem near_or_deep {i : ι} {y : X}
    (hle : infDist y (E i).carrier ≤ (E i).radius (1 / 20))
    (h : y ∈ (E i).carrier ∨ ∃ w, dist x₀ w ≤ 1000 ∧
      infDist w (E i).carrier = (E i).radius (1 / 20) ∧
      dist y w + infDist y (E i).carrier = (E i).radius (1 / 20)) :
    infDist (D y) (D '' (E i).carrier) = infDist y (E i).carrier ∧
      (dist x₀ y ≤ 6000 ∨ infDist (D y) (D '' (E i).carrier) ≤ (E i).radius (1 / 20) - 5000) := by
  have hfree := hS.free hX (i := i) (x := y) (by linarith)
  have e := IsEnd.infDist_map hX hS.developing (hS.isEnd i) hfree
  refine ⟨e, ?_⟩
  rw [e]
  rcases le_or_gt (infDist y (E i).carrier) ((E i).radius (1 / 20) - 5000) with h' | h'
  · exact Or.inr h'
  rcases h with h | ⟨w, hw, -, hyw⟩
  · rw [infDist_zero_of_mem h] at h'
    linarith [hS.ten_thousand_lt_radius i]
  · exact Or.inl (by linarith [dist_triangle x₀ w y, dist_comm w y])

/-- **Uniqueness** of the lift. -/
theorem lift_unique {y y' : X} (hyy : D y = D y')
    (h : IsPieceLift E x₀ s y)
    (h' : IsPieceLift E x₀ s y') : y = y' := by
  obtain ⟨hiso, -⟩ := hS.centre_ball hX hs₂ hne hx₀
  have hnear : dist x₀ y ≤ 6000 → dist x₀ y' ≤ 6000 → y = y' := fun a a' =>
    dist_eq_zero.1 (by
      rw [← hiso y (by rw [mem_ball, dist_comm]; linarith) y'
        (by rw [mem_ball, dist_comm]; linarith), hyy, dist_self])
  have hR : ∀ i ∈ s, 0 ≤ (E i).radius (1 / 20) := fun i _ => by
    linarith [hS.ten_thousand_lt_radius i]
  have hballcase : ∀ {p : X} {i : ι}, i ∈ s → dist x₀ p ≤ 1000 →
      ¬infDist (D p) (D '' (E i).carrier) ≤ (E i).radius (1 / 20) - 5000 := fun hi hp hle => by
    linarith [hS.lower_map hX hs₂ hx₀ hi (u := D _)
      (((hS.developing.dist_le _ x₀).trans_eq (dist_comm _ _)).trans (by linarith : _ ≤ (3000 : ℝ)))]
  refine lift_cases (x₀ := x₀) h (fun hy => ?_) (fun i hi hle hy => ?_) hR <;>
    refine lift_cases (x₀ := x₀) h' (fun hy' => ?_) (fun j hj hle' hy' => ?_) hR
  · exact hnear (by linarith) (by linarith)
  · obtain ⟨-, hn | hd⟩ := hS.near_or_deep hX hle' hy'
    · exact hnear (by linarith) hn
    · exact absurd (hyy ▸ hd) (hballcase hj hy)
  · obtain ⟨-, hn | hd⟩ := hS.near_or_deep hX hle hy
    · exact hnear hn (by linarith)
    · exact absurd (hyy ▸ hd) (hballcase hi hy')
  obtain ⟨e, hn⟩ := hS.near_or_deep hX hle hy
  obtain ⟨e', hn'⟩ := hS.near_or_deep hX hle' hy'
  rcases eq_or_ne i j with rfl | hij
  swap
  · -- in two tubes downstairs, so near the centre
    have h430 := hS.near_of_two_tubes hX hx₀ hi hj hij (u := D y) (by rw [e]; exact hle)
      (by rw [hyy, e']; exact hle')
    rcases hn with hn | hd
    · rcases hn' with hn' | hd
      · exact hnear hn hn'
      · linarith [hS.lower_map hX hs₂ hx₀ hj (u := D y) (by linarith), hyy ▸ hd]
    · linarith [hS.lower_map hX hs₂ hx₀ hi (u := D y) (by linarith)]
  have hE := hS.isEnd i
  have hrr : infDist y' (E i).carrier = infDist y (E i).carrier := by rw [← e, ← e', hyy]
  rcases (infDist_nonneg (x := y) (s := (E i).carrier)).eq_or_lt with hr | hr
  · have hm : ∀ {p : X}, infDist p (E i).carrier = 0 → p ∈ (E i).carrier := fun hp =>
      (hE.isClosed.mem_iff_infDist_zero hE.nonempty).2 hp
    exact dist_eq_zero.1 (by
      rw [← hE.isometric _ (hm hr.symm) _ (hm (hrr.trans hr.symm)), hyy, dist_self])
  rcases hy with hy | ⟨w, hw, hwR, hyw⟩
  · rw [infDist_zero_of_mem hy] at hr; exact absurd hr (lt_irrefl 0)
  rcases hy' with hy' | ⟨w', hw', hwR', hyw'⟩
  · rw [infDist_zero_of_mem hy'] at hrr; linarith
  -- the same foot
  obtain ⟨a, ha, had⟩ := exists_foot hX hE.convex hE.nonempty hE.isClosed y
  obtain ⟨a', ha', had'⟩ := exists_foot hX hE.convex hE.nonempty hE.isClosed y'
  have hDa : dist (D y) (D a) = infDist (D y) (D '' (E i).carrier) :=
    le_antisymm (((hS.developing.dist_le _ _).trans_eq had).trans_eq e.symm)
      (infDist_le_dist_of_mem (mem_image_of_mem D ha))
  have haa : D a = D a' := foot_unique isHypBall_upperHalfSpace (hE.convex_image hX)
    (mem_image_of_mem D ha) hDa (mem_image_of_mem D ha')
    (by rw [hDa, e, ← hrr, hyy, ← had']; exact hS.developing.dist_le _ _)
  have haa' : a = a' := dist_eq_zero.1 (by rw [← hE.isometric a ha a' ha', haa, dist_self])
  subst haa'
  -- the two tops
  have htop : ∀ {p q : X}, infDist q (E i).carrier = (E i).radius (1 / 20) →
      dist p q + infDist p (E i).carrier = (E i).radius (1 / 20) → dist x₀ q ≤ 1000 →
      dist p a = infDist p (E i).carrier →
      infDist (D p) (D '' (E i).carrier) = infDist p (E i).carrier →
      dist (D a) (D p) + dist (D p) (D q) = dist (D a) (D q) ∧
        dist (D p) (D q) = dist p q := by
    intro p q hq hpq hxq hpa hp
    have hq' := (hS.infDist_map_of_mem_ball hX hx₀ hi (y := q) (by linarith)).1
    have h1 := infDist_le_dist_of_mem (x := D q) (mem_image_of_mem D ha)
    have h2 := hS.developing.dist_le a p
    have h3 := hS.developing.dist_le p q
    have h4 := dist_triangle (D a) (D p) (D q)
    rw [hq', hq] at h1
    rw [dist_comm a p, hpa] at h2
    constructor <;> linarith [dist_comm (D q) (D a)]
  obtain ⟨hb, hlen⟩ := htop hwR hyw hw had e
  obtain ⟨hb', hlen'⟩ := htop hwR' hyw' hw' had' e'
  rw [← hyy] at hb' hlen'
  have hne' : D a ≠ D y := fun h0 => by
    rw [← e, ← hDa, h0, dist_self] at hr; exact lt_irrefl 0 hr
  have hww : D w = D w' :=
    UpperHalfSpace.eq_of_between hne' hb hb' (by rw [hlen, hlen']; linarith)
  have hww' : w = w' := dist_eq_zero.1 (by
    rw [← hiso w (by rw [mem_ball, dist_comm]; linarith) w'
      (by rw [mem_ball, dist_comm]; linarith), hww, dist_self])
  subst hww'
  -- both on the segment from the foot to the top
  obtain ⟨c, hc⟩ := exists_segment_of_forall hX a w
  have haw : dist a w = (E i).radius (1 / 20) := by
    refine le_antisymm ?_ ?_
    · linarith [dist_triangle a y w, dist_comm a y]
    · rw [dist_comm, ← hwR]; exact infDist_le_dist_of_mem ha
  have hR0 : 0 < (E i).radius (1 / 20) := by linarith [hS.ten_thousand_lt_radius i]
  have ht : infDist y (E i).carrier / (E i).radius (1 / 20) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg infDist_nonneg hR0.le, (div_le_one hR0).2 hle⟩
  rw [← eq_of_dist_eq hX hc ht (u := y) (by rw [haw, div_mul_cancel₀ _ hR0.ne', dist_comm, had])
      (by rw [haw, sub_mul, one_mul, div_mul_cancel₀ _ hR0.ne']; linarith),
    ← eq_of_dist_eq hX hc ht (u := y')
      (by rw [haw, div_mul_cancel₀ _ hR0.ne', dist_comm, had', hrr])
      (by rw [haw, sub_mul, one_mul, div_mul_cancel₀ _ hR0.ne']; linarith)]

/-- **Existence** of the radial lift over a witness. -/
theorem exists_radial_lift {i : ι} (hi : i ∈ s) {w : UpperHalfSpace}
    (hw : w ∈ closedBall (D x₀) 1000)
    (hwR : infDist w (D '' (E i).carrier) = (E i).radius (1 / 20)) :
    ∃ W a, ∃ c : ℝ → X, D W = w ∧ dist x₀ W ≤ 1000 ∧ a ∈ (E i).carrier ∧
      dist W a = infDist W (E i).carrier ∧ IsSegment c a W ∧
      infDist W (E i).carrier = (E i).radius (1 / 20) ∧
      ∀ u, dist u w + infDist u (D '' (E i).carrier) = (E i).radius (1 / 20) →
        D (c (infDist u (D '' (E i).carrier) / (E i).radius (1 / 20))) = u ∧
        infDist (c (infDist u (D '' (E i).carrier) / (E i).radius (1 / 20))) (E i).carrier =
          infDist u (D '' (E i).carrier) ∧
        dist (c (infDist u (D '' (E i).carrier) / (E i).radius (1 / 20))) W +
            infDist u (D '' (E i).carrier) = (E i).radius (1 / 20) := by
  obtain ⟨hiso, himg⟩ := hS.centre_ball hX hs₂ hne hx₀
  obtain ⟨W, hWb, rfl⟩ : w ∈ D '' ball x₀ 8000 :=
    himg ▸ closedBall_subset_ball (by norm_num) hw
  have hW : dist x₀ W ≤ 1000 := by
    rw [← hiso x₀ (mem_ball_self (by norm_num)) W hWb]; exact mem_closedBall'.1 hw
  have hE := hS.isEnd i
  set R := (E i).radius (1 / 20) with hRdef
  have hR0 : 0 < R := by linarith [hS.ten_thousand_lt_radius i]
  have hWR : infDist W (E i).carrier = R := by
    rw [← (hS.infDist_map_of_mem_ball hX hx₀ hi (y := W) (by linarith)).1]; exact hwR
  obtain ⟨a, ha, had⟩ := exists_foot hX hE.convex hE.nonempty hE.isClosed W
  obtain ⟨c, hc⟩ := exists_segment_of_forall hX a W
  refine ⟨W, a, c, rfl, hW, ha, had, hc, hWR, fun u hu => ?_⟩
  set r := infDist u (D '' (E i).carrier) with hrdef
  have hfree : ∀ y ∈ Sing, y ∉ (E i).carrier → ∀ b ∈ (E i).carrier,
      infDist W (E i).carrier < dist b y := hS.free hX (by linarith)
  have haW : dist a W = R := by rw [dist_comm, had, hWR]
  obtain ⟨hseg, hlen⟩ := hS.developing.isSegment_map hc fun t ht =>
    IsEnd.notMem_sing_of_foot hfree ha had (by linarith) hc (Ioo_subset_Ioc_self ht)
  rw [haW] at hlen
  have ht : r / R ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg infDist_nonneg hR0.le, (div_le_one hR0).2 (by linarith [dist_nonneg (x := u) (y := D W)])⟩
  -- the nearest point of `u` is that of `D W`
  obtain ⟨z, hz, hzd⟩ := exists_foot isHypBall_upperHalfSpace (hE.convex_image hX)
    (hE.nonempty.image D) hE.isClosed_image u
  have hza : D a = z := foot_unique isHypBall_upperHalfSpace (hE.convex_image hX)
    (mem_image_of_mem D ha) (by rw [dist_comm, hlen, hwR]) hz
    (by rw [dist_comm (D W) (D a), hlen]
        linarith [dist_triangle (D W) u z, dist_comm (D W) u])
  refine ⟨?_, ?_, ?_⟩
  · refine eq_of_dist_eq isHypBall_upperHalfSpace hseg ht ?_ ?_
    · rw [hlen, div_mul_cancel₀ _ hR0.ne', hza, dist_comm, hzd]
    · rw [hlen, sub_mul, one_mul, div_mul_cancel₀ _ hR0.ne']; linarith
  · refine le_antisymm ((infDist_le_dist_of_mem ha).trans_eq ?_) ?_
    · rw [dist_comm, hc.dist_left ht, haW, div_mul_cancel₀ _ hR0.ne']
    · have h := infDist_le_infDist_add_dist (x := W) (y := c (r / R)) (s := (E i).carrier)
      rw [dist_comm W, hc.dist_right ht, haW, hWR, sub_mul, one_mul,
        div_mul_cancel₀ _ hR0.ne'] at h
      linarith
  · rw [hc.dist_right ht, haW, sub_mul, one_mul, div_mul_cancel₀ _ hR0.ne']; linarith

/-- The radial region of an end is closed, and the radial lift is continuous on it. -/
theorem continuousOn_radialRegion {G : UpperHalfSpace → X} {i : ι} (hi : i ∈ s)
    (hG : ∀ u ∈ radialRegion D E (D x₀) i, ∀ y, D y = u →
      (∃ w, dist x₀ w ≤ 1000 ∧ infDist w (E i).carrier = (E i).radius (1 / 20) ∧
        dist y w + infDist y (E i).carrier = (E i).radius (1 / 20)) → G u = y) :
    IsClosed (radialRegion D E (D x₀) i) ∧ ContinuousOn G (radialRegion D E (D x₀) i) := by
  have hE := hS.isEnd i
  obtain ⟨hiso, -⟩ := hS.centre_ball hX hs₂ hne hx₀
  set R := (E i).radius (1 / 20) with hRdef
  have hR0 : 0 < R := by linarith [hS.ten_thousand_lt_radius i]
  set S := radialRegion D E (D x₀) i with hSdef
  -- witnesses of convergent sequences converge along subsequences
  have hlim : ∀ (u : ℕ → UpperHalfSpace) (v : UpperHalfSpace) (w : ℕ → UpperHalfSpace),
      Tendsto u atTop (𝓝 v) → (∀ n, w n ∈ closedBall (D x₀) 1000) →
      (∀ n, infDist (w n) (D '' (E i).carrier) = R) →
      (∀ n, dist (u n) (w n) + infDist (u n) (D '' (E i).carrier) = R) →
      ∃ w₀ ∈ closedBall (D x₀) 1000, ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (w ∘ φ) atTop (𝓝 w₀) ∧ infDist w₀ (D '' (E i).carrier) = R ∧
        dist v w₀ + infDist v (D '' (E i).carrier) = R := by
    intro u v w hu hw hwR huw
    obtain ⟨w₀, hw₀, φ, hφ, hlim⟩ := (isCompact_closedBall (D x₀) 1000).tendsto_subseq hw
    have hcd := continuous_infDist_pt (D '' (E i).carrier)
    refine ⟨w₀, hw₀, φ, hφ, hlim, tendsto_nhds_unique ((hcd.tendsto w₀).comp hlim) ?_, ?_⟩
    · simpa only [Function.comp_def, hwR] using tendsto_const_nhds
    · have hu' := hu.comp hφ.tendsto_atTop
      refine tendsto_nhds_unique ((hu'.dist hlim).add ((hcd.tendsto v).comp hu')) ?_
      simpa only [Function.comp_def, huw] using tendsto_const_nhds
  refine ⟨isSeqClosed_iff_isClosed.1 fun u v hu hv => ?_, fun v hv => ?_⟩
  · choose w hw hwR huw using hu
    obtain ⟨w₀, hw₀, -, -, -, h1, h2⟩ := hlim u v w hv hw hwR huw
    exact ⟨w₀, hw₀, h1, h2⟩
  rw [ContinuousWithinAt, tendsto_iff_seq_tendsto]
  intro u hu'
  obtain ⟨hu, hum⟩ := tendsto_nhdsWithin_iff.1 hu'
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  have hmem : ∀ n, ∃ m, n ≤ m ∧ u (ns m) ∈ S := fun n => by
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hns.eventually hum)
    exact ⟨max n N, le_max_left _ _, hN _ (le_max_right _ _)⟩
  choose m hm hmS using hmem
  have hmt : Tendsto m atTop atTop := tendsto_atTop_mono hm tendsto_id
  choose w hw hwR huw using hmS
  obtain ⟨w₀, hw₀, φ, hφ, hwlim, hw₀R, hvw⟩ :=
    hlim (fun n => u (ns (m n))) v w (hu.comp (hns.comp hmt)) hw hwR huw
  refine ⟨m ∘ φ, ?_⟩
  choose W a c hDW hW ha hWa hc hWR hlift using
    fun n => hS.exists_radial_lift hX hs₂ hne hx₀ hi (hw n) (hwR n)
  obtain ⟨W₀, a₀, c₀, hDW₀, hW₀, ha₀, hWa₀, hc₀, hW₀R, hlift₀⟩ :=
    hS.exists_radial_lift hX hs₂ hne hx₀ hi hw₀ hw₀R
  obtain ⟨hv1, hv2, hv3⟩ := hlift₀ v hvw
  rw [hG v hv _ hv1 ⟨W₀, hW₀, hW₀R, by rw [hv2]; exact hv3⟩]
  set t₀ := infDist v (D '' (E i).carrier) / R with ht₀
  set t := fun n => infDist (u (ns (m n))) (D '' (E i).carrier) / R with htdef
  have hGn : ∀ n, G (u (ns (m n))) = c n (t n) := fun n => by
    obtain ⟨h1, h2, h3⟩ := hlift n _ (huw n)
    exact hG _ ⟨w n, hw n, hwR n, huw n⟩ _ h1 ⟨W n, hW n, hWR n, by rw [h2]; exact h3⟩
  have hWlim : Tendsto (fun n => dist (W (φ n)) W₀) atTop (𝓝 0) := by
    refine (tendsto_iff_dist_tendsto_zero.1 hwlim).congr fun n => ?_
    rw [Function.comp_apply, ← hDW, ← hDW₀,
      hiso _ (by rw [mem_ball, dist_comm]; linarith [hW (φ n)]) _
        (by rw [mem_ball, dist_comm]; linarith)]
  have halim : Tendsto (fun n => dist (a (φ n)) a₀) atTop (𝓝 0) := by
    have hup : Tendsto (fun n => cosh (R + 2 * dist (W (φ n)) W₀) / cosh R) atTop (𝓝 1) := by
      have h := ((continuous_cosh.tendsto _).comp ((hWlim.const_mul 2).const_add R)).div_const
        (cosh R)
      simpa [(cosh_pos R).ne', Function.comp_def] using h
    have hc1 : Tendsto (fun n => cosh (dist (a (φ n)) a₀)) atTop (𝓝 1) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
        (fun n => one_le_cosh _) fun n => ?_
      rw [le_div_iff₀ (cosh_pos R), mul_comm]
      have h := cosh_dist_foot_le hX hE.convex (ha₀) hWa₀ (ha (φ n)) (hWa (φ n))
      rwa [hWa₀, hW₀R, dist_comm a₀, dist_comm W₀] at h
    have h := ((continuousOn_arcosh.continuousWithinAt self_mem_Ici).tendsto).comp
      (tendsto_nhdsWithin_iff.2 ⟨hc1, Eventually.of_forall fun n => one_le_cosh _⟩)
    simpa [Function.comp_def, arcosh_cosh, arcosh_zero] using h
  have htlim : Tendsto (fun n => |t (φ n) - t₀| * R) atTop (𝓝 0) := by
    have h : Tendsto (fun n => t (φ n)) atTop (𝓝 t₀) :=
      (((continuous_infDist_pt _).tendsto v).comp
        ((hu.comp (hns.comp hmt)).comp hφ.tendsto_atTop)).div_const R
    simpa using ((h.sub_const t₀).abs.mul_const R)
  have htI : ∀ n, t n ∈ Icc (0 : ℝ) 1 := fun n => ⟨div_nonneg infDist_nonneg hR0.le,
    (div_le_one hR0).2 (by linarith [huw n, dist_nonneg (x := u (ns (m n))) (y := w n)])⟩
  have ht₀I : t₀ ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg infDist_nonneg hR0.le,
    (div_le_one hR0).2 (by linarith [dist_nonneg (x := v) (y := w₀)])⟩
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
    (by simpa using (halim.add hWlim).add htlim))
  simp only [Function.comp_apply]
  rw [hGn]
  refine (dist_triangle _ (c₀ (t (φ n))) _).trans (add_le_add ?_ ?_)
  · refine (dist_le_interp_of_forall hX (hc (φ n)) hc₀ (htI _)).trans (add_le_add ?_ ?_)
    exacts [mul_le_of_le_one_left dist_nonneg (by linarith [(htI (φ n)).1]),
      mul_le_of_le_one_left dist_nonneg (htI _).2]
  · rw [hc₀.dist_eq _ (htI _) _ ht₀I, dist_comm a₀, hWa₀, hW₀R]

/-- **The lift** on the region around a centre: continuous, a section of the developing map, equal
to its inverse near the centre, singular only on axes, with the distances and displacements of
hyperbolic space in the tubes. -/
theorem exists_lift :
    ∃ G : UpperHalfSpace → X, ContinuousOn G (liftRegion D E (D x₀) s) ∧
      (∀ u ∈ liftRegion D E (D x₀) s, D (G u) = u) ∧
      (∀ u ∈ closedBall (D x₀) 1000, dist x₀ (G u) ≤ 1000) ∧
      (∀ u ∈ liftRegion D E (D x₀) s, G u ∈ Sing →
        ∃ i ∈ s, u ∈ D '' (E i).carrier ∧ ¬Disjoint (E i).carrier Sing) ∧
      ∀ u ∈ liftRegion D E (D x₀) s, ∀ i ∈ s,
        infDist u (D '' (E i).carrier) ≤ (E i).radius (1 / 20) →
          infDist (G u) (E i).carrier = infDist u (D '' (E i).carrier) ∧
            dist (G u) ((E i).mer (G u)) = dist u ((E i).hol • u) := by
  obtain ⟨hiso, himg⟩ := hS.centre_ball hX hs₂ hne hx₀
  let P : X → Prop := IsPieceLift E x₀ s
  have hball : ∀ u ∈ closedBall (D x₀) 1000, ∃ y, D y = u ∧ dist x₀ y ≤ 1000 := fun u hu => by
    obtain ⟨y, hy, rfl⟩ : u ∈ D '' ball x₀ 8000 :=
      himg ▸ closedBall_subset_ball (by norm_num) hu
    exact ⟨y, rfl, by
      rw [← hiso x₀ (mem_ball_self (by norm_num)) y hy]; exact mem_closedBall'.1 hu⟩
  have hex : ∀ u, u ∈ liftRegion D E (D x₀) s → ∃ y, D y = u ∧ P y := fun u hu => by
    rcases hu with hu | hu
    · obtain ⟨y, hy, hyb⟩ := hball u hu
      exact ⟨y, hy, Or.inl hyb⟩
    obtain ⟨i, hi, hu⟩ := mem_iUnion₂.1 hu
    rcases hu with ⟨y, hy, rfl⟩ | ⟨w, hw, hwR, huw⟩
    · exact ⟨y, rfl, Or.inr ⟨i, hi, Or.inl hy⟩⟩
    · obtain ⟨W, a, c, -, hW, -, -, -, hWR, hlift⟩ :=
        hS.exists_radial_lift hX hs₂ hne hx₀ hi hw hwR
      obtain ⟨h1, h2, h3⟩ := hlift u huw
      exact ⟨_, h1, Or.inr ⟨i, hi, Or.inr ⟨W, hW, hWR, by rw [h2]; exact h3⟩⟩⟩
  have : Nonempty X := ⟨x₀⟩
  choose! G hGD hGP using hex
  have hGeq : ∀ u ∈ liftRegion D E (D x₀) s, ∀ y, D y = u → P y → G u = y := fun u hu y hy hP =>
    hS.lift_unique hX hs₂ hne hx₀ ((hGD u hu).trans hy.symm) (hGP u hu) hP
  have hsubB : closedBall (D x₀) 1000 ⊆ liftRegion D E (D x₀) s := subset_union_left
  have hsubI : ∀ i ∈ s, D '' (E i).carrier ∪ radialRegion D E (D x₀) i ⊆
      liftRegion D E (D x₀) s := fun i hi =>
    (subset_iUnion₂ (s := fun i (_ : i ∈ s) => D '' (E i).carrier ∪ radialRegion D E (D x₀) i)
      i hi).trans subset_union_right
  have hGball : ∀ u ∈ closedBall (D x₀) 1000, dist x₀ (G u) ≤ 1000 := fun u hu => by
    obtain ⟨y, hy, hyb⟩ := hball u hu
    rw [hGeq u (hsubB hu) y hy (Or.inl hyb)]; exact hyb
  refine ⟨G, ?_, hGD, hGball, fun u hu hGS => ?_, fun u hu i hi hui => ?_⟩
  · have hclB : ContinuousOn G (closedBall (D x₀) 1000) := by
      refine LipschitzOnWith.continuousOn (K := 1) (LipschitzOnWith.of_dist_le_mul fun u hu v hv => ?_)
      rw [← hiso _ (by rw [mem_ball, dist_comm]; linarith [hGball u hu]) _
        (by rw [mem_ball, dist_comm]; linarith [hGball v hv]), hGD u (hsubB hu),
        hGD v (hsubB hv), NNReal.coe_one, one_mul]
    have hclK : ∀ i ∈ s, ContinuousOn G (D '' (E i).carrier) := fun i hi => by
      refine LipschitzOnWith.continuousOn (K := 1) (LipschitzOnWith.of_dist_le_mul ?_)
      rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
      have e : ∀ {p}, p ∈ (E i).carrier → G (D p) = p := fun {p} hp =>
        hGeq _ (hsubI i hi (Or.inl (mem_image_of_mem D hp))) p rfl (Or.inr ⟨i, hi, Or.inl hp⟩)
      rw [e hp, e hq, (hS.isEnd i).isometric p hp q hq, NNReal.coe_one, one_mul]
    have hclR : ∀ i ∈ s, IsClosed (radialRegion D E (D x₀) i) ∧
        ContinuousOn G (radialRegion D E (D x₀) i) := fun i hi =>
      hS.continuousOn_radialRegion hX hs₂ hne hx₀ hi fun u hu y hy hw =>
        hGeq u (hsubI i hi (Or.inr hu)) y hy (Or.inr ⟨i, hi, Or.inr hw⟩)
    rw [liftRegion, ← iUnion_subtype (fun i => i ∈ s) fun i =>
      D '' (E i.1).carrier ∪ radialRegion D E (D x₀) i.1]
    refine hclB.union_of_isClosed ((locallyFinite_of_finite _).continuousOn_iUnion
      (fun i => (hS.isEnd i.1).isClosed_image.union (hclR i.1 i.2).1)
      fun i => (hclK i.1 i.2).union_of_isClosed (hclR i.1 i.2).2 (hS.isEnd i.1).isClosed_image
        (hclR i.1 i.2).1) isClosed_closedBall (isClosed_iUnion_of_finite
      fun i => (hS.isEnd i.1).isClosed_image.union (hclR i.1 i.2).1)
  · refine lift_cases (x₀ := x₀) (hGP u hu) (fun hy => ?_) (fun i hi hle hy => ?_)
      (fun i _ => by linarith [hS.ten_thousand_lt_radius i])
    · obtain ⟨j, hj⟩ := hS.sing_subset _ hGS
      obtain ⟨i, hi⟩ := hne
      obtain ⟨k, hk, hki⟩ := hs₂ i hi
      linarith [hS.radius_sub_le_infDist hX hki (hx₀ k hk) (hx₀ i hi) j,
        hS.ten_thousand_lt_radius j, infDist_le_dist_of_mem (x := x₀) hj]
    · have hK : G u ∈ (E i).carrier := by
        by_contra hK
        obtain ⟨a, ha, had⟩ := exists_foot hX (hS.isEnd i).convex (hS.isEnd i).nonempty
          (hS.isEnd i).isClosed (G u)
        have := hS.free hX (i := i) (x := G u) (by linarith) _ hGS hK a ha
        rw [dist_comm, had] at this
        exact lt_irrefl _ this
      exact ⟨i, hi, ⟨G u, hK, hGD u hu⟩, fun hd => hd.notMem_of_mem_left hK hGS⟩
  · have key : infDist (G u) (E i).carrier ≤ (E i).radius (1 / 20) + 10000 := by
      refine lift_cases (x₀ := x₀) (hGP u hu) (fun hy => ?_) (fun j hj hle hy => ?_)
        (fun i _ => by linarith [hS.ten_thousand_lt_radius i])
      · linarith [infDist_le_infDist_add_dist (x := G u) (y := x₀) (s := (E i).carrier),
          hx₀ i hi, dist_comm x₀ (G u)]
      · rcases eq_or_ne j i with rfl | hji
        · linarith
        obtain ⟨e, -⟩ := hS.near_or_deep hX hle hy
        rw [hGD u hu] at e
        have h430 := hS.near_of_two_tubes hX hx₀ hj hi hji (u := u) (by rw [e]; exact hle) hui
        have := hGball u (mem_closedBall.2 (by linarith))
        linarith [infDist_le_infDist_add_dist (x := G u) (y := x₀) (s := (E i).carrier),
          hx₀ i hi, dist_comm x₀ (G u)]
    have hfree := hS.free hX key
    constructor
    · rw [← IsEnd.infDist_map hX hS.developing (hS.isEnd i) hfree, hGD u hu]
    · rw [IsEnd.dist_mer hX hS.developing (hS.isEnd i) hfree
        (by linarith [hS.outer_le_forty i]), hGD u hu]

end IsEndSystem

end Hyperbolic.Branched
