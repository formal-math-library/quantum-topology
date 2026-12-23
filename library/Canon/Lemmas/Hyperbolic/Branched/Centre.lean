/-
The centre of a tetrahedron of ends.
-/
import Canon.Lemmas.Hyperbolic.Branched.Turnover
import Canon.Lemmas.Geometry.Metric.HypConvex.ThreeSets
import Canon.Lemmas.Hyperbolic.HalfSpaceTopology

/-!
# The centre of a tetrahedron of ends

Six ends indexed by the edges of a tetrahedron, with meridians multiplying to one at each corner,
have a point within `130` of all six tubes.  Near it the developing map is isometric, two tubes
near one point have only one such point coarsely, and in hyperbolic space no point is moved little
by the holonomies of two of them.

## Main results

* `Hyperbolic.Branched.IsEndSystem.exists_centre`.
* `Hyperbolic.Branched.IsEndSystem.radius_sub_le_infDist`, `IsEndSystem.ball_of_near`.
* `Hyperbolic.Branched.IsEndSystem.dist_le_of_near`, `IsEndSystem.dist_map_le_of_near`: coarse
  uniqueness.
* `Hyperbolic.Branched.IsEndSystem.not_exists_sinh_lt`: the holonomies are far apart.
-/

open Real Set Metric HypConvex
open scoped MatrixGroups

noncomputable section

namespace Hyperbolic.Branched.IsEndSystem

variable {X ι : Type*} [MetricSpace X] [CompleteSpace X] {D : X → UpperHalfSpace} {Sing : Set X}
  {E : ι → EndData X} {t₁ : ℝ} (hS : IsEndSystem D Sing E t₁)
  (hX : ∀ (x : X) (r : ℝ), 0 < r → IsHypBall x r)
include hS hX

/-- A point near two tubes has nearest points that are nearly as near as the two ends are. -/
theorem exists_pair {i j : ι} {w : X} {C : ℝ}
    (hi : infDist w (E i).carrier ≤ (E i).radius (1 / 20) + C)
    (hj : infDist w (E j).carrier ≤ (E j).radius (1 / 20) + C) :
    ∃ a ∈ (E i).carrier, ∃ b ∈ (E j).carrier, dist w a ≤ (E i).radius (1 / 20) + C ∧
      dist w b ≤ (E j).radius (1 / 20) + C ∧
      dist a b ≤ (E i).radius (1 / 20) + (E j).radius (1 / 20) + 2 * C := by
  obtain ⟨a, ha, had⟩ :=
    exists_foot hX (hS.isEnd i).convex (hS.isEnd i).nonempty (hS.isEnd i).isClosed w
  obtain ⟨b, hb, hbd⟩ :=
    exists_foot hX (hS.isEnd j).convex (hS.isEnd j).nonempty (hS.isEnd j).isClosed w
  exact ⟨a, ha, b, hb, had.trans_le hi, hbd.trans_le hj,
    by linarith [dist_triangle_left a b w]⟩

/-- From two tubes to a third. -/
theorem infDist_le_of_pairs {A B G : ι} (hAB : A ≠ B) {q u v : X} {C : ℝ} (hC : C ≤ 140)
    (hqA : infDist q (E A).carrier ≤ (E A).radius (1 / 20) + C)
    (hqB : infDist q (E B).carrier ≤ (E B).radius (1 / 20) + C)
    (huA : infDist u (E A).carrier ≤ (E A).radius (1 / 20) + 6)
    (huG : infDist u (E G).carrier ≤ (E G).radius (1 / 20) + 6)
    (hvB : infDist v (E B).carrier ≤ (E B).radius (1 / 20) + 6)
    (hvG : infDist v (E G).carrier ≤ (E G).radius (1 / 20) + 6) :
    infDist q (E G).carrier ≤ (E G).radius (1 / 20) + 3 * C + 18 := by
  obtain ⟨a, ha, b, hb, hqa, hqb, -⟩ := hS.exists_pair hX hqA hqB
  obtain ⟨a₂, ha₂, g₂, hg₂, -, -, hag⟩ := hS.exists_pair hX huA huG
  obtain ⟨b₁, hb₁, g₁, hg₁, -, -, hbg⟩ := hS.exists_pair hX hvB hvG
  have h := infDist_le_of_three hX (hS.isEnd A).convex (hS.isEnd B).convex (hS.isEnd A).isClosed
    (hS.isEnd B).isClosed (fun _ h₁ _ h₂ => hS.radius_add_le_dist hX hAB h₁ h₂) ha hb hqa hqb
    (hS.isEnd G).convex (hS.isEnd G).isClosed (by linarith [hS.ten_thousand_lt_radius A])
    (by linarith [hS.ten_thousand_lt_radius B]) (by linarith [hS.ten_thousand_lt_radius G])
    (C' := 2 * 6) (by norm_num) ha₂ hg₂ hb₁ hg₁ hag hbg
  linarith

/-- **The centre**: a point within `130` of the tubes of the six ends of a tetrahedron. -/
theorem exists_centre {e : Fin 4 → Fin 4 → ι} {M : Fin 4 → Fin 4 → X ≃ᵢ X}
    (hsymm : ∀ i j, e i j = e j i) (hne : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → e i j ≠ e i l)
    (hM : ∀ i j, i ≠ j → ∀ x, dist x (M i j x) = dist x ((E (e i j)).mer x))
    (hcorner : ∀ σ : Equiv.Perm (Fin 4), Equiv.Perm.sign σ = 1 →
      ∀ x, M (σ 0) (σ 1) (M (σ 0) (σ 2) (M (σ 0) (σ 3) x)) = x) :
    ∃ x₀, ∀ i j, i ≠ j →
      infDist x₀ (E (e i j)).carrier ≤ (E (e i j)).radius (1 / 20) + 130 := by
  have horder : ∀ i j l : Fin 4, i ≠ j → i ≠ l → j ≠ l →
      ∃ σ : Equiv.Perm (Fin 4), Equiv.Perm.sign σ = 1 ∧ σ 0 = i ∧
        (σ 1 = j ∧ σ 2 = l ∨ σ 1 = l ∧ σ 2 = j) := by decide +kernel
  have hσne : ∀ (σ : Equiv.Perm (Fin 4)) (a b : Fin 4), a ≠ b → σ a ≠ σ b :=
    fun σ a b h h' => h (σ.injective h')
  have hpair : ∀ i j l, i ≠ j → i ≠ l → j ≠ l →
      ∃ w, infDist w (E (e i j)).carrier ≤ (E (e i j)).radius (1 / 20) + 6 ∧
        infDist w (E (e i l)).carrier ≤ (E (e i l)).radius (1 / 20) + 6 := by
    intro i j l hij hil hjl
    obtain ⟨σ, hσ, h0, h⟩ := horder i j l hij hil hjl
    obtain ⟨w, hw1, hw2⟩ := hS.exists_near_two hX (e (σ 0) (σ 1)) (e (σ 0) (σ 2)) (e (σ 0) (σ 3))
      (hM _ _ (hσne σ 0 1 (by decide))) (hM _ _ (hσne σ 0 2 (by decide)))
      (hM _ _ (hσne σ 0 3 (by decide))) (hcorner σ hσ)
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h0, h1] at hw1 <;> rw [h0, h2] at hw2
    exacts [⟨w, hw1, hw2⟩, ⟨w, hw2, hw1⟩]
  obtain ⟨q, hq1, hq2⟩ := hpair 0 1 2 (by decide) (by decide) (by decide)
  -- from two edges to the third one of their corner, then to the edge of their far ends
  have h03 : infDist q (E (e 0 3)).carrier ≤ (E (e 0 3)).radius (1 / 20) + 36 := by
    obtain ⟨u, hu1, hu2⟩ := hpair 0 1 3 (by decide) (by decide) (by decide)
    obtain ⟨v, hv1, hv2⟩ := hpair 0 2 3 (by decide) (by decide) (by decide)
    linarith [hS.infDist_le_of_pairs hX (hne 0 1 2 (by decide) (by decide) (by decide))
      (by norm_num : (6 : ℝ) ≤ 140) hq1 hq2 hu1 hu2 hv1 hv2]
  have h12 : infDist q (E (e 1 2)).carrier ≤ (E (e 1 2)).radius (1 / 20) + 36 := by
    obtain ⟨u, hu1, hu2⟩ := hpair 1 0 2 (by decide) (by decide) (by decide)
    obtain ⟨v, hv1, hv2⟩ := hpair 2 0 1 (by decide) (by decide) (by decide)
    rw [hsymm 1 0] at hu1
    rw [hsymm 2 0] at hv1
    rw [hsymm 2 1] at hv2
    linarith [hS.infDist_le_of_pairs hX (hne 0 1 2 (by decide) (by decide) (by decide))
      (by norm_num : (6 : ℝ) ≤ 140) hq1 hq2 hu1 hu2 hv1 hv2]
  have last : ∀ a, a ≠ 0 → a ≠ 3 →
      infDist q (E (e 0 a)).carrier ≤ (E (e 0 a)).radius (1 / 20) + 36 →
      infDist q (E (e a 3)).carrier ≤ (E (e a 3)).radius (1 / 20) + 126 := by
    intro a ha0 ha3 h
    obtain ⟨u, hu1, hu2⟩ := hpair a 0 3 ha0 ha3 (by decide)
    obtain ⟨v, hv1, hv2⟩ := hpair 3 0 a (by decide) (Ne.symm ha3) (Ne.symm ha0)
    rw [hsymm a 0] at hu1
    rw [hsymm 3 0] at hv1
    rw [hsymm 3 a] at hv2
    linarith [hS.infDist_le_of_pairs hX (hne 0 a 3 (Ne.symm ha0) (by decide) ha3)
      (by norm_num : (36 : ℝ) ≤ 140) h h03 hu1 hu2 hv1 hv2]
  have h13 := last 1 (by decide) (by decide) (by linarith)
  have h23 := last 2 (by decide) (by decide) (by linarith)
  have key : ∀ i j : Fin 4, i < j →
      infDist q (E (e i j)).carrier ≤ (E (e i j)).radius (1 / 20) + 130 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith
  refine ⟨q, fun i j hij => ?_⟩
  rcases hij.lt_or_gt with h | h
  · exact key i j h
  · rw [hsymm]; exact key j i h

variable {A B : ι} (hAB : A ≠ B) {x₀ : X} {C : ℝ}
  (hA : infDist x₀ (E A).carrier ≤ (E A).radius (1 / 20) + C)
  (hB : infDist x₀ (E B).carrier ≤ (E B).radius (1 / 20) + C)
include hAB hA hB

/-- A point near two tubes is nowhere deep in a tube. -/
theorem radius_sub_le_infDist (k : ι) :
    (E k).radius (1 / 20) - C ≤ infDist x₀ (E k).carrier := by
  rcases eq_or_ne k A with rfl | hk
  · linarith [hS.radius_add_le_infDist hX hAB x₀]
  · linarith [hS.radius_add_le_infDist hX hk x₀]

/-- **The ball about a point near two tubes** develops isometrically onto its image. -/
theorem ball_of_near {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ∀ k, ρ ≤ (E k).radius (1 / 20) - C) :
    (∀ p ∈ ball x₀ ρ, ∀ q ∈ ball x₀ ρ, dist (D p) (D q) = dist p q) ∧
      D '' ball x₀ ρ = ball (D x₀) ρ := by
  have h : ∀ y ∈ Sing, ρ ≤ dist x₀ y := fun y hy => by
    obtain ⟨k, hk⟩ := hS.sing_subset y hy
    linarith [hρ k, hS.radius_sub_le_infDist hX hAB hA hB k,
      infDist_le_dist_of_mem (x := x₀) hk]
  exact ⟨fun p hp q hq => hS.developing.dist_map_of_ball hX h hp hq,
    hS.developing.image_ball hX h hρ0⟩

/-- **Coarse uniqueness** of the point near two tubes. -/
theorem dist_le_of_near (hC : C ≤ 140) {x : X}
    (hxA : infDist x (E A).carrier ≤ (E A).radius (1 / 20) + C)
    (hxB : infDist x (E B).carrier ≤ (E B).radius (1 / 20) + C) : dist x x₀ ≤ 4 * C + 6 := by
  obtain ⟨a, ha, b, hb, hqa, hqb, -⟩ := hS.exists_pair hX hA hB
  exact dist_le_of_infDist_le_two hX (hS.isEnd A).convex (hS.isEnd B).convex
    (hS.isEnd A).isClosed (hS.isEnd B).isClosed
    (fun _ h₁ _ h₂ => hS.radius_add_le_dist hX hAB h₁ h₂) ha hb hqa hqb
    (by linarith [hS.ten_thousand_lt_radius A]) (by linarith [hS.ten_thousand_lt_radius B])
    hxA hxB

/-- The images of the nearest points on the two ends are nearest points, seen from the image of
the point at a bounded product. -/
theorem exists_feet_map (hC : C ≤ 140) :
    ∃ a ∈ (E A).carrier, ∃ b ∈ (E B).carrier,
      dist (D x₀) (D a) = infDist (D x₀) (D '' (E A).carrier) ∧
      dist (D x₀) (D b) = infDist (D x₀) (D '' (E B).carrier) ∧
      dist (D x₀) (D a) = infDist x₀ (E A).carrier ∧
      dist (D x₀) (D b) = infDist x₀ (E B).carrier ∧
      product (D x₀) (D a) (D b) ≤ C + 1 := by
  obtain ⟨a, ha, had⟩ :=
    exists_foot hX (hS.isEnd A).convex (hS.isEnd A).nonempty (hS.isEnd A).isClosed x₀
  obtain ⟨b, hb, hbd⟩ :=
    exists_foot hX (hS.isEnd B).convex (hS.isEnd B).nonempty (hS.isEnd B).isClosed x₀
  have hgap := hS.radius_add_le_dist hX hAB ha hb
  have hC0 : 0 ≤ C := by linarith [dist_triangle_left a b x₀]
  have hRA := hS.ten_thousand_lt_radius A
  have hRB := hS.ten_thousand_lt_radius B
  have hra : (E A).radius (1 / 20) - C ≤ infDist x₀ (E A).carrier :=
    hS.radius_sub_le_infDist hX hAB hA hB A
  have hrb : (E B).radius (1 / 20) - C ≤ infDist x₀ (E B).carrier :=
    hS.radius_sub_le_infDist hX hAB hA hB B
  -- the segments to the two ends keep their lengths
  have hray : ∀ {i : ι} {z : X}, z ∈ (E i).carrier →
      dist x₀ z = infDist x₀ (E i).carrier → 0 < infDist x₀ (E i).carrier →
      infDist x₀ (E i).carrier ≤ (E i).radius (1 / 20) + 10000 →
      dist (D x₀) (D z) = dist x₀ z ∧
        dist (D x₀) (D z) = infDist (D x₀) (D '' (E i).carrier) ∧
        ∀ c, IsSegment c x₀ z → IsSegment (D ∘ c) (D x₀) (D z) := by
    intro i z hz hzd h0 hle
    have hfree := hS.free hX hle
    have hseg : ∀ c, IsSegment c x₀ z → IsSegment (D ∘ c) (D x₀) (D z) ∧
        dist (D x₀) (D z) = dist x₀ z := fun c hc => hS.developing.isSegment_map hc fun t ht => by
      have h := IsEnd.notMem_sing_of_foot hfree hz hzd h0 hc.reverse (t := 1 - t)
        ⟨by linarith [ht.2], by linarith [ht.1]⟩
      simpa using h
    obtain ⟨c, hc⟩ := exists_segment_of_forall hX x₀ z
    exact ⟨(hseg c hc).2, by
      rw [(hseg c hc).2, hzd, IsEnd.infDist_map hX hS.developing (hS.isEnd i) hfree],
      fun c hc => (hseg c hc).1⟩
  obtain ⟨hDa, hDaf, hsa⟩ := hray ha had (by linarith) (by linarith)
  obtain ⟨hDb, hDbf, hsb⟩ := hray hb hbd (by linarith) (by linarith)
  refine ⟨a, ha, b, hb, hDaf, hDbf, hDa.trans had, hDb.trans hbd, ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨ca, hca⟩ := exists_segment_of_forall hX x₀ a
  obtain ⟨cb, hcb⟩ := exists_segment_of_forall hX x₀ b
  set s := C + 1 with hsdef
  have hs0 : 0 ≤ s := by linarith
  have h1 := dist_le_one_of_le_product isHypBall_upperHalfSpace (hsa ca hca) (hsb cb hcb) hs0
    (by rw [product] at hlt; linarith)
  rw [hDa, hDb] at h1
  have hma : s / dist x₀ a ∈ Icc (0 : ℝ) 1 := by
    rw [had]; exact ⟨div_nonneg hs0 infDist_nonneg, (div_le_one (by linarith)).2 (by linarith)⟩
  have hmb : s / dist x₀ b ∈ Icc (0 : ℝ) 1 := by
    rw [hbd]; exact ⟨div_nonneg hs0 infDist_nonneg, (div_le_one (by linarith)).2 (by linarith)⟩
  obtain ⟨hiso, -⟩ := hS.ball_of_near hX hAB hA hB (ρ := 150) (by norm_num)
    fun k => by linarith [hS.ten_thousand_lt_radius k]
  have ea := hca.dist_left hma
  have eb := hcb.dist_left hmb
  rw [div_mul_cancel₀ _ (by linarith)] at ea eb
  simp only [Function.comp_apply] at h1
  rw [hiso _ (by rw [mem_ball, dist_comm, ea]; linarith) _
    (by rw [mem_ball, dist_comm, eb]; linarith)] at h1
  have ea' := hca.dist_right hma
  have eb' := hcb.dist_right hmb
  rw [sub_mul, one_mul, div_mul_cancel₀ _ (by linarith)] at ea' eb'
  linarith [dist_triangle4 a (ca (s / dist x₀ a)) (cb (s / dist x₀ b)) b,
    dist_comm a (ca (s / dist x₀ a))]

/-- Any points of the two images see each other from the image of the point at a bounded
product. -/
theorem product_map_le (hC : C ≤ 140) {α β : UpperHalfSpace} (hα : α ∈ D '' (E A).carrier)
    (hβ : β ∈ D '' (E B).carrier) : product (D x₀) α β ≤ C + 3 := by
  obtain ⟨a, ha, b, hb, hDaf, hDbf, hDa, hDb, hprod⟩ := hS.exists_feet_map hX hAB hA hB hC
  have pa := sub_one_le_product_foot isHypBall_upperHalfSpace ((hS.isEnd A).convex_image hX)
    (mem_image_of_mem D ha) hDaf hα
  have pb := sub_one_le_product_foot isHypBall_upperHalfSpace ((hS.isEnd B).convex_image hX)
    (mem_image_of_mem D hb) hDbf hβ
  rw [hDa] at pa
  rw [hDb, product_comm (D x₀) (D b) β] at pb
  have hra := hS.radius_sub_le_infDist hX hAB hA hB A
  have hrb := hS.radius_sub_le_infDist hX hAB hA hB B
  have hRA := hS.ten_thousand_lt_radius A
  have hRB := hS.ten_thousand_lt_radius B
  have h1 : product (D x₀) α (D b) ≤ C + 2 := by
    rcases min_le_iff.1 (min_product_le isHypBall_upperHalfSpace (D x₀) (D a) α (D b)) with h | h <;>
      linarith
  rcases min_le_iff.1 (min_product_le isHypBall_upperHalfSpace (D x₀) α β (D b)) with h | h <;>
    linarith

/-- The distances from the images of the two ends are those upstairs. -/
theorem infDist_map_of_near (hC : C ≤ 140) :
    infDist (D x₀) (D '' (E A).carrier) = infDist x₀ (E A).carrier ∧
      infDist (D x₀) (D '' (E B).carrier) = infDist x₀ (E B).carrier := by
  obtain ⟨a, -, b, -, hDaf, hDbf, hDa, hDb, -⟩ := hS.exists_feet_map hX hAB hA hB hC
  exact ⟨hDaf.symm.trans hDa, hDbf.symm.trans hDb⟩

/-- **Coarse uniqueness in hyperbolic space**: a point near the images of both ends is near the
image of the point. -/
theorem dist_map_le_of_near (hC : C ≤ 140) {p : UpperHalfSpace} {C₁ : ℝ}
    (hpA : infDist p (D '' (E A).carrier) ≤ (E A).radius (1 / 20) + C₁)
    (hpB : infDist p (D '' (E B).carrier) ≤ (E B).radius (1 / 20) + C₁) :
    dist p (D x₀) ≤ C₁ + 3 * C + 9 := by
  obtain ⟨α, hα, hpα⟩ := (infDist_lt_iff ((hS.isEnd A).nonempty.image D)).1
    (lt_add_one (infDist p (D '' (E A).carrier)))
  obtain ⟨β, hβ, hpβ⟩ := (infDist_lt_iff ((hS.isEnd B).nonempty.image D)).1
    (lt_add_one (infDist p (D '' (E B).carrier)))
  have h := hS.product_map_le hX hAB hA hB hC hα hβ
  obtain ⟨eA, eB⟩ := hS.infDist_map_of_near hX hAB hA hB hC
  have lA := infDist_le_dist_of_mem (x := D x₀) hα
  have lB := infDist_le_dist_of_mem (x := D x₀) hβ
  have hra := hS.radius_sub_le_infDist hX hAB hA hB A
  have hrb := hS.radius_sub_le_infDist hX hAB hA hB B
  rcases min_le_iff.1 (min_product_le isHypBall_upperHalfSpace (D x₀) α p β) with h' | h' <;>
    rw [product] at h'
  · linarith [dist_comm p α, dist_comm p (D x₀)]
  · linarith [dist_comm p (D x₀)]

/-- **Far holonomies**: no point of hyperbolic space is moved little by the holonomies of two
ends with a point near both tubes. -/
theorem not_exists_sinh_lt (hC : C ≤ 140) :
    ¬ ∃ p : UpperHalfSpace, sinh (dist p ((E A).hol • p) / 2) < exp (-300) / 40 ∧
      sinh (dist p ((E B).hol • p) / 2) < exp (-300) / 40 := by
  rintro ⟨p, hpA, hpB⟩
  -- a point moved little is deep in both tubes downstairs
  have hdeep : ∀ i, sinh (dist p ((E i).hol • p) / 2) < exp (-300) / 40 →
      infDist p (D '' (E i).carrier) + 300 ≤ (E i).radius (1 / 20) := by
    intro i hp
    by_cases hpi : p ∈ D '' (E i).carrier
    · rw [infDist_zero_of_mem hpi]; linarith [hS.ten_thousand_lt_radius i]
    refine EndData.le_radius (hS.isEnd i).outer_pos (hS.isEnd i).inner_nonneg (by norm_num) ?_
    refine (EndData.profile_add_le (hS.isEnd i).inner_nonneg infDist_nonneg 300).trans ?_
    rw [← (hS.isEnd i).displacement p hpi]
    have e : exp 300 * (exp (-300) / 40) = 1 / 40 := by
      rw [← mul_div_assoc, ← exp_add]; norm_num
    have hsmall : (E i).outer ≤ exp (-300) / 40 :=
      (hS.outer_le i).trans (div_le_div_of_nonneg_right (exp_le_exp.2 (by norm_num)) (by norm_num))
    have h := mul_le_mul_of_nonneg_left
      (add_le_add hp.le ((hS.isEnd i).inner_le.trans hsmall)) (exp_pos 300).le
    linarith
  have hdA := hdeep A hpA
  have hdB := hdeep B hpB
  obtain ⟨α, hα, hpα⟩ := (infDist_lt_iff ((hS.isEnd A).nonempty.image D)).1
    (lt_add_one (infDist p (D '' (E A).carrier)))
  obtain ⟨β, hβ, hpβ⟩ := (infDist_lt_iff ((hS.isEnd B).nonempty.image D)).1
    (lt_add_one (infDist p (D '' (E B).carrier)))
  have h := hS.product_map_le hX hAB hA hB hC hα hβ
  obtain ⟨eA, eB⟩ := hS.infDist_map_of_near hX hAB hA hB hC
  have lA := infDist_le_dist_of_mem (x := D x₀) hα
  have lB := infDist_le_dist_of_mem (x := D x₀) hβ
  have hsum := hS.radius_add_le_infDist hX hAB x₀
  rw [product] at h
  linarith [dist_triangle_left α β p]

end Hyperbolic.Branched.IsEndSystem
