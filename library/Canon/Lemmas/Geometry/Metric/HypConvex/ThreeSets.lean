/-
Coarse triangles of three convex sets.
-/
import Canon.Lemmas.Geometry.Metric.HypConvex.Projection

/-!
# Three convex sets

Let `A`, `B`, `G` be convex sets far apart, `R` their radii, with gaps equal to the sums of the
radii up to `C`.  The point that divides a nearly shortest segment from `A` to `B` into `R_A` and
`R_B` is within `R_G + O(C)` of `G`, and it is near every point that is within `R_A + C` of `A`
and `R_B + C` of `B`.

## Main results

* `HypConvex.dist_le_of_infDist_le_two`: the point near two sets is coarsely unique.
* `HypConvex.infDist_le_of_three`: it is coarsely as near to the third set as it can be.
-/

open Real Set Metric

namespace HypConvex

variable {X : Type*} [MetricSpace X] [CompleteSpace X]
  (hX : ∀ (x : X) (r : ℝ), 0 < r → IsHypBall x r) {A B G : Set X} {RA RB RG C : ℝ} {a₀ b₀ q : X}
  (hA : ∀ {c : ℝ → X} {p r}, IsSegment c p r → p ∈ A → r ∈ A → MapsTo c (Icc 0 1) A)
  (hB : ∀ {c : ℝ → X} {p r}, IsSegment c p r → p ∈ B → r ∈ B → MapsTo c (Icc 0 1) B)
  (hAc : IsClosed A) (hBc : IsClosed B) (hgap : ∀ a ∈ A, ∀ b ∈ B, RA + RB ≤ dist a b)
  (ha₀ : a₀ ∈ A) (hb₀ : b₀ ∈ B) (hqa : dist q a₀ ≤ RA + C) (hqb : dist q b₀ ≤ RB + C)
include hX hA hB hAc hBc hgap ha₀ hb₀ hqa hqb

/-- The feet of a point near two sets: their distances and their product. -/
theorem exists_feet_of_near :
    ∃ a ∈ A, ∃ b ∈ B, dist q a = infDist q A ∧ dist q b = infDist q B ∧
      RA - C ≤ dist q a ∧ RB - C ≤ dist q b ∧ product q a b ≤ C := by
  obtain ⟨a, ha, had⟩ := exists_foot hX hA ⟨a₀, ha₀⟩ hAc q
  obtain ⟨b, hb, hbd⟩ := exists_foot hX hB ⟨b₀, hb₀⟩ hBc q
  have ha' : dist q a ≤ RA + C := by linarith [infDist_le_dist_of_mem (x := q) ha₀]
  have hb' : dist q b ≤ RB + C := by linarith [infDist_le_dist_of_mem (x := q) hb₀]
  have h := hgap a ha b hb
  have htri := dist_triangle a q b
  rw [dist_comm a q] at htri
  refine ⟨a, ha, b, hb, had, hbd, by linarith, by linarith, ?_⟩
  rw [product]; linarith

/-- **Coarse uniqueness**: a point within `R_A + C` of `A` and `R_B + C` of `B` is near `q`. -/
theorem dist_le_of_infDist_le_two (hRA : 2 * C + 2 < RA) (hRB : 2 * C + 3 < RB) {x : X}
    (hxA : infDist x A ≤ RA + C) (hxB : infDist x B ≤ RB + C) : dist x q ≤ 4 * C + 6 := by
  obtain ⟨a, ha, b, hb, had, hbd, hqA, hqB, hab⟩ :=
    exists_feet_of_near hX hA hB hAc hBc hgap ha₀ hb₀ hqa hqb
  obtain ⟨xa, hxa, hxad⟩ := exists_foot hX hA ⟨a₀, ha₀⟩ hAc x
  obtain ⟨xb, hxb, hxbd⟩ := exists_foot hX hB ⟨b₀, hb₀⟩ hBc x
  have pa := sub_one_le_product_foot hX hA ha had hxa
  have pb := sub_one_le_product_foot hX hB hb hbd hxb
  rw [product_comm q b xb] at pb
  -- the product of the two feet of `x` seen from `q` is bounded
  have hfeet : product q xa xb ≤ C + 2 := by
    rcases min_le_iff.1 (min_product_le hX q a xa b) with h | h
    · linarith
    rcases min_le_iff.1 (min_product_le hX q xa xb b) with h' | h'
    · linarith
    · linarith
  have ea := infDist_le_dist_of_mem (x := q) hxa
  have eb := infDist_le_dist_of_mem (x := q) hxb
  rcases min_le_iff.1 (min_product_le hX q xa x xb) with h | h
  · rw [product] at h
    linarith [dist_comm xa x, dist_comm x q]
  · rw [product] at h
    linarith [dist_comm x q]

/-- **The third set**: if its gaps to `A` and `B` are at most the sums of the radii and `C'`,
the point `q` is within `R_G + O(C + C')` of it. -/
theorem infDist_le_of_three (hG : ∀ {c : ℝ → X} {p r}, IsSegment c p r → p ∈ G → r ∈ G →
      MapsTo c (Icc 0 1) G) (hGc : IsClosed G) (hRA : 2 * C + 4 < RA) (hRB : 2 * C + 4 < RB)
    (hRG : 0 ≤ RG) {C' : ℝ} (hC' : 0 ≤ C') {a₂ g₂ b₁ g₁ : X} (ha₂ : a₂ ∈ A) (hg₂ : g₂ ∈ G) (hb₁ : b₁ ∈ B) (hg₁ : g₁ ∈ G)
    (hAG : dist a₂ g₂ ≤ RA + RG + C') (hBG : dist b₁ g₁ ≤ RB + RG + C') :
    infDist q G ≤ RG + 3 * C + C' + 6 := by
  obtain ⟨a, ha, b, hb, had, hbd, hqA, hqB, hab⟩ :=
    exists_feet_of_near hX hA hB hAc hBc hgap ha₀ hb₀ hqa hqb
  obtain ⟨g, hg, hgd⟩ := exists_foot hX hG ⟨g₂, hg₂⟩ hGc q
  have hC : 0 ≤ C := (product_nonneg q a b).trans hab
  rw [← hgd]
  by_contra hlt
  rw [not_le] at hlt
  have key : ∀ (S : Set X) (RS : ℝ) (s s' g' : X),
      (∀ {c : ℝ → X} {p r}, IsSegment c p r → p ∈ S → r ∈ S → MapsTo c (Icc 0 1) S) →
      s ∈ S → dist q s = infDist q S → RS - C ≤ dist q s → 2 * C + 4 < RS → s' ∈ S → g' ∈ G →
      dist s' g' ≤ RS + RG + C' → product q s g ≤ C + 1 → False := by
    intro S RS s s' g' hS hs hsd hqS hRS hs' hg' hSG hsg
    have p1 := sub_one_le_product_foot hX hS hs hsd hs'
    have p2 := sub_one_le_product_foot hX hG hg hgd hg'
    rw [product_comm q g g'] at p2
    have hsg' : product q s' g ≤ C + 2 := by
      rcases min_le_iff.1 (min_product_le hX q s s' g) with h | h <;> linarith
    have hs'g' : product q s' g' ≤ C + 3 := by
      rcases min_le_iff.1 (min_product_le hX q s' g' g) with h | h <;> linarith
    rw [product] at hs'g'
    linarith [infDist_le_dist_of_mem (x := q) hs', infDist_le_dist_of_mem (x := q) hg']
  rcases min_le_iff.1 (min_product_le hX q a g b) with h | h
  · exact key A RA a a₂ g₂ hA ha had hqA hRA ha₂ hg₂ hAG (by linarith)
  · exact key B RB b b₁ g₁ hB hb hbd hqB hRB hb₁ hg₁ hBG (by rw [product_comm]; linarith)

end HypConvex
