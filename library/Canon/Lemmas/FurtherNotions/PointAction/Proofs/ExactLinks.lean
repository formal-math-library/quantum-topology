/-
The operators of the skeins on a surface with banded points, by weighted rings and flat strips.
-/
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.BigRings
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.ExactStrips
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.RingExchange
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.SplitZero

/-!
# Flat links with as many strips as the colours say

The skeins of a thickened surface without marked points act on the vector space of the surface with
coloured banded points at these places.  Weighted rings round the points, beside flat links with as
many strips near each point as its colour says, give all these operators.

## Main results

* `FurtherNotions.PointAction.markedMap_ring_strips`: a ring round the strips near a point acts by the
  scalar of its colour.
* `FurtherNotions.PointAction.exists_markedMap_mem_span_isFlat`: the operators.
-/

open scoped Manifold ContDiff
open BordismB Function Metric FurtherNotions.FlatCrossing FurtherNotions.MarkedPoints QuantumRep Set Skein
  WRT
open Canon.Skein.Encircling (rootPoly)
open Canon.TL (gramMatrix)

noncomputable section

namespace FurtherNotions.PointAction

variable {S : ExtendedSurface} [ConnectedSpace S.surface.carrier] {P : BandedPoints S} {p : ℕ}
  (hp : 3 ≤ p) {A : ℂˣ} (hA : orderOf A = 2 * p) (hP : ∀ i, P.colour i ∈ theoryColours p)
  {E : Fin P.count → ℂ → S.surface.carrier}
  (hE : ∀ i, IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ (E i)) (hEi : ∀ i, Injective (E i))
  (hEd : Pairwise fun i j => Disjoint (range (E i)) (range (E j)))
  (hEt : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, E i (1 / 4 * t : ℝ) = P.interval i t)
  (hF : ∀ n m : Fin P.count → ℕ,
    ∃ F : Fin P.count → EuclideanSpace ℝ (Fin 2) → S.surface.carrier,
      (∀ i, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (F i)) ∧ (∀ i, Injective (F i)) ∧
      (Pairwise fun i j => Disjoint (range (F i)) (range (F j))) ∧
      (∀ i, (Manifold.Orientation.euclidean 2).Preserves S.surface.orientation (F i)) ∧
      (∀ i z, 1 ≤ ‖z‖ → F i !₂[4 / 3 * z.re, z.im / 6] = E i z) ∧
      (∀ i (k k' : Fin (n i)), ∀ u ∈ Icc (cableStrand _ k (-1)) (cableStrand _ k' 1),
        F i !₂[(1 + u) * (n i / (n i + m i : ℕ)) - 1, 0] = P.interval i u) ∧
      ∀ i (k k' : Fin (m i)), ∀ u ∈ Icc (cableStrand _ k (-1)) (cableStrand _ k' 1),
        F i !₂[1 - (1 - u) * (m i / (n i + m i : ℕ)), 0] = E i (5 / 8 + 1 / 8 * u : ℝ))
  {q : Polynomial ℂ}
  (hq : ∀ c ∈ theoryColours p, ∀ c' ∈ theoryColours p, rootPoly A (c + c') ∣ q ∧
    IsUnit (gramMatrix (-((A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2)) (c + c')).det)
  {r : ℝ} (hr : 0 < r) {T : ℕ → Finset ℝ}
  (hT : ∀ j ≤ q.natDegree, (T j).card = j ∧
    ((T j : Set ℝ).Pairwise fun s t => 2 * r < |s - t|) ∧ ∀ t ∈ T j, |t| + r ≤ 1)
include hEi hEd hT

omit [ConnectedSpace S.surface.carrier] in
/-- The rings are at small heights and off the discs of radius `9`. -/
theorem ring_notMem {k : Fin P.count → ℕ}
    (hk : k ∈ Fintype.piFinset fun _ : Fin P.count => Finset.range (q.natDegree + 1))
    {y : S.surface.carrier × ℝ}
    (hy : y ∈ ⋃ i, (E i '' sphere 0 9) ×ˢ ⋃ t ∈ T (k i), Icc (t - r) (t + r)) :
    |y.2| ≤ 1 ∧ ∀ i v, ‖v‖ < 9 → E i v ≠ y.1 := by
  obtain ⟨i, ⟨v, hv, hvy⟩, hy⟩ := mem_iUnion.1 hy
  obtain ⟨t, ht, hy⟩ := mem_iUnion₂.1 hy
  have h1 := (hT (k i) (Nat.lt_succ_iff.1
    (Finset.mem_range.1 (Fintype.mem_piFinset.1 hk i)))).2.2 t ht
  refine ⟨abs_le.2 ⟨?_, ?_⟩, fun j w hw h => hw.ne ?_⟩
  · linarith [hy.1, neg_abs_le t]
  · linarith [hy.2, le_abs_self t]
  · obtain rfl : j = i := by_contra fun hji =>
      disjoint_left.1 (hEd hji) ⟨w, rfl⟩ ⟨v, hvy.trans h.symm⟩
    rw [hEi j (h.trans hvy.symm)]
    exact mem_sphere_zero_iff_norm.1 hv

include hP hE hEt hF hq hr

/-- **A ring round the strips near a banded point**, beside weighted rings round all the points,
acts by the scalar of the colour of the point. -/
theorem markedMap_ring_strips
    {L : (Fin P.count → ℕ) → FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (punctured (markedPoints P) × ℝ)}
    (hL : ∀ k ∈ Fintype.piFinset fun _ : Fin P.count => Finset.range (q.natDegree + 1),
      shadow (L k) = ⋃ i, (E i '' sphere 0 9) ×ˢ ⋃ t ∈ T (k i), Icc (t - r) (t + r))
    {e : Fin P.count → ℂ × ℝ → punctured (markedPoints P) × ℝ}
    (he : ∀ i, ∀ v ∈ annulus, ∀ z, Prod.map Subtype.val id (e i (v, z)) = (E i v, z))
    {N : Fin P.count → ℕ}
    {J R : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (punctured (markedPoints P) × ℝ)} {i : Fin P.count}
    (hJ : IsFlat annulus e 4 (5 / 8) (1 / 8) N J)
    (hJe : ∀ y ∈ J, |y.2| ≤ 4 → ∃ i, ∃ v ∈ annulus, e i (v, y.2) = y)
    (hR : IsStripRing e (5 / 8) (1 / 8) 1 i (R : Set (punctured (markedPoints P) × ℝ))) :
    markedMap P hp hA
      (∑ k ∈ Fintype.piFinset fun _ : Fin P.count => Finset.range (q.natDegree + 1),
        (∏ i, q.coeff (k i)) •
          SkeinModule.mk (markedOrientation P) ℂ A ((L k).union (J.union R))) =
      peripheralValue (A : ℂ) (P.colour i) • markedMap P hp hA
        (∑ k ∈ Fintype.piFinset fun _ : Fin P.count => Finset.range (q.natDegree + 1),
          (∏ i, q.coeff (k i)) • SkeinModule.mk (markedOrientation P) ℂ A ((L k).union J)) := by
  have hEE : ∀ {i j v w}, E i v = E j w → i = j ∧ v = w := fun {i j v w} h => by
    obtain rfl : i = j := by_contra fun hij => disjoint_left.1 (hEd hij) ⟨v, rfl⟩ ⟨w, h.symm⟩
    exact ⟨rfl, hEi i h⟩
  have hLy : ∀ k ∈ Fintype.piFinset fun _ : Fin P.count => Finset.range (q.natDegree + 1),
      ∀ y ∈ shadow (L k), |y.2| ≤ 1 ∧ ∀ i v, ‖v‖ < 9 → E i v ≠ y.1 := fun k hk y hy =>
    ring_notMem hEi hEd hT hk (hL k hk ▸ hy)
  obtain ⟨d, hdc, hdi, hdA, hdm, hR⟩ := hR
  -- the places of the strips as further banded points
  have hv0 : ((1 / 8 : ℝ) : ℂ) ≠ 0 := by norm_num
  have hPQ := disjoint_intervalSet_segmentPoints hE hEi hEd hEt rfl hv0 N
  have hQ : ∀ j t, (segmentPoints hE hEi hEd (5 / 8 : ℝ) hv0 N).interval j t =
      E j (5 / 8 + 1 / 8 * t : ℝ) := fun j t => congrArg (E j) (by
    rw [Complex.real_smul]
    push_cast
    ring)
  have hB : ∀ x ∈ markedPoints (joinPoints P _ hPQ), ∃ j, E j 0 = x ∨ E j (5 / 8 : ℝ) = x := by
    intro x hx
    rcases (markedPoints_joinPoints hPQ).le hx with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact ⟨j, .inl ((congrArg (E j) (by norm_num)).trans (hEt j 0 (by norm_num)))⟩
    · exact ⟨j, .inr ((congrArg (E j) (by norm_num)).trans (hQ j 0).symm)⟩
  have hex : ∀ k, ∃ L' : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (punctured (markedPoints (joinPoints P _ hPQ)) × ℝ),
      k ∈ Fintype.piFinset (fun _ : Fin P.count => Finset.range (q.natDegree + 1)) →
        shadow L' = shadow (L k) := fun k => by
    by_cases hk : k ∈ Fintype.piFinset fun _ : Fin P.count => Finset.range (q.natDegree + 1)
    · refine (exists_shadow_eq (o := S.surface.orientation) (L k) fun y hy h => ?_).imp
        fun _ h _ => h
      rw [(isClosed_markedPoints _).closure_eq] at h
      obtain ⟨j, h | h⟩ := hB _ h
      · exact (hLy k hk y hy).2 j 0 (by norm_num) h
      · exact (hLy k hk y hy).2 j _ (by rw [Complex.norm_real]; norm_num) h
    · exact ⟨∅, fun h => absurd h hk⟩
  choose L' hL' using hex
  have hQi : (joinPoints P _ hPQ).interval (i.natAdd _) 0 = E i (5 / 8 : ℝ) :=
    (congrFun (interval_joinPoints_natAdd hPQ i) 0).trans
      ((hQ i 0).trans (congrArg (E i) (by norm_num)))
  obtain ⟨w, hw, hdw⟩ := hdm (5 / 8) (by norm_num)
  refine markedMap_ring hp hA (markedPoints_joinPoints hPQ)
    (hPQ.mono_left (markedPoints_subset_intervalSet P)) (i := i) (j₁ := i.castAdd _)
    (j₂ := i.natAdd _) (fun h4 => ?_) (congrFun (interval_joinPoints_castAdd hPQ i) 0)
    ((mem_intervalSet _).2
      ⟨i, 0, by norm_num, (congrFun (interval_joinPoints_natAdd hPQ i) 0).symm⟩) _ (L' := L')
    (fun n hn hne => ?_) hL' (fun k hk y hy => ⟨(hLy k hk y hy).1, fun h => ?_⟩)
    (a := 4) (by norm_num) (fun y hy hy4 => ?_) (d := E i ∘ d)
    ((hE i).contMDiff.continuous.comp hdc).continuousOn ((hEi i).comp hdi).injOn
    ⟨w, hw, (congrArg (E i) hdw).trans hQi.symm⟩
    (Subset.antisymm ?_ (singleton_subset_iff.2 ⟨⟨w, ball_subset_closedBall hw,
      (congrArg (E i) hdw).trans hQi.symm⟩, _, rfl⟩)) (disjoint_left.2 ?_)
    (fun k hk => disjoint_left.2 fun y hy hy' => ?_) one_pos le_rfl ?_
  · subst h4
    have h := hP i
    rw [theoryColours, if_pos (by decide), colours, Finset.mem_range] at h
    omega
  · obtain ⟨F, hF, hFi, hFd, hFo, hFE, hFP, hFQ⟩ :=
      hF (fun i => n (i.castAdd _)) fun i => n (i.natAdd _)
    refine (map_sum (markedMap { joinPoints P _ hPQ with colour := n } hp hA) _ _).trans
      ((Finset.sum_congr rfl fun k _ => map_smul _ _ _).trans ?_)
    exact sum_smul_markedMap_joinPoints_eq_zero hp hA hE hEi hEd hEt rfl hv0 hPQ (c := n)
      (fun h => hne (congrFun h i).symm) hF hFi hFd hFo hFE hFP hFQ
      (fun i => (hq _ (hn _) _ (hn _)).1) (fun i => (hq _ (hn _) _ (hn _)).2) hr
      (fun j hj => (hT j hj).1) (fun j hj => (hT j hj).2.1) (fun j hj => (hT j hj).2.2)
      fun k hk => (hL' k hk).trans (hL k hk)
  · obtain ⟨j, t, ht, h⟩ := (mem_intervalSet _).1 h
    refine (hLy k hk y hy).2 j (5 / 8 + 1 / 8 * t : ℝ) ?_ ((hQ j t).symm.trans h)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  · obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨j, v, hv, hvx⟩ := hJe x hx (le_of_lt hy4)
    obtain ⟨k, t, ht, hvt⟩ := (hJ.mem_iff j v hv x.2 (abs_le.1 (le_of_lt hy4))).1
      ((congrArg (· ∈ (J : Set _)) hvx).mpr hx)
    refine (mem_intervalSet _).2 ⟨j, cableStrand (N j) k t, cableStrand_mem_Icc k ht, ?_⟩
    exact (hQ j _).trans ((congrArg (E j) hvt.symm).trans
      (congrArg Prod.fst ((he j v hv x.2).symm.trans (congrArg _ hvx))))
  · rintro _ ⟨⟨v, -, rfl⟩, hv⟩
    obtain ⟨j, h | h⟩ := hB _ hv
    · exact absurd (hEE h).2 (norm_pos_iff.1 (hdA v).1).symm
    · rw [mem_singleton_iff, hQi, ← h, (hEE h).1]
  · rintro _ ⟨v, hv, rfl⟩ h
    obtain ⟨j, t, ht, h⟩ := (mem_intervalSet _).1 h
    obtain ⟨w', hw', hdw'⟩ := hdm (5 / 8 + 1 / 8 * t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [mem_ball_zero_iff, hdi (hdw'.trans (hEE ((hQ j t).symm.trans h)).2),
      mem_sphere_zero_iff_norm.1 hv] at hw'
    exact hw'.false
  · obtain ⟨⟨v, -, hv⟩, -⟩ := hy'
    exact (hLy k hk y hy).2 i (d v) ((hdA v).2.trans (by norm_num)) hv
  · refine (congrArg (image _) hR).trans ((image_image _ _ _).trans (Set.ext fun y => ?_))
    constructor
    · rintro ⟨⟨_, z⟩, ⟨⟨v, hv, rfl⟩, hz⟩, rfl⟩
      exact (congrArg (· ∈ _) (he i _ (hdA v) z)).mpr ⟨⟨v, hv, rfl⟩, hz⟩
    · rintro ⟨⟨v, hv, hvy⟩, hz⟩
      exact ⟨(d v, y.2), ⟨⟨v, hv, rfl⟩, hz⟩, (he i _ (hdA v) y.2).trans (Prod.ext hvy rfl)⟩

/-- **All operators come from exact flat links.**  For the planes `E i` of `exists_wideCharts` and
the weights of `exists_ringWeights` there are rings over the circles of radius `9`.  Beside flat
links with as many strips in each plane as the colour of the banded point says, the weighted rings
give all operators of the skeins of the thickened surface without the centres. -/
theorem exists_markedMap_mem_span_isFlat [Nonempty (Fin P.count)]
    (hq0 : q.eval (-((A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2)) ≠ 0) :
    ∃ (e : Fin P.count → ℂ × ℝ → punctured (markedPoints P) × ℝ)
      (L : (Fin P.count → ℕ) →
        FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (punctured (markedPoints P) × ℝ)),
      (∀ i, ∀ v ∈ annulus, ∀ z, Prod.map Subtype.val id (e i (v, z)) = (E i v, z)) ∧
      (∀ k ∈ Fintype.piFinset fun _ : Fin P.count => Finset.range (q.natDegree + 1),
        shadow (L k) = ⋃ i, (E i '' sphere 0 9) ×ˢ ⋃ t ∈ T (k i), Icc (t - r) (t + r)) ∧
      ∀ x : SkeinModule (markedOrientation P) ℂ A, markedMap P hp hA x ∈ Submodule.span ℂ
        ((fun J => ∑ k ∈ Fintype.piFinset fun _ : Fin P.count => Finset.range (q.natDegree + 1),
          (∏ i, q.coeff (k i)) •
            markedMap P hp hA (SkeinModule.mk (markedOrientation P) ℂ A ((L k).union J))) ''
          {J | IsFlat annulus e 4 (5 / 8) (1 / 8) P.colour J ∧
            ∀ y ∈ J, |y.2| ≤ 4 → ∃ i, ∃ v ∈ annulus, e i (v, y.2) = y}) := by
  have hE0 : ∀ i, E i 0 = P.interval i 0 := fun i => by simpa using hEt i 0 (by norm_num)
  obtain ⟨e, heT, he⟩ : ∃ e : Fin P.count → ℂ × ℝ → punctured (markedPoints P) × ℝ,
      IsTubes ((𝓡 2).prod 𝓘(ℝ, ℝ)) (annulus ×ˢ univ) e ∧
        ∀ i, ∀ v ∈ annulus, ∀ z, Prod.map Subtype.val id (e i (v, z)) = (E i v, z) :=
    ColouredCylinder.exists_isTubes hE hEi hEd hE0
  have hM : ∀ i, Disjoint (E i '' sphere 0 9) (closure (markedPoints P)) := fun i => by
    rw [(isClosed_markedPoints P).closure_eq, disjoint_left]
    rintro _ ⟨v, hv, rfl⟩ ⟨j, h⟩
    obtain rfl : j = i := by_contra fun hji =>
      disjoint_left.1 (hEd hji) ⟨0, rfl⟩ ⟨v, h.symm.trans (hE0 j).symm⟩
    rw [hEi j (h.symm.trans (hE0 j).symm), mem_sphere_zero_iff_norm, norm_zero] at hv
    exact absurd hv (by norm_num)
  obtain ⟨L, hL, hLr⟩ := exists_bigRings (S := S.surface) hE hEi hEd (by norm_num) hM hq0 hr
    (fun j hj => (hT j hj).1) fun j hj => (hT j hj).2.1
  refine ⟨e, L, he, hL, fun x => ?_⟩
  have key := map_mem_span_isFlat (S := S.surface) (c := fun i => P.interval i 0) hE hE0 heT he hp
    hA (a := 4) (m := 5 / 8) (r := 1 / 8) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (s := Fintype.piFinset fun _ : Fin P.count => Finset.range (q.natDegree + 1))
    (fun k => ∏ i, q.coeff (k i)) (L := L) (fun k hk y hy => by
      obtain ⟨h1, h2⟩ := ring_notMem hEi hEd hT hk ((hL k hk).le (mem_image_of_mem _ hy))
      refine ⟨h1.trans (by norm_num), fun i h => ?_⟩
      obtain ⟨v, hv, h⟩ := h
      exact h2 i v ((mem_ball_zero_iff.1 hv).trans (by norm_num)) h) hLr (markedMap P hp hA)
    (radical_le_ker_markedMap hp hA ⟨_, ‹Nonempty (Fin P.count)›.some, rfl⟩) hP one_pos
    (by norm_num) (fun N J R i hJ hJe hR _ =>
      markedMap_ring_strips hp hA hP hE hEi hEd hEt hF hq hr hT hL he hJ hJe hR) x
  refine (congrArg (fun M => markedMap P hp hA x ∈ Submodule.span ℂ M)
    (image_congr fun J _ => ?_)).mp key
  exact (map_sum (markedMap P hp hA) _ _).trans (Finset.sum_congr rfl fun k _ => map_smul _ _ _)

end FurtherNotions.PointAction
