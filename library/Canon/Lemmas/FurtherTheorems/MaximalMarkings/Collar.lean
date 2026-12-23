/-
Homeomorphisms of a disc with a row of holes, corrected near its circles.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.PlaneCircle
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.CircleBands
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.RowStar

/-!
# Correction near the circles

A homeomorphism of a disc with a row of holes onto itself preserves orientation and fixes the lowest
points of the circles.  Then some homeomorphism of the plane has the same values on the circles and
moves only points near them.  If a given closed set reaches the circles in their lowest points only,
then the homeomorphism moves it only near these points.

## Main results

* `FurtherTheorems.MaximalMarkings.exists_circleLift_of_side`
* `FurtherTheorems.MaximalMarkings.IsRowDisc.exists_collar`
-/

open Metric Set Filter Surface.Planar BordismPresentation.GenusZero
open scoped Topology ComplexConjugate

noncomputable section

namespace FurtherTheorems.MaximalMarkings

/-- **Maps which preserve orientation on one side of a circle** act on it through increasing
lifts. -/
theorem exists_circleLift_of_side {c : ℂ} {s : ℝ} (hs : 0 < s) {B U : Set ℂ}
    (hB : B = ball c s ∨ B = (closedBall c s)ᶜ) (hU : IsOpen U) (hCU : sphere c s ⊆ U) {ρ : ℂ → ℂ}
    (hc : ContinuousOn ρ (U ∩ closure B)) (hi : InjOn ρ (U ∩ closure B))
    (hm : MapsTo ρ (U ∩ B) B) (hρ : MapsTo ρ (sphere c s) (sphere c s))
    (h0 : ρ (circlePoint c s 0) = circlePoint c s 0)
    (ho : ∀ z ∈ U ∩ B, IsOrientationPreservingAt ρ z) :
    ∃ G : CircleLift, ∀ x, ρ (circlePoint c s x) = circlePoint c s (G.toFun x) := by
  classical
  have hBo : IsOpen B := by
    rcases hB with rfl | rfl
    exacts [isOpen_ball, isClosed_closedBall.isOpen_compl]
  have hBf : frontier B = sphere c s := by
    rcases hB with rfl | rfl
    · exact frontier_ball c hs.ne'
    · rw [frontier_compl, frontier_closedBall c hs.ne']
  have hBd : ∀ {z w : ℂ}, dist z c = dist w c → z ∈ B → w ∈ B := fun {z w} h hz => by
    rcases hB with rfl | rfl
    · exact mem_ball.2 (h ▸ mem_ball.1 hz)
    · exact fun hw => hz (mem_closedBall.2 (h ▸ mem_closedBall.1 hw))
  have hsB : sphere c s ⊆ U ∩ closure B := fun z hz =>
    ⟨hCU hz, frontier_subset_closure (hBf ▸ hz)⟩
  obtain ⟨G, h | h⟩ := exists_circleLift_compare (f := id) (g := ρ) hs hs continuousOn_id
    (injOn_id _) (hc.mono hsB) (hi.mono hsB) (by rw [image_id]; exact hρ.image_subset) h0.symm
  · exact ⟨G, h⟩
  exfalso
  obtain ⟨R, hR, hRn, -, -, hRc⟩ := exists_circle_reparam c G (B := fun _ => 1) continuous_const
    (r := s) (ε := s / 2) (by linarith) hs le_rfl
  have hRd : ∀ z, dist (R.symm z) c = dist z c := fun z => by
    rw [dist_eq_norm, dist_eq_norm, ← hRn, R.apply_symm_apply]
  -- the reflection which undoes the change of direction
  let κ : ℂ → ℂ := fun z => c - conj (z - c)
  have hκ : ∀ y, κ (circlePoint c s y) = circlePoint c s (-y) := fun y => by
    have e : ((2 * Real.pi * -y - Real.pi / 2 : ℝ) : ℂ) * Complex.I =
        -((2 * Real.pi * y - Real.pi / 2 : ℝ) * Complex.I) - Real.pi * Complex.I := by
      push_cast; ring
    simp only [κ, circlePoint, add_sub_cancel_left, map_mul, Complex.conj_ofReal,
      ← Complex.exp_conj, Complex.conj_I]
    rw [e, Complex.exp_sub, Complex.exp_pi_mul_I]
    simp [sub_eq_add_neg, div_neg]
  have hκd : ∀ z, dist (κ z) c = dist z c := fun z => by
    simp only [κ, dist_eq_norm, sub_sub_cancel_left, norm_neg, RCLike.norm_conj]
  set g : ℂ → ℂ := fun z => R.symm (κ (ρ z)) with hg
  have hgs : ∀ z ∈ sphere c s, g z = z := fun z hz => by
    obtain ⟨x, rfl⟩ := (range_circlePoint c hs.le).symm.subset hz
    rw [hg]
    simp only [h, id_eq, hκ, neg_neg]
    exact R.symm_apply_eq.2 (hRc x).symm
  have hgB : MapsTo g (U ∩ B) B := fun z hz => hBd ((hκd _).symm.trans (hRd _).symm) (hm hz)
  -- glued with the identity on the other side it preserves orientation
  have hF : ContinuousOn (B.piecewise g id) U := by
    refine ContinuousOn.piecewise (fun z hz => hgs z (hBf ▸ hz.2)) ?_ continuousOn_id
    have hκc : Continuous κ := by fun_prop
    exact R.symm.continuous.comp_continuousOn (hκc.comp_continuousOn hc)
  have hFi : InjOn (B.piecewise g id) U := fun z hz w hw e => by
    by_cases hzB : z ∈ B <;> by_cases hwB : w ∈ B <;> simp only [hzB, hwB, piecewise_eq_of_mem,
      piecewise_eq_of_notMem, not_false_eq_true, id_eq] at e
    · have := R.symm.injective e
      exact hi ⟨hz, subset_closure hzB⟩ ⟨hw, subset_closure hwB⟩
        ((starRingEnd ℂ).injective (by simpa [κ] using this))
    · exact absurd (e ▸ hgB ⟨hz, hzB⟩) hwB
    · exact absurd (e ▸ hgB ⟨hw, hwB⟩) hzB
    · exact e
  have hv : circlePoint c s 0 ∈ sphere c s := (range_circlePoint c hs.le).subset (mem_range_self 0)
  obtain ⟨δ, hδ, hδU⟩ := isOpen_iff.1 hU _ (hCU hv)
  have hvB := frontier_eq_closure_inter_closure.subset (hBf.symm ▸ hv)
  obtain ⟨w, hw, hwB⟩ := mem_closure_iff.1 hvB.1 _ isOpen_ball (mem_ball_self hδ)
  have hvB' : circlePoint c s 0 ∈ closure (closure B)ᶜ := by
    have := mem_sphere.1 hv
    rw [closure_compl]
    rcases hB with rfl | rfl
    · simp [closure_ball c hs.ne', interior_closedBall c hs.ne', this]
    · simp [closure_compl, interior_closedBall c hs.ne', closure_ball c hs.ne', this]
  obtain ⟨u, hu, huB⟩ := mem_closure_iff.1 hvB' _ isOpen_ball (mem_ball_self hδ)
  have hgw : IsOrientationPreservingAt g w :=
    (LocalDegree.isOrientationPreservingAt_of_isPreconnected (by rw [Complex.finrank_real_complex])
      hU hF hFi (convex_ball _ δ).isPreconnected hδU hu hw
      ((isOrientationPreservingAt_id u).congr (by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds huB] with z hz
        exact (piecewise_eq_of_notMem _ _ _ fun h => hz (subset_closure h)).symm))).congr (by
      filter_upwards [hBo.mem_nhds hwB] with z hz
      exact piecewise_eq_of_mem _ _ _ hz)
  refine Complex.not_isOrientationPreservingAt_conj (ho w ⟨hδU hw, hwB⟩)
    (((isOrientationPreservingAt_affine (neg_ne_zero.2 one_ne_zero) (c + conj c) _).comp
      ((hR _).comp hgw)).congr (Eventually.of_forall fun z => ?_))
  simp [g, κ]
  ring

variable {R : ℝ} {a : Finset ℂ} {ρ : ℂ → ℂ}

/-- The boundary of a disc with a row of holes consists of its circles. -/
theorem IsRowDisc.mem_rim_iff (h : IsRowDisc R a) {z : ℂ} :
    z ∈ holedDisc R a ∧ z ∉ openHoledDisc R a ↔ ∃ i ∈ rims R a, ‖z - i.1‖ = i.2 := by
  rw [mem_holedDisc_iff, mem_openHoledDisc_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    by_cases hz : ‖z‖ < R
    · have : ∃ w ∈ a, ‖z - w‖ ≤ 1 / 2 := by
        by_contra hn
        exact h3 ⟨hz, fun w hw => not_le.1 fun h => hn ⟨w, hw, h⟩⟩
      obtain ⟨w, hw, hzw⟩ := this
      exact ⟨(w, 1 / 2), Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hw),
        hzw.antisymm (h2 w hw)⟩
    · exact ⟨(0, R), Finset.mem_insert_self _ _, by simpa using h1.antisymm (not_lt.1 hz)⟩
  · suffices ∀ i ∈ rims R a, ‖z - i.1‖ = i.2 → (‖z‖ ≤ R ∧ ∀ w ∈ a, 1 / 2 ≤ ‖z - w‖) ∧
        ¬ (‖z‖ < R ∧ ∀ w ∈ a, 1 / 2 < ‖z - w‖) from fun ⟨i, hi, hz⟩ => this i hi hz
    refine forall_rims.2 ⟨fun hz => ?_, fun w hw hz => ?_⟩
    · rw [sub_zero] at hz
      refine ⟨⟨hz.le, fun w hw => ?_⟩, fun h => h.1.ne hz⟩
      linarith [norm_sub_norm_le z w, (h.mem w hw).2]
    · refine ⟨⟨?_, fun u hu => ?_⟩, fun h => (h.2 w hw).ne' hz⟩
      · linarith [norm_le_norm_sub_add z w, (h.mem w hw).2]
      · by_cases e : u = w
        · rw [e, hz]
        have h1 : 1 < dist w u := h.pairwise hw hu (Ne.symm e)
        have h2 := dist_triangle_left w u z
        rw [dist_eq_norm z w, hz, dist_eq_norm z u] at h2
        dsimp only at h2
        linarith

/-- The circles have positive radii, real centres and marked lowest points. -/
theorem IsRowDisc.rim (h : IsRowDisc R a) : ∀ i ∈ rims R a, 0 < i.2 ∧ i.1.im = 0 ∧
    circlePoint i.1 i.2 0 ∈ vertices R a := by
  refine forall_rims.2 ⟨⟨by linarith [h.half_lt], rfl, ?_⟩, fun z hz => ⟨one_half_pos,
    (h.mem z hz).1, ?_⟩⟩ <;> rw [circlePoint_zero]
  · exact Or.inl (by simp)
  · exact Or.inr ⟨z, hz, by push_cast; ring⟩

/-- A homeomorphism of the disc with holes which fixes the lowest points keeps the circles. -/
theorem IsRowDisc.norm_apply_sub (h : IsRowDisc R a) (hc : ContinuousOn ρ (holedDisc R a))
    (hb : BijOn ρ (holedDisc R a) (holedDisc R a))
    (hb₀ : BijOn ρ (openHoledDisc R a) (openHoledDisc R a)) (hv : ∀ v ∈ vertices R a, ρ v = v)
    {i : ℂ × ℝ} (hi : i ∈ rims R a) {z : ℂ} (hz : ‖z - i.1‖ = i.2) : ‖ρ z - i.1‖ = i.2 := by
  obtain ⟨ε, hap, hε⟩ := (h.eventually_isApart.and self_mem_nhdsWithin).exists
  have hε' : (0 : ℝ) < ε := hε
  have hS : sphere i.1 i.2 ⊆ holedDisc R a := fun w hw =>
    (h.mem_rim_iff.2 ⟨i, hi, mem_sphere_iff_norm.1 hw⟩).1
  have hconn : IsPreconnected ((fun w => |‖ρ w - i.1‖ - i.2|) '' sphere i.1 i.2) :=
    (isPreconnected_sphere (by simp) _ _).image _
      (((hc.mono hS).sub continuousOn_const).norm.sub continuousOn_const).abs
  have hval : ∀ w ∈ sphere i.1 i.2, |‖ρ w - i.1‖ - i.2| = 0 ∨ ε ≤ |‖ρ w - i.1‖ - i.2| := by
    intro w hw
    have hw' := h.mem_rim_iff.2 ⟨i, hi, mem_sphere_iff_norm.1 hw⟩
    obtain ⟨j, hj, hjw⟩ := h.mem_rim_iff.1 ⟨hb.mapsTo hw'.1, fun ho => by
      obtain ⟨u, hu, e⟩ := hb₀.surjOn ho
      exact hw'.2 (hb.injOn (BordismPresentation.openHoledDisc_subset R a hu) hw'.1 e ▸ hu)⟩
    by_cases hij : j = i
    · exact .inl (by rw [← hij, hjw, sub_self, abs_zero])
    · exact .inr ((hap j hj i hi hij).le_abs_sub (by rwa [hjw, sub_self, abs_zero]))
  obtain ⟨hi0, -, hiv⟩ := h.rim i hi
  have hn := norm_circlePoint_sub i.1 hi0.le 0
  have h0 : (0 : ℝ) ∈ (fun w => |‖ρ w - i.1‖ - i.2|) '' sphere i.1 i.2 :=
    ⟨_, mem_sphere_iff_norm.2 hn, by simp only [hv _ hiv, hn, sub_self, abs_zero]⟩
  rcases hval z (mem_sphere_iff_norm.2 hz) with h1 | h1
  · exact sub_eq_zero.1 (abs_eq_zero.1 h1)
  · obtain ⟨w, hw, hwe⟩ := hconn.ordConnected.out h0
      (mem_image_of_mem _ (mem_sphere_iff_norm.2 hz))
      ⟨(half_pos hε').le, (half_le_self hε'.le).trans h1⟩
    have := hval w hw
    simp only at hwe
    rw [hwe] at this
    rcases this with h | h <;> linarith

/-- **The action on the circles** of a homeomorphism which preserves orientation inside. -/
theorem IsRowDisc.exists_circleLift (h : IsRowDisc R a) (hc : ContinuousOn ρ (holedDisc R a))
    (hb : BijOn ρ (holedDisc R a) (holedDisc R a))
    (hb₀ : BijOn ρ (openHoledDisc R a) (openHoledDisc R a))
    (ho : ∀ z ∈ openHoledDisc R a, IsOrientationPreservingAt ρ z)
    (hv : ∀ v ∈ vertices R a, ρ v = v) : ∀ i ∈ rims R a, ∃ G : CircleLift,
      ∀ x, ρ (circlePoint i.1 i.2 x) = circlePoint i.1 i.2 (G.toFun x) := by
  -- inside an open set around one circle the disc with holes is one side of the circle
  have key : ∀ i ∈ rims R a, ∀ B : Set ℂ, (B = ball i.1 i.2 ∨ B = (closedBall i.1 i.2)ᶜ) →
      ∀ U : Set ℂ, IsOpen U → sphere i.1 i.2 ⊆ U → U ∩ B = openHoledDisc R a →
        ∃ G : CircleLift, ∀ x, ρ (circlePoint i.1 i.2 x) = circlePoint i.1 i.2 (G.toFun x) := by
    intro i hi B hB U hU hiU hUB
    have hcl : U ∩ closure B ⊆ holedDisc R a := fun z hz => by
      by_cases hzB : z ∈ B
      · exact BordismPresentation.openHoledDisc_subset R a (hUB ▸ ⟨hz.1, hzB⟩)
      refine (h.mem_rim_iff.2 ⟨i, hi, ?_⟩).1
      have hz' := hz.2
      rcases hB with rfl | rfl
      · rw [closure_ball _ (h.rim i hi).1.ne', mem_closedBall, dist_eq_norm] at hz'
        rw [mem_ball, dist_eq_norm, not_lt] at hzB
        exact hz'.antisymm hzB
      · rw [closure_compl, interior_closedBall _ (h.rim i hi).1.ne', mem_compl_iff, mem_ball,
          dist_eq_norm, not_lt] at hz'
        rw [notMem_compl_iff, mem_closedBall, dist_eq_norm] at hzB
        exact hzB.antisymm hz'
    exact exists_circleLift_of_side (h.rim i hi).1 hB hU hiU (hc.mono hcl) (hb.injOn.mono hcl)
      (fun z hz => (hUB.superset (hb₀.mapsTo (hUB ▸ hz))).2) (fun z hz => mem_sphere_iff_norm.2
        (h.norm_apply_sub hc hb hb₀ hv hi (mem_sphere_iff_norm.1 hz))) (hv _ (h.rim i hi).2.2)
      fun z hz => ho z (hUB ▸ hz)
  have hopen : ∀ s : Finset ℂ, IsOpen (⋃ z ∈ s, closedBall z (1 / 2 : ℝ))ᶜ := fun s =>
    (s.finite_toSet.isClosed_biUnion fun z _ => isClosed_closedBall).isOpen_compl
  refine forall_rims.2 ⟨?_, fun w hw => ?_⟩
  · refine key _ (Finset.mem_insert_self _ _) _ (.inl rfl) _ (hopen a) (fun z hz hza => ?_)
      (inter_comm _ _)
    obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.1 hza
    rw [mem_sphere_zero_iff_norm] at hz
    rw [mem_closedBall, dist_eq_norm] at hzw
    linarith [norm_le_norm_sub_add z w, (h.mem w hw).2]
  · refine key _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hw)) _ (.inr rfl)
      (ball 0 R ∩ (⋃ z ∈ a.erase w, closedBall z (1 / 2 : ℝ))ᶜ) (isOpen_ball.inter (hopen _))
      (fun z hz => ⟨?_, fun hza => ?_⟩) ?_
    · rw [mem_sphere, dist_eq_norm] at hz
      rw [mem_ball_zero_iff]
      linarith [norm_le_norm_sub_add z w, (h.mem w hw).2]
    · obtain ⟨u, hu, hzu⟩ := mem_iUnion₂.1 hza
      have h1 : 1 < dist w u := h.pairwise hw (Finset.mem_of_mem_erase hu)
        (Finset.ne_of_mem_erase hu).symm
      linarith [dist_triangle_left w u z, mem_sphere.1 hz, mem_closedBall.1 hzu]
    · have e : ⋃ z ∈ a, closedBall z (1 / 2 : ℝ) =
          closedBall w (1 / 2) ∪ ⋃ z ∈ a.erase w, closedBall z (1 / 2) := by
        conv_lhs => rw [← Finset.insert_erase hw]
        exact Finset.set_biUnion_insert _ _ _
      rw [openHoledDisc, e, Set.sdiff_eq, compl_union, inter_assoc, inter_comm (closedBall _ _)ᶜ]

/-- A closed set which touches a circle only in its lowest point stays near this point when it is
turned near the circle. -/
theorem exists_forall_circlePoint_mem {c : ℂ} {r : ℝ} (hr : 0 < r) (G : CircleLift) {E O : Set ℂ}
    (hE : IsClosed E) (hEc : ∀ z ∈ E, ‖z - c‖ = r → z = circlePoint c r 0) (hO : IsOpen O)
    (hcO : circlePoint c r 0 ∈ O) :
    ∃ δ, 0 < δ ∧ ∀ s, |s - r| < δ → ∀ x, circlePoint c s x ∈ E → ∀ t ∈ Icc (0 : ℝ) 1,
      circlePoint c s (x + t * (G.toFun x - x)) ∈ O := by
  have hG := G.continuous
  have hp : Continuous fun q : ℝ × ℝ × ℝ => circlePoint c q.1 q.2.1 := by
    unfold circlePoint
    fun_prop
  have hg : Continuous fun q : ℝ × ℝ × ℝ =>
      circlePoint c q.1 (q.2.1 + q.2.2 * (G.toFun q.2.1 - q.2.1)) := by
    unfold circlePoint
    fun_prop
  have hk : ∀ s x, ∀ k : ℤ, circlePoint c s (x + k) = circlePoint c s x := fun s x k => by
    simpa using (periodic_circlePoint c s).int_mul k x
  have hI : IsCompact (Icc (0 : ℝ) 1) := isCompact_Icc
  have hQ := ((isCompact_Icc (a := r - 1) (b := r + 1)).prod (hI.prod hI)).inter_right
    ((hE.preimage hp).inter (hO.isClosed_compl.preimage hg))
  obtain ⟨δ, hδ, h⟩ := hQ.exists_forall_le' (f := fun q => |q.1 - r|) (a := 0) (by fun_prop)
      fun q hq => abs_pos.2 fun e => by
    obtain ⟨-, hqE, hq0⟩ := hq
    rw [mem_preimage, sub_eq_zero.1 e] at hqE
    obtain ⟨k, hk0⟩ := eq_add_int_of_circlePoint_eq hr.ne'
      (hEc _ hqE (norm_circlePoint_sub c hr.le _)).symm
    have h1 := G.map_add_int 0 k
    rw [G.map_zero] at h1
    rw [mem_preimage, sub_eq_zero.1 e, hk0, h1, sub_self, mul_zero, add_zero, hk] at hq0
    exact hq0 hcO
  refine ⟨min δ 1, lt_min hδ one_pos, fun s hs x hx t ht => by_contra fun hn => ?_⟩
  rw [lt_min_iff] at hs
  have hs1 := abs_lt.1 hs.2
  have e : x + t * (G.toFun x - x) =
      Int.fract x + t * (G.toFun (Int.fract x) - Int.fract x) + ⌊x⌋ := by
    have := G.map_add_int (Int.fract x) ⌊x⌋
    rw [Int.fract_add_floor] at this
    rw [this]
    linear_combination (t - 1) * Int.fract_add_floor x
  rw [e, hk] at hn
  refine (h (s, Int.fract x, t) ⟨⟨⟨by linarith, by linarith⟩, ⟨Int.fract_nonneg x,
    (Int.fract_lt_one x).le⟩, ht⟩, ?_, hn⟩).not_gt hs.1
  rwa [mem_preimage, ← hk _ _ ⌊x⌋, Int.fract_add_floor]

/-- **Correction near the circles**: the homeomorphism `τ` agrees with `ρ` on the circles.  The
points of the set `E` stay where they are, or near the lowest points of the circles. -/
theorem IsRowDisc.exists_collar (h : IsRowDisc R a) (hc : ContinuousOn ρ (holedDisc R a))
    (hb : BijOn ρ (holedDisc R a) (holedDisc R a))
    (hb₀ : BijOn ρ (openHoledDisc R a) (openHoledDisc R a))
    (ho : ∀ z ∈ openHoledDisc R a, IsOrientationPreservingAt ρ z)
    (hv : ∀ v ∈ vertices R a, ρ v = v) {E O : Set ℂ} (hE : IsClosed E)
    (hEv : E \ openHoledDisc R a ⊆ vertices R a) (hO : IsOpen O) (hvO : vertices R a ⊆ O) :
    ∃ τ : ℂ ≃ₜ ℂ, (∀ z, (τ z ∈ holedDisc R a ↔ z ∈ holedDisc R a) ∧
        (τ z ∈ openHoledDisc R a ↔ z ∈ openHoledDisc R a)) ∧
      (∀ z ∈ holedDisc R a \ openHoledDisc R a, τ z = ρ z) ∧
      ∀ z ∈ E, τ z = z ∨ z ∈ O ∧ τ z ∈ O := by
  have : Nonempty CircleLift := ⟨⟨id, continuous_id, strictMono_id, fun _ => rfl, rfl⟩⟩
  choose! G hG using h.exists_circleLift hc hb hb₀ ho hv
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i ∈ rims R a,
      ∀ s, |s - i.2| < ε → ∀ x, circlePoint i.1 s x ∈ E → ∀ t ∈ Icc (0 : ℝ) 1,
        circlePoint i.1 s (x + t * ((G i).toFun x - x)) ∈ O := by
    refine (eventually_all_finset _).2 fun i hi => ?_
    obtain ⟨hi0, him, hiv⟩ := h.rim i hi
    obtain ⟨δ', hδ', h2⟩ := exists_forall_circlePoint_mem hi0 (G i) hE (fun z hz e => by
      have hci : ∀ i ∈ rims R a, sphere i.1 i.2 ∈ circles R a :=
        forall_rims.2 ⟨mem_insert _ _, fun w hw => mem_insert_of_mem _ (mem_image_of_mem _ hw)⟩
      exact h.eq_of_mem_circle (hci i hi) (hEv ⟨hz, (h.mem_rim_iff.2 ⟨i, hi, e⟩).2⟩) hiv
        (mem_sphere_iff_norm.2 e) (mem_sphere_iff_norm.2 (norm_circlePoint_sub _ hi0.le _)))
      hO (hvO hiv)
    filter_upwards [Ioo_mem_nhdsGT hδ'] with ε hε s hs using h2 s (hs.trans hε.2)
  obtain ⟨ε, ⟨τ, h1, h2, h3⟩, h4, hε⟩ :=
    ((h.exists_bandHomeo G).and (hev.and self_mem_nhdsWithin)).exists
  have hpt : ∀ (c w : ℂ), ∃ x, circlePoint c ‖w - c‖ x = w := fun c w =>
    (range_circlePoint c (norm_nonneg _)).symm.subset (mem_sphere_iff_norm.2 rfl)
  refine ⟨τ, h1, fun z hz => ?_, fun z hz => ?_⟩
  · obtain ⟨i, hi, hzi⟩ := h.mem_rim_iff.1 hz
    obtain ⟨x, hx⟩ := hpt i.1 z
    obtain ⟨t, -, ht1, ht⟩ := h2 i hi i.2 (h.rim i hi).1.le (by simpa using hε)
    rw [← hx, hzi, ht, ht1 rfl, one_mul, add_sub_cancel, hG i hi]
  · by_cases hz' : ∀ i ∈ rims R a, ε ≤ |‖z - i.1‖ - i.2|
    · exact .inl (h3 z hz')
    push Not at hz'
    obtain ⟨i, hi, hzi⟩ := hz'
    obtain ⟨x, hx⟩ := hpt i.1 z
    obtain ⟨t, ht, -, htx⟩ := h2 i hi _ (norm_nonneg _) hzi
    have := h4 i hi _ hzi x (hx.symm ▸ hz)
    refine .inr ⟨?_, ?_⟩
    · have h0 := this 0 (left_mem_Icc.2 zero_le_one)
      rwa [zero_mul, add_zero, hx] at h0
    · have := this t ht
      rwa [← htx, hx] at this

end FurtherTheorems.MaximalMarkings
