/-
The rims of a turned pair of sheets.
-/
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.LevelDisc
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.TurnedEdge

/-!
# The rims of a turned pair

On the edge the lift of a turned pair climbs in the bands.  Where it is below zero or above the
number of copies, the first rim runs along the fibres of the bands and is connected, and no circle
of the second rim bounds a disc.

## Main results

* `FurtherTheorems.ZeroSurgery.edgeLift_mem_Ioo`
* `FurtherTheorems.ZeroSurgery.IsCountPair.exists_fibre_rim`
* `FurtherTheorems.ZeroSurgery.IsCountPair.isPreconnected_below`
* `FurtherTheorems.ZeroSurgery.IsCountPair.isPreconnected_above`
* `FurtherTheorems.ZeroSurgery.IsCountPair.exists_boundsNoDisc`
* `FurtherTheorems.ZeroSurgery.IsCountPair.two_le_or`
-/

noncomputable section
open Set Metric Filter Function Topology Real
open scoped Manifold ContDiff
open Canon Canon.Sutured Canon.Sutured.Piece

namespace FurtherTheorems.ZeroSurgery

section
variable {δ ζ η o t : ℝ} {k l : ℕ}

/-- The climb runs from zero to one. -/
private theorem bandClimb_mem (hδ : 0 < δ) (ho : o ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    bandClimb δ o t ∈ Icc (0 : ℝ) 1 := by
  rw [← bandClimb_eq_zero hδ o (min_le_right t _), ← bandClimb_eq_one hδ o (le_max_right t _)]
  exact ⟨monotone_bandClimb hδ ho (min_le_left _ _), monotone_bandClimb hδ ho (le_max_left _ _)⟩

/-- The turn on a band is at most one in absolute value. -/
theorem abs_bandTurn_le (δ t : ℝ) (ho : o ∈ Icc (0 : ℝ) 1) : |bandTurn δ o t| ≤ 1 :=
  abs_le.2 (convex_Icc (-1 : ℝ) 1 (abs_le.1 (abs_bandStep_le δ _)) (abs_le.1 (abs_bandStep_le δ _))
    (sub_nonneg.2 ho.2) ho.1 (by ring))

/-- A step is below its value at `-(δ / 32)` before that point. -/
private theorem bandStep_le (hδ : 0 < δ) (ht : t ≤ -(δ / 32)) :
    bandStep δ t ≤ -bandStep 1 (1 / 32) := by
  have := monotone_bandStep hδ ht
  rwa [bandStep_neg, bandStep_div hδ] at this

/-- The step is not negative behind zero. -/
private theorem bandStep_nonneg (hδ : 0 < δ) (ht : 0 ≤ t) : 0 ≤ bandStep δ t := by
  have := monotone_bandStep hδ (show -t ≤ t by linarith)
  rw [bandStep_neg] at this
  linarith

/-- The lift on the edge lies between `-1` and one more than the number of copies. -/
theorem edgeLift_mem_Ioo (hδ : 0 < δ) (hζ : ζ ∈ Ioo (0 : ℝ) (1 / 4))
    (hη : η ∈ Ioo 0 (ζ * bandStep 1 (1 / 32))) (k l : ℕ) (ho : o ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    edgeLift δ ζ η k l o t ∈ Ioo (-1 : ℝ) (k + l + 1) := by
  obtain ⟨h1, h2⟩ := bandClimb_mem hδ ho t
  obtain ⟨h3, h4⟩ := bandClimb_mem (show 0 < 2 * δ by linarith) ho t
  obtain ⟨h5, h6⟩ := abs_le.1 (abs_bandTurn_le δ t ho)
  have h7 := (abs_le.1 (abs_bandStep_le 1 (1 / 32))).2
  have h8 := mul_le_mul_of_nonneg_left h7 hζ.1.le
  have h9 := mul_le_mul_of_nonneg_left h5 hζ.1.le
  have h10 := mul_le_mul_of_nonneg_left h6 hζ.1.le
  have h11 := mul_le_mul_of_nonneg_left h2 (k.cast_nonneg (α := ℝ))
  have h12 := mul_le_mul_of_nonneg_left h4 (l.cast_nonneg (α := ℝ))
  have h13 := mul_nonneg (k.cast_nonneg (α := ℝ)) h1
  have h14 := mul_nonneg (l.cast_nonneg (α := ℝ)) h3
  constructor <;> rw [edgeLift] <;> linarith [hζ.2, hη.1, hη.2]

/-- Before the band the lift on the edge is below zero. -/
theorem edgeLift_le_neg (hδ : 0 < δ) (hζ : 0 ≤ ζ) (k l : ℕ) (ho : o ∈ Icc (0 : ℝ) 1)
    (ht : t ≤ -(δ / 4)) : edgeLift δ ζ η k l o t ≤ η - ζ * bandStep 1 (1 / 32) := by
  have h : bandTurn δ o t ∈ Iic (-bandStep 1 (1 / 32)) :=
    convex_Iic _ (bandStep_le hδ (by linarith)) (bandStep_le hδ (by linarith))
      (sub_nonneg.2 ho.2) ho.1 (by ring)
  have := mul_le_mul_of_nonneg_left (mem_Iic.1 h) hζ
  rw [edgeLift, bandClimb_eq_zero hδ o (by linarith),
    bandClimb_eq_zero (show 0 < 2 * δ by linarith) o (by linarith)]
  linarith

/-- Behind the band the lift on the edge is above the number of copies. -/
theorem add_le_edgeLift (hδ : 0 < δ) (hζ : 0 ≤ ζ) (k l : ℕ) (ho : o ∈ Icc (0 : ℝ) 1)
    (ht : δ / 4 ≤ t) : k + l + η ≤ edgeLift δ ζ η k l o t := by
  have h : bandTurn δ o t ∈ Ici (0 : ℝ) := convex_Ici _ (bandStep_nonneg hδ (by linarith))
    (bandStep_nonneg hδ (by linarith)) (sub_nonneg.2 ho.2) ho.1 (by ring)
  have := mul_nonneg hζ (mem_Ici.1 h)
  rw [edgeLift, bandClimb_eq_one hδ o (by linarith),
    bandClimb_eq_one (show 0 < 2 * δ by linarith) o (by linarith)]
  linarith

/-- Where the lift on the edge is below zero the first sheet does not climb yet. -/
theorem bandClimb_eq_zero_of_edgeLift_neg (hδ : 0 < δ) (hζ : ζ ∈ Icc (0 : ℝ) (1 / 2)) (hη : 0 ≤ η)
    (hl : 0 < l) (ho : o = 0 ∨ o = 1) (hv : edgeLift δ ζ η k l o t < 0) : bandClimb δ o t = 0 := by
  have hoI : o ∈ Icc (0 : ℝ) 1 := by rcases ho with rfl | rfl <;> simp
  obtain ⟨h1, -⟩ := bandClimb_mem hδ hoI t
  obtain ⟨h3, -⟩ := bandClimb_mem (show 0 < 2 * δ by linarith) hoI t
  obtain ⟨h5, -⟩ := abs_le.1 (abs_bandTurn_le δ t hoI)
  have h9 := mul_le_mul_of_nonneg_left h5 hζ.1
  have h13 := mul_nonneg (k.cast_nonneg (α := ℝ)) h1
  have h14 := mul_nonneg (l.cast_nonneg (α := ℝ)) h3
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
  rw [edgeLift] at hv
  rcases ho with rfl | rfl
  · rcases le_or_gt t (δ / 16) with ht | ht
    · simp [bandClimb, smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (show t - δ / 16 ≤ 0 by linarith) (show 0 ≤ δ / 16 by linarith))]
    · have : 0 ≤ bandTurn δ 0 t := by
        simpa [bandTurn] using bandStep_nonneg hδ (show 0 ≤ t - δ / 32 by linarith)
      have := mul_nonneg hζ.1 this
      linarith
  · rcases le_or_gt t (-(δ / 8)) with ht | ht
    · exact bandClimb_eq_zero hδ _ ht
    · have : bandClimb (2 * δ) 1 t = 1 := by
        simp only [bandClimb, sub_self, zero_mul, zero_add, one_mul]
        exact smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith)
      rw [this] at hv
      linarith [hζ.2]

/-- Where the lift on the edge is above the number of copies the first sheet has climbed. -/
theorem bandClimb_eq_one_of_lt_edgeLift (hδ : 0 < δ) (hζ : ζ ∈ Icc (0 : ℝ) (1 / 2))
    (hη : η ≤ ζ * bandStep 1 (1 / 32)) (hl : 0 < l) (ho : o = 0 ∨ o = 1)
    (hv : k + l < edgeLift δ ζ η k l o t) : bandClimb δ o t = 1 := by
  have hoI : o ∈ Icc (0 : ℝ) 1 := by rcases ho with rfl | rfl <;> simp
  obtain ⟨-, h1⟩ := bandClimb_mem hδ hoI t
  obtain ⟨-, h3⟩ := bandClimb_mem (show 0 < 2 * δ by linarith) hoI t
  obtain ⟨-, h5⟩ := abs_le.1 (abs_bandTurn_le δ t hoI)
  have h7 := (abs_le.1 (abs_bandStep_le 1 (1 / 32))).2
  have h8 := mul_le_mul_of_nonneg_left h7 hζ.1
  have h9 := mul_le_mul_of_nonneg_left h5 hζ.1
  have h13 := mul_le_mul_of_nonneg_left h1 (k.cast_nonneg (α := ℝ))
  have h14 := mul_le_mul_of_nonneg_left h3 (l.cast_nonneg (α := ℝ))
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
  rw [edgeLift] at hv
  rcases ho with rfl | rfl
  · rcases le_or_gt (δ / 8) t with ht | ht
    · exact bandClimb_eq_one hδ _ ht
    · have : bandClimb (2 * δ) 0 t = 0 := by
        simp only [bandClimb, sub_zero, zero_mul, add_zero, one_mul]
        exact smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
          (by linarith))
      rw [this] at hv
      linarith [hζ.2]
  · rcases le_or_gt (-(δ / 16)) t with ht | ht
    · simp [bandClimb, smoothTransition.one_of_one_le (show 1 ≤ (t + δ / 8) / (δ / 16) by
        rw [le_div_iff₀ (by linarith)]; linarith)]
    · have : bandTurn δ 1 t ≤ -bandStep 1 (1 / 32) := by
        simpa [bandTurn] using bandStep_le hδ (show t + δ / 32 ≤ -(δ / 32) by linarith)
      have := mul_le_mul_of_nonneg_left this hζ.1
      linarith

end

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ ψ φ' ψ' : N → ℂ} {v : N → ℝ} {V : Set N} {δ ζ η w : ℝ} {o : N → ℝ}
  {e : N × ℝ → N} {k l : ℕ}

/-- Where the lift is at most a whole number the levels are too. -/
theorem levelFun_le (hd : P.IsLiftedPair φ ψ v V) (hw : w ∈ Ioc (0 : ℝ) (1 / 4)) {x : N}
    (hx : x ∈ V) {m : ℤ} (hm : v x ≤ m) : levelFun w v φ ψ x ≤ m := by
  have := monotone_stair hw.1 hw.2 (add_le_add_right hm (Canon.turn (ψ x)))
  rw [stair_add_intCast] at this
  rw [hd.levelFun_eq hx (norm_mul_exp_turn (ψ x))]
  linarith

/-- Where the lift is at least a whole number the levels are too. -/
theorem le_levelFun (hd : P.IsLiftedPair φ ψ v V) (hw : w ∈ Ioc (0 : ℝ) (1 / 4)) {x : N}
    (hx : x ∈ V) {m : ℤ} (hm : m ≤ v x) : m ≤ levelFun w v φ ψ x := by
  have := monotone_stair hw.1 hw.2 (add_le_add_right hm (Canon.turn (ψ x)))
  rw [stair_add_intCast] at this
  rw [hd.levelFun_eq hx (norm_mul_exp_turn (ψ x))]
  linarith

/-- A point of the first rim near the sutures lies on a fibre of the band, along which the rim map
climbs. -/
theorem IsCountPair.exists_fibre_rim (h : IsCountPair P δ o e k l φ ψ)
    (hT : IsTurnedEdge P δ o k l ζ η φ ψ φ' ψ' v) {x : N} (hx : x ∈ P.rim φ')
    (hs : |P.sign x| ≤ δ) : ∃ y ∈ P.sutures, e (y, P.sign x) = x ∧ (o y = 0 ∨ o y = 1) ∧
      ∀ t ∈ Icc (-δ) δ, e (y, t) ∈ P.edge ∧ v (e (y, t)) = edgeLift δ ζ η k l (o y) t ∧
        φ' (e (y, t)) = (Circle.exp (2 * π * (k * (bandClimb δ (o y) t -
          bandClimb δ (o y) (P.sign x)))) : ℂ) := by
  have hδ := h.left.isBanded.pos
  have he := h.left.isBanded.chart
  obtain ⟨⟨y, s⟩, ⟨hy, hs'⟩, rfl⟩ := he.bijOn.surjOn ⟨hx.1, hs⟩
  rw [he.sign y hy s hs']
  have hE (t) (ht : t ∈ Icc (-δ) δ) : e (y, t) ∈ P.edge :=
    (he.bijOn.mapsTo (mk_mem_prod hy ht)).1
  refine ⟨y, hy, rfl, h.isSideChoice.eq_zero_or_one hy.1 (by rw [hy.2, abs_zero]; exact hδ.le),
    fun t ht => ⟨hE t ht, ?_, ?_⟩⟩
  · rw [hT.lift _ (hE t ht), he.sign y hy t ht,
      sideChoice_apply_band hδ.le he h.isSideChoice hy (mem_connectedComponentIn hy) ht]
  · have h1 := h.band_left y hy s hs'
    rw [← hT.left (hE s hs'), hx.2] at h1
    rw [hT.left (hE t ht), h.band_left y hy t ht,
      show 2 * π * (k * (bandClimb δ (o y) t - bandClimb δ (o y) s)) =
        2 * π * (k * (bandClimb δ (o y) t - o y)) - 2 * π * (k * (bandClimb δ (o y) s - o y)) by
        ring, Circle.exp_sub, Circle.coe_div, eq_div_iff (Circle.coe_ne_zero _),
      mul_right_comm (φ y), ← h1, one_mul]

/-- A part of the first rim cut out by a condition on the lift is connected, if the condition holds
on one side of the band and fails on the other, and passes to that side along the fibres, where the
first sheet does not climb. -/
private theorem IsCountPair.isPreconnected_part (h : IsCountPair P δ o e k l φ ψ)
    (hT : IsTurnedEdge P δ o k l ζ η φ ψ φ' ψ' v) (b : Bool) {p : ℝ → Prop}
    (hp : ∀ i ∈ Icc (0 : ℝ) 1, ∀ t, δ / 4 ≤ sideSign b * t → p (edgeLift δ ζ η k l i t))
    (hn : ∀ i ∈ Icc (0 : ℝ) 1, ∀ t, sideSign b * t ≤ -(δ / 4) → ¬ p (edgeLift δ ζ η k l i t))
    (hc : ∀ i, i = 0 ∨ i = 1 → ∀ t, p (edgeLift δ ζ η k l i t) → ∀ s,
      sideSign b * t ≤ sideSign b * s →
        p (edgeLift δ ζ η k l i s) ∧ bandClimb δ i s = bandClimb δ i t) :
    IsPreconnected {x ∈ P.rim φ' | p (v x)} := by
  have hδ := h.left.isBanded.pos
  have he := h.left.isBanded.chart
  have hσ : sideSign b * sideSign b = 1 := by cases b <;> simp [sideSign]
  set S := {x ∈ P.rim φ' | p (v x)}
  set A := {x ∈ outerPart P (δ / 4) b | φ x = 1}
  have hAS : A ⊆ S := fun x hx => ⟨⟨hx.1.1, (hT.left hx.1.1).trans hx.2⟩, by
    rw [hT.lift x hx.1.1]
    exact hp _ (h.isSideChoice.mem_Icc x) _ hx.1.2⟩
  have key (x) (hx : x ∈ S) : ∃ T ⊆ S, IsPreconnected T ∧ x ∈ T ∧ (T ∩ A).Nonempty := by
    rcases le_or_gt (δ / 4) (sideSign b * P.sign x) with hs | hs
    · exact ⟨{x}, singleton_subset_iff.2 hx, isPreconnected_singleton, rfl, x, rfl,
        ⟨hx.1.1, hs⟩, (hT.left hx.1.1).symm.trans hx.1.2⟩
    have hs' : -(δ / 4) < sideSign b * P.sign x := not_le.1 fun h' =>
      hn _ (h.isSideChoice.mem_Icc x) _ h' (hT.lift x hx.1.1 ▸ hx.2)
    have hI : P.sign x ∈ Icc (-δ) δ := by cases b <;> simp only [sideSign] at hs hs' <;>
      constructor <;> linarith
    obtain ⟨y, hy, hyx, hoy, hfib⟩ := h.exists_fibre_rim hT hx.1 (abs_le.2 hI)
    set J := {t | t ∈ Icc (-δ) δ ∧ sideSign b * P.sign x ≤ sideSign b * t}
    have hJ : IsPreconnected J := ((convex_Icc (-δ) δ).inter
      (convex_halfSpace_ge (IsLinearMap.isLinearMap_smul (sideSign b)) _)).isPreconnected
    have hpx : p (edgeLift δ ζ η k l (o y) (P.sign x)) := by
      rw [← (hfib _ hI).2.1, hyx]
      exact hx.2
    have hJS : MapsTo (fun t => e (y, t)) J S := fun t ht => by
      obtain ⟨h1, h2, h3⟩ := hfib t ht.1
      obtain ⟨h4, h5⟩ := hc _ hoy _ hpx t ht.2
      exact ⟨⟨h1, by rw [h3, h5]; simp⟩, by rwa [h2]⟩
    have hq : sideSign b * (δ / 4) ∈ J := by
      refine ⟨?_, by rw [← mul_assoc, hσ, one_mul]; exact hs.le⟩
      cases b <;> simp only [sideSign] <;> constructor <;> linarith
    refine ⟨_, image_subset_iff.2 hJS, hJ.image _ (he.continuousOn.comp (by fun_prop) fun t ht =>
      mk_mem_prod hy ht.1), ⟨P.sign x, ⟨hI, le_rfl⟩, hyx⟩, _, ⟨_, hq, rfl⟩, ⟨(hJS hq).1.1, ?_⟩,
      (hT.left (hJS hq).1.1).symm.trans (hJS hq).1.2⟩
    rw [he.sign y hy _ hq.1, ← mul_assoc, hσ, one_mul]
  refine isPreconnected_of_forall_pair fun x hx z hz => ?_
  obtain ⟨T, hTS, hTc, hxT, a, haT, haA⟩ := key x hx
  obtain ⟨T', hTS', hTc', hzT, a', haT', haA'⟩ := key z hz
  exact ⟨T ∪ A ∪ T', union_subset (union_subset hTS hAS) hTS', .inl (.inl hxT), .inr hzT,
    (hTc.union a haT haA (h.left.hasOneCurve.isPreconnected b)).union a' (.inr haA') haT' hTc'⟩

/-- The part of the first rim where the lift is clearly below zero is connected. -/
theorem IsCountPair.isPreconnected_below (h : IsCountPair P δ o e k l φ ψ)
    (hζ : ζ ∈ Ioo (0 : ℝ) (1 / 2)) (hη : η ∈ Ioo 0 (ζ * bandStep 1 (1 / 32)))
    (hT : IsTurnedEdge P δ o k l ζ η φ ψ φ' ψ' v) :
    ∃ w₀ > (0 : ℝ), ∀ w ∈ Ioo 0 w₀, IsPreconnected {x ∈ P.rim φ' | v x ≤ -w} := by
  have hδ := h.left.isBanded.pos
  refine ⟨ζ * bandStep 1 (1 / 32) - η, sub_pos.2 hη.2, fun w hw => h.isPreconnected_part hT false
    (p := fun r => r ≤ -w) (fun i hi t ht => ?_) (fun i hi t ht => ?_) fun i hi t ht s hs => ?_⟩
  · simp only [sideSign] at ht
    linarith [edgeLift_le_neg hδ hζ.1.le (η := η) k l hi (show t ≤ -(δ / 4) by linarith), hw.2]
  · simp only [sideSign] at ht
    have := add_le_edgeLift hδ hζ.1.le (η := η) k l hi (show δ / 4 ≤ t by linarith)
    have : (0 : ℝ) ≤ k + l := by positivity
    linarith [hw.1, hη.1]
  · simp only [sideSign] at hs
    have hiI : i ∈ Icc (0 : ℝ) 1 := by rcases hi with rfl | rfl <;> simp
    have hle := monotone_edgeLift hδ hζ.1.le η k l hiI (show s ≤ t by linarith)
    have hz {r : ℝ} (hr : edgeLift δ ζ η k l i r ≤ -w) : bandClimb δ i r = 0 :=
      bandClimb_eq_zero_of_edgeLift_neg hδ (Ioo_subset_Icc_self hζ) hη.1.le h.right_pos hi
        (hr.trans_lt (neg_neg_of_pos hw.1))
    exact ⟨hle.trans ht, (hz (hle.trans ht)).trans (hz ht).symm⟩

/-- The part of the first rim where the lift is clearly above the number of copies is connected. -/
theorem IsCountPair.isPreconnected_above (h : IsCountPair P δ o e k l φ ψ)
    (hζ : ζ ∈ Ioo (0 : ℝ) (1 / 2)) (hη : η ∈ Ioo 0 (ζ * bandStep 1 (1 / 32)))
    (hT : IsTurnedEdge P δ o k l ζ η φ ψ φ' ψ' v) :
    ∃ w₀ > (0 : ℝ), ∀ w ∈ Ioo 0 w₀, IsPreconnected {x ∈ P.rim φ' | k + l + w ≤ v x} := by
  have hδ := h.left.isBanded.pos
  refine ⟨η, hη.1, fun w hw => h.isPreconnected_part hT true
    (fun i hi t ht => ?_) (fun i hi t ht => ?_) fun i hi t ht s hs => ?_⟩
  · simp only [sideSign, one_mul] at ht
    linarith [add_le_edgeLift hδ hζ.1.le (η := η) k l hi ht, hw.2]
  · simp only [sideSign, one_mul] at ht
    have := edgeLift_le_neg hδ hζ.1.le (η := η) k l hi ht
    have : (0 : ℝ) ≤ k + l := by positivity
    linarith [hw.1, hη.2]
  · simp only [sideSign, one_mul] at hs
    have hiI : i ∈ Icc (0 : ℝ) 1 := by rcases hi with rfl | rfl <;> simp
    have hle := monotone_edgeLift hδ hζ.1.le η k l hiI hs
    have hz {r : ℝ} (hr : k + l + w ≤ edgeLift δ ζ η k l i r) : bandClimb δ i r = 1 :=
      bandClimb_eq_one_of_lt_edgeLift hδ (Ioo_subset_Icc_self hζ) hη.2.le h.right_pos hi
        ((lt_add_of_pos_right _ hw.1).trans_le hr)
    exact ⟨ht.trans hle, (hz (ht.trans hle)).trans (hz ht).symm⟩

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]

/-- The first rim meets the sutures at least twice, or it meets no crossing and none of its circles
bounds a disc. -/
theorem IsCountPair.two_le_or (h : IsCountPair P δ o e k l φ ψ) (hN : IsOrientableManifold 3 N)
    (hP : P.IsTaut) (hne : P.sutures.Nonempty) (hd : P.IsLiftedPair φ' ψ' v V)
    (hζ : ζ ∈ Ioo (0 : ℝ) (1 / 4)) (hη : η ∈ Ioo 0 (ζ * bandStep 1 (1 / 32)))
    (hT : IsTurnedEdge P δ o k l ζ η φ ψ φ' ψ' v) :
    2 ≤ (P.rim φ' ∩ P.sutures).ncard ∨
      ¬ (P.rim φ' ∩ P.rim ψ').Nonempty ∧ BoundsNoDisc P (P.rim φ') := by
  have hδ := h.left.isBanded.pos
  have he := h.left.isBanded.chart
  have hrim : P.rim φ' = P.rim φ := Set.ext fun x => and_congr_right fun hx => by rw [hT.left hx]
  rw [hrim, or_iff_not_imp_left]
  intro h2
  have hemp : P.rim φ ∩ P.sutures = ∅ := by
    obtain ⟨m, hm⟩ := h.even_ncard
    exact (ncard_eq_zero h.left.isSheet.finite_rim_inter_sutures).1 (by omega)
  have hdisj : Disjoint (P.rim φ) P.sutures := disjoint_iff_inter_eq_empty.2 hemp
  -- the first sheet is opposite on the sutures
  have hopp (y) (hy : y ∈ P.sutures) : φ y = -1 :=
    (h.left.isBanded.turning y hy).1 (fun z hz h1 => hdisj.le_bot ⟨⟨(connectedComponentIn_subset _ _
      hz).1, h1⟩, connectedComponentIn_subset _ _ hz⟩) y (mem_connectedComponentIn hy)
  refine ⟨?_, fun f hf hfs hfi hfr => hP.not_mapsTo_rim_sdiff_sutures hN hne
    h.left.not_hasTrivialCircle hf hfs (hfi.mono sphere_subset_closedBall)
      fun z hz => ⟨hfr hz, fun hy => hdisj.le_bot ⟨hfr hz, hy⟩⟩⟩
  rintro ⟨x, hx, hxψ⟩
  have hx' : x ∈ P.rim φ' := hrim ▸ hx
  have ho := h.isSideChoice.mem_Icc x
  obtain ⟨n, hn⟩ : ∃ n : ℤ, v x = n := by
    have := hd.eq x (hd.side_subset hx.1.ge)
    rw [hx'.2, hxψ.2, norm_one, Complex.ofReal_one, one_mul, one_mul, eq_comm, Circle.coe_eq_one,
      Circle.exp_eq_one] at this
    obtain ⟨n, hn⟩ := this
    exact ⟨n, mul_left_cancel₀ two_pi_pos.ne' (by linarith)⟩
  have hv := hT.lift x hx.1
  rw [hn] at hv
  obtain ⟨h1, h2⟩ := edgeLift_mem_Ioo hδ hζ hη k l ho (P.sign x)
  rw [← hv] at h1 h2
  have hlo : -1 < n := by exact_mod_cast h1
  have hhi : n < k + l + 1 := by exact_mod_cast h2
  have hs : |P.sign x| < δ / 4 := by
    rw [abs_lt]
    constructor <;> by_contra! hs
    · have := edgeLift_le_neg hδ hζ.1.le (η := η) k l ho hs
      have : (n : ℝ) < 0 := by linarith [hη.2]
      have : n < 0 := by exact_mod_cast this
      omega
    · have := add_le_edgeLift hδ hζ.1.le (η := η) k l ho hs
      have : (k + l : ℝ) < n := by linarith [hη.1]
      have : (k + l : ℤ) < n := by exact_mod_cast this
      omega
  obtain ⟨y, hy, hyx, hoy, -⟩ := h.exists_fibre_rim hT hx' (by linarith)
  have hI : P.sign x ∈ Icc (-δ) δ := abs_le.1 (by linarith)
  -- so the second sheet does not climb between the suture and the crossing
  have hψ : ψ x = ψ y := by
    rw [← hyx]
    refine h.straight_right hy hI (.inl (not_lt.1 fun h8 => ?_))
    have := h.straight_left hy hI (.inr h8.le)
    rw [hyx, hx.2, hopp y hy] at this
    norm_num at this
  have hψy : starRingEnd ℂ (ψ y) = -1 := by
    obtain ⟨u, -, hu, hue⟩ := h.exists_shift
    have hu0 : Circle.exp (2 * π * u y) = 1 := by
      obtain ⟨i, hi⟩ : ∃ i : ℤ, o y = i :=
        hoy.elim (fun h => ⟨0, by simp [h]⟩) fun h => ⟨1, by simp [h]⟩
      refine Circle.exp_eq_one.2 ⟨(k + l) * i, ?_⟩
      rw [hue y hy.1, hy.2, bandClimb_eq_self hδ _ (by rw [abs_zero]; linarith),
        bandClimb_eq_self (show 0 < 2 * δ by linarith) _ (by rw [abs_zero]; linarith), hi]
      push_cast
      ring
    have := hu y hy.1.ge
    rwa [hu0, Circle.coe_one, mul_one, hopp y hy, eq_comm] at this
  have hr := hT.right x hx.1
  set a := ζ * bandTurn δ (o x) (P.sign x) + η
  have ha : |a| < 1 / 2 := by
    have h3 := abs_le.1 (abs_bandTurn_le δ (P.sign x) ho)
    have h4 := mul_le_mul_of_nonneg_left (le_of_abs_le (abs_bandStep_le 1 (1 / 32))) hζ.1.le
    have h5 := mul_le_mul_of_nonneg_left h3.1 hζ.1.le
    have h6 := mul_le_mul_of_nonneg_left h3.2 hζ.1.le
    rw [abs_lt]
    constructor <;> simp only [a] <;> linarith [hζ.2, hη.1, hη.2]
  rw [hxψ.2, hψ, hψy, ← Complex.exp_pi_mul_I, ← Circle.coe_exp, ← Circle.coe_mul,
    ← Circle.exp_add, eq_comm, Circle.coe_eq_one, Circle.exp_eq_one] at hr
  obtain ⟨m, hm⟩ := hr
  have hm' : (m : ℝ) = 1 / 2 - a := mul_left_cancel₀ two_pi_pos.ne' (by linarith)
  obtain ⟨h3, h4⟩ := abs_lt.1 ha
  have h5 : (0 : ℝ) < m := by linarith
  have h6 : (m : ℝ) < 1 := by linarith
  have h5 : 0 < m := by exact_mod_cast h5
  have h6 : m < 1 := by exact_mod_cast h6
  omega

/-- Where the second rim is turned a little, no circle of it bounds a disc that keeps away from the
lifts at a point of the inner half of each band. -/
private theorem IsCountPair.exists_boundsNoDisc_of_lift (h : IsCountPair P δ o e k l φ ψ)
    (hN : IsOrientableManifold 3 N) (hP : P.IsTaut) (hne : P.sutures.Nonempty) :
    ∃ η₀ > (0 : ℝ), ∀ ζ ∈ Ioo 0 η₀, ∀ η ∈ Ioo 0 (ζ * bandStep 1 (1 / 32)), ∀ φ' ψ' v,
      IsTurnedEdge P δ o k l ζ η φ ψ φ' ψ' v → ∀ (q : ℝ → Prop) (s : ℝ), |s| ≤ δ / 8 →
        (∀ i, i = 0 ∨ i = 1 → ∀ t, |t - s| < δ / 64 → ¬ q (edgeLift δ ζ η k l i t)) →
          BoundsNoDisc P {x ∈ P.rim ψ' | q (v x)} := by
  have hδ := h.left.isBanded.pos
  have he := h.left.isBanded.chart
  have hχ : P.IsSheet (starRingEnd ℂ ∘ ψ) := h.right.isSheet.conj
  have hconj (x : N) : (starRingEnd ℂ ∘ ψ) x = 1 ↔ ψ x = 1 := by
    rw [comp_apply, map_eq_one_iff _ (RingHom.injective _)]
  have hS : ContMDiff ((𝓡 3).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ) ∞ fun q : N × ℝ × ℝ =>
      -(q.2.1 * bandTurn δ (o q.1) (P.sign q.1) + q.2.2) :=
    (((contDiff_fst.contMDiff.comp contMDiff_snd).mul (((contDiff_bandTurn δ).contMDiff.comp
      (h.isSideChoice.contMDiff.prodMk_space P.contMDiff_sign)).comp contMDiff_fst)).add
        (contDiff_snd.contMDiff.comp contMDiff_snd)).neg
  obtain ⟨r, hr, H, hHc, hH0, hH⟩ := exists_smallTurn hχ hS fun x => by simp
  have : CompactSpace (P.sheet (starRingEnd ℂ ∘ ψ)) :=
    isCompact_iff_compactSpace.1 hχ.isCompact_sheet
  -- the sheet moves only a little
  obtain ⟨r', hr', hnear⟩ : ∃ r' > (0 : ℝ), ∀ p : ball (0 : ℝ × ℝ) r, ‖(p : ℝ × ℝ)‖ < r' →
      ∀ x, |P.sign (H (x, p)) - P.sign x| < δ / 64 := by
    have hev : ∀ᶠ p in 𝓝 (⟨0, mem_ball_self hr⟩ : ball (0 : ℝ × ℝ) r),
        ∀ x ∈ univ, |P.sign (H (x, p)) - P.sign x| < δ / 64 := by
      refine isCompact_univ.eventually_forall_of_forall_eventually fun x _ => ?_
      refine Continuous.continuousAt (by
        have := P.continuous_sign
        fun_prop) |>.eventually_lt_const ?_
      simp only [hH0 x ⟨0, mem_ball_self hr⟩ rfl, sub_self, abs_zero]
      positivity
    obtain ⟨r', hr', hball⟩ := Metric.eventually_nhds_iff.1 hev
    exact ⟨r', hr', fun p hp x => hball (by
      rwa [Subtype.dist_eq, dist_zero_right]) x trivial⟩
  refine ⟨min r r', lt_min hr hr', fun ζ hζ η hη φ' ψ' v hT q s hs hq f hf hfs hfi hfr => ?_⟩
  obtain ⟨hζr, hζr'⟩ := lt_min_iff.1 hζ.2
  have hηζ : η < ζ := hη.2.trans_le (mul_le_of_le_one_right hζ.1.le
    (le_of_abs_le (abs_bandStep_le 1 (1 / 32))))
  have hpn : ‖((ζ, η) : ℝ × ℝ)‖ = ζ := by
    rw [Prod.norm_def, Real.norm_of_nonneg hζ.1.le, Real.norm_of_nonneg hη.1.le,
      max_eq_left hηζ.le]
  set p : ball (0 : ℝ × ℝ) r := ⟨(ζ, η), by rwa [mem_ball_zero_iff, hpn]⟩
  obtain ⟨-, hh, g, hg⟩ := hH p
  have hcm (w : Circle) : (w : ℂ) ∈ sphere (0 : ℂ) 1 :=
    mem_sphere_zero_iff_norm.2 (Circle.norm_coe w)
  -- the circle moved back to the rim of the second sheet
  let c : Circle → P.sheet fun x => (starRingEnd ℂ ∘ ψ) x *
      (Circle.exp (2 * π * -(ζ * bandTurn δ (o x) (P.sign x) + η)) : ℂ) := fun w =>
    ⟨f w, (hfr (hcm w)).1.1.ge, by
      rw [← (hfr (hcm w)).1.2, hT.right _ (hfr (hcm w)).1.1, ← mul_neg]
      rfl⟩
  have hc : Continuous c := (hf.comp_continuous continuous_subtype_val
    fun w => sphere_subset_closedBall (hcm w)).subtype_mk _
  set G : Circle → P.sheet (starRingEnd ℂ ∘ ψ) := fun w => g.symm (c w)
  have hG : Continuous G := g.symm.continuous.comp hc
  have hGf (w : Circle) : H (G w, p) = f w := by
    rw [← hg, g.apply_symm_apply]
  have hGi : Injective G := fun w w' hw => by
    have := congrArg (fun x => H (x, p)) hw
    simp only [hGf] at this
    exact Subtype.ext (hfi (sphere_subset_closedBall (hcm w)) (sphere_subset_closedBall (hcm w'))
      this)
  have hGe (w : Circle) : (G w : N) ∈ P.rim (starRingEnd ℂ ∘ ψ) :=
    ⟨(hh _).1 (by rw [hGf]; exact (hfr (hcm w)).1.1), (G w).2.2⟩
  -- it misses the sutures, since the rim runs along the fibres of the inner half of the band
  have hsut (w : Circle) : (G w : N) ∉ P.sutures := fun hy => by
    have hI {t : ℝ} (ht : |t| ≤ δ / 8) : t ∈ Icc (-δ) δ := abs_le.1 (by linarith)
    have hrange := hχ.range_eq_component (γ := fun w => (G w : N))
      (continuous_subtype_val.comp hG) (Subtype.val_injective.comp hGi)
      (range_subset_iff.2 hGe)
    have hmem : e (G w, s) ∈ connectedComponentIn (P.rim (starRingEnd ℂ ∘ ψ)) (G w) := by
      refine (isPreconnected_Icc.image (fun t => e (G w, t)) (he.continuousOn.comp (by fun_prop)
        fun t ht => mk_mem_prod hy (hI (abs_le.2 ht)))).subset_connectedComponentIn
          ⟨0, abs_le.1 (by rw [abs_zero]; linarith), he.zero _ hy⟩ ?_ ⟨s, abs_le.1 hs, rfl⟩
      rintro _ ⟨t, ht, rfl⟩
      refine ⟨(he.bijOn.mapsTo (mk_mem_prod hy (hI (abs_le.2 ht)))).1, ?_⟩
      rw [hconj, h.straight_right hy (hI (abs_le.2 ht)) (.inl (abs_le.2 ht)), ← hconj]
      exact (hGe w).2
    rw [← connectedComponentIn_eq (hrange ▸ mem_range_self w), ← hrange] at hmem
    obtain ⟨w', hw'⟩ := hmem
    have h1 := hnear p (by rwa [hpn]) (G w')
    rw [hGf, show (G w' : N) = _ from hw', he.sign _ hy _ (hI hs)] at h1
    have h2 := hfr (hcm w')
    refine hq _ (h.isSideChoice.eq_zero_or_one h2.1.1 ?_) _ h1 (hT.lift _ h2.1.1 ▸ h2.2)
    have := abs_sub_abs_le_abs_sub (P.sign (f w')) s
    linarith
  -- the disc with the track of the circle
  let κ : ℝ → ball (0 : ℝ × ℝ) r := fun u =>
    ⟨(projIcc (0 : ℝ) 1 zero_le_one (1 - u) : ℝ) • (ζ, η), by
      obtain ⟨h0, h1⟩ := (projIcc (0 : ℝ) 1 zero_le_one (1 - u)).2
      rw [mem_ball_zero_iff, norm_smul, hpn, Real.norm_of_nonneg h0]
      exact (mul_le_of_le_one_left hζ.1.le h1).trans_lt hζr⟩
  have hκ : Continuous κ := by fun_prop
  have hκ0 : κ 0 = p := Subtype.ext (by simp [κ, p])
  have hexp (t : ℝ) : Complex.exp (2 * π * Complex.I * t) = Circle.exp (2 * π * t) := by
    rw [Circle.coe_exp]
    push_cast
    ring_nf
  obtain ⟨D, hD, hDs, hDt⟩ := Canon.exists_disc_of_homotopy hf hfs
    (H := fun q => H (G (Circle.exp (2 * π * q.2)), κ q.1)) (by fun_prop)
    (fun u t => by rw [mul_add, mul_one, Circle.periodic_exp])
    (fun q => by
      obtain ⟨-, -, g, hg⟩ := hH (κ q.1)
      rw [← hg]
      exact (g _).2.1)
    fun t => by rw [hexp, hκ0, hGf]
  have hDG (w : Circle) : D w = G w := by
    have := hDt (Canon.turn w)
    simp only [hexp, show Circle.exp (2 * π * Canon.turn w) = w from
      Subtype.ext (exp_turn (Circle.norm_coe w))] at this
    exact this.trans (hH0 _ _ (by simp [κ]))
  refine hP.not_mapsTo_rim_sdiff_sutures hN hne h.right.not_hasTrivialCircle hD hDs
    (fun z hz z' hz' hzz => ?_) fun z hz => ?_
  · have := (hDG ⟨z, hz⟩).symm.trans (hzz.trans (hDG ⟨z', hz'⟩))
    exact congrArg Subtype.val (hGi (Subtype.ext this))
  · rw [show D z = _ from hDG ⟨z, hz⟩]
    exact ⟨⟨(hGe _).1, (hconj _).1 (hGe _).2⟩, hsut _⟩

/-- For a small turn no circle of the second rim bounds a disc where the lift is below zero or above
the number of copies. -/
theorem IsCountPair.exists_boundsNoDisc (h : IsCountPair P δ o e k l φ ψ)
    (hN : IsOrientableManifold 3 N) (hP : P.IsTaut) (hne : P.sutures.Nonempty) :
    ∃ η₀ > (0 : ℝ), ∀ ζ ∈ Ioo 0 η₀, ∀ η ∈ Ioo 0 (ζ * bandStep 1 (1 / 32)), ∀ φ' ψ' v,
      IsTurnedEdge P δ o k l ζ η φ ψ φ' ψ' v →
      BoundsNoDisc P {x ∈ P.rim ψ' | v x < 0} ∧ BoundsNoDisc P {x ∈ P.rim ψ' | k + l < v x} := by
  have hδ := h.left.isBanded.pos
  obtain ⟨η₀, hη₀, hdisc⟩ := h.exists_boundsNoDisc_of_lift hN hP hne
  have hs : |3 * δ / 32| ≤ δ / 8 := by rw [abs_of_pos (by positivity)]; linarith
  refine ⟨min η₀ (1 / 2), lt_min hη₀ one_half_pos, fun ζ hζ η hη φ' ψ' v hT => ?_⟩
  obtain ⟨hζ1, hζ2⟩ := lt_min_iff.1 hζ.2
  constructor
  · refine hdisc ζ ⟨hζ.1, hζ1⟩ η hη φ' ψ' v hT (· < 0) _ hs fun i hi t ht hlt => ?_
    have h0 := bandClimb_eq_zero_of_edgeLift_neg hδ ⟨hζ.1.le, hζ2.le⟩ hη.1.le h.right_pos hi hlt
    obtain ⟨h1, h2⟩ := abs_lt.1 ht
    have hpos {a : ℝ} (ha : 0 < a) : 0 < smoothTransition (a / (δ / 16)) :=
      smoothTransition.pos_of_pos (div_pos ha (by positivity))
    refine h0.not_gt ?_
    rcases hi with rfl | rfl
    · simpa [bandClimb] using hpos (show 0 < t - δ / 16 by linarith)
    · simpa [bandClimb] using hpos (show 0 < t + δ / 8 by linarith)
  · refine hdisc ζ ⟨hζ.1, hζ1⟩ η hη φ' ψ' v hT (k + l < ·) _ ((abs_neg _).trans_le hs)
      fun i hi t ht hlt => ?_
    have h0 := bandClimb_eq_one_of_lt_edgeLift hδ ⟨hζ.1.le, hζ2.le⟩ hη.2.le h.right_pos hi hlt
    obtain ⟨h1, h2⟩ := abs_lt.1 ht
    have hone {a : ℝ} (ha : a < δ / 16) : smoothTransition (a / (δ / 16)) < 1 :=
      smoothTransition.lt_one_of_lt_one ((div_lt_one (by positivity)).2 ha)
    refine h0.not_lt ?_
    rcases hi with rfl | rfl
    · simpa [bandClimb] using hone (show t - δ / 16 < δ / 16 by linarith)
    · simpa [bandClimb] using hone (show t + δ / 8 < δ / 16 by linarith)

end FurtherTheorems.ZeroSurgery
end
