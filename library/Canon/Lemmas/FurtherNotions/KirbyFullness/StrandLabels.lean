/-
Labels on the components of the framed link of a relative 2-handlebody in standard form.
-/
import Canon.Lemmas.FurtherNotions.KirbyFullness.Admissible
import Canon.Lemmas.FurtherNotions.KirbySteps.ThinImage
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.StandardStrands
import Canon.Lemmas.Tangle.Coloured.Product

/-!
# Labels on the ends of the tangle of a standard form

A relative 2-handlebody in standard form is built from a framed tangle.  A locally constant function
on its framed link gives labels to the components of the tangle.  On the legs of a 1-handle they are
mirrored, since the two legs of a strand through the handle have one label.

## Main definitions

* `FurtherNotions.RelativeHandlebody.legLabels`: the labels on the legs of a 1-handle.

## Main results

* `FurtherNotions.RelativeHandlebody.admits_of_continuousOn`: the labels on the ends of the tangle.
* `FurtherNotions.RelativeHandlebody.exists_faceStand_eq`: the points of the framed link on a foot of a
  handle of `M_{s,t}` lie on its leg.
-/

open Set Function Metric TangleB Skein
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

variable {s t m a c : ℕ} {k : ℕ → ℕ} {h ε : ℝ}

/-- The colours of the ends on a face are those of its points, from left to right. -/
theorem map_fst_ptWord_eq {α : Type*} (T : TangleB a c) (κ : ℝ × ℝ × ℝ → α) (top : Bool)
    {P : List ℝ} (hP : P.Pairwise (· < ·))
    (hmem : ∀ x, x ∈ P ↔ (x, 0, if top = true then T.height else 0) ∈ T.carrier) :
    (T.ptWord κ top).map Prod.fst =
      P.map fun x => κ (x, 0, if top = true then T.height else 0) := by
  have hz (x : ℝ) : ((x, 0, if top = true then T.height else 0) : ℝ × ℝ × ℝ).2.2 = 0 ∨
      ((x, 0, if top = true then T.height else 0) : ℝ × ℝ × ℝ).2.2 = T.height := by
    cases top
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hL : (T.faceEnds top).map (fun e => (T.endPoint e).1) = P := by
    refine List.Subset.antisymm_of_pairwise ?_ hP ?_ ?_
    · rw [List.pairwise_map]
      exact T.pairwise_faceEnds top
    · intro x hx
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
      rw [hmem, ← T.endPoint_eq_of_face ((T.mem_faceEnds top e).1 he)]
      exact T.endPoint_mem_carrier' e
    · intro x hx
      obtain ⟨i, hi⟩ := (mem_carrier_iff_of_face T (hz x)).1 ((hmem x).1 hx)
      obtain ⟨b, hb⟩ : ∃ b, T.endPoint (i, b) = (x, 0, if top = true then T.height else 0) := by
        rcases hi with hi | hi
        · exact ⟨false, hi⟩
        · exact ⟨true, hi⟩
      refine List.mem_map.2 ⟨(i, b), (T.mem_faceEnds top _).2 ?_, congrArg Prod.fst hb⟩
      rw [IsTopEnd, hb]
      cases top
      · simp [T.height_pos.ne]
      · simp
  rw [ptWord, List.map_map, ← hL, List.map_map]
  refine List.map_congr_left fun e he => ?_
  show κ (T.endPoint e) = _
  rw [T.endPoint_eq_of_face ((T.mem_faceEnds top e).1 he)]
  rfl

/-! ### The legs of a strand -/

/-- The part of a cable within `ε` of a strand through a 1-handle lies in the legs of half width
`ε`. -/
theorem standCable_mem_legs (e : Stand s m t) (j : Fin (e.count k)) (b : Bool) {y u : ℝ}
    (hy : |y| ≤ ε) (hu : -1 < u) (hu' : u ≤ e.depth) :
    standCable h e b ((offset (e.count k) j, y), u) ∈ lowerLegs s m k ε ∪ upperLegs t h ε := by
  set q : (ℝ × ℝ) × ℝ := ((offset (e.count k) j, y), u) with hq
  have hH : 0 < cableHeight q := cableHeight_pos hu
  have hH' : cableHeight q ≤ e.reach := by
    refine ((strictMono_cableHeight q.1).monotone hu').trans_eq ?_
    have := e.reach_mem.1
    rw [cableHeight_of_ge (by simp only [Stand.depth]; linarith), Stand.depth]
    ring
  have h0 : ∃ j < e.count k,
      standCable h e b q 0 = 2 * e.number + 1 / 2 + offset (e.count k) j * spread (cableHeight q) ∨
      standCable h e b q 0 = 2 * e.number + 3 / 2 +
        offset (e.count k) j * spread (cableHeight q) := by
    cases b
    · refine ⟨j, j.2, Or.inl ?_⟩
      simp only [standCable, standardFoot, cableRay, Matrix.cons_val_zero, hq]
      ring
    · refine ⟨e.count k - 1 - j, by have := j.2; omega, Or.inr ?_⟩
      rw [offset_rev j.2]
      simp only [standCable, standardFoot, cableRay, Matrix.cons_val_zero, hq]
      ring
  have h1 : |standCable h e b q 1| ≤ ε * spread (cableHeight q) := by
    have h3 : standCable h e b q 1 = y * spread (cableHeight q) := by
      cases b <;> simp [standCable, standardFoot, cableRay, hq]
    rw [h3, abs_mul, abs_of_pos (spread_pos hH)]
    exact mul_le_mul_of_nonneg_right hy (spread_pos hH).le
  have h2 : standCable h e b q 2 = e.level h + e.side * cableHeight q := by
    rw [standCable, standardFoot_apply_two]
    simp only [cableRay, Matrix.cons_val]
    ring
  clear_value q
  obtain i | i | i := e
  · simp only [Stand.level, Stand.side, one_mul, zero_add, Stand.reach] at h2 hH'
    exact Or.inl ⟨by rwa [h2], Or.inl ⟨i, i.2, by rwa [h2], by rwa [h2], by rwa [h2]⟩⟩
  · simp only [Stand.level, Stand.side, one_mul, Stand.reach] at h2 hH'
    have e : ∀ p : Space, raise (-1 / 2) p = !₂[p 0, p 1, p 2 - 1 / 2] := fun p => by
      ext j
      fin_cases j <;> simp [raise]
      ring
    refine Or.inl ⟨by linarith, Or.inr ⟨i, i.2, ?_⟩⟩
    rw [e, h2]
    refine ⟨?_, ?_, ?_⟩ <;> simp only [Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one,
      add_sub_cancel_left]
    · exact hH
    · exact h1
    · simpa [Stand.number, Stand.count] using h0
  · simp only [Stand.level, Stand.side, neg_one_mul, Stand.reach] at h2 hH'
    refine Or.inr ⟨by linarith, i, i.2, ?_⟩
    rw [h2]
    refine ⟨?_, ?_, ?_⟩ <;> simp only [Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one,
      sub_add_cancel_left, neg_neg]
    · exact hH
    · exact h1
    · simpa [Stand.number, Stand.count] using h0

/-- The strands on a foot are less than `1 / 4` away from its middle. -/
theorem abs_offset_mem {n : ℕ} (j : Fin n) : |offset n j| < 1 / 4 :=
  (abs_offset_lt j.2).trans (by norm_num)

/-- Half a strand is shorter than `2` in the coordinate of the cable. -/
theorem Stand.depth_lt (e : Stand s m t) : e.depth < 2 := by
  have := e.reach_mem.2
  rw [Stand.depth]
  linarith

/-- Half a strand has positive length in the coordinate of the cable. -/
theorem Stand.depth_pos (e : Stand s m t) : 0 < e.depth := by
  have := e.reach_mem.1
  rw [Stand.depth]
  linarith

/-- A locally constant function on the framed link has the same value at both ends of a strand. -/
theorem eq_of_continuousOn_strand {α : Type*} [TopologicalSpace α] [DiscreteTopology α] (hh : 2 < h)
    (x₀ : (standingBase s m t hh).region.Front) {A : Set (standingBase s m t hh).region.Front}
    (hε : 0 ≤ ε) (hA : ((standingBase s m t hh).region.outside : Set Space) ∩
      (lowerLegs s m k ε ∪ upperLegs t h ε) ⊆ (standingBase s m t hh).region.trace A)
    {κ : (standingBase s m t hh).region.Front → α} (hκ : ContinuousOn κ A) (e : Stand s m t)
    (j : Fin (e.count k)) :
    κ ((standingBase s m t hh).region.point x₀
        (standCable h e false ((offset (e.count k) j, 0), e.depth))) =
      κ ((standingBase s m t hh).region.point x₀
        (standCable h e true ((offset (e.count k) j, 0), e.depth))) := by
  have hc := isCable_stand hh e
  let γ : ℝ → (standingBase s m t hh).region.Front := fun u =>
    (standingBase s m t hh).region.cableChart x₀ (standCable h e) ((offset (e.count k) j, 0), u)
  have hd := e.depth_pos
  have hd' := e.depth_lt
  have hγ : ContinuousOn γ (Icc (-e.depth) e.depth) := fun u hu =>
    ((hc.isLocalDiffeomorphAt_cableChart x₀ (q := ((offset (e.count k) j, 0), u))
      ⟨abs_offset_mem j, by linarith [hu.1], by linarith [hu.2]⟩).contMDiffAt.continuousAt.comp
        (Continuous.prodMk_right (offset (e.count k) j, 0)).continuousAt).continuousWithinAt
  have hmem (b : Bool) (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ e.depth) :
      (standingBase s m t hh).region.point x₀
        (standCable h e b ((offset (e.count k) j, 0), u)) ∈ A := by
    have ho := hc.mem_outside b ((offset (e.count k) j, 0), u)
      ⟨abs_offset_mem j, by linarith, by linarith⟩
    exact (Region.mem_trace_iff_point ho).1
      (hA ⟨ho, standCable_mem_legs e j b (by rwa [abs_zero]) (by linarith) hu'⟩)
  have hsub : MapsTo γ (Icc (-e.depth) e.depth) A := fun u hu => by
    rcases le_or_gt 0 u with h0 | h0
    · rw [show γ u = _ from if_pos h0]
      exact hmem false u h0 hu.2
    · rw [show γ u = _ from if_neg (not_le.2 h0)]
      exact hmem true (-u) (by linarith) (by linarith [hu.1])
  have key := isPreconnected_Icc.constant (hκ.comp hγ hsub) (x := e.depth) (y := -e.depth)
    ⟨by linarith, le_rfl⟩ ⟨le_rfl, by linarith⟩
  have h1 : γ e.depth = _ := if_pos hd.le
  have h2 : γ (-e.depth) = _ := if_neg (by simpa using hd)
  simp only [comp_apply, h1, h2, neg_neg] at key
  exact key

/-- A locally constant function on the framed link has one value on each leg. -/
theorem eq_of_continuousOn_leg {α : Type*} [TopologicalSpace α] [DiscreteTopology α] (hh : 2 < h)
    (x₀ : (standingBase s m t hh).region.Front) {A : Set (standingBase s m t hh).region.Front}
    (hA : ((standingBase s m t hh).region.outside : Set Space) ∩
      (lowerLegs s m k ε ∪ upperLegs t h ε) ⊆ (standingBase s m t hh).region.trace A)
    {κ : (standingBase s m t hh).region.Front → α} (hκ : ContinuousOn κ A) (e : Stand s m t)
    (j : Fin (e.count k)) (b : Bool) {y u : ℝ} (hy : |y| ≤ ε) (hu : -1 < u) (hu' : u ≤ e.depth) :
    κ ((standingBase s m t hh).region.point x₀
        (standCable h e b ((offset (e.count k) j, y), u))) =
      κ ((standingBase s m t hh).region.point x₀
        (standCable h e b ((offset (e.count k) j, 0), e.depth))) := by
  have hc := isCable_stand hh e
  have hd := e.depth_pos
  have hd' := e.depth_lt
  let K : Set ((ℝ × ℝ) × ℝ) := ({offset (e.count k) j} ×ˢ Icc (-ε) ε) ×ˢ Ioc (-1) e.depth
  have hK : IsPreconnected K :=
    (isPreconnected_singleton.prod isPreconnected_Icc).prod isPreconnected_Ioc
  have ho : ∀ q ∈ K, standCable h e b q ∈ (standingBase s m t hh).region.outside := by
    rintro ⟨⟨x, y⟩, u⟩ ⟨⟨rfl, hy⟩, hu⟩
    exact hc.mem_outside b _ ⟨abs_offset_mem j, hu.1, hu.2.trans_lt hd'⟩
  have hcont : ContinuousOn
      (fun q => (standingBase s m t hh).region.point x₀ (standCable h e b q)) K := fun q hq =>
    ((Region.contMDiffAt_point (ho q hq)).continuousAt.comp
      ((contDiff_standardFoot _ _ b).continuous.comp
        (contDiff_cableRay e.side).continuous).continuousAt).continuousWithinAt
  have hmaps : MapsTo
      (fun q => (standingBase s m t hh).region.point x₀ (standCable h e b q)) K A := by
    rintro ⟨⟨x, y⟩, u⟩ hq
    refine (Region.mem_trace_iff_point (ho _ hq)).1 (hA ⟨ho _ hq, ?_⟩)
    obtain ⟨⟨rfl, hy⟩, hu⟩ := hq
    exact standCable_mem_legs e j b (abs_le.2 hy) hu.1 hu.2
  exact hK.constant (hκ.comp hcont hmaps) ⟨⟨rfl, abs_le.1 hy⟩, hu, hu'⟩
    ⟨⟨rfl, by linarith [abs_nonneg y], by linarith [abs_nonneg y]⟩, by linarith, le_rfl⟩

/-- The points of a cable on the middle plane of a foot. -/
theorem exists_cableRay_eq {σ : ℝ} (hσ : σ ^ 2 = 1) {v : Space} (hv : 1 / 2 < ‖v‖) (h0 : v 0 = 0)
    (h2 : 0 < σ * v 2) (h2' : σ * v 2 ≤ 8) (h1 : |v 1| ≤ 8 * (ε * spread (σ * v 2 / 8))) :
    ∃ y u, |y| ≤ ε ∧ -1 < u ∧ u ≤ 7 / 4 ∧ cableRay σ ((0, y), u) = v := by
  set H := σ * v 2 / 8 with hH
  have hH0 : 0 < H := by positivity
  have hs := spread_pos hH0
  set y := v 1 / 8 / spread H with hy
  have hc := one_le_coneLength (0, y)
  have hv1 : v 1 = 8 * (y * spread H) := by
    rw [hy]
    field_simp
  have hf : ContinuousOn (fun u : ℝ => cableHeight ((0, y), u)) (Icc (-1) (7 / 4)) :=
    (contDiff_cableHeight.continuous.comp (by fun_prop)).continuousOn
  have hlow : cableHeight ((0, y), -1) < H := by
    by_contra hcon
    rw [cableHeight_of_le (by norm_num), Real.rpow_neg_one, not_lt,
      le_div_iff₀ (by positivity)] at hcon
    have h3 : spread H = 8 * H / 3 := spread_of_le (by nlinarith)
    have h4 : ‖v‖ ^ 2 = 64 * (H * coneLength (0, y)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
      rw [mul_pow, sq_coneLength, h0, hv1, h3]
      have h5 : v 2 ^ 2 = 64 * H ^ 2 := by
        rw [hH]
        linear_combination (-(v 2) ^ 2) * hσ
      rw [h5]
      ring
    have h5 : ‖v‖ ^ 2 ≤ (1 / 2) ^ 2 := by
      rw [h4]
      have h6 : H * coneLength (0, y) ≤ 1 / 16 := by linarith
      have h7 : 0 ≤ H * coneLength (0, y) := by positivity
      nlinarith
    exact absurd (pow_le_pow_iff_left₀ (norm_nonneg v) (by norm_num) two_ne_zero |>.1 h5)
      (not_le.2 hv)
  have hhigh : cableHeight ((0, y), 7 / 4) = 1 := by
    rw [cableHeight_of_ge (by norm_num)]
    norm_num
  obtain ⟨u, hu, e⟩ := intermediate_value_Icc (by norm_num) hf ⟨hlow.le, by
    show H ≤ cableHeight ((0, y), 7 / 4)
    rw [hhigh, hH]
    linarith⟩
  change cableHeight ((0, y), u) = H at e
  refine ⟨y, u, ?_, lt_of_le_of_ne hu.1 ?_, hu.2, ?_⟩
  · rw [hv1, abs_mul, abs_mul, abs_of_pos hs] at h1
    have h3 : |y| * spread H ≤ ε * spread H := by
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 8)] at h1
      linarith
    exact le_of_mul_le_mul_right h3 hs
  · rintro rfl
    exact hlow.ne e
  · ext i
    fin_cases i
    · simp [cableRay, h0]
    · simp [cableRay, e, hv1]
    · simp only [cableRay, e, hH]
      simp
      linear_combination v 2 * hσ

/-- A leg on a foot of a handle of `M_{s,t}` stands in the middle of the foot. -/
theorem apply_zero_of_mem_leg {i i' : ℕ} {z r : ℝ} {b : Bool} {v : Space}
    (hv : v ∈ closedBall (0 : Space) 2) (h : ∃ j < 1,
      standardFoot i z b v 0 = 2 * i' + 1 / 2 + offset 1 j * r ∨
        standardFoot i z b v 0 = 2 * i' + 3 / 2 + offset 1 j * r) : v 0 = 0 := by
  obtain ⟨j, hj, h⟩ := h
  obtain rfl : j = 0 := by omega
  have h0 : offset 1 0 = 0 := by norm_num [offset]
  rw [h0, zero_mul, add_zero, add_zero, standardFoot_apply_zero] at h
  obtain ⟨b', h⟩ : ∃ b' : Bool, ((2 * i + b.toNat : ℕ) : ℝ) + 1 / 2 +
      (if b then -1 else 1) * v 0 / 8 = ((2 * i' + b'.toNat : ℕ) : ℝ) + 1 / 2 := by
    rcases h with h | h
    · exact ⟨false, by rw [h]; simp⟩
    · refine ⟨true, ?_⟩
      rw [h]
      push_cast [Bool.toNat_true]
      ring
  have h1 := abs_le.1 (abs_apply_le hv 0)
  obtain ⟨rfl, rfl⟩ := eq_of_abs_sub_lt (n := i) (n' := i') (b := b) (b' := b') <| by
    rw [abs_lt]
    cases b <;> simp only [Bool.false_eq_true, if_false, if_true] at h <;> constructor <;> linarith
  cases b <;> simp only [Bool.false_eq_true, if_false, if_true] at h <;> linarith

variable (m) in
/-- The handles of `M_{s,t}`. -/
def faceStand : Fin s ⊕ Fin t → Stand s m t :=
  Sum.elim .inl fun i => .inr (.inr i)

/-- Points of the framed link on a foot of a handle of `M_{s,t}` lie on its leg. -/
theorem exists_faceStand_eq {S : FramedTangleB a c} (hS : IsThin ε S) (hh : 2 < S.height + 2)
    (e : Fin s ⊕ Fin t) (b : Bool) {v : Space} (hv : v ∈ closedBall (0 : Space) 2)
    (hp : standardFoot (faceStand m e).number ((faceStand m e).level (S.height + 2)) b v ∈
      ((standingBase s m t hh).region.outside : Set Space) ∩
        (lowerLegs s m k ε ∪ raise 1 '' ribbon ε S ∪ upperLegs t (S.height + 2) ε)) :
    ∃ y u, |y| ≤ ε ∧ -1 < u ∧ u ≤ (faceStand m e).depth ∧
      standCable (S.height + 2) (faceStand m e) b ((0, y), u) =
        standardFoot (faceStand m e).number
          ((faceStand m e).level (S.height + 2)) b v := by
  obtain ⟨ho, hp⟩ := hp
  have hn : 1 / 2 < ‖v‖ := by
    by_contra hcon
    refine ho.2 ?_
    simp only [mem_iUnion]
    exact ⟨_, mem_feet_iff.2 ⟨faceStand m e, rfl⟩, b, v,
      mem_closedBall_zero_iff.2 (not_lt.1 hcon), rfl⟩
  have h2 := abs_le.1 (abs_apply_le hv 2)
  have hrib : ∀ p ∈ raise 1 '' ribbon ε S, 1 ≤ p 2 ∧ p 2 ≤ S.height + 1 := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨-, -, -, h3, h4⟩ := hS.mem_box p hp
    have h5 : raise 1 p 2 = p 2 + 1 := by simp [raise]
    constructor <;> linarith
  have key : ∃ y u, |y| ≤ ε ∧ -1 < u ∧ u ≤ 7 / 4 ∧
      cableRay (faceStand m e).side ((0, y), u) = v := by
    have hone (i : ℕ) (z : ℝ) : standardFoot i z b v 1 = v 1 / 8 := by cases b <;> rfl
    obtain i | i := e
    · change standardFoot i 0 b v ∈ _ at hp
      have h3 := standardFoot_apply_two i 0 b v
      rcases hp with (⟨-, ⟨i', -, h4, h5, h6⟩ | ⟨i', -, h4, -⟩⟩ | hr) | ⟨hu, -⟩
      · rw [h3, zero_add] at h4 h5
        rw [hone, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)] at h5
        refine exists_cableRay_eq (by norm_num [faceStand, Stand.side]) hn
          (apply_zero_of_mem_leg hv h6) ?_ ?_ ?_ <;>
          simp only [faceStand, Sum.elim_inl, Stand.side, one_mul] <;> linarith
      · simp [raise] at h4
        linarith
      · linarith [(hrib _ hr).1]
      · linarith
    · change standardFoot i (S.height + 2) b v ∈ _ at hp
      have h3 := standardFoot_apply_two i (S.height + 2) b v
      rcases hp with (⟨hz, -⟩ | hr) | ⟨-, i', -, h4, h5, h6⟩
      · linarith
      · linarith [(hrib _ hr).2]
      · simp only [Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, h3, hone,
          sub_add_cancel_left] at h4 h5 h6
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)] at h5
        refine exists_cableRay_eq (by norm_num [faceStand, Stand.side]) hn
          (apply_zero_of_mem_leg hv h6) ?_ ?_ ?_ <;>
          simp only [faceStand, Sum.elim_inr, Stand.side, neg_one_mul]
        · linarith
        · linarith
        · rw [neg_div]
          linarith
  obtain ⟨y, u, hy, hu, hu', e'⟩ := key
  refine ⟨y, u, hy, hu, hu'.trans_eq ?_, congrArg _ e'⟩
  obtain i | i := e <;> norm_num [faceStand, Stand.depth, Stand.reach]

/-! ### The places of the legs -/

/-- The places of the legs of a 1-handle, from left to right. -/
def Stand.places (k : ℕ → ℕ) (e : Stand s m t) : List ℝ :=
  (List.finRange (e.count k)).map
      (fun j : Fin (e.count k) => 2 * e.number + 1 / 2 + offset (e.count k) j) ++
    (List.finRange (e.count k)).map
      fun j : Fin (e.count k) => 2 * e.number + 3 / 2 + offset (e.count k) j

/-- The places of the legs of a 1-handle are those of its strands on the first foot and on the
second foot. -/
theorem Stand.mem_places {e : Stand s m t} {x : ℝ} : x ∈ e.places k ↔ ∃ j < e.count k,
    x = 2 * e.number + 1 / 2 + offset (e.count k) j ∨
      x = 2 * e.number + 3 / 2 + offset (e.count k) j := by
  simp only [places, List.mem_append, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨j, j.2, Or.inl rfl⟩
    · exact ⟨j, j.2, Or.inr rfl⟩
  · rintro ⟨j, hj, rfl | rfl⟩
    · exact Or.inl ⟨⟨j, hj⟩, rfl⟩
    · exact Or.inr ⟨⟨j, hj⟩, rfl⟩

/-- If the 1-handles of a list are in increasing order, then so are the places of all their legs. -/
theorem Stand.pairwise_places {l : List (Stand s m t)}
    (hl : l.Pairwise fun e e' => e.number < e'.number) :
    (l.flatMap (Stand.places k)).Pairwise (· < ·) := by
  refine List.pairwise_flatMap.2 ⟨fun e _ => ?_, hl.imp fun {e e'} h x hx y hy => ?_⟩
  · rw [places, List.pairwise_append, List.pairwise_map, List.pairwise_map]
    refine ⟨(List.pairwise_lt_finRange _).imp fun h => ?_,
      (List.pairwise_lt_finRange _).imp fun h => ?_, fun x hx y hy => ?_⟩
    · have := strictMono_offset (e.count k) h
      linarith
    · have := strictMono_offset (e.count k) h
      linarith
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy
      have h1 := abs_lt.1 (abs_offset_mem i)
      have h2 := abs_lt.1 (abs_offset_mem j)
      linarith
  · have h' : (e.number : ℝ) + 1 ≤ e'.number := by exact_mod_cast h
    obtain ⟨i, hi, hx⟩ := Stand.mem_places.1 hx
    obtain ⟨j, hj, hy⟩ := Stand.mem_places.1 hy
    have h1 := abs_lt.1 (abs_offset_lt hi)
    have h2 := abs_lt.1 (abs_offset_lt hj)
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> linarith

/-- The 1-handles with legs on the lower face of the box of the tangle, from left to right. -/
def lowerStands (s m t : ℕ) : List (Stand s m t) :=
  (List.finRange s).map .inl ++ (List.finRange m).map fun i => .inr (.inl i)

/-- The 1-handles with legs on the upper face of the box of the tangle, from left to right. -/
def upperStands (s m t : ℕ) : List (Stand s m t) :=
  (List.finRange t).map fun i => .inr (.inr i)

/-- The 1-handles with legs on the lower face are listed in increasing order. -/
theorem pairwise_lowerStands :
    (lowerStands s m t).Pairwise fun e e' => e.number < e'.number := by
  rw [lowerStands, List.pairwise_append, List.pairwise_map, List.pairwise_map]
  refine ⟨(List.pairwise_lt_finRange _).imp fun h => h,
    (List.pairwise_lt_finRange _).imp fun h => Nat.add_lt_add_left h _, fun e he e' he' => ?_⟩
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 he
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 he'
  exact i.2.trans_le (Nat.le_add_right _ _)

/-- The 1-handles with legs on the upper face are listed in increasing order. -/
theorem pairwise_upperStands :
    (upperStands s m t).Pairwise fun e e' => e.number < e'.number :=
  List.pairwise_map.2 ((List.pairwise_lt_finRange _).imp fun h => h)

/-- From the height `3 / 8` on, the legs meet the plane of the feet exactly over the places of the
strands. -/
theorem mem_legs_iff_of_le {i n : ℕ} {x z : ℝ} (hz : 3 / 8 ≤ z) : !₂[x, 0, z] ∈ legs i n 1 ↔
    ∃ j < n, x = 2 * i + 1 / 2 + offset n j ∨ x = 2 * i + 3 / 2 + offset n j := by
  have h1 := spread_of_ge hz
  constructor
  · rintro ⟨-, -, j, hj, h⟩
    simp only [Matrix.cons_val, Matrix.cons_val_zero, h1, mul_one] at h
    exact ⟨j, hj, h⟩
  · rintro ⟨j, hj, h⟩
    refine ⟨?_, ?_, j, hj, ?_⟩
    · simp only [Matrix.cons_val]
      linarith
    · simp [h1]
    · simpa only [Matrix.cons_val, Matrix.cons_val_zero, h1, mul_one] using h

/-- The places of the legs on the lower face are those of the points at which the lower legs meet
the plane of the feet at the height `1`. -/
theorem mem_places_lowerStands {x : ℝ} : x ∈ (lowerStands s m t).flatMap (Stand.places k) ↔
    !₂[x, 0, 1] ∈ lowerLegs s m k 1 := by
  have h1 : raise (-1 / 2) !₂[x, 0, 1] = !₂[x, 0, 1 / 2] := by
    ext j
    fin_cases j <;> simp [raise]
    norm_num
  have h2 : (!₂[x, 0, 1] : Space) 2 ≤ 1 := by simp
  rw [lowerLegs, mem_ofPred_eq, h1, and_iff_right h2]
  simp only [mem_legs_iff_of_le (show (3 / 8 : ℝ) ≤ 1 by norm_num),
    mem_legs_iff_of_le (show (3 / 8 : ℝ) ≤ 1 / 2 by norm_num), lowerStands, List.flatMap_append,
    List.mem_append, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and,
    exists_exists_eq_and, Stand.mem_places, Stand.number, Stand.count]
  exact or_congr ⟨fun ⟨i, h⟩ => ⟨i, i.2, h⟩, fun ⟨i, hi, h⟩ => ⟨⟨i, hi⟩, h⟩⟩
    ⟨fun ⟨i, h⟩ => ⟨i, i.2, h⟩, fun ⟨i, hi, h⟩ => ⟨⟨i, hi⟩, h⟩⟩

/-- The places of the legs on the upper face are those of the points at which the upper legs meet
the plane of the feet at the height `h - 1`. -/
theorem mem_places_upperStands {x : ℝ} : x ∈ (upperStands s m t).flatMap (Stand.places k) ↔
    !₂[x, 0, h - 1] ∈ upperLegs t h 1 := by
  have h1 : !₂[(!₂[x, 0, h - 1] : Space) 0, (!₂[x, 0, h - 1] : Space) 1,
      h - (!₂[x, 0, h - 1] : Space) 2] = (!₂[x, 0, 1] : Space) := by
    ext j
    fin_cases j <;> simp
  have h2 : h - 1 ≤ (!₂[x, 0, h - 1] : Space) 2 := by simp
  rw [upperLegs, mem_ofPred_eq, h1, and_iff_right h2]
  simp only [mem_legs_iff_of_le (show (3 / 8 : ℝ) ≤ 1 by norm_num), upperStands, List.mem_flatMap,
    List.mem_map, List.mem_finRange, true_and, exists_exists_eq_and, Stand.mem_places, Stand.number,
    Stand.count]
  exact ⟨fun ⟨i, h⟩ => ⟨i, i.2, h⟩, fun ⟨i, hi, h⟩ => ⟨⟨i, hi⟩, h⟩⟩

/-! ### Labels -/

variable {α : Type*} (hh : 2 < h) (x₀ : (standingBase s m t hh).region.Front)
  (κ : (standingBase s m t hh).region.Front → α)

/-- The value of a function on the front boundary on the strand `j` through a 1-handle. -/
def strandLabel (e : Stand s m t) (j : ℕ) : α :=
  κ ((standingBase s m t hh).region.point x₀
    (standCable h e false ((offset (e.count k) j, 0), e.depth)))

variable (k) in
/-- The values of a function on the legs of a 1-handle, from left to right. -/
def legLabels (e : Stand s m t) : List α :=
  let u := (List.range (e.count k)).map (strandLabel (k := k) hh x₀ κ e)
  u ++ u.reverse

variable {hh x₀ κ}

/-- A locally constant function on the framed link takes the labels of a 1-handle at the ends of its
legs on the box of the tangle. -/
theorem map_places_eq [TopologicalSpace α] [DiscreteTopology α]
    {A : Set (standingBase s m t hh).region.Front}
    (hε : 0 ≤ ε) (hA : ((standingBase s m t hh).region.outside : Set Space) ∩
      (lowerLegs s m k ε ∪ upperLegs t h ε) ⊆ (standingBase s m t hh).region.trace A)
    (hκ : ContinuousOn κ A) (e : Stand s m t) :
    (e.places k).map (fun x => κ ((standingBase s m t hh).region.point x₀
      (boxPoint (x, 0, e.face h)))) = legLabels k hh x₀ κ e := by
  have h1 (j : Fin (e.count k)) (b : Bool) := standCable_of_ge (h := h) ⟨e, j⟩ b (x := 0) (y := 0)
    (by norm_num)
  simp only [mul_zero, sub_zero, Strand.shift] at h1
  rw [legLabels, Stand.places, List.map_append, List.map_map, List.map_map, ← List.map_reverse,
    ← List.map_coe_finRange_eq_range, ← List.map_reverse, List.finRange_reverse, List.map_map,
    List.map_map, List.map_map]
  refine congrArg₂ _ (List.map_congr_left fun j _ => ?_) (List.map_congr_left fun j _ => ?_)
  · simp only [comp_apply, strandLabel, h1]
    rfl
  · simp only [comp_apply, strandLabel]
    rw [eq_of_continuousOn_strand hh x₀ hε hA hκ e j.rev, h1]
    simp only [Strand.place, Strand.shift]
    rw [show ((j.rev : Fin (e.count k)) : ℕ) = e.count k - 1 - j by rw [Fin.val_rev]; omega,
      offset_rev j.2, sub_neg_eq_add]

/-- The points of the tangle lie outside the feet. -/
theorem boxPoint_mem_outside {S : FramedTangleB a c} (hS : IsThin ε S) (hh : 2 < S.height + 2)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ S.carrier) :
    boxPoint p ∈ (standingBase s m t hh).region.outside ∧ boxPoint p ∈ raise 1 '' ribbon ε S := by
  obtain ⟨v, hv⟩ : ∃ v, (p, v) ∈ S.framing := by
    rcases hp with hp | hp
    · obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 hp
      exact ⟨_, S.mem_framing_arc i hx⟩
    · obtain ⟨j, x, rfl⟩ := mem_iUnion.1 hp
      exact ⟨_, S.mem_framing_circle j x⟩
  have h1 : (!₂[p.1, p.2.1, p.2.2] : Space) ∈ ribbon ε S :=
    ⟨_, hv, 0, by rw [abs_zero]; exact hS.pos.le, by simp⟩
  have h2 : boxPoint p = raise 1 !₂[p.1, p.2.1, p.2.2] := by
    ext j
    fin_cases j <;> simp [boxPoint, raise]
  obtain ⟨-, -, -, h3, h4⟩ := hS.mem_box _ h1
  simp only [Matrix.cons_val] at h3 h4
  have h5 : boxPoint p 2 = p.2.2 + 1 := rfl
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, h2 ▸ mem_image_of_mem _ h1⟩
  · show 0 < boxPoint p 2
    linarith
  · show boxPoint p 2 < S.height + 2
    linarith
  · simp only [mem_iUnion, not_exists]
    rintro φ hφ b ⟨w, hw, e⟩
    obtain ⟨i, rfl⟩ := mem_feet_iff.1 hφ
    change standardFoot i.number (i.level (S.height + 2)) b w = boxPoint p at e
    have h6 := abs_le.1 ((PiLp.norm_apply_le w 2).trans (mem_closedBall_zero_iff.1 hw))
    have h7 := standardFoot_apply_two i.number (i.level (S.height + 2)) b w
    rw [e, h5] at h7
    obtain i | i | i := i <;> simp only [Stand.level] at h7 <;> linarith

/-- **The labels on the ends of the tangle.** -/
theorem admits_of_continuousOn [TopologicalSpace α] [DiscreteTopology α] {S : FramedTangleB a c}
    (hh : 2 < S.height + 2) {x₀ : (standingBase s m t hh).region.Front}
    {κ : (standingBase s m t hh).region.Front → α} {A : Set (standingBase s m t hh).region.Front}
    (hS : IsPlaced s t m k S) (hthin : IsThin ε S)
    (hA : ((standingBase s m t hh).region.outside : Set Space) ∩
      (lowerLegs s m k ε ∪ raise 1 '' ribbon ε S ∪ upperLegs t (S.height + 2) ε) ⊆
        (standingBase s m t hh).region.trace A)
    (hκ : ContinuousOn κ A) :
    S.toTangleB.Admits ((lowerStands s m t).flatMap (legLabels k hh x₀ κ))
      ((upperStands s m t).flatMap (legLabels k hh x₀ κ)) := by
  let κ' (p : ℝ × ℝ × ℝ) : α := κ ((standingBase s m t hh).region.point x₀ (boxPoint p))
  have hbox : Continuous boxPoint := by
    unfold boxPoint
    fun_prop
  have hA' : ((standingBase s m t hh).region.outside : Set Space) ∩
      (lowerLegs s m k ε ∪ upperLegs t (S.height + 2) ε) ⊆
        (standingBase s m t hh).region.trace A :=
    fun p hp => hA ⟨hp.1, hp.2.elim (fun h => Or.inl (Or.inl h)) Or.inr⟩
  have hκ' : ContinuousOn κ' S.carrier := by
    refine hκ.comp (fun p hp => ?_) fun p hp => ?_
    · exact ((Region.contMDiffAt_point (boxPoint_mem_outside hthin hh hp).1).continuousAt.comp
        hbox.continuousAt).continuousWithinAt
    · obtain ⟨h1, h2⟩ := boxPoint_mem_outside (s := s) (m := m) (t := t) hthin hh hp
      exact (Region.mem_trace_iff_point h1).1 (hA ⟨h1, Or.inl (Or.inr h2)⟩)
  have key (l : List (Stand s m t)) (z : ℝ) (hl : ∀ e ∈ l, e.face (S.height + 2) = z) :
      (l.flatMap (Stand.places k)).map (fun x => κ' (x, 0, z)) =
        l.flatMap (legLabels k hh x₀ κ) := by
    rw [List.map_flatMap]
    refine List.flatMap_congr fun e he => ?_
    rw [← hl e he]
    exact map_places_eq hthin.pos.le hA' hκ e
  refine ⟨κ', isColouring_of_continuousOn hκ', ?_, ?_⟩
  · rw [map_fst_ptWord_eq _ κ' false (Stand.pairwise_places pairwise_lowerStands) fun x =>
      mem_places_lowerStands.trans (hS.bottom x).symm]
    refine key _ _ fun e he => ?_
    rcases List.mem_append.1 he with he | he <;> obtain ⟨i, -, rfl⟩ := List.mem_map.1 he <;> rfl
  · rw [map_fst_ptWord_eq _ κ' true (Stand.pairwise_places pairwise_upperStands) fun x =>
      (mem_places_upperStands (h := S.height + 2)).trans ?_]
    · refine key _ _ fun e he => ?_
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 he
      exact add_sub_cancel_right _ _
    · rw [show S.height + 2 - 1 = S.height + 1 by ring]
      exact (hS.top x).symm

end FurtherNotions.RelativeHandlebody

end
