/-
Curves on a drawn link and the edges of its code.
-/
import Canon.Bridge.Proofs.KhRTwo.SaddlePlaces
import Canon.Bridge.Proofs.Knot.Movie.PlaceSets
import Canon.Lemmas.Knot.IntervalLift

/-!
# Curves on a drawn link

A connected part of a drawn link without crossings lies on one edge or free circle of the code.
Near a crossing two smooth curves along the link show, anticlockwise, the four slots of the
crossing.

## Main definitions

* `KhRTwo.HasSlots`: curves through the slots of a crossing.

## Main results

* `KhRTwo.IsOver.of_isPreconnected`: connected parts without crossings.
* `KhRTwo.exists_slots`: the slots around a crossing.
-/

noncomputable section

open Canon.LinkHomology Set Filter
open scoped ContDiff Topology

namespace KhRTwo

variable {Z : Canon.DrawnDiagram} {q : MarkedPoint Z.diagram.toUnorientedDiagram}

/-- The point of the plane under a point of space. -/
abbrev planePoint (P : EuclideanSpace ℝ (Fin 3)) : ℝ × ℝ := (P 0, P 1)

/-- No other point of the link lies over the point of the plane under `P`. -/
def IsSingle (Z : Canon.DrawnDiagram) (P : EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ Q ∈ Z.link.image, planePoint Q = planePoint P → Q = P

theorem IsSingle.not_isDoublePoint {i : Fin Z.link.numComponents} {u : ℝ}
    (h : IsSingle Z (Z.link.curve i u)) : ¬Z.link.IsDoublePoint (i, u) := fun hd =>
  let ⟨j, s, hs, hne⟩ := isDoublePoint_iff_exists_ne.1 hd
  hne (h _ (mem_iUnion.2 ⟨j, s, rfl⟩) hs)

/-- A marked point lies over the points of its arc. -/
theorem isOver_of_liesOn {i : Fin Z.link.numComponents} {u : ℝ} (h : Z.drawing.LiesOn q (i, u))
    (hd : ¬Z.link.IsDoublePoint (i, u)) : IsOver Z q (Z.link.shadow i u) := by
  obtain ⟨p, hp, hs, hd'⟩ := (isOver_pointAt hd).exists_liesOn
  exact (isOver_pointAt hd).of_samePlace (Z.drawing.samePlace_of_shadow_eq hp h hs.symm hd')

/-- **A connected part of a drawn link without crossings** lies on one edge or free circle. -/
theorem IsOver.of_isPreconnected {S : Set (EuclideanSpace ℝ (Fin 3))} (hS : IsPreconnected S)
    (hsub : S ⊆ Z.link.image) (hd : ∀ P ∈ S, IsSingle Z P) {P P' : EuclideanSpace ℝ (Fin 3)}
    (hP : P ∈ S) (hP' : P' ∈ S) (h : IsOver Z q (planePoint P)) : IsOver Z q (planePoint P') := by
  obtain ⟨r, hr⟩ := Z.drawing.exists_liesOn_of_isPreconnected hS ⟨P, hP⟩ hsub
    fun i u hu => (hd _ hu).not_isDoublePoint
  obtain ⟨i, u, rfl⟩ := mem_iUnion.1 (hsub hP)
  obtain ⟨j, v, rfl⟩ := mem_iUnion.1 (hsub hP')
  exact (isOver_of_liesOn (hr _ _ hP') (hd _ hP').not_isDoublePoint).of_samePlace
    ((isOver_of_liesOn (hr _ _ hP) (hd _ hP).not_isDoublePoint).samePlace h)

/-- A smooth curve along a drawn link through a crossing runs there along one of its strands, in its
direction or against it, and lies on the edges at the two slots of this strand before and after the
crossing. -/
theorem exists_branch {α : ℝ → EuclideanSpace ℝ (Fin 3)} (hα : ContDiff ℝ ∞ α) {η : ℝ}
    (hη : 0 < η) (hL : ∀ t ∈ Icc (-η) η, α t ∈ Z.link.image) (h0 : deriv α 0 ≠ 0)
    (hd : ¬IsSingle Z (α 0)) :
    ∃ (x : Fin Z.diagram.numCrossings × Bool) (c : ℝ), c ≠ 0 ∧
      Z.link.curve (Z.drawing.strand x).1 (Z.drawing.strand x).2 = α 0 ∧
      deriv α 0 = c • deriv (Z.link.curve (Z.drawing.strand x).1) (Z.drawing.strand x).2 ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ b : Bool, IsOver Z
        (.inl (x.1, if decide (0 < c) = b then Z.diagram.outSlot x.1 x.2
          else Z.diagram.inSlot x.1 x.2)) (planePoint (α (if b then t else -t))) := by
  have hp : (0 : ℝ) < (2 * Real.pi)⁻¹ := by positivity
  let L' := Knot.Link.ofPeriodOne Z.link (Equiv.refl _)
  obtain ⟨i, ψ, hψ, hval, hder⟩ := L'.exists_lift_Icc hα (neg_le_self hη.le) fun t ht => by
    obtain ⟨j, v, hv⟩ := mem_iUnion.1 (hL t ht)
    exact mem_iUnion.2 ⟨j, 2 * Real.pi * v, by
      rw [Knot.Link.ofPeriodOne_apply, inv_mul_cancel_left₀ (by positivity)]
      exact hv⟩
  obtain ⟨a, ha, ha'⟩ := hder 0 ⟨neg_lt_zero.2 hη, hη⟩
  let u : ℝ → ℝ := fun t => (2 * Real.pi)⁻¹ * ψ t
  have hu : ∀ t ∈ Icc (-η) η, Z.link.curve i (u t) = α t := fun t ht => (hval t ht).symm
  have h0m : (0 : ℝ) ∈ Icc (-η) η := ⟨(neg_lt_zero.2 hη).le, hη.le⟩
  set c := (2 * Real.pi)⁻¹ * a with hc
  have hcu : HasDerivAt u c 0 := ha.const_mul _
  have hαc : deriv α 0 = c • deriv (Z.link.curve i) (u 0) := by
    rw [ha', show deriv (L' i) (ψ 0) = (2 * Real.pi)⁻¹ • deriv (Z.link.curve i) (u 0) from
      Knot.Link.deriv_curve_comp_const_mul _ _ _, smul_smul, mul_comm]
  have hc0 : c ≠ 0 := fun h => h0 (by rw [hαc, h, zero_smul])
  -- the strand
  have hdbl : Z.link.IsDoublePoint (i, u 0) := by
    simp only [IsSingle, not_forall] at hd
    obtain ⟨Q, hQ, hs, hne⟩ := hd
    obtain ⟨j, v, rfl⟩ := mem_iUnion.1 hQ
    rw [← hu 0 h0m] at hs hne
    exact isDoublePoint_iff_exists_ne.2 ⟨j, v, hs, hne⟩
  obtain ⟨x, hx, k, hk⟩ := (isDoublePoint_iff_strand Z.drawing).1 hdbl
  obtain rfl : (Z.drawing.strand x).1 = i := hx
  have hk : u 0 = (Z.drawing.strand x).2 + k := hk
  -- no other crossing is near
  obtain ⟨ρ, hρ, hclear⟩ : ∃ ρ > 0, ∀ w, |w - u 0| < ρ → w ≠ u 0 →
      ¬Z.link.IsDoublePoint ((Z.drawing.strand x).1, w) := by
    have h := Z.drawing.toVisits.eventually_not_isDoublePoint (Z.drawing.strand x).1 (u 0)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h
    obtain ⟨ρ, hρ, h⟩ := h
    exact ⟨ρ, hρ, fun w hw hne => h (by rwa [Real.dist_eq]) hne⟩
  have hnear : ∀ w, |w - u 0| < ρ → w ≠ u 0 → IsOver Z (.inl (x.1, if u 0 < w then
      Z.diagram.outSlot x.1 x.2 else Z.diagram.inSlot x.1 x.2))
        (Z.link.shadow (Z.drawing.strand x).1 w) := by
    intro w hw hne
    refine isOver_of_liesOn ?_ (hclear w hw hne)
    have hfree : ∀ ε, 0 < ε → ε < ρ → ¬Z.link.IsDoublePoint ((Z.drawing.strand x).1,
        (Z.drawing.strand x).2 + ε) ∧ ¬Z.link.IsDoublePoint ((Z.drawing.strand x).1,
          (Z.drawing.strand x).2 - ε) := fun ε hε hερ => by
      constructor <;> rw [← isDoublePoint_add_int k] <;> refine hclear _ ?_ ?_ <;>
        first
          | (rw [abs_lt]; constructor <;> linarith)
          | (intro h; linarith)
    split_ifs with h
    · rw [abs_lt] at hw
      exact Z.drawing.liesOn_outSlot.2 ⟨rfl, w - u 0, sub_pos.2 h, ⟨k, by linarith⟩,
        fun ε hε => (hfree ε hε.1 (by linarith [hε.2])).1⟩
    · rw [abs_lt] at hw
      have h := lt_of_le_of_ne (not_lt.1 h) hne
      exact Z.drawing.liesOn_inSlot.2 ⟨rfl, u 0 - w, sub_pos.2 h, ⟨k, by linarith⟩,
        fun ε hε => (hfree ε hε.1 (by linarith [hε.2])).2⟩
  refine ⟨x, c, hc0, ?_, ?_, ?_⟩
  · rw [← hu 0 h0m, hk, curve_add_int]
  · rw [hαc, hk, ← deriv_comp_add_const]
    exact congrArg (c • deriv · _) (funext fun s => curve_add_int _ _ _ k)
  -- the curve runs along the strand or against it
  have hslope : ∀ᶠ t in 𝓝[≠] (0 : ℝ), 0 < c * slope u 0 t :=
    ((hasDerivAt_iff_tendsto_slope.1 hcu).const_mul c).eventually (lt_mem_nhds (mul_self_pos.2 hc0))
  have hcont : ∀ᶠ t in 𝓝 (0 : ℝ), |u t - u 0| < ρ := by
    filter_upwards [Metric.continuous_iff'.1 (continuous_const.mul hψ : Continuous u) 0 ρ hρ]
      with t ht
    rwa [← Real.dist_eq]
  have hneg : Tendsto (fun t : ℝ => -t) (𝓝[>] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨(continuous_neg.tendsto' 0 0 neg_zero).mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) => (neg_lt_zero.2 ht).ne⟩
  have hpos : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_id.mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) => ht.ne'⟩
  have hη' : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ Icc (-η) η := Icc_mem_nhds (neg_lt_zero.2 hη) hη
  have hall := (hslope.and ((hcont.and hη').filter_mono nhdsWithin_le_nhds))
  filter_upwards [hpos.eventually hall, hneg.eventually hall, self_mem_nhdsWithin]
    with t ht ht' (h0t : 0 < t) b
  have key : ∀ s, s ≠ 0 → 0 < c * slope u 0 s → |u s - u 0| < ρ → s ∈ Icc (-η) η →
      IsOver Z (.inl (x.1, if decide (0 < c) = decide (0 < s) then Z.diagram.outSlot x.1 x.2
        else Z.diagram.inSlot x.1 x.2)) (planePoint (α s)) := by
    intro s hs hsl hsρ hsη
    have hslope : u s - u 0 = slope u 0 s * s := by
      rw [slope_def_field, sub_zero, div_mul_cancel₀ _ hs]
    have hne : u s ≠ u 0 := fun h => by
      rw [sub_eq_zero.2 h, eq_comm, mul_eq_zero] at hslope
      rcases hslope with h | h
      · rw [h, mul_zero] at hsl
        exact hsl.false
      · exact hs h
    have h := hnear (u s) hsρ hne
    rw [show Z.link.shadow (Z.drawing.strand x).1 (u s) = planePoint (α s) from
      congrArg planePoint (hu s hsη)] at h
    have hiff : u 0 < u s ↔ (decide (0 < c) = decide (0 < s)) := by
      rw [← sub_pos, hslope, decide_eq_decide]
      rcases lt_or_gt_of_ne hc0 with h1 | h1
      · have hm : slope u 0 s < 0 := lt_of_not_ge fun hm =>
          (mul_nonpos_of_nonpos_of_nonneg h1.le hm).not_gt hsl
        rcases lt_or_gt_of_ne hs with h2 | h2
        · simp [h1.not_gt, h2.not_gt, mul_pos_of_neg_of_neg hm h2]
        · simp [h1.not_gt, h2, (mul_neg_of_neg_of_pos hm h2).not_gt]
      · simp [h1, mul_pos_iff_of_pos_left (pos_of_mul_pos_right hsl h1.le)]
    simpa only [hiff] using h
  cases b
  · have h := key (-t) (neg_lt_zero.2 h0t).ne ht'.1 ht'.2.1 ht'.2.2
    rwa [decide_eq_false (neg_lt_zero.2 h0t).not_gt] at h
  · have h := key t h0t.ne' ht.1 ht.2.1 ht.2.2
    rwa [decide_eq_true h0t] at h

/-- The velocity of the projection. -/
theorem deriv_shadow (L : Canon.Link) (i : Fin L.numComponents) (t : ℝ) :
    deriv (L.shadow i) t = planePoint (deriv (L.curve i) t) := by
  have h := ((L.smooth i).differentiable (by simp) t).hasDerivAt
  exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt t h).prodMk
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt t h)).deriv

/-- The four slots of the crossing `c`, anticlockwise from `s` on, lie on the curves `α` and `β`
before the time `0` and on `α` and `β` after it. -/
def HasSlots (Z : Canon.DrawnDiagram) (α β : ℝ → EuclideanSpace ℝ (Fin 3))
    (c : Fin Z.diagram.numCrossings) (s : Fin 4) : Prop :=
  (β 0 2 < α 0 2 ↔ s = 1 ∨ s = 3) ∧
    ∀ᶠ t in 𝓝[>] (0 : ℝ), IsOver Z (.inl (c, s)) (planePoint (α (-t))) ∧
      IsOver Z (.inl (c, s + 1)) (planePoint (β (-t))) ∧
      IsOver Z (.inl (c, s + 2)) (planePoint (α t)) ∧
      IsOver Z (.inl (c, s + 3)) (planePoint (β t))

/-- **The slots around a crossing**: the curves `α` and `β` run along the drawn link and cross over
one point of the plane at the time `0`, the second from the right to the left of the first. -/
theorem exists_slots {α β : ℝ → EuclideanSpace ℝ (Fin 3)} (hα : ContDiff ℝ ∞ α)
    (hβ : ContDiff ℝ ∞ β) {η : ℝ} (hη : 0 < η) (hαL : ∀ t ∈ Icc (-η) η, α t ∈ Z.link.image)
    (hβL : ∀ t ∈ Icc (-η) η, β t ∈ Z.link.image) (h : planePoint (α 0) = planePoint (β 0))
    (hne : α 0 ≠ β 0)
    (hdet : 0 < Canon.Link.planeCross (planePoint (deriv α 0)) (planePoint (deriv β 0))) :
    ∃ (c : Fin Z.diagram.numCrossings) (s : Fin 4),
      Z.drawing.crossingPoint c = planePoint (α 0) ∧ HasSlots Z α β c s := by
  have h0 : (0 : ℝ) ∈ Icc (-η) η := ⟨(neg_lt_zero.2 hη).le, hη.le⟩
  obtain ⟨⟨c, b⟩, p, hp, hx, hp', hαs⟩ := exists_branch hα hη hαL
    (fun h => by simp [h, Canon.Link.planeCross] at hdet)
    fun h' => hne (h' _ (hβL 0 h0) h.symm).symm
  obtain ⟨⟨c', b'⟩, q, hq, hy, hq', hβs⟩ := exists_branch hβ hη hβL
    (fun h => by simp [h, Canon.Link.planeCross] at hdet) fun h' => hne (h' _ (hαL 0 h0) h)
  have hc : Z.drawing.crossingPoint c = planePoint (α 0) := by
    rw [← shadow_strand Z.drawing (c, b), ← hx]
    rfl
  obtain rfl : c = c' := crossingPoint_injective Z.drawing (by
    rw [hc, h, ← shadow_strand Z.drawing (c', b'), ← hy]
    rfl)
  have hb : b' = !b := by
    cases b <;> cases b' <;> first | rfl | exact absurd (hx.symm.trans hy) hne
  subst hb
  -- the sign of the crossing
  have hpos : Z.diagram.isPositive c = (b == (decide (0 < p) == decide (0 < q))) := by
    rw [hp', hq'] at hdet
    have hX : 0 < p * q * Canon.Link.planeCross
        (deriv (Z.link.shadow (Z.drawing.strand (c, b)).1) (Z.drawing.strand (c, b)).2)
        (deriv (Z.link.shadow (Z.drawing.strand (c, !b)).1) (Z.drawing.strand (c, !b)).2) := by
      rw [deriv_shadow, deriv_shadow]
      refine hdet.trans_eq ?_
      simp only [Canon.Link.planeCross, PiLp.smul_apply, smul_eq_mul]
      ring
    have hsign : ∀ X, 0 < p * q * X → X ≠ 0 ∧ (0 < X ↔ decide (0 < p) = decide (0 < q)) := by
      intro X hX
      refine ⟨fun h => by simp [h] at hX, ?_⟩
      have hpq : 0 < p * q ↔ decide (0 < p) = decide (0 < q) := by
        rcases lt_or_gt_of_ne hp with h1 | h1 <;> rcases lt_or_gt_of_ne hq with h2 | h2
        · simp [h1.not_gt, h2.not_gt, mul_pos_of_neg_of_neg h1 h2]
        · simp [h1.not_gt, h2, (mul_neg_of_neg_of_pos h1 h2).not_gt]
        · simp [h1, h2.not_gt, (mul_neg_of_pos_of_neg h1 h2).not_gt]
        · simp [h1, h2]
      rw [← hpq]
      exact ⟨fun h => pos_of_mul_pos_left hX h.le, fun h => pos_of_mul_pos_right hX h.le⟩
    have h := Z.drawing.positive c
    obtain ⟨hX0, hXs⟩ := hsign _ hX
    rw [Bool.eq_iff_iff, h]
    cases b
    · rw [Bool.not_false] at hX0 hXs
      rw [show ∀ v w, Canon.Link.planeCross v w = -Canon.Link.planeCross w v from fun v w => by
        simp only [Canon.Link.planeCross]; ring, neg_pos, ← not_le, hX0.symm.le_iff_lt]
      refine (not_congr hXs).trans ?_
      cases decide (0 < p) <;> cases decide (0 < q) <;> simp
    · refine hXs.trans ?_
      cases decide (0 < p) <;> cases decide (0 < q) <;> simp
  set P := decide (0 < p)
  set Q := decide (0 < q)
  refine ⟨c, if P then Z.diagram.inSlot c b else Z.diagram.outSlot c b, hc, ?_, ?_⟩
  · have h := Z.drawing.higher c
    rw [← hx, ← hy]
    have hout : ∀ b, (if P then Z.diagram.inSlot c b else Z.diagram.outSlot c b) = 1 ∨
        (if P then Z.diagram.inSlot c b else Z.diagram.outSlot c b) = 3 ↔ b = true := fun b => by
      simp only [Canon.LinkDiagram.outSlot, Canon.LinkDiagram.inSlot]
      cases b <;> cases P <;> cases Z.diagram.isPositive c <;> decide
    rw [hout]
    cases b
    · simpa using h.le
    · simpa using h
  have hs₀ : (if P = false then Z.diagram.outSlot c b else Z.diagram.inSlot c b) =
      if P then Z.diagram.inSlot c b else Z.diagram.outSlot c b := by
    cases P <;> rfl
  have hs₁ : (if Q = false then Z.diagram.outSlot c !b else Z.diagram.inSlot c !b) =
      (if P then Z.diagram.inSlot c b else Z.diagram.outSlot c b) + 1 := by
    simp only [Canon.LinkDiagram.outSlot, Canon.LinkDiagram.inSlot, hpos]
    cases b <;> cases P <;> cases Q <;> rfl
  have hs₂ : (if P = true then Z.diagram.outSlot c b else Z.diagram.inSlot c b) =
      (if P then Z.diagram.inSlot c b else Z.diagram.outSlot c b) + 2 := by
    simp only [Canon.LinkDiagram.outSlot, Canon.LinkDiagram.inSlot, hpos]
    cases b <;> cases P <;> cases Q <;> rfl
  have hs₃ : (if Q = true then Z.diagram.outSlot c !b else Z.diagram.inSlot c !b) =
      (if P then Z.diagram.inSlot c b else Z.diagram.outSlot c b) + 3 := by
    simp only [Canon.LinkDiagram.outSlot, Canon.LinkDiagram.inSlot, hpos]
    cases b <;> cases P <;> cases Q <;> rfl
  filter_upwards [hαs, hβs] with t h1 h2
  rw [← hs₁, ← hs₂, ← hs₃, ← hs₀]
  exact ⟨h1 false, h2 false, h1 true, h2 true⟩

end KhRTwo

end
