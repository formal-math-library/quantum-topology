/-
Arcs over discs with clean rims.
-/
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.FlatTangle
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Straighten.Arcs
import Canon.Other.Proofs.Lemmas.Knot.MorsePosition
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.Discs
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Arcs over discs with clean rims

A rim is clean if the picture crosses it transversally and at no crossing.  All radii of some
interval between two given ones have clean rims, for two pictures at once.  Over a disc with a
clean rim the picture is arcs, and they descend as soon as they can be ranked with the higher of
two at a crossing of the greater rank.

## Main definitions

* `Canon.Link.HasCleanRim`.
* `Canon.Link.CyclicArcs`: arcs of which three make a cyclic triangle.

## Main results

* `Canon.Link.exists_cleanRadii`: an interval of clean radii.
* `Canon.Link.IsRimArcs.exists_subset`: a connected piece over the disc lies on one arc.
* `Canon.Link.IsRimArcs.exists_descendingArcs`: ranked arcs descend.
-/

noncomputable section

open Set MeasureTheory Filter Topology

namespace Canon.Link

variable {L L' : Link} {c : ℝ × ℝ} {r : ℝ}

/-- The circle is crossed transversally and at no crossing. -/
def HasCleanRim (L : Link) (c : ℝ × ℝ) (r : ℝ) : Prop :=
  ∀ i s, L.sqDist c i s = r ^ 2 →
    L.radialSpeed c i s ≠ 0 ∧ ∀ j t, L.shadow i s = L.shadow j t → L.curve i s = L.curve j t

/-- The squares of the radii that are not clean lie in a closed null set. -/
private theorem exists_uncleanValues (hL : L.IsGeneric) (c : ℝ × ℝ) :
    ∃ S : Set ℝ, IsClosed S ∧ volume S = 0 ∧ ∀ r : ℝ, r ^ 2 ∉ S → L.HasCleanRim c r := by
  obtain ⟨n, P, -, -, hP⟩ := exists_crossingsIn hL univ
  refine ⟨(⋃ i, L.sqDist c i '' ({s | L.radialSpeed c i s = 0} ∩ Icc 0 1)) ∪
    range fun x => ((P x).1 - c.1) ^ 2 + ((P x).2 - c.2) ^ 2,
    (isClosed_iUnion_of_finite fun i => ?_).union (finite_range _).isClosed,
    measure_union_null (measure_iUnion_null fun i => measure_mono_null
      (image_mono inter_subset_left) ?_) ((finite_range _).measure_zero _), fun r hr i s hs => ?_⟩
  · exact ((isCompact_Icc.inter_left (isClosed_eq (L.continuous_radialSpeed c i)
      continuous_const)).image (L.continuous_sqDist c i)).isClosed
  · refine MorsePosition.null_image_of_hasDerivAt_zero fun s hs => ?_
    have h := L.hasDerivAt_sqDist_self c i s
    rwa [show L.radialSpeed c i s = 0 from hs, mul_zero] at h
  refine ⟨fun h0 => hr (.inl (mem_iUnion.2 ⟨i, Int.fract s, ⟨?_, Int.fract_nonneg s,
    (Int.fract_lt_one s).le⟩, ?_⟩)), fun j t hst => ?_⟩
  · have e : L.radialSpeed c i (Int.fract s) = L.radialSpeed c i s := by
      conv_rhs => rw [← Int.fract_add_floor s]
      rw [radialSpeed, radialSpeed, L.shadow_add_int, L.deriv_shadow_add_int]
    exact e.trans h0
  · rw [← hs, sqDist, sqDist, ← L.shadow_add_int i (Int.fract s) ⌊s⌋, Int.fract_add_floor]
  · by_contra hne
    obtain ⟨x, hx⟩ := hP i j s t hst hne (mem_univ _)
    refine hr (.inr ⟨x, ?_⟩)
    show ((P x).1 - c.1) ^ 2 + ((P x).2 - c.2) ^ 2 = r ^ 2
    rw [hx]
    exact hs

/-- Between two radii is an interval of radii whose rims are clean for both pictures. -/
theorem exists_cleanRadii (hL : L.IsGeneric) (hL' : L'.IsGeneric) (c : ℝ × ℝ) {r₀ r₁ : ℝ}
    (h₀ : 0 ≤ r₀) (h : r₀ < r₁) : ∃ a b, r₀ < a ∧ a < b ∧ b < r₁ ∧
      ∀ r ∈ Ioo a b, L.HasCleanRim c r ∧ L'.HasCleanRim c r := by
  obtain ⟨S, hS, hS0, hSc⟩ := exists_uncleanValues hL c
  obtain ⟨S', hS', hS'0, hS'c⟩ := exists_uncleanValues hL' c
  obtain ⟨q, hq, hqS⟩ : ∃ q ∈ Ioo (r₀ ^ 2) (r₁ ^ 2), q ∉ S ∪ S' := by
    by_contra hall
    push Not at hall
    have hle := measure_mono (μ := volume) hall
    rw [measure_union_null hS0 hS'0, nonpos_iff_eq_zero, Real.volume_Ioo,
      ENNReal.ofReal_eq_zero] at hle
    nlinarith
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1
    (isOpen_Ioo.inter (hS.union hS').isOpen_compl) q ⟨hq, hqS⟩
  have hmem : ∀ x, |x - q| < ε → x ∈ Ioo (r₀ ^ 2) (r₁ ^ 2) ∧ x ∉ S ∪ S' := fun x hx =>
    hball (by rwa [Metric.mem_ball, Real.dist_eq])
  have hlo := (hmem (q - ε / 2) (by rw [abs_lt]; constructor <;> linarith)).1
  have hhi := (hmem (q + ε / 2) (by rw [abs_lt]; constructor <;> linarith)).1
  have hnn : 0 ≤ q - ε / 2 := (sq_nonneg r₀).trans hlo.1.le
  refine ⟨√(q - ε / 2), √(q + ε / 2), ?_, Real.sqrt_lt_sqrt hnn (by linarith), ?_,
    fun r hr => ?_⟩
  · rw [← Real.sqrt_sq h₀]
    exact Real.sqrt_lt_sqrt (sq_nonneg r₀) hlo.1
  · rw [← Real.sqrt_sq (h₀.trans h.le)]
    exact Real.sqrt_lt_sqrt (by linarith) hhi.2
  have hr0 : 0 ≤ r := (Real.sqrt_nonneg _).trans hr.1.le
  have e₁ : q - ε / 2 < r ^ 2 := by
    rw [← Real.sq_sqrt hnn]
    exact pow_lt_pow_left₀ hr.1 (Real.sqrt_nonneg _) two_ne_zero
  have e₂ : r ^ 2 < q + ε / 2 := by
    rw [← Real.sq_sqrt (show 0 ≤ q + ε / 2 by linarith)]
    exact pow_lt_pow_left₀ hr.2 hr0 two_ne_zero
  have hout := (hmem (r ^ 2) (by rw [abs_lt]; constructor <;> linarith)).2
  exact ⟨hSc r fun h => hout (.inl h), hS'c r fun h => hout (.inr h)⟩

/-- Arcs over a disc with a clean rim of which three cross pairwise once, each over the one before
in their cyclic order, and that have no other double points over the disc. -/
structure CyclicArcs (L : Link) (c : ℝ × ℝ) (r : ℝ) (m : ℕ) where
  /-- The component of each arc. -/
  comp : Fin m → Fin L.numComponents
  /-- The first parameter of each arc. -/
  lo : Fin m → ℝ
  /-- The last parameter of each arc. -/
  hi : Fin m → ℝ
  radius_pos : 0 < r
  isRimArcs : L.IsRimArcs c r comp lo hi
  rim : L.HasCleanRim c r
  leaves : ∀ i, ∃ w, L.shadow i w ∉ roundDisc c r
  /-- The three arcs. -/
  side : Fin 3 → Fin m
  side_injective : Function.Injective side
  /-- A point under another over the disc is on the arc before that of the other. -/
  lower_before : ∀ j j', ∀ s ∈ Icc (lo j) (hi j), ∀ u ∈ Icc (lo j') (hi j'),
    L.shadow (comp j) s = L.shadow (comp j') u → L.curve (comp j) s 2 < L.curve (comp j') u 2 →
      ∃ v, j = side v ∧ j' = side (v + 1)
  /-- Each crosses the next once. -/
  existsUnique_crossing : ∀ v, ∃! p : ℝ × ℝ,
    p.1 ∈ Icc (lo (side v)) (hi (side v)) ∧ p.2 ∈ Icc (lo (side (v + 1))) (hi (side (v + 1))) ∧
      L.shadow (comp (side v)) p.1 = L.shadow (comp (side (v + 1))) p.2 ∧
      L.curve (comp (side v)) p.1 2 < L.curve (comp (side (v + 1))) p.2 2

variable {m : ℕ} {comp : Fin m → Fin L.numComponents} {lo hi : Fin m → ℝ}

/-- A connected set of points over the disc lies on one arc. -/
theorem IsRimArcs.exists_subset (h : L.IsRimArcs c r comp lo hi)
    (hleave : ∀ i, ∃ w, L.shadow i w ∉ roundDisc c r) {S : Set (EuclideanSpace ℝ (Fin 3))}
    (hS : IsPreconnected S) (hne : S.Nonempty)
    (hover : ∀ x ∈ S, ∃ i s, L.curve i s = x ∧ L.shadow i s ∈ roundDisc c r) :
    ∃ j, S ⊆ L.curve (comp j) '' Icc (lo j) (hi j) := by
  have hcl : ∀ j, IsClosed (L.curve (comp j) '' Icc (lo j) (hi j)) := fun j =>
    (isCompact_Icc.image (L.smooth _).continuous).isClosed
  have hall : ∀ x ∈ S, ∃ j, x ∈ L.curve (comp j) '' Icc (lo j) (hi j) := by
    intro x hx
    obtain ⟨i, s, rfl, hs⟩ := hover x hx
    obtain ⟨j, q, rfl, hq⟩ := h.cover i s (hleave i) hs
    exact ⟨j, _, hq, L.curve_add_int _ _ _⟩
  obtain ⟨x, hx⟩ := hne
  obtain ⟨j, hj⟩ := hall x hx
  refine ⟨j, (isPreconnected_iff_subset_of_disjoint_closed.1 hS _
    (⋃ l : {l // l ≠ j}, L.curve (comp l.1) '' Icc (lo l.1) (hi l.1)) (hcl j)
    (isClosed_iUnion_of_finite fun l => hcl l.1) (fun y hy => ?_) ?_).resolve_right
    fun hright => ?_⟩
  · obtain ⟨l, hl⟩ := hall y hy
    by_cases e : l = j
    · exact .inl (e ▸ hl)
    · exact .inr (mem_iUnion.2 ⟨⟨l, e⟩, hl⟩)
  · refine eq_empty_of_forall_notMem fun y ⟨_, ⟨v, hv, hvy⟩, hy⟩ => ?_
    obtain ⟨l, w, hw, hwy⟩ := mem_iUnion.1 hy
    exact l.2 (h.eq_imp j l.1 v hv w hw (hvy.trans hwy.symm)).1.symm
  · obtain ⟨l, w, hw, hwx⟩ := mem_iUnion.1 (hright hx)
    obtain ⟨v, hv, hvx⟩ := hj
    exact l.2 (h.eq_imp j l.1 v hv w hw (hvx.trans hwx.symm)).1.symm

/-- Arcs over a disc that can be ranked and directed so that of two points over one place that
on the arc of greater rank, or the later on one arc, is the higher, are descending arcs once
sorted by their ranks, where the height grows along each arc wherever its shadow stops. -/
theorem IsRimArcs.exists_descendingArcs_sorted (h : L.IsRimArcs c r comp lo hi)
    (hr : 0 < r) (hrim : L.HasCleanRim c r) (hleave : ∀ i, ∃ w, L.shadow i w ∉ roundDisc c r)
    (rk : Fin m → ℕ) (dir : Fin m → ℝ) (hdir : ∀ j, dir j = 1 ∨ dir j = -1)
    (hrk : ∀ j j', ∀ s ∈ Icc (lo j) (hi j), ∀ u ∈ Icc (lo j') (hi j'),
      L.shadow (comp j) s = L.shadow (comp j') u →
        L.curve (comp j) s 2 < L.curve (comp j') u 2 →
          rk j < rk j' ∨ j = j' ∧ dir j * s < dir j * u)
    (hsteady : ∀ j, ∀ s ∈ Icc (lo j) (hi j),
      deriv (L.shadow (comp j)) s ≠ 0 ∨ 0 < dir j * deriv (fun t => L.curve (comp j) t 2) s) :
    ∃ A : L.DescendingArcs c r m, A.comp = comp ∘ Tuple.sort rk ∧ A.lo = lo ∘ Tuple.sort rk ∧
      A.hi = hi ∘ Tuple.sort rk := by
  let σ := Tuple.sort rk
  have hne : ∀ i s, ((L.shadow i s).1 - c.1) ^ 2 + ((L.shadow i s).2 - c.2) ^ 2 = r ^ 2 →
      L.radialSpeed c i s ≠ 0 := fun i s hs => (hrim i s hs).1
  have hends : ∀ j, ∀ s ∈ ({lo j, hi j} : Set ℝ), s ∈ Icc (lo j) (hi j) := fun j s hs => by
    rcases hs with rfl | rfl
    exacts [left_mem_Icc.2 (h.lt j).le, right_mem_Icc.2 (h.lt j).le]
  have hmax : ∀ j, ∀ x ∈ ({lo j, hi j} : Set ℝ),
      IsLocalMaxOn (L.sqDist c (comp j)) (Icc (lo j) (hi j)) x := fun j x hx =>
    eventually_of_mem self_mem_nhdsWithin fun v hv =>
      (show L.sqDist c (comp j) v ≤ r ^ 2 from h.mem_disc j v hv).trans (h.rim j x hx).ge
  have hcone : ∀ j, ∀ x ∈ ({lo j, hi j} : Set ℝ), ∀ y ∈ Icc (lo j) (hi j),
      (y - x) • (2 * L.radialSpeed c (comp j) x) ≤ 0 := fun j x hx y hy => by
    have hseg : segment ℝ x y ⊆ Icc (lo j) (hi j) :=
      (convex_Icc _ _).segment_subset (hends j x hx) hy
    simpa using (hmax j x hx).hasFDerivWithinAt_nonpos
      (L.hasDerivAt_sqDist_self c (comp j) x).hasFDerivAt.hasFDerivWithinAt
      (sub_mem_posTangentConeAt_of_segment_subset hseg)
  refine ⟨{
    comp := comp ∘ σ
    lo := lo ∘ σ
    hi := hi ∘ σ
    dir := dir ∘ σ
    dir_eq := fun j => hdir (σ j)
    radius_pos := hr
    lo_lt := fun j => h.lt (σ j)
    hi_lt := fun j => ?_
    cover := fun i s hs => ?_
    inj := fun j j' s hs u hu e =>
      (h.eq_imp (σ j) (σ j') s hs u hu e).imp_left (σ.injective ·)
    mem_open := fun j s hs => ?_
    sqDist_lo := fun j => h.rim (σ j) _ (mem_insert _ _)
    sqDist_hi := fun j => h.rim (σ j) _ (mem_insert_of_mem _ rfl)
    speed_lo := fun j => ?_
    speed_hi := fun j => ?_
    rim_injective := fun j j' s hs u hu e => ?_
    later_higher := fun j j' s hs u hu hord e => ?_
    steady := fun j => hsteady (σ j) }, rfl, rfl, rfl⟩
  · by_contra hge
    have hmem : lo (σ j) + 1 ∈ Icc (lo (σ j)) (hi (σ j)) := ⟨by linarith, not_lt.1 hge⟩
    have := (h.eq_imp (σ j) (σ j) _ hmem (lo (σ j)) (left_mem_Icc.2 (h.lt _).le)
      (L.periodic _ _)).2
    linarith
  · obtain ⟨j, q, rfl, hq⟩ := h.cover i s (hleave i) hs
    exact ⟨σ.symm j, by simp, q, by simpa using hq⟩
  · refine (show L.sqDist c (comp (σ j)) s ≤ r ^ 2 from
      h.mem_disc (σ j) s (Ioo_subset_Icc_self hs)).lt_of_ne fun he => ?_
    rcases h.eq_or_eq_of_mem_rim hne (Ioo_subset_Icc_self hs) he with e | e
    exacts [hs.1.ne' e, hs.2.ne e]
  · have h' := hcone (σ j) _ (mem_insert _ _) _ (right_mem_Icc.2 (h.lt _).le)
    rw [smul_eq_mul] at h'
    refine lt_of_le_of_ne ?_ (hne _ _ (h.rim (σ j) _ (mem_insert _ _)))
    show L.radialSpeed c (comp (σ j)) (lo (σ j)) ≤ 0
    nlinarith [h.lt (σ j)]
  · have h' := hcone (σ j) _ (mem_insert_of_mem _ rfl) _ (left_mem_Icc.2 (h.lt _).le)
    rw [smul_eq_mul] at h'
    refine lt_of_le_of_ne ?_ (hne _ _ (h.rim (σ j) _ (mem_insert_of_mem _ rfl))).symm
    show (0 : ℝ) ≤ L.radialSpeed c (comp (σ j)) (hi (σ j))
    nlinarith [h.lt (σ j)]
  · obtain ⟨hj, hsu⟩ := h.eq_imp (σ j) (σ j') s (hends _ s hs) u (hends _ u hu)
      ((hrim _ s (h.rim (σ j) s hs)).2 _ u e)
    exact ⟨σ.injective hj, hsu⟩
  · have hle : rk (σ j) ≤ rk (σ j') := Tuple.monotone_sort rk (by
      rcases hord with h' | ⟨rfl, -⟩
      exacts [h'.le, le_rfl])
    rcases lt_trichotomy (L.curve (comp (σ j)) s 2) (L.curve (comp (σ j')) u 2) with hz | hz | hz
    · exact hz
    · obtain ⟨hj, hsu⟩ := h.eq_imp (σ j) (σ j') s hs u hu (by
        ext l
        fin_cases l
        exacts [congrArg Prod.fst e, congrArg Prod.snd e, hz])
      obtain rfl := σ.injective hj
      rcases hord with h' | ⟨-, h'⟩
      exacts [absurd h' (lt_irrefl _), absurd (hsu ▸ h') (lt_irrefl _)]
    · rcases hrk (σ j') (σ j) u hu s hs e.symm hz with h' | ⟨hj, h'⟩
      · exact absurd h' hle.not_gt
      · obtain rfl := σ.injective hj
        rcases hord with h'' | ⟨-, h''⟩
        exacts [absurd h'' (lt_irrefl _), absurd h' (not_lt.2 h''.le)]

/-- **Arcs over a disc descend if they can be ranked and directed so that of two points over one
place that on the arc of greater rank, or the later on one arc, is the higher**, where the height
grows along each arc wherever its shadow stops. -/
theorem IsRimArcs.exists_descendingArcs_of_order (h : L.IsRimArcs c r comp lo hi)
    (hr : 0 < r) (hrim : L.HasCleanRim c r) (hleave : ∀ i, ∃ w, L.shadow i w ∉ roundDisc c r)
    (rk : Fin m → ℕ) (dir : Fin m → ℝ) (hdir : ∀ j, dir j = 1 ∨ dir j = -1)
    (hrk : ∀ j j', ∀ s ∈ Icc (lo j) (hi j), ∀ u ∈ Icc (lo j') (hi j'),
      L.shadow (comp j) s = L.shadow (comp j') u →
        L.curve (comp j) s 2 < L.curve (comp j') u 2 →
          rk j < rk j' ∨ j = j' ∧ dir j * s < dir j * u)
    (hsteady : ∀ j, ∀ s ∈ Icc (lo j) (hi j),
      deriv (L.shadow (comp j)) s ≠ 0 ∨ 0 < dir j * deriv (fun t => L.curve (comp j) t 2) s) :
    Nonempty (L.DescendingArcs c r m) :=
  let ⟨A, _⟩ := h.exists_descendingArcs_sorted hr hrim hleave rk dir hdir hrk hsteady
  ⟨A⟩

/-- **Arcs over a disc descend if they can be ranked so that of two points over one place that
on the arc of greater rank is the higher.** -/
theorem IsRimArcs.exists_descendingArcs (h : L.IsRimArcs c r comp lo hi) (hgen : L.IsGeneric)
    (hr : 0 < r) (hrim : L.HasCleanRim c r) (hleave : ∀ i, ∃ w, L.shadow i w ∉ roundDisc c r)
    (rk : Fin m → ℕ)
    (hrk : ∀ j j', ∀ s ∈ Icc (lo j) (hi j), ∀ u ∈ Icc (lo j') (hi j'),
      L.shadow (comp j) s = L.shadow (comp j') u →
        L.curve (comp j) s 2 < L.curve (comp j') u 2 → rk j < rk j') :
    Nonempty (L.DescendingArcs c r m) :=
  h.exists_descendingArcs_of_order hr hrim hleave rk (fun _ => 1) (fun _ => .inl rfl)
    (fun j j' s hs u hu e hz => .inl (hrk j j' s hs u hu e hz))
    fun _ _ _ => .inl (hgen.immersed _ _)

end Canon.Link

end
