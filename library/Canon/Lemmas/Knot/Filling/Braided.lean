/-
Counterclockwise transverse polygons with fillings as closures of quasipositive braids.
-/
import Canon.Lemmas.Braid.ConfLoop.HolonomyPerm
import Canon.Lemmas.Braid.MarkedFamily
import Canon.Lemmas.Knot.Filling.BraidedClosure
import Canon.Lemmas.Knot.Filling.BraidedVertex
import Canon.Lemmas.Knot.Filling.Path
import Canon.Lemmas.Knot.Polygon.BreakReps
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The braided end of a filling

A counterclockwise transverse polygon that has a filling is, up to transverse isotopy, the
closure of a quasipositive braid: the filling continued by rays is a branched covering of the
whole plane, whose monodromy over a large circle is the holonomy of the polygon.

* `Knot.Filling.IsFilling.isQuasipositive_of_holonomy`: the holonomy of the strands of a filled
  set of segments is quasipositive.
* `Knot.Filling.IsFilling.exists_isClosure`: the closure.
-/

open Topology PolyLink Filter Set Braid Function
open scoped Manifold ContDiff

noncomputable section

namespace Knot.Filling

variable {m : ℕ} {E : Set (R3 × R3)} {S : Set (ℂ × ℂ)} {r z : Fin (m + 1) → ℝ → ℝ}

/-- The projections of the vertices and of the branch points. -/
def specialPoints (S : Set (ℂ × ℂ)) (E : Set (R3 × R3)) : Set ℂ :=
  Prod.fst '' {x ∈ S | 0 < x.2.im ∧ ¬SheetAt S x Set.univ} ∪
    proj '' (Prod.fst '' E ∪ Prod.snd '' E)

theorem proj_drop (x : ℂ × ℂ) : proj (drop x) = x.1 := by
  apply Complex.ext <;> simp [proj]

theorem IsFilling.finite_specialPoints (hS : IsFilling E S) : (specialPoints S E).Finite :=
  (hS.finite_branch.image _).union
    (((hS.finite.image _).union (hS.finite.image _)).image _)

/-- The special points are below the filling. -/
theorem IsFilling.specialPoints_subset (hS : IsFilling E S) :
    specialPoints S E ⊆ Prod.fst '' S := by
  rintro v (⟨x, hx, rfl⟩ | ⟨X, ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩, rfl⟩)
  · exact ⟨x, hx.1, rfl⟩
  · exact ⟨lift e.1, hS.lift_mem (mem_carrier.2 ⟨e, he, left_mem_segment ℝ _ _⟩), rfl⟩
  · exact ⟨lift e.2, hS.lift_mem (mem_carrier.2 ⟨e, he, right_mem_segment ℝ _ _⟩), rfl⟩

/-- **Quasipositive holonomy.**  If counterclockwise segments with strands have a filling and
meet only at common ends, two at each, then the holonomy of the strands is quasipositive. -/
theorem IsFilling.isQuasipositive_of_holonomy (hS : IsFilling E S)
    (h : IsStrands (carrier E) r z) (hpos : ∀ e ∈ E, 0 < cross2 e.1 e.2)
    (hoff : ∀ X ∈ carrier E, proj X ≠ 0)
    (hopen : ∀ e ∈ E, ∀ e' ∈ E, ∀ X ∈ openSegment ℝ e.1 e.2, X ∈ segment ℝ e'.1 e'.2 → e' = e)
    (hvert : ∀ v ∈ Prod.fst '' E ∪ Prod.snd '' E, ∃ A B, (A, v) ∈ E ∧ (v, B) ∈ E ∧
      ∀ e ∈ E, v ∈ segment ℝ e.1 e.2 → e = (A, v) ∨ e = (v, B))
    {g : BraidGroup (m + 1)} (hg : Holonomy r z 0 (2 * Real.pi) g) : IsQuasipositive g := by
  set T := S ∪ rays (carrier E) with hT
  set V := specialPoints S E with hV
  have hTc : ∀ M, IsCompact (T ∩ {x | ‖x.1‖ ≤ M}) := hS.isCompact_union_rays hoff
  have hVf : V.Finite := hS.finite_specialPoints
  have hsheet : ∀ w ∈ Vᶜ, ∀ p ∈ fibre T w, SheetAt T (w, p) Set.univ := fun w hw p hp => by
    refine hS.sheetAt_union_rays h hpos hoff hopen hp (fun hpS him => ?_) fun _ e he => ?_
    · by_contra hns
      exact hw (Or.inl ⟨(w, p), ⟨hpS, him, hns⟩, rfl⟩)
    · constructor <;> intro heq <;> refine hw (Or.inr ⟨drop (w, p), ?_, proj_drop _⟩)
      · exact Or.inl ⟨e, he, heq.symm⟩
      · exact Or.inr ⟨e, he, heq.symm⟩
  -- a large circle
  obtain ⟨R₀, hR₀⟩ := isBounded_iff_forall_norm_le.1 hS.isCompact.isBounded
  set R := max R₀ 0 + 1 with hR
  have hR0 : 0 < R := by positivity
  have hSR : ∀ x ∈ S, ‖x.1‖ < R := fun x hx =>
    (norm_fst_le x).trans_lt ((hR₀ x hx).trans_lt ((le_max_left _ _).trans_lt (lt_add_one _)))
  have hVR : ∀ v ∈ V, ‖v‖ < R := fun v hv => by
    obtain ⟨x, hx, rfl⟩ := hS.specialPoints_subset hv
    exact hSR x hx
  have hrR : ∀ a θ, r a θ < R := fun a θ => by
    have h1 := hSR _ (hS.lift_mem ((h.mem_iff θ _ _ (h.radius_pos a θ)).2 ⟨a, rfl, rfl⟩))
    rwa [cyl_eq_drop, show (lift (drop (_, _))).1 = _ from proj_drop _, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (h.radius_pos a θ).le, Complex.norm_exp_ofReal_mul_I, mul_one] at h1
  set r' : Fin (m + 1) → ℝ → ℝ := fun a θ => Real.log (r a θ) - Real.log R with hr'
  have hr'c : ∀ a, Continuous (r' a) := fun a =>
    ((h.continuous_radius a).log fun θ => (h.radius_pos a θ).ne').sub continuous_const
  have hinj' : ∀ θ a b, r' a θ = r' b θ → z a θ = z b θ → a = b := fun θ a b h1 h2 =>
    h.injective θ a b (Real.log_injOn_pos (h.radius_pos a θ) (h.radius_pos b θ)
      (sub_left_inj.1 h1)) h2
  have hcirc : ∀ θ, range (fun a => (z a θ : ℂ) + r' a θ * Complex.I) =
      fibre T (circleMap 0 R θ) := fun θ => by
    set w := circleMap 0 R θ with hw
    have hwn : ‖w‖ = R := by rw [hw, norm_circleMap_zero, abs_of_pos hR0]
    have hw0 : w ≠ 0 := norm_pos_iff.1 (hwn ▸ hR0)
    have hray : ∀ a, rayPoint r z a θ w = (z a θ : ℂ) + r' a θ * Complex.I := fun a => by
      have hang : angleNear θ w = θ := by
        rw [hw, circleMap, zero_add]
        exact angleNear_of_polar θ hR0 (by simp [Real.pi_pos, Real.pi_pos.le])
      simp [rayPoint, hr', hang, hwn]
    ext p
    constructor
    · rintro ⟨a, rfl⟩
      refine Or.inr ((mem_rays_iff h θ hw0 _).2 ⟨?_, a, (hray a).symm⟩)
      simpa [hr'] using Real.log_le_log (h.radius_pos a θ) (hrR a θ).le
    · rintro (hp | hp)
      · exact absurd (hSR _ hp) (by simp [hwn])
      · obtain ⟨a, ha⟩ := ((mem_rays_iff h θ hw0 p).1 hp).2
        exact ⟨a, ((ha.trans (hray a))).symm⟩
  -- the family
  have hcard : ∀ w ∈ Vᶜ, ∃ k, ∃ N ∈ 𝓝 w, ∃ e : Fin k → ℂ → ℂ, (∀ a, ContinuousOn (e a) N) ∧
      ∀ x ∈ N, Injective (e · x) ∧ range (e · x) = fibre T x :=
    fun w hw => exists_sections hTc (hsheet w hw)
  have hncard : ∀ w ∈ Vᶜ, (fibre T w).ncard = m + 1 := fun w hw => by
    have hconn : IsConnected Vᶜ :=
      hVf.countable.isConnected_compl_of_one_lt_rank (by simp [Complex.rank_real_complex])
    have hR' : circleMap 0 R 0 ∈ Vᶜ := fun hv => (hVR _ hv).ne (by
      rw [norm_circleMap_zero, abs_of_pos hR0])
    have hloc : ∀ x ∈ Vᶜ, ContinuousWithinAt (fun y => (fibre T y).ncard) Vᶜ x := fun x hx => by
      obtain ⟨k, N, hN, e, -, he⟩ := hcard x hx
      refine (continuousWithinAt_const (b := k)).congr_of_eventuallyEq_of_mem ?_ hx
      filter_upwards [mem_nhdsWithin_of_mem_nhds hN] with y hy
      rw [← (he y hy).2, ncard_range_of_injective (he y hy).1, Nat.card_fin]
    rw [hconn.isPreconnected.constant hloc hw hR', ← hcirc 0, ncard_range_of_injective
      (fun a b hab => hinj' 0 a b (by simpa using congrArg Complex.im hab)
        (by simpa using congrArg Complex.re hab)), Nat.card_fin]
  have hE : IsPointFamily m (fibre T) Vᶜ := fun w hw => by
    obtain ⟨k, N, hN, e, hec, he⟩ := hcard w hw
    obtain rfl : k = m + 1 := by
      rw [← hncard w hw, ← (he w (mem_of_mem_nhds hN)).2,
        ncard_range_of_injective (he w (mem_of_mem_nhds hN)).1, Nat.card_fin]
    exact ⟨N, hN, e, fun a => (hec a).mono inter_subset_left, fun x hx => he x hx.1⟩
  -- the half twists
  have hturn : ∀ v, ∀ p ∈ fibre T v, HalfTurnAt T (v, p) := fun v p hp => by
    by_cases hreg : ((v, p) ∈ S → 0 < p.im → SheetAt S (v, p) Set.univ) ∧
        (p.im = 0 → ∀ e ∈ E, drop (v, p) ≠ e.1 ∧ drop (v, p) ≠ e.2)
    · exact (hS.sheetAt_union_rays h hpos hoff hopen hp hreg.1 hreg.2).halfTurnAt
    rcases not_and_or.1 hreg with hbr | hve
    · push Not at hbr
      obtain ⟨hpS, him, hns⟩ := hbr
      refine (((hS.inner _ hpS him).resolve_left hns).congr ?_).halfTurnAt
      filter_upwards [((by fun_prop : Continuous fun y : ℂ × ℂ => y.2.im)).continuousAt.eventually
        (lt_mem_nhds (show 0 < ((v, p) : ℂ × ℂ).2.im from him))] with y hy
      exact ⟨Or.inl, fun hy' => hy'.resolve_right fun hyR => absurd hyR.1 (not_le.2 hy)⟩
    · obtain ⟨h0, e, he, hX⟩ :
          p.im = 0 ∧ ∃ e ∈ E, drop (v, p) = e.1 ∨ drop (v, p) = e.2 := by
        push Not at hve
        obtain ⟨h0, e, he, h1⟩ := hve
        exact ⟨h0, e, he, or_iff_not_imp_left.2 h1⟩
      have hXV : drop (v, p) ∈ Prod.fst '' E ∪ Prod.snd '' E :=
        hX.imp (fun hX => ⟨e, he, hX.symm⟩) fun hX => ⟨e, he, hX.symm⟩
      obtain ⟨A, B, hA, hB, honly⟩ := hvert _ hXV
      rw [← lift_drop (x := (v, p)) h0]
      refine hS.halfTurnAt_vertex h hoff hA hB (hpos _ hA) (hpos _ hB) ?_
      have hclosed : IsClosed (carrier (E \ {(A, drop (v, p)), (drop (v, p), B)})) :=
        (isCompact_carrier hS.finite.sdiff).isClosed
      have hnot : drop (v, p) ∉ carrier (E \ {(A, drop (v, p)), (drop (v, p), B)}) := fun hm => by
        obtain ⟨e', he', hm'⟩ := mem_carrier.1 hm
        exact he'.2 (honly e' he'.1 hm')
      filter_upwards [hclosed.isOpen_compl.mem_nhds hnot] with Y hY hYc
      obtain ⟨e', he', hY'⟩ := mem_carrier.1 hYc
      by_cases hm : e' ∈ ({(A, drop (v, p)), (drop (v, p), B)} : Set (R3 × R3))
      · rcases hm with rfl | rfl
        · exact Or.inl hY'
        · exact Or.inr hY'
      · exact (hY (mem_carrier.2 ⟨e', ⟨he', hm⟩, hY'⟩)).elim
  have hloc : ∀ v ∈ V, IsHalfTwistsAt m (fibre T) v := fun v _ =>
    isHalfTwistsAt_of_halfTurnAt hTc hVf hE (hturn v)
  -- the circle and the polygon
  obtain ⟨g', hg'⟩ := exists_holonomy_add hr'c h.continuous_height (fun θ a b hab => by
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    exact hab (hinj' θ a b hcon.1 hcon.2)) 0
  rw [zero_add] at hg'
  have hq : IsQuasipositive g' := hE.isQuasipositive_circleMap hVf hloc hR0 hVR
    (fun a => (hr'c a).continuousOn) (fun a => (h.continuous_height a).continuousOn)
    (fun θ _ => hinj' θ) (fun θ _ => hcirc θ) hg'
  obtain ⟨τ, hτ⟩ := h.exists_perm_add_two_pi
  refine hq.of_isConj (Holonomy.isConj_of_family
    (R := fun u a θ => (1 - u) * r a θ + u * r' a θ) (Z := fun _ a θ => z a θ) (π := τ)
    (fun a => ((continuous_const.sub continuous_fst).mul
      ((h.continuous_radius a).comp continuous_snd)).add
        (continuous_fst.mul ((hr'c a).comp continuous_snd)))
    (fun a => (h.continuous_height a).comp continuous_snd) (fun u hu θ _ a b hab => ?_)
    (fun u _ a => ?_) (fun u _ a => ?_) (by simpa using hg) (by simpa using hg'))
  · by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    refine hab (h.injective θ a b ?_ hcon.2)
    have hmono : ∀ {x y : ℝ}, 0 < x → x < y →
        (1 - u) * x + u * (Real.log x - Real.log R) <
          (1 - u) * y + u * (Real.log y - Real.log R) := fun {x y} hx hxy => by
      have hlog := Real.log_lt_log hx hxy
      rcases hu.1.eq_or_lt with h0 | h0
      · rw [← h0]
        linarith
      · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hxy.le (sub_nonneg.2 hu.2))
          (mul_lt_mul_of_pos_left (by linarith) h0)
    rcases lt_trichotomy (r a θ) (r b θ) with hlt | heq | hlt
    · exact absurd hcon.1 (hmono (h.radius_pos a θ) hlt).ne
    · exact heq
    · exact absurd hcon.1 (hmono (h.radius_pos b θ) hlt).ne'
  · have h1 := (hτ a 0).1
    rw [zero_add] at h1
    simp only [hr', h1]
  · have h1 := (hτ a 0).2
    rw [zero_add] at h1
    exact h1

variable {n : ℕ} {B : Fin n → Set ℝ} {γ μ C : ℝ} {q : Fin n → ℝ → R3}

/-- A point of an edge is the value at a parameter of its gap. -/
theorem exists_apply_eq (h : IsTransPath B γ μ C q) {i : Fin n} {a b : ℝ} (hg : IsGap (B i) a b)
    {X : R3} (hX : X ∈ segment ℝ (q i a) (q i b)) : ∃ t ∈ Icc a b, q i t = X := by
  obtain ⟨s, hs0, hs1, rfl⟩ := mem_segment_iff.1 hX
  have hd := sub_pos.2 hg.2.2.1
  refine ⟨a + s * (b - a), ⟨by nlinarith, by nlinarith⟩, ?_⟩
  rw [h.apply_of_gap hg ⟨by nlinarith, by nlinarith⟩, add_sub_cancel_left, mul_div_assoc,
    div_self hd.ne', mul_one]

/-- A gap with a point of an edge in it, moved next to a given parameter. -/
theorem exists_gap_of_mem_segment (h : IsTransPath B γ μ C q)
    (hinj : ∀ i j s t, q i s = q j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    {i : Fin n} {s : ℝ}
    {e : R3 × R3} (he : e ∈ pathEdges B q) (hs : q i s ∈ segment ℝ e.1 e.2) :
    ∃ a b, IsGap (B i) a b ∧ s ∈ Icc a b ∧ e = (q i a, q i b) := by
  obtain ⟨j, c, d, hg, rfl⟩ := he
  obtain ⟨t, ht, hqt⟩ := exists_apply_eq h hg hs
  obtain ⟨rfl, k, hk⟩ := hinj i j s t hqt.symm
  refine ⟨_, _, hg.shift (h.breaks i) k, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
  simp only [(h.periodic i).int_mul k _]

/-- The edges of an injective polygon meet only at their ends. -/
theorem eq_of_mem_openSegment_pathEdges (h : IsTransPath B γ μ C q)
    (hinj : ∀ i j s t, q i s = q j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) {e e' : R3 × R3}
    (he : e ∈ pathEdges B q) (he' : e' ∈ pathEdges B q) {X : R3}
    (hX : X ∈ openSegment ℝ e.1 e.2) (hX' : X ∈ segment ℝ e'.1 e'.2) : e' = e := by
  obtain ⟨i, a, b, hg, rfl⟩ := he
  obtain ⟨t, ht0, ht1, rfl⟩ := mem_openSegment_iff.1 hX
  have hd := sub_pos.2 hg.2.2.1
  have hs : a + t * (b - a) ∈ Ioo a b := ⟨by nlinarith, by nlinarith⟩
  have hq : q i (a + t * (b - a)) = q i a + t • (q i b - q i a) := by
    rw [h.apply_of_gap hg (Ioo_subset_Icc_self hs), add_sub_cancel_left, mul_div_assoc,
      div_self hd.ne', mul_one]
  rw [← hq] at hX'
  obtain ⟨c, d, hg', hs', rfl⟩ := exists_gap_of_mem_segment h hinj he' hX'
  rcases hg.eq_or_eq hg' (Ioo_subset_Icc_self hs) hs' with ⟨rfl, rfl⟩ | ⟨e1, -⟩ | ⟨e1, -⟩
  · rfl
  · exact absurd e1 hs.2.ne
  · exact absurd e1 hs.1.ne'

/-- Two edges meet at every end of an edge of an injective polygon. -/
theorem exists_two_pathEdges (h : IsTransPath B γ μ C q)
    (hinj : ∀ i j s t, q i s = q j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) {v : R3}
    (hv : v ∈ Prod.fst '' pathEdges B q ∪ Prod.snd '' pathEdges B q) :
    ∃ A C', (A, v) ∈ pathEdges B q ∧ (v, C') ∈ pathEdges B q ∧
      ∀ e ∈ pathEdges B q, v ∈ segment ℝ e.1 e.2 → e = (A, v) ∨ e = (v, C') := by
  obtain ⟨i, b, hb, rfl⟩ : ∃ i, ∃ b ∈ B i, q i b = v := by
    rcases hv with ⟨e, ⟨i, a, b, hg, rfl⟩, rfl⟩ | ⟨e, ⟨i, a, b, hg, rfl⟩, rfl⟩
    · exact ⟨i, a, hg.1, rfl⟩
    · exact ⟨i, b, hg.2.1, rfl⟩
  have hB := h.breaks i
  obtain ⟨a, ha, hab, hmax⟩ := hB.exists_prev (b - γ / 2)
  have hga : IsGap (B i) a b := by
    refine ⟨ha, hb, by linarith [hB.pos], eq_empty_iff_forall_notMem.2 fun y hy => ?_⟩
    obtain ⟨⟨h1, h2⟩, hyB⟩ := hy
    rcases le_or_gt y (b - γ / 2) with h3 | h3
    · linarith [hmax y hyB h3]
    · linarith [hB.gap y hyB b hb h2, hB.pos]
  obtain ⟨b', c, hgc, hb'b, hbc⟩ := hB.exists_gap b
  obtain rfl : b' = b := hb'b.eq_or_lt.resolve_right fun hlt => hgc.notMem hb hlt hbc
  refine ⟨q i a, q i c, ⟨i, a, b', hga, rfl⟩, ⟨i, b', c, hgc, rfl⟩, fun e he hm => ?_⟩
  obtain ⟨a₁, b₁, hg₁, hs₁, rfl⟩ := exists_gap_of_mem_segment h hinj he hm
  rcases hs₁.1.eq_or_lt with h1 | h1
  · subst h1
    exact Or.inr (by rw [hgc.eq_of_left hg₁])
  rcases hs₁.2.eq_or_lt with h2 | h2
  · subst h2
    exact Or.inl (by rw [hga.eq_of_right hg₁])
  · exact (hg₁.notMem hb h1 h2).elim

/-- A counterclockwise segment avoids the axis. -/
theorem proj_ne_zero_of_mem_segment {A A' X : R3} (hc : 0 < cross2 A A')
    (hX : X ∈ segment ℝ A A') : proj X ≠ 0 := by
  obtain ⟨s, -, -, rfl⟩ := mem_segment_iff.1 hX
  intro h0
  have h1 : A 0 + s * (A' 0 - A 0) = 0 := by simpa [proj] using congrArg Complex.re h0
  have h2 : A 1 + s * (A' 1 - A 1) = 0 := by simpa [proj] using congrArg Complex.im h0
  simp only [cross2] at hc
  have h3 : s * (A 0 * A' 1 - A 1 * A' 0) = 0 := by linear_combination A 0 * h2 - A 1 * h1
  obtain rfl : s = 0 := (mul_eq_zero.1 h3).resolve_right hc.ne'
  simp only [zero_mul, add_zero] at h1 h2
  simp [h1, h2] at hc

/-- **The braided end.**  A counterclockwise transverse polygon with a filling gives, up to
transverse isotopy, the closure of a quasipositive braid. -/
theorem IsFilling.exists_isClosure (h : IsTransPath B γ μ C q)
    (hinj : ∀ i j s t, q i s = q j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hpos : ∀ i a b, IsGap (B i) a b → 0 < cross2 (q i a) (q i b)) (hn : 0 < n)
    (hS : IsFilling (pathEdges B q) S) {L : Link (𝓡 3) R3 n} (hL : NearTransverseIso q L) :
    ∃ (N : ℕ) (β : BraidGroup N), 1 ≤ N ∧ IsQuasipositive β ∧ IsClosure β L := by
  classical
  have hw := h.isWinding hinj hpos
  obtain ⟨d, Θ, hΘ⟩ := hw.exists_isAngle
  have : Nonempty (Σ c, Fin (d c)) := ⟨⟨⟨0, hn⟩, ⟨0, hΘ.winding_pos _⟩⟩⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero
    (Fintype.card_pos (α := Σ c, Fin (d c))).ne'
  set e := Fintype.equivFinOfCardEq hm with he
  have hstr := hΘ.isStrands hw e
  rw [← carrier_pathEdges h] at hstr
  obtain ⟨g, hg⟩ := hstr.exists_holonomy 0
  rw [zero_add] at hg
  have hpos' : ∀ e ∈ pathEdges B q, 0 < cross2 e.1 e.2 := by
    rintro _ ⟨i, a, b, hgap, rfl⟩
    exact hpos i a b hgap
  refine ⟨m + 1, g, Nat.le_add_left 1 m, hS.isQuasipositive_of_holonomy hstr hpos'
    (fun X hX => ?_) (fun e he e' he' X hX hX' => eq_of_mem_openSegment_pathEdges h hinj he he'
      hX hX') (fun v hv => exists_two_pathEdges h hinj hv) hg,
    h.isClosure_of_isHolonomyOf hinj hpos hn hL ⟨d, Θ, e, hΘ, hg⟩⟩
  obtain ⟨e', he', hX'⟩ := mem_carrier.1 hX
  exact proj_ne_zero_of_mem_segment (hpos' e' he') hX'

end Knot.Filling
