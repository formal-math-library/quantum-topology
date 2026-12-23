/-
Two parallel circles of the flat three-torus joined by two parallel arcs: every surface meets
them an even number of times.
-/
import Canon.AlgebraicTopology.InstantonFloer.Singular.Category
import Canon.Lemmas.GaugeAnalysis.SurfaceParity
import Canon.Lemmas.InstantonFloer.TorusWink
import Mathlib.Analysis.Convex.Contractible

/-!
# Two circles joined by two arcs

In the flat three-torus take the circles `q₁ = 0, q₂ = 0` and `q₁ = 1/2, q₂ = 0` and the two
straight arcs from one to the other at `q₀ = 0` and `q₀ = 1/4`.  The circles are parallel and the
arcs bound a rectangle with pieces of the circles, so a closed surface transverse to the circles
meets them an even number of times, and one that misses them meets the arcs an even number of
times.  The torus `q₁ = 1/4` misses the circles and crosses both arcs; the torus `q₁ = 1/4 + 2 q₀`
crosses one arc and runs through the circles.

## Main definitions

* `GaugeAnalysis.EvenCrossings.arcs`: the two arcs.

## Main results

* `GaugeAnalysis.EvenCrossings.isLinkLocus_arcs`: they are a curve with ends on the circles.
* `GaugeAnalysis.EvenCrossings.even_card_link`, `even_card_arcs`: the two parities.
* `GaugeAnalysis.EvenCrossings.exists_surface_two`, `exists_surface_one`: the two tori.
-/

open Set Filter Topology InstantonFloer InstantonFloer.TorusSlice GaugeAnalysis.SurfaceParity
open scoped Manifold ContDiff
open Manifold (FlatTorus)
open Manifold.FlatTorus (proj lift proj_lift continuous_proj)
open InstantonFloer.TorusWink

noncomputable section

namespace GaugeAnalysis.EvenCrossings

/-- The arcs `q₂ = 0, 0 ≤ q₁ ≤ 1/2` at `q₀ = 0` and at `q₀ = 1/4`. -/
def arcs : Set (FlatTorus 3) :=
  {q : FlatTorus 3 | (q 0 = 0 ∨ q 0 = ((1 / 4 : ℝ) : AddCircle (1 : ℝ))) ∧ q 2 = 0 ∧
    ∃ s ∈ Icc (0 : ℝ) (1 / 2), q 1 = (s : AddCircle (1 : ℝ))}

/-- The points of the two arcs. -/
theorem mem_arcs_iff {x : FlatTorus 3} :
    x ∈ arcs ↔ ∃ t, (t = 0 ∨ t = 1 / 4) ∧ ∃ s ∈ Icc (0 : ℝ) (1 / 2), x = proj (pt t s) := by
  constructor
  · rintro ⟨h0, h2, s, hs, h1⟩
    rcases h0 with h0 | h0
    · refine ⟨0, Or.inl rfl, s, hs, funext fun i => ?_⟩
      fin_cases i
      exacts [h0, h1, h2]
    · refine ⟨1 / 4, Or.inr rfl, s, hs, funext fun i => ?_⟩
      fin_cases i
      exacts [h0, h1, h2]
  · rintro ⟨t, rfl | rfl, s, hs, rfl⟩
    exacts [⟨Or.inl rfl, rfl, s, hs, rfl⟩, ⟨Or.inr rfl, rfl, s, hs, rfl⟩]

/-- The point of the plane `q₂ = 0`. -/
theorem continuous_pt_prod : Continuous fun p : ℝ × ℝ => pt p.1 p.2 := by
  have h : Continuous fun p : ℝ × ℝ => (![p.1, p.2, 0] : Fin 3 → ℝ) :=
    continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop
  exact (PiLp.continuous_toLp 2 _).comp h

/-- The two arcs are closed. -/
theorem isClosed_arcs : IsClosed arcs := by
  have h : arcs = (fun p : ℝ × ℝ => (proj (pt p.1 p.2) : FlatTorus 3)) ''
      (({0, 1 / 4} : Set ℝ) ×ˢ Icc (0 : ℝ) (1 / 2)) := by
    ext x
    rw [mem_arcs_iff]
    constructor
    · rintro ⟨t, ht, s, hs, rfl⟩
      exact ⟨(t, s), ⟨ht, hs⟩, rfl⟩
    · rintro ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩
      exact ⟨t, ht, s, hs, rfl⟩
  rw [h]
  exact (((toFinite _).isCompact.prod isCompact_Icc).image
    (continuous_proj.comp continuous_pt_prod)).isClosed

/-- Near a point of an arc the arcs are that segment. -/
theorem proj_mem_arcs_iff {w : EuclideanSpace ℝ (Fin 3)} {t s : ℝ} (ht : t = 0 ∨ t = 1 / 4)
    (hs : s ∈ Icc (0 : ℝ) (1 / 2)) (h0 : |w 0 - t| < 1 / 8) (h1 : |w 1 - s| < 1 / 4)
    (h2 : |w 2| < 1) :
    (proj w : FlatTorus 3) ∈ arcs ↔ w 0 = t ∧ w 2 = 0 ∧ 0 ≤ w 1 ∧ w 1 ≤ 1 / 2 := by
  change ((w 0 : AddCircle (1 : ℝ)) = 0 ∨
      (w 0 : AddCircle (1 : ℝ)) = ((1 / 4 : ℝ) : AddCircle (1 : ℝ))) ∧
    (w 2 : AddCircle (1 : ℝ)) = 0 ∧
    (∃ r ∈ Icc (0 : ℝ) (1 / 2), (w 1 : AddCircle (1 : ℝ)) = (r : AddCircle (1 : ℝ))) ↔ _
  rw [abs_lt] at h0 h1
  rw [coe_eq_zero_iff h2]
  refine and_congr ?_ (and_congr_right fun _ => ?_)
  · rcases ht with rfl | rfl <;>
      rw [coe_eq_zero_iff (abs_lt.2 ⟨by linarith, by linarith⟩),
        coe_eq_coe_iff (abs_lt.2 ⟨by linarith, by linarith⟩)]
    · exact ⟨fun h => h.resolve_right fun h' => by linarith, Or.inl⟩
    · exact ⟨fun h => h.resolve_left fun h' => by linarith, Or.inr⟩
  · constructor
    · rintro ⟨r, hr, hwr⟩
      rw [(coe_eq_coe_iff (abs_lt.2
        ⟨by linarith [hs.1, hr.2], by linarith [hs.2, hr.1]⟩)).1 hwr]
      exact hr
    · exact fun h => ⟨w 1, h, rfl⟩

/-- An arc meets the circles only at its ends. -/
theorem proj_pt_mem_link_iff' (t : ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) (1 / 2)) :
    (proj (pt t s) : FlatTorus 3) ∈ TorusWink.link ↔ s = 0 ∨ s = 1 / 2 := by
  rw [proj_mem_link_iff]
  simp only [pt_apply_one, pt_apply_two]
  rw [coe_eq_zero_iff (abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩),
    coe_eq_coe_iff (abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩)]
  simp

/-- The two arcs are a curve with its ends on the two circles. -/
theorem isLinkLocus_arcs : IsLinkLocus TorusWink.link arcs := by
  refine ⟨isClosed_arcs, ?_, ?_⟩
  · rintro x ⟨hx, hxl⟩
    obtain ⟨t, ht, s, hs, rfl⟩ := mem_arcs_iff.1 hx
    have hs0 : 0 < s :=
      lt_of_le_of_ne hs.1 fun h => hxl ((proj_pt_mem_link_iff' t hs).2 (Or.inl h.symm))
    have hs1 : s < 1 / 2 :=
      lt_of_le_of_ne hs.2 fun h => hxl ((proj_pt_mem_link_iff' t hs).2 (Or.inr h))
    obtain ⟨φ, hφ, hxφ, h⟩ := exists_chart_at t s
      (lt_min (lt_min hs0 (by linarith : 0 < 1 / 2 - s)) (by norm_num : (0 : ℝ) < 1 / 8))
      Manifold.exchangeZeroOne
    refine ⟨φ, hφ, hxφ, fun y hy => ?_⟩
    obtain ⟨w, rfl, hw0, hw1, hw2, hφw⟩ := h y hy
    have hle := min_le_right (min s (1 / 2 - s)) (1 / 8)
    have hle1 := (min_le_left (min s (1 / 2 - s)) (1 / 8)).trans (min_le_left _ _)
    have hle2 := (min_le_left (min s (1 / 2 - s)) (1 / 8)).trans (min_le_right _ _)
    rw [proj_mem_arcs_iff ht hs (hw0.trans_le hle) (hw1.trans_le (hle.trans (by norm_num)))
      (hw2.trans_le (hle.trans (by norm_num))), hφw]
    rw [abs_lt] at hw1
    simp only [Manifold.exchangeZeroOne_apply_one, Manifold.exchangeZeroOne_apply_two,
      PiLp.sub_apply, pt_apply_zero, pt_apply_two, sub_zero, sub_eq_zero]
    exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, by linarith, by linarith⟩⟩
  · rintro x ⟨hx, hxl⟩
    obtain ⟨t, ht, s, hs, rfl⟩ := mem_arcs_iff.1 hx
    rcases (proj_pt_mem_link_iff' t hs).1 hxl with rfl | rfl
    · obtain ⟨φ, hφ, hxφ, h⟩ := exists_chart_at t 0 (by norm_num : (0 : ℝ) < 1 / 8)
        (ContinuousLinearEquiv.refl ℝ _)
      refine ⟨φ, hφ, hxφ, fun y hy => ?_⟩
      obtain ⟨w, rfl, hw0, hw1, hw2, hφw⟩ := h y hy
      rw [proj_mem_link_iff_zero (by simpa using hw1.trans (by norm_num : (1 / 8 : ℝ) < 1 / 2))
          (hw2.trans (by norm_num)),
        proj_mem_arcs_iff ht hs hw0 (hw1.trans (by norm_num)) (hw2.trans (by norm_num)), hφw]
      rw [sub_zero, abs_lt] at hw1
      simp only [ContinuousLinearEquiv.refl_apply, PiLp.sub_apply, pt_apply_zero, pt_apply_one,
        pt_apply_two, sub_zero, sub_eq_zero]
      exact ⟨trivial, fun h => ⟨h.1, h.2.1, h.2.2.1⟩,
        fun h => ⟨h.1, h.2.1, h.2.2, by linarith⟩⟩
    · obtain ⟨φ, hφ, hxφ, h⟩ := exists_chart_at t (1 / 2) (by norm_num : (0 : ℝ) < 1 / 8)
        Manifold.flipOne
      refine ⟨φ, hφ, hxφ, fun y hy => ?_⟩
      obtain ⟨w, rfl, hw0, hw1, hw2, hφw⟩ := h y hy
      rw [proj_mem_link_iff_half (hw1.trans (by norm_num)) (hw2.trans (by norm_num)),
        proj_mem_arcs_iff ht hs hw0 (hw1.trans (by norm_num)) (hw2.trans (by norm_num)), hφw]
      rw [abs_lt] at hw1
      simp only [Manifold.flipOne_apply_zero, Manifold.flipOne_apply_one,
        Manifold.flipOne_apply_two, PiLp.sub_apply, pt_apply_zero, pt_apply_one, pt_apply_two,
        sub_zero, sub_eq_zero]
      refine ⟨⟨fun h => ⟨by linarith [h.1], h.2⟩, fun h => ⟨by linarith [h.1], h.2⟩⟩,
        fun h => ⟨h.1, h.2.1, by linarith [h.2.2.2]⟩,
        fun h => ⟨h.1, h.2.1, by linarith, by linarith [h.2.2]⟩⟩

variable {Y : Type} [TopologicalSpace Y]

/-- Two signs that both products confirm make an even sum. -/
theorem even_add_of_pos {m n : ℕ} {u v : ℝ} (hu : 0 < (-1 : ℝ) ^ m * u)
    (hv : 0 < (-1 : ℝ) ^ n * v) (huv : 0 < u * v) : Even (m + n) := by
  rcases Nat.even_or_odd (m + n) with he | ho
  · exact he
  · exfalso
    have h := mul_pos hu hv
    rw [mul_mul_mul_comm, ← pow_add, ho.neg_one_pow] at h
    linarith

/-- **A surface meets the two parallel circles an even number of times.** -/
theorem even_card_link [T2Space Y] (e : C(FlatTorus 3, Y)) (he : Function.Injective e)
    {S : Set Y} {F : Finset S} (h : IsTransverseSurface (e '' TorusWink.link) S F) :
    Even F.card := by
  classical
  obtain ⟨hScomp, -, -, c, hc, h0, hC⟩ := h
  obtain ⟨f, hfS, hf⟩ := exists_sideMap hScomp hc h0
  let P : C(ℝ × ℝ, Y) :=
    e.comp ⟨fun p => proj (pt p.1 p.2), continuous_proj.comp continuous_pt_prod⟩
  obtain ⟨Γ, hΓ⟩ := exists_side f P
  -- a start of the two circles off the surface
  have hmem : ∀ x : S, (x : Y) ∈ e '' TorusWink.link → x ∈ F := fun x hx => by
    have h : (x, (0 : ℝ)) ∈ c ⁻¹' (e '' TorusWink.link) := by rwa [mem_preimage, h0]
    rw [hC] at h
    exact h.1
  have hrow : ∀ s : ℝ, s = 0 ∨ s = 1 / 2 → ∀ t, P (t, s) ∈ e '' TorusWink.link := fun s hs t =>
    ⟨_, proj_mem_link_iff.2 ⟨by rcases hs with rfl | rfl <;> simp, by simp⟩, rfl⟩
  have hinj : ∀ (s a : ℝ), InjOn (fun t => P (t, s)) (Ioo a (a + 1)) := by
    intro s a t ht t' ht' hh
    exact (coe_eq_coe_iff (abs_lt.2 ⟨by linarith [ht.1, ht'.2], by linarith [ht.2, ht'.1]⟩)).1
      (congrFun (he hh) 0)
  have hbad : ∀ s : ℝ, s = 0 ∨ s = 1 / 2 → {t ∈ Ioo (0 : ℝ) 1 | P (t, s) ∈ S}.Finite := by
    intro s hs
    refine Set.Finite.of_finite_image (f := fun t => P (t, s))
      ((F.finite_toSet.image Subtype.val).subset ?_)
      ((hinj s 0).mono fun t ht => by simpa using ht.1)
    rintro _ ⟨t, ⟨-, hS⟩, rfl⟩
    exact ⟨⟨_, hS⟩, hmem ⟨_, hS⟩ (hrow s hs t), rfl⟩
  obtain ⟨t₀, ht₀, hnot⟩ := ((Ioo_infinite (zero_lt_one (α := ℝ))).sdiff
    ((hbad 0 (Or.inl rfl)).union (hbad _ (Or.inr rfl)))).nonempty
  have hoff : ∀ s : ℝ, s = 0 ∨ s = 1 / 2 → P (t₀, s) ∉ S ∧ P (t₀ + 1, s) ∉ S := by
    intro s hs
    have h1 : P (t₀, s) ∉ S := fun hS => hnot (by
      rcases hs with rfl | rfl
      exacts [Or.inl ⟨ht₀, hS⟩, Or.inr ⟨ht₀, hS⟩])
    refine ⟨h1, ?_⟩
    rwa [show P (t₀ + 1, s) = P (t₀, s) from congrArg e (funext fun i => by
      fin_cases i
      · show ((t₀ + 1 : ℝ) : AddCircle (1 : ℝ)) = (t₀ : AddCircle (1 : ℝ))
        rw [AddCircle.coe_add, AddCircle.coe_period, add_zero]
      · rfl
      · rfl)]
  -- the lift grows by one number of turns along both
  obtain ⟨k, hk⟩ := exists_int_eq (isPreconnected_univ (α := ℝ × ℝ))
    (D := fun p => (Γ (p.1 + 1, p.2) - Γ p) / (2 * Real.pi)) (by fun_prop) fun p _ => by
    have hp : P (p.1 + 1, p.2) = P p := congrArg e (funext fun i => by
      fin_cases i
      · show ((p.1 + 1 : ℝ) : AddCircle (1 : ℝ)) = (p.1 : AddCircle (1 : ℝ))
        rw [AddCircle.coe_add, AddCircle.coe_period, add_zero]
      · rfl
      · rfl)
    obtain ⟨j, hj⟩ := Circle.exp_eq_exp.1 ((hΓ (p.1 + 1, p.2)).trans
      ((congrArg f hp).trans (hΓ p).symm))
    refine ⟨j, ?_⟩
    simp only [hj]
    field_simp
    ring
  have hturn : ∀ s, Real.cos (Γ (t₀ + 1, s) / 2) = (-1 : ℝ) ^ k * Real.cos (Γ (t₀, s) / 2) := by
    intro s
    rw [← cos_half_add_int_mul]
    have := hk (t₀, s) (mem_univ _)
    field_simp at this
    congr 2
    linarith
  have hcross : ∀ s : ℝ, s = 0 ∨ s = 1 / 2 → ∃ F' : Finset S,
      (∀ x : S, x ∈ F' ↔ x ∈ F ∧ (x : Y) ∈ (fun t => P (t, s)) '' Icc t₀ (t₀ + 1)) ∧
      0 < (-1 : ℝ) ^ F'.card *
        (Real.cos (Γ (t₀, s) / 2) * Real.cos (Γ (t₀ + 1, s) / 2)) := fun s hs =>
    exists_crossings hc h0 hC hfS hf (g := fun t => P (t, s)) (by fun_prop)
      (Γ := fun t => Γ (t, s)) (by fun_prop) (fun t => hΓ _) (by linarith) (hoff s hs).1
      (hoff s hs).2 (fun t _ => hrow s hs t) (hinj s t₀)
  obtain ⟨F₀, hF₀, hpos₀⟩ := hcross 0 (Or.inl rfl)
  obtain ⟨F₁, hF₁, hpos₁⟩ := hcross _ (Or.inr rfl)
  have hsplit : F = F₀ ∪ F₁ := by
    ext x
    rw [Finset.mem_union, hF₀, hF₁]
    refine ⟨fun hx => ?_, fun h => h.elim And.left And.left⟩
    have hxC : (x : Y) ∈ e '' TorusWink.link := by
      have : (x, (0 : ℝ)) ∈ c ⁻¹' (e '' TorusWink.link) := by rw [hC]; exact ⟨hx, trivial⟩
      rwa [mem_preimage, h0] at this
    obtain ⟨q, hq, hqe⟩ := hxC
    obtain ⟨τ, hτ, hτq⟩ : ∃ τ ∈ Icc t₀ (t₀ + 1), (τ : AddCircle (1 : ℝ)) = q 0 := by
      refine ⟨(AddCircle.equivIco 1 t₀ (q 0)).1,
        Ico_subset_Icc_self (AddCircle.equivIco 1 t₀ (q 0)).2, ?_⟩
      exact (AddCircle.equivIco 1 t₀).symm_apply_apply (q 0)
    rcases hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine Or.inl ⟨hx, τ, hτ, (congrArg e ?_).trans hqe⟩
      funext i
      fin_cases i
      exacts [hτq, h1.symm, h2.symm]
    · refine Or.inr ⟨hx, τ, hτ, (congrArg e ?_).trans hqe⟩
      funext i
      fin_cases i
      exacts [hτq, h1.symm, h2.symm]
  have hdisj : Disjoint F₀ F₁ := Finset.disjoint_left.2 fun x h₀ h₁ => by
    obtain ⟨a, -, hax⟩ := ((hF₀ x).1 h₀).2
    obtain ⟨b, -, hbx⟩ := ((hF₁ x).1 h₁).2
    have := (coe_eq_coe_iff (show |(0 : ℝ) - 1 / 2| < 1 by norm_num)).1
      (congrFun (he (hax.trans hbx.symm)) 1)
    norm_num at this
  rw [hsplit, Finset.card_union_of_disjoint hdisj]
  have hne : ∀ s : ℝ, s = 0 ∨ s = 1 / 2 → Real.cos (Γ (t₀, s) / 2) ≠ 0 := fun s hs h =>
    (hoff s hs).1 ((hfS _).1 ((hΓ _).symm.trans ((cos_half_eq_zero_iff _).1 h)))
  refine even_add_of_pos hpos₀ hpos₁ ?_
  rw [hturn, hturn]
  have := mul_pos (sq_pos_iff.2 (hne 0 (Or.inl rfl))) (sq_pos_iff.2 (hne _ (Or.inr rfl)))
  have hkk : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
    rw [← zpow_add₀ (by norm_num), (Even.add_self k).neg_one_zpow]
  calc (0 : ℝ) < _ := this
    _ = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) *
        (Real.cos (Γ (t₀, 0) / 2) ^ 2 * Real.cos (Γ (t₀, 1 / 2) / 2) ^ 2) := by rw [hkk, one_mul]
    _ = _ := by ring

/-- **A surface off the two circles meets the two arcs an even number of times.** -/
theorem even_card_arcs [T2Space Y] (e : C(FlatTorus 3, Y)) (he : Function.Injective e)
    {S C : Set Y} {G : Finset S} (h : IsTransverseSurface C S G) (hC' : e '' arcs ⊆ C)
    (hG : ∀ x ∈ G, (x : Y) ∈ e '' arcs) (hK : Disjoint S (e '' TorusWink.link)) :
    Even G.card := by
  classical
  obtain ⟨hScomp, -, -, c, hc, h0, hC⟩ := h
  obtain ⟨f, hfS, hf⟩ := exists_sideMap hScomp hc h0
  let P : C(ℝ × ℝ, Y) :=
    e.comp ⟨fun p => proj (pt p.1 p.2), continuous_proj.comp continuous_pt_prod⟩
  obtain ⟨Γ, hΓ⟩ := exists_side f P
  have hrow : ∀ s : ℝ, s = 0 ∨ s = 1 / 2 → ∀ t, P (t, s) ∉ S := fun s hs t hS =>
    disjoint_left.1 hK hS
      ⟨_, proj_mem_link_iff.2 ⟨by rcases hs with rfl | rfl <;> simp, by simp⟩, rfl⟩
  have hcross : ∀ t : ℝ, t = 0 ∨ t = 1 / 4 → ∃ F' : Finset S,
      (∀ x : S, x ∈ F' ↔ x ∈ G ∧ (x : Y) ∈ (fun s => P (t, s)) '' Icc 0 (1 / 2)) ∧
      0 < (-1 : ℝ) ^ F'.card * (Real.cos (Γ (t, 0) / 2) * Real.cos (Γ (t, 1 / 2) / 2)) :=
    fun t ht => exists_crossings hc h0 hC hfS hf (g := fun s => P (t, s)) (by fun_prop)
      (Γ := fun s => Γ (t, s)) (by fun_prop) (fun s => hΓ _) (by norm_num)
      (hrow 0 (Or.inl rfl) t) (hrow _ (Or.inr rfl) t)
      (fun s hs => hC' ⟨_, mem_arcs_iff.2 ⟨t, ht, s, hs, rfl⟩, rfl⟩)
      fun s hs s' hs' hh => (coe_eq_coe_iff (abs_lt.2
        ⟨by linarith [hs.1, hs'.2], by linarith [hs.2, hs'.1]⟩)).1 (congrFun (he hh) 1)
  obtain ⟨G₀, hG₀, hpos₀⟩ := hcross 0 (Or.inl rfl)
  obtain ⟨G₁, hG₁, hpos₁⟩ := hcross _ (Or.inr rfl)
  have hsplit : G = G₀ ∪ G₁ := by
    ext x
    rw [Finset.mem_union, hG₀, hG₁]
    refine ⟨fun hx => ?_, fun h => h.elim And.left And.left⟩
    obtain ⟨q, hq, hqe⟩ := hG x hx
    obtain ⟨t, rfl | rfl, s, hs, rfl⟩ := mem_arcs_iff.1 hq
    exacts [Or.inl ⟨hx, s, hs, hqe⟩, Or.inr ⟨hx, s, hs, hqe⟩]
  have hdisj : Disjoint G₀ G₁ := Finset.disjoint_left.2 fun x h₀ h₁ => by
    obtain ⟨a, -, hax⟩ := ((hG₀ x).1 h₀).2
    obtain ⟨b, -, hbx⟩ := ((hG₁ x).1 h₁).2
    have := (coe_eq_coe_iff (show |(0 : ℝ) - 1 / 4| < 1 by norm_num)).1
      (congrFun (he (hax.trans hbx.symm)) 0)
    norm_num at this
  rw [hsplit, Finset.card_union_of_disjoint hdisj]
  have hside : ∀ s : ℝ, s = 0 ∨ s = 1 / 2 →
      0 < Real.cos (Γ (0, s) / 2) * Real.cos (Γ (1 / 4, s) / 2) := fun s hs => by
    have := neg_one_pow_card_mul_pos (h := fun t => Real.cos (Γ (t, s) / 2)) (by fun_prop)
      (a := 0) ∅ (1 / 4) (by norm_num) (fun t _ => iff_of_false (fun hz => hrow s hs t
        ((hfS _).1 ((hΓ _).symm.trans ((cos_half_eq_zero_iff _).1 hz))))
          (Finset.notMem_empty t)) (by simp) (by simp)
    simpa using this
  refine even_add_of_pos hpos₀ hpos₁ ?_
  calc (0 : ℝ) < _ := mul_pos (hside 0 (Or.inl rfl)) (hside _ (Or.inr rfl))
    _ = _ := by ring

/-- The torus `q₁ = 1/4` misses the circles and crosses both arcs. -/
theorem exists_surface_two : ∃ (S : Set (FlatTorus 3)) (G : Finset S),
    Disjoint S TorusWink.link ∧ IsTransverseSurface arcs S G ∧ G.card = 2 := by
  classical
  refine ⟨{q : FlatTorus 3 | q 1 = ((1 / 4 : ℝ) : AddCircle (1 : ℝ))},
    {⟨proj (pt 0 (1 / 4)), rfl⟩, ⟨proj (pt (1 / 4) (1 / 4)), rfl⟩}, ?_, ?_, ?_⟩
  · refine disjoint_left.2 fun q hq hK => ?_
    rcases hK with ⟨h, -⟩ | ⟨h, -⟩
    · have h' := (coe_eq_zero_iff (show |(1 / 4 : ℝ)| < 1 by norm_num)).1 (hq.symm.trans h)
      norm_num at h'
    · have h' := (coe_eq_coe_iff (show |(1 / 4 : ℝ) - 1 / 2| < 1 by norm_num)).1 (hq.symm.trans h)
      norm_num at h'
  · refine TorusSlice.isTransverseSurface 1 (1 / 4) (r := 1 / 8) (by norm_num) (by norm_num) _ _
      fun y s hs hys => ?_
    rw [abs_lt] at hs
    simp only [Finset.mem_insert, Finset.mem_singleton, or_and_right, exists_or, exists_eq_left,
      Fin.forall_fin_two]
    change (y 0 = 0 ∨ y 0 = ((1 / 4 : ℝ) : AddCircle (1 : ℝ))) ∧ y 2 = 0 ∧
        (∃ r ∈ Icc (0 : ℝ) (1 / 2), y 1 = (r : AddCircle (1 : ℝ))) ↔
      ((0 : AddCircle (1 : ℝ)) = y 0 ∧ (0 : AddCircle (1 : ℝ)) = y 2) ∨
        (((1 / 4 : ℝ) : AddCircle (1 : ℝ)) = y 0 ∧ (0 : AddCircle (1 : ℝ)) = y 2)
    constructor
    · rintro ⟨h0 | h0, h2, -⟩
      exacts [Or.inl ⟨h0.symm, h2.symm⟩, Or.inr ⟨h0.symm, h2.symm⟩]
    · rintro (⟨h0, h2⟩ | ⟨h0, h2⟩)
      exacts [⟨Or.inl h0.symm, h2.symm, s, ⟨by linarith, by linarith⟩, hys⟩,
        ⟨Or.inr h0.symm, h2.symm, s, ⟨by linarith, by linarith⟩, hys⟩]
  · rw [Finset.card_pair]
    intro h
    have := (coe_eq_coe_iff (show |(0 : ℝ) - 1 / 4| < 1 by norm_num)).1
      (congrFun (congrArg Subtype.val h) 0)
    norm_num at this

/-- The coordinates `q₁ - 2 q₀` and `(q₀, q₂)`. -/
def shear : FlatTorus 3 ≃ₜ AddCircle (1 : ℝ) × (Fin 2 → AddCircle (1 : ℝ)) :=
  (split 1).trans
    { toFun := fun p => (p.1 - 2 • p.2 0, p.2)
      invFun := fun p => (p.1 + 2 • p.2 0, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }

/-- The torus `q₁ = 1/4 + 2 q₀` crosses one arc. -/
theorem exists_surface_one : ∃ (S : Set (FlatTorus 3)) (G : Finset S),
    IsTransverseSurface arcs S G ∧ G.card = 1 := by
  classical
  have hx : proj (pt 0 (1 / 4)) ∈
      {y : FlatTorus 3 | (shear y).1 = ((1 / 4 : ℝ) : AddCircle (1 : ℝ))} := by
    show ((1 / 4 : ℝ) : AddCircle (1 : ℝ)) - 2 • ((0 : ℝ) : AddCircle (1 : ℝ)) = _
    simp
  refine ⟨{y | (shear y).1 = ((1 / 4 : ℝ) : AddCircle (1 : ℝ))}, {⟨_, hx⟩}, ?_,
    Finset.card_singleton _⟩
  refine isTransverseSurface_of_homeomorph_prod shear
    (isOpenEmbedding_arcMap (1 / 4) (r := 1 / 16) (by norm_num) (by norm_num))
    (arcMap_zero _ _) exists_isOpenEmbedding_plane nonempty_rOrientation_torus _ _ fun y hy => ?_
  rw [range_arcMap _ (by norm_num)] at hy
  obtain ⟨r, hr, hyr⟩ := hy
  rw [abs_lt] at hr
  have hy1 : y 1 - 2 • y 0 = (r : AddCircle (1 : ℝ)) := hyr
  simp only [Finset.mem_singleton, exists_eq_left]
  constructor
  · rintro ⟨h0 | h0, h2, s, hs, h1⟩
    · funext i
      fin_cases i
      exacts [h0.symm, h2.symm]
    · exfalso
      have h := (coe_eq_coe_iff (x := r + 1 / 2) (y := s)
        (abs_lt.2 ⟨by linarith [hs.2], by linarith [hs.1]⟩)).1 (by
          rw [AddCircle.coe_add, ← hy1, h0, ← h1, ← AddCircle.coe_nsmul]
          norm_num)
      linarith [hs.2]
  · intro h
    have h0 : y 0 = 0 := (congrFun h 0).symm
    have h2 : y 2 = 0 := (congrFun h 1).symm
    rw [h0, smul_zero, sub_zero] at hy1
    exact ⟨Or.inl h0, h2, r, ⟨by linarith, by linarith⟩, hy1⟩

end GaugeAnalysis.EvenCrossings

end
