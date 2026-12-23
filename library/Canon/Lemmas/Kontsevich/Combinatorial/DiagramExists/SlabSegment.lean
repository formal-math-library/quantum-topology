/-
A closed curve of a tangle run through a window of its diagram that carries one node at most.
-/
import Canon.Lemmas.Diagram.SlicedLookup
import Canon.Lemmas.Tangle.CrossTurnWindow
import Canon.Lemmas.Tangle.Morse
import Canon.Lemmas.Kontsevich.Combinatorial.DiagramExists.WindowCount

/-!
# Passages through a window with one node

A passage is a piece of a closed curve of a tangle that joins two points on the sides of a
horizontal window and lies strictly inside it in between. When the window carries one node, or
none, the places of its two end points among the points of the sides are joined by the row of
elementary pieces of the window.

* `Kontsevich.CutWalk.circlePlace`: the place of a point of a closed curve on its level.
* `Kontsevich.CutWalk.IsPassage`: a piece of a closed curve through a window.
* `Kontsevich.CutWalk.IsPassage.of_regular`: a passage through a window without node is a vertical
  strand.
* `Kontsevich.CutWalk.IsPassage.exists_hit`: a passage meets the level of a node once.
-/

open Set Filter Topology Autonomous.WordCat TangleB
open Diagram (Elementary simpleThrough simpleEnds)

namespace TangleB

variable {a c : ℕ} {T : TangleB a c} {x₀ x₁ u v z : ℝ} {l : List Bool}

/-- A sign word reads every window with the same points of the level. -/
theorem IsStrandWord.congr_levelJets (h : T.IsStrandWord x₀ x₁ z l)
    (he : T.levelJets x₀ x₁ z = T.levelJets u v z) : T.IsStrandWord u v z l := by
  obtain ⟨js, hm, hp, hr, rfl⟩ := h
  exact ⟨js, fun j => (hm j).trans (by rw [he]), hp, hr, rfl⟩

/-- A level with one node is cut next to the node into two regular parts and the node alone. -/
theorem IsLayerAt.exists_windows {s : Slab RibbonCat.sig} (h : T.IsLayerAt x₀ x₁ z s) :
    ∃ x u v, x₀ < u ∧ u < x ∧ x < v ∧ v < x₁ ∧ T.IsNode (x, z) s.gen ∧
      T.IsStrandWord x₀ x z s.left ∧ T.IsStrandWord x x₁ z s.right ∧
      T.IsLevelWord x₀ u z s.left ∧ T.IsLevelWord v x₁ z s.right ∧
      T.IsLayerAt u v z ⟨[], s.gen, []⟩ ∧ T.IsLayerAt x₀ v z ⟨s.left, s.gen, []⟩ ∧
      (∀ j ∈ T.jets, j.1.2.2 = z → x₀ < j.1.1 → j.1.1 < x → j.1.1 < u) ∧
      ∀ j ∈ T.jets, j.1.2.2 = z → x < j.1.1 → j.1.1 < x₁ → v < j.1.1 := by
  obtain ⟨hc, x, hx₀, hx₁, hn, hL, hR⟩ := h
  obtain ⟨u, hu₀, hu, hfree⟩ := exists_free_left hL.finite_levelJets hx₀ le_rfl
  obtain ⟨v, hv, hv₁, hfree'⟩ := exists_free_right hR.finite_levelJets le_rfl hx₁
  have hcu : ∀ j ∈ T.jets, j.1.2.2 = z → j.1.1 ≠ u := fun j hj hjz e =>
    hfree j hj hjz e.ge (e.trans_lt hu)
  have hcv : ∀ j ∈ T.jets, j.1.2.2 = z → j.1.1 ≠ v := fun j hj hjz e =>
    hfree' j hj hjz (hv.trans_eq e.symm) e.le
  have hempty : T.levelJets u x z = ∅ := eq_empty_iff_forall_notMem.2 fun j hj =>
    hfree j hj.1 hj.2.1 hj.2.2.1.le hj.2.2.2
  have hempty' : T.levelJets x v z = ∅ := eq_empty_iff_forall_notMem.2 fun j hj =>
    hfree' j hj.1 hj.2.1 hj.2.2.1 hj.2.2.2.le
  have eL : T.levelJets x₀ x z = T.levelJets x₀ u z := by
    rw [levelJets_eq_union hu₀.le hu.le hcu, hempty, union_empty]
  have eR : T.levelJets x x₁ z = T.levelJets v x₁ z := by
    rw [levelJets_eq_union hv.le hv₁.le hcv, hempty', empty_union]
  refine ⟨x, u, v, hu₀, hu, hv, hv₁, hn, hL, hR,
    ⟨fun j hj hjz => ⟨(hc j hj hjz).1, hcu j hj hjz⟩, hL.congr_levelJets eL⟩,
    ⟨fun j hj hjz => ⟨hcv j hj hjz, (hc j hj hjz).2⟩, hR.congr_levelJets eR⟩,
    ⟨fun j hj hjz => ⟨hcu j hj hjz, hcv j hj hjz⟩, x, hu, hv, hn, isStrandWord_nil_of_forall_notMem
        (eq_empty_iff_forall_notMem.1 hempty),
      isStrandWord_nil_of_forall_notMem (eq_empty_iff_forall_notMem.1 hempty')⟩,
    ⟨fun j hj hjz => ⟨(hc j hj hjz).1, hcv j hj hjz⟩, x, hx₀, hv, hn, hL,
      isStrandWord_nil_of_forall_notMem (eq_empty_iff_forall_notMem.1 hempty')⟩,
    fun j hj hjz _ hlt => not_le.1 fun hle => hfree j hj hjz hle hlt,
    fun j hj hjz hgt _ => not_le.1 fun hle => hfree' j hj hjz hgt hle⟩

/-- The window of a word of one slab has one level with a node. -/
theorem IsWordIn.exists_layer_of_singleton {a' b' : ℝ} {s : Slab RibbonCat.sig}
    (h : T.IsWordIn x₀ x₁ a' b' [] [s]) :
    ∃ ζ, a' < ζ ∧ ζ < b' ∧ T.IsLayerAt x₀ x₁ ζ s ∧
      ∀ z ∈ Icc a' b', z ≠ ζ → ∃ l, T.IsLevelWord x₀ x₁ z l := by
  obtain ⟨zs, ws, -, hr, hf, hw, ho⟩ := h
  cases hf with
  | nil => simp at hw
  | @cons ζ wz zs' ws' hi hrest =>
    obtain ⟨s', hs', rfl⟩ := isItemAt_nil_iff.1 hi
    obtain ⟨rfl, hnil⟩ := List.cons.inj hw
    cases hrest with
    | nil =>
      exact ⟨ζ, (hr ζ List.mem_cons_self).1, (hr ζ List.mem_cons_self).2, hs', fun z hz hne =>
        (ho z hz fun hmem => hne (List.mem_singleton.1 hmem)).1⟩
    | cons hi' _ =>
      obtain ⟨_, -, rfl⟩ := isItemAt_nil_iff.1 hi'
      simp at hnil

/-- The levels of a window of the empty word are regular. -/
theorem IsWordIn.forall_isLevelWord_of_nil {a' b' : ℝ} (h : T.IsWordIn x₀ x₁ a' b' [] []) :
    ∀ z ∈ Icc a' b', ∃ l, T.IsLevelWord x₀ x₁ z l := by
  obtain ⟨zs, ws, -, -, hf, hw, ho⟩ := h
  cases hf with
  | nil => exact fun z hz => (ho z hz List.not_mem_nil).1
  | cons hi _ =>
    obtain ⟨_, -, rfl⟩ := isItemAt_nil_iff.1 hi
    simp at hw

end TangleB

namespace Kontsevich.CutWalk

variable {k : ℕ} {T : TangleB 0 k} {κ : Fin k} {lo hi ζ t t' : ℝ} {s : Slab RibbonCat.sig}

/-- The place of a point of a closed curve among the points of its level, counted from `0` at
the left. -/
noncomputable def circlePlace (T : TangleB 0 k) (κ : Fin k) (τ : ℝ) : ℕ :=
  (T.levelJets 0 (T.circle κ τ).1 (circleHeight T κ τ)).ncard

/-- The jet of a point of a closed curve lies in the window of the box. -/
theorem jet_mem_levelJets (T : TangleB 0 k) (κ : Fin k) (τ : ℝ) :
    (T.circle κ τ, deriv (T.circle κ) τ) ∈ T.levelJets 0 T.width (circleHeight T κ τ) :=
  ⟨Or.inr ⟨κ, τ, rfl⟩, rfl, (T.circle_mem_openBox κ τ).1, (T.circle_mem_openBox κ τ).2.1⟩

/-- The points of a tangle without arcs lie on its closed curves. -/
theorem exists_circle_of_mem_jets {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hj : j ∈ T.jets) :
    ∃ κ τ, j = (T.circle κ τ, deriv (T.circle κ) τ) := by
  rcases hj with ⟨i, -⟩ | h
  · exact i.elim0
  · exact h

/-- The velocity of the height is the vertical velocity. -/
theorem hasDerivAt_circleHeight (T : TangleB 0 k) (κ : Fin k) (τ : ℝ) :
    HasDerivAt (circleHeight T κ) (deriv (T.circle κ) τ).2.2 τ :=
  ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
    |>.comp_hasDerivAt τ ((T.circle_contDiff κ).differentiable (by simp) τ).hasDerivAt

/-- A critical point of the height between two parameters of one height. -/
theorem exists_critical (T : TangleB 0 k) (κ : Fin k) {σ σ' : ℝ} (h : σ < σ')
    (he : circleHeight T κ σ = circleHeight T κ σ') :
    ∃ r ∈ Ioo σ σ', (deriv (T.circle κ) r).2.2 = 0 := by
  obtain ⟨r, hr, hr0⟩ := exists_deriv_eq_zero h
      (T.contDiff_circleHeight κ).continuous.continuousOn he
  exact ⟨r, hr, by rwa [(hasDerivAt_circleHeight T κ r).deriv] at hr0⟩

/-- The points of a regular level are regular points of the height. -/
theorem vert_ne_zero_of_isLevelWord {τ : ℝ} {l : List Bool}
    (hl : T.IsLevelWord 0 T.width (circleHeight T κ τ) l) :
    (deriv (T.circle κ) τ).2.2 ≠ 0 := by
  obtain ⟨-, js, hm, -, hr, -⟩ := hl
  exact hr _ ((hm _).2 (jet_mem_levelJets T κ τ))

/-- The place is constant near a regular level, and cuts its word at the direction of the
curve. -/
theorem eventually_circlePlace {τ : ℝ} {l : List Bool}
    (hl : T.IsLevelWord 0 T.width (circleHeight T κ τ) l) :
    (∀ᶠ σ in 𝓝 τ, circlePlace T κ σ = circlePlace T κ τ) ∧
      ∃ L R, l = L ++ decide ((deriv (T.circle κ) τ).2.2 < 0) :: R ∧
        L.length = circlePlace T κ τ := by
  obtain ⟨L, R, he, -, hev⟩ :=
    IsLevelWord.eventually_place hl (T.circle_mem_openBox κ τ).1 (T.circle_mem_openBox κ τ).2.1
  exact ⟨hev.mono fun σ hσ => hσ.trans hev.self_of_nhds.symm, L, R, he, hev.self_of_nhds.symm⟩

/-- The place is constant along an interval of regular levels. -/
theorem circlePlace_eq_of_regular {S : Set ℝ} (hS : IsPreconnected S)
    (h : ∀ τ ∈ S, ∃ l, T.IsLevelWord 0 T.width (circleHeight T κ τ) l) {σ σ' : ℝ} (hσ : σ ∈ S)
    (hσ' : σ' ∈ S) : circlePlace T κ σ = circlePlace T κ σ' := by
  refine hS.constant (fun τ hτ => ?_) hσ hσ'
  obtain ⟨l, hl⟩ := h τ hτ
  have hev : circlePlace T κ =ᶠ[𝓝 τ] fun _ => circlePlace T κ τ := (eventually_circlePlace hl).1
  exact (continuousAt_const.congr hev.symm).continuousWithinAt

/-- The closed curve `κ` passes the window from `lo` to `hi` from the parameter `t` to the
parameter `t'`. -/
structure IsPassage (T : TangleB 0 k) (lo hi : ℝ) (κ : Fin k) (t t' : ℝ) : Prop where
  lt : t < t'
  left : circleHeight T κ t = lo ∨ circleHeight T κ t = hi
  right : circleHeight T κ t' = lo ∨ circleHeight T κ t' = hi
  inside : ∀ τ ∈ Ioo t t', lo < circleHeight T κ τ ∧ circleHeight T κ τ < hi

namespace IsPassage

variable (hp : IsPassage T lo hi κ t t')
include hp

/-- A passage is shorter than a period. -/
theorem le_add_one : t' ≤ t + 1 := by
  by_contra h
  obtain ⟨h1, h2⟩ := hp.inside (t + 1) ⟨by linarith, not_le.1 h⟩
  rw [T.circleHeight_periodic κ t] at h1 h2
  rcases hp.left with e | e <;> linarith

/-- A passage stays in the closed window. -/
theorem mem_Icc (hlh : lo ≤ hi) {τ : ℝ} (hτ : τ ∈ Icc t t') :
    circleHeight T κ τ ∈ Icc lo hi := by
  rcases eq_or_lt_of_le hτ.1 with rfl | h1
  · rcases hp.left with e | e <;> rw [e] <;> constructor <;> linarith
  · rcases eq_or_lt_of_le hτ.2 with rfl | h2
    · rcases hp.right with e | e <;> rw [e] <;> constructor <;> linarith
    · exact ⟨(hp.inside τ ⟨h1, h2⟩).1.le, (hp.inside τ ⟨h1, h2⟩).2.le⟩

/-- A passage through a window without node is a vertical strand. -/
theorem of_regular (hlh : lo ≤ hi) (h : ∀ z ∈ Icc lo hi, ∃ l, T.IsLevelWord 0 T.width z l) :
    circleHeight T κ t ≠ circleHeight T κ t' ∧ circlePlace T κ t = circlePlace T κ t' := by
  refine ⟨fun e => ?_, circlePlace_eq_of_regular isPreconnected_Icc
    (fun τ hτ => h _ (hp.mem_Icc hlh hτ)) (left_mem_Icc.2 hp.lt.le) (right_mem_Icc.2 hp.lt.le)⟩
  obtain ⟨r, hr, hr0⟩ := exists_critical T κ hp.lt e
  obtain ⟨l, hl⟩ := h _ (hp.mem_Icc hlh (Ioo_subset_Icc_self hr))
  exact vert_ne_zero_of_isLevelWord hl hr0

variable (hlo : lo < ζ) (hhi : ζ < hi) (hlay : T.IsLayerAt 0 T.width ζ s)
  (hreg : ∀ z ∈ Icc lo hi, z ≠ ζ → ∃ l, T.IsLevelWord 0 T.width z l)
include hlo hhi hreg

/-- The height along a passage is critical only at the level of the node. -/
theorem eq_of_critical {r : ℝ} (hr : r ∈ Icc t t') (hr0 : (deriv (T.circle κ) r).2.2 = 0) :
    circleHeight T κ r = ζ := by
  by_contra hne
  obtain ⟨l, hl⟩ := hreg _ (hp.mem_Icc (hlo.trans hhi).le hr) hne
  exact vert_ne_zero_of_isLevelWord hl hr0

include hlay

/-- A passage meets the level of the node exactly once. -/
theorem exists_hit : ∃ τ₀ ∈ Ioo t t', circleHeight T κ τ₀ = ζ ∧
    ∀ τ ∈ Ioo t t', τ ≠ τ₀ → circleHeight T κ τ ≠ ζ := by
  have hex : ∃ τ₀ ∈ Ioo t t', circleHeight T κ τ₀ = ζ := by
    by_cases e : circleHeight T κ t = circleHeight T κ t'
    · obtain ⟨r, hr, hr0⟩ := exists_critical T κ hp.lt e
      exact ⟨r, hr, hp.eq_of_critical hlo hhi hreg (Ioo_subset_Icc_self hr) hr0⟩
    · have hc := (T.contDiff_circleHeight κ).continuous.continuousOn (s := Icc t t')
      rcases hp.left with e₁ | e₁ <;> rcases hp.right with e₂ | e₂
      · exact absurd (e₁.trans e₂.symm) e
      · exact intermediate_value_Ioo hp.lt.le hc ⟨by linarith, by linarith⟩
      · exact intermediate_value_Ioo' hp.lt.le hc ⟨by linarith, by linarith⟩
      · exact absurd (e₁.trans e₂.symm) e
  obtain ⟨τ₀, hτ₀, hz⟩ := hex
  refine ⟨τ₀, hτ₀, hz, fun τ hτ hne hτz => ?_⟩
  obtain ⟨x, -, -, -, -, -, -, hn, hL, hR, -, -, -, -, -, -⟩ := hlay.exists_windows
  -- critical points of the passage lie over the node and are one point
  have hone : ∀ r r', r ∈ Ioo t t' → r' ∈ Ioo t t' → (deriv (T.circle κ) r).2.2 = 0 →
      (deriv (T.circle κ) r').2.2 = 0 → r = r' := by
    have hproj : ∀ r, r ∈ Ioo t t' → (deriv (T.circle κ) r).2.2 = 0 →
        proj (T.circle κ r) = (x, ζ) := by
      intro r hr hr0
      have hrz := hp.eq_of_critical hlo hhi hreg (Ioo_subset_Icc_self hr) hr0
      have hjet := jet_mem_levelJets T κ r
      rw [hrz] at hjet
      refine Prod.ext ?_ hrz
      rcases lt_trichotomy (T.circle κ r).1 x with hlt | heq | hgt
      · obtain ⟨js, hm, -, hrg, -⟩ := hL
        exact absurd hr0 (hrg _ ((hm _).2 ⟨hjet.1, hjet.2.1, hjet.2.2.1, hlt⟩))
      · exact heq
      · obtain ⟨js, hm, -, hrg, -⟩ := hR
        exact absurd hr0 (hrg _ ((hm _).2 ⟨hjet.1, hjet.2.1, hgt, hjet.2.2.2⟩))
    intro r r' hr hr' hr0 hr'0
    have hq := hproj r hr hr0
    have hq' := hproj r' hr' hr'0
    have heq : T.circle κ r = T.circle κ r' := by
      cases hg : s.gen with
      | box g =>
        rw [hg] at hn
        obtain ⟨j, hj, j', hj', -, -, -, hall, hv, hv', -⟩ := hn
        rcases hall _ (jet_mem_levelJets T κ r).1 hq with e | e
        · have := T.jets_ext (jet_mem_levelJets T κ r).1 hj e
          exact absurd (this ▸ hr0) hv
        · have := T.jets_ext (jet_mem_levelJets T κ r).1 hj' e
          exact absurd (this ▸ hr0) hv'
      | cup b =>
        rw [hg] at hn
        obtain ⟨κ', σ, -, -, -, -, -, -, hall⟩ := hn
        exact (hall _ (jet_mem_levelJets T κ r).1 hq).trans
          (hall _ (jet_mem_levelJets T κ r').1 hq').symm
      | cap b =>
        rw [hg] at hn
        obtain ⟨κ', σ, -, -, -, -, -, -, hall⟩ := hn
        exact (hall _ (jet_mem_levelJets T κ r).1 hq).trans
          (hall _ (jet_mem_levelJets T κ r').1 hq').symm
    obtain ⟨-, n, hn'⟩ := T.circle_eq_imp heq
    have h1 : |(n : ℝ)| < 1 := by
      rw [← hn', abs_lt]
      constructor <;> linarith [hr.1, hr.2, hr'.1, hr'.2, hp.le_add_one]
    have h2 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
    rw [h2, Int.cast_zero] at hn'
    linarith
  have key : ∀ σ σ', σ ∈ Ioo t t' → σ' ∈ Ioo t t' → circleHeight T κ σ = ζ →
      circleHeight T κ σ' = ζ → σ < σ' → False := by
    intro σ σ' hσ hσ' hσz hσz' hlt
    obtain ⟨r, hr, hr0⟩ := exists_critical T κ hlt (hσz.trans hσz'.symm)
    have hrI : r ∈ Ioo t t' := ⟨hσ.1.trans hr.1, hr.2.trans hσ'.2⟩
    obtain ⟨r', hr', hr'0⟩ := exists_critical T κ hr.1
      (hσz.trans (hp.eq_of_critical hlo hhi hreg (Ioo_subset_Icc_self hrI) hr0).symm)
    exact hr'.2.ne (hone r' r ⟨hσ.1.trans hr'.1, hr'.2.trans hrI.2⟩ hrI hr'0 hr0)
  rcases lt_or_gt_of_ne hne with h | h
  · exact key τ τ₀ hτ hτ₀ hτz hz h
  · exact key τ₀ τ hτ₀ hτ hz hτz h

/-- The two ends of a passage inherit what holds on the two sides of the node near the hit. -/
theorem ends_of_eventually {τ₀ : ℝ} (hτ₀ : τ₀ ∈ Ioo t t') (hz : circleHeight T κ τ₀ = ζ)
    {Pb Pa : ℕ → Prop}
    (hev : ∀ᶠ τ in 𝓝 τ₀, (circleHeight T κ τ < ζ → Pb (circlePlace T κ τ)) ∧
      (ζ < circleHeight T κ τ → Pa (circlePlace T κ τ))) :
    ((circleHeight T κ t = lo → Pb (circlePlace T κ t)) ∧
      (circleHeight T κ t = hi → Pa (circlePlace T κ t))) ∧
    (circleHeight T κ t' = lo → Pb (circlePlace T κ t')) ∧
      (circleHeight T κ t' = hi → Pa (circlePlace T κ t')) := by
  obtain ⟨τ₁, hτ₁, hz₁, huniq⟩ := hp.exists_hit hlo hhi hlay hreg
  obtain rfl : τ₀ = τ₁ := by
    by_contra hne
    exact huniq τ₀ hτ₀ hne hz
  have hlh := (hlo.trans hhi).le
  have hoff : ∀ τ ∈ Icc t t', τ ≠ τ₀ → circleHeight T κ τ ≠ ζ := by
    intro τ hτ hne
    rcases eq_or_lt_of_le hτ.1 with rfl | h1
    · rcases hp.left with e | e <;> rw [e]
      · exact hlo.ne
      · exact hhi.ne'
    · rcases eq_or_lt_of_le hτ.2 with rfl | h2
      · rcases hp.right with e | e <;> rw [e]
        · exact hlo.ne
        · exact hhi.ne'
      · exact huniq τ ⟨h1, h2⟩ hne
  have half : ∀ {e : ℝ} {S : Set ℝ}, S ⊆ Icc t t' → IsPreconnected S → τ₀ ∉ S → e ∈ S →
      (∃ᶠ τ in 𝓝 τ₀, τ ∈ S) → (circleHeight T κ e = lo → Pb (circlePlace T κ e)) ∧
        (circleHeight T κ e = hi → Pa (circlePlace T κ e)) := by
    intro e S hS hpre hnot he hfr
    obtain ⟨τ, hτ, hτ'⟩ := (hfr.and_eventually hev).exists
    have hne : ∀ σ ∈ S, circleHeight T κ σ ≠ ζ := fun σ hσ =>
      hoff σ (hS hσ) fun h => hnot (h ▸ hσ)
    have hconst : circlePlace T κ e = circlePlace T κ τ :=
      circlePlace_eq_of_regular hpre (fun σ hσ => hreg _ (hp.mem_Icc hlh (hS hσ)) (hne σ hσ))
        he hτ
    rw [hconst]
    have hside : ∀ {σ σ'}, σ ∈ S → σ' ∈ S → circleHeight T κ σ < ζ → circleHeight T κ σ' < ζ := by
      intro σ σ' hσ hσ' hlt
      by_contra hge
      obtain ⟨r, hr, hrz⟩ := hpre.intermediate_value hσ hσ'
        (T.contDiff_circleHeight κ).continuous.continuousOn ⟨hlt.le, not_lt.1 hge⟩
      exact hne r hr hrz
    refine ⟨fun h => hτ'.1 (hside he hτ (h ▸ hlo)), fun h => hτ'.2 ?_⟩
    refine lt_of_le_of_ne (not_lt.1 fun hlt => ?_) (hne τ hτ).symm
    exact absurd (hside hτ he hlt) (not_lt.2 (h ▸ hhi.le))
  refine ⟨half (S := Ico t τ₀) (fun σ hσ => ⟨hσ.1, hσ.2.le.trans hτ₀.2.le⟩)
    isPreconnected_Ico (fun h => lt_irrefl _ h.2) (left_mem_Ico.2 hτ₀.1) ?_, half (S := Ioc τ₀ t')
      (fun σ hσ => ⟨hτ₀.1.le.trans hσ.1.le, hσ.2⟩) isPreconnected_Ioc (fun h => lt_irrefl _ h.1)
      (right_mem_Ioc.2 hτ₀.2) ?_⟩
  · have h : ∀ᶠ τ in 𝓝[<] τ₀, τ ∈ Ico t τ₀ := Ico_mem_nhdsLT hτ₀.1
    exact h.frequently.filter_mono nhdsWithin_le_nhds
  · have h : ∀ᶠ τ in 𝓝[>] τ₀, τ ∈ Ioc τ₀ t' := Ioc_mem_nhdsGT hτ₀.2
    exact h.frequently.filter_mono nhdsWithin_le_nhds

end IsPassage

end Kontsevich.CutWalk
