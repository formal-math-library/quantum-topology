/-
The exchange of two saddles.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Exchange.Cuts
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Exchange.Core
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Exchange.Loops
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Valuation.Refine.Independence

/-!
# Exchanging two saddles

Along a path of band balls which exchanges the saddles the balls are those carried by any exchange
shift. Both ends are straight at admissible levels with two further levels in the slab, so their
values may be compared there, in the model renamed so as to have a loop, in either direction of
the path.

## Main results

* `HandleCalculus.Gamma4.SaddlePair.IsExchangeShift.mem_image_iff`
* `HandleCalculus.Gamma4.SaddlePair.markingEquiv_exchange`
-/

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Gamma4

variable {A A' : Finset ℝ} {B : Set (ℂ × ℝ)}

/-- Regular levels may be added to valid ones. -/
theorem IsValid.of_subset (h : IsValid A B) (hA : A ⊆ A')
    (hreg : ∀ a ∈ A', a ∉ A → IsRegularLevel B a) : IsValid A' B := by
  refine ⟨fun a ha => (em (a ∈ A)).elim (h.1 a) (hreg a ha), fun x hx hxA => ?_⟩
  obtain ⟨σ, hσ⟩ := h.2 x hx fun hm => hxA (hA hm)
  exact ⟨σ, fun y hy => hσ y (connectedComponentIn_mono x
    (fun p hp => show p ∈ frontier B ∩ {p | p.2 ∉ A} from ⟨hp.1, fun hm => hp.2 (hA hm)⟩) hy)⟩

namespace SaddlePair

variable {X : SaddlePair}

namespace IsExchangeShift

variable {V : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)}

/-- Each shift is vertical. -/
theorem isVertical (hV : X.IsExchangeShift V) (u : ℝ) : IsVertical (V u) :=
  ⟨hV.fst_eq u, hV.strictMono u⟩

/-- A shift keeps the slab. -/
theorem abs_relHeight_le (hV : X.IsExchangeShift V) (u : ℝ) {p : ℂ × ℝ} {h : ℝ} (hh : 14 / 5 ≤ h)
    (hp : |X.relHeight p| ≤ h) : |X.relHeight (V u p)| ≤ h := by
  rcases le_or_gt (14 / 5) |X.relHeight p| with h1 | h1
  · rwa [hV.eq_self u p (.inr h1)]
  obtain ⟨v, z⟩ := p
  have he : ∀ t : ℝ, X.relHeight (v, X.level + X.unit * t) = t := fun t => by
    simp [relHeight, X.unit_ne_zero]
  have hfix : ∀ t : ℝ, |t| = 14 / 5 → X.relHeight (V u (v, X.level + X.unit * t)) = t :=
    fun t ht => by rw [hV.eq_self u _ (.inr (by rw [he, ht])), he]
  obtain ⟨h2, h3⟩ := abs_lt.1 h1
  have e1 := relHeight_le_of_isVertical (hV.isVertical u) (v := v)
      (z := X.level + X.unit * -(14 / 5)) (z' := z)
    (by rw [he]; linarith)
  have e2 := relHeight_le_of_isVertical (hV.isVertical u) (v := v)
      (z := z) (z' := X.level + X.unit * (14 / 5))
    (by rw [he]; linarith)
  rw [hfix _ (by norm_num)] at e1
  rw [hfix _ (by norm_num)] at e2
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The shift carries the first model to the moved ones. -/
theorem slabFun_apply (hV : X.IsExchangeShift V) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (p : ℂ × ℝ) :
    X.slabFun (3 / 2 - 3 * u) (-(3 / 2) + 3 * u) (V u p) =
      X.slabFun (3 / 2) (-(3 / 2)) p := by
  obtain ⟨v, z⟩ := p
  have hfst : V u (v, z) = (v, (V u (v, z)).2) := Prod.ext (hV.fst_eq u _) rfl
  by_cases hbox : ∃ i, v ∈ X.chart i '' closedBall 0 1
  swap
  · push Not at hbox
    rw [hfst]
    simp only [slabFun, X.sectionFun_of_notMem (hbox 0) (hbox 1)]
  obtain ⟨i, w, hw, rfl⟩ := hbox
  have hw2 : ‖w‖ ≤ 2 := by linarith [mem_closedBall_zero_iff.1 hw]
  set ζ := X.relHeight (X.chart i w, z) with hζ
  have hz : z = X.level + X.unit * ζ := by
    simp only [hζ, relHeight]
    rw [mul_div_cancel₀ _ X.unit_ne_zero]
    ring
  have he : ∀ t : ℝ, X.relHeight (X.chart i w, X.level + X.unit * t) = t := fun t => by
    simp [relHeight, X.unit_ne_zero]
  have key : ∀ c d : ℝ, (∀ t ∈ Icc (c - 1 / 2) (c + 1 / 2),
      V u (X.chart i w, X.level + X.unit * t) = (X.chart i w, X.level + X.unit * (t + d))) →
      saddleWeight (X.relHeight (V u (X.chart i w, z)) - (c + d)) = saddleWeight (ζ - c) := by
    intro c d hs
    rcases le_or_gt ζ (c - 1 / 2) with h1 | h1
    · have h2 := relHeight_le_of_isVertical (X := X) (hV.isVertical u) (v := X.chart i w) (z := z)
        (z' := X.level + X.unit * (c - 1 / 2)) (by rw [he, ← hζ]; exact h1)
      rw [hs _ ⟨le_rfl, by linarith⟩, he] at h2
      rw [saddleWeight_of_le (by linarith), saddleWeight_of_le (by linarith)]
    rcases le_or_gt (c + 1 / 2) ζ with h2 | h2
    · have h3 := relHeight_le_of_isVertical (X := X) (hV.isVertical u) (v := X.chart i w)
        (z := X.level + X.unit * (c + 1 / 2))
        (z' := z) (by rw [he, ← hζ]; exact h2)
      rw [hs _ ⟨by linarith, le_rfl⟩, he] at h3
      rw [saddleWeight_of_ge (by linarith), saddleWeight_of_ge (by linarith)]
    · rw [show z = X.level + X.unit * ζ from hz, hs ζ ⟨h1.le, h2.le⟩, he]
      congr 1
      ring
  rw [hfst, X.slabFun_chart _ _ i hw2, X.slabFun_chart _ _ i hw2, ← hfst, ← hζ]
  match i with
  | 0 =>
    have := key (3 / 2) (-(3 * u)) fun t ht => by
      rw [hV.shift_first u hu _ (mem_image_of_mem _ hw) t
        ⟨by linarith [ht.1], by linarith [ht.2]⟩, sub_eq_add_neg]
    simp only [Matrix.cons_val_zero]
    rw [show (3 : ℝ) / 2 - 3 * u = 3 / 2 + -(3 * u) by ring, this]
  | 1 =>
    have := key (-(3 / 2)) (3 * u) fun t ht => by
      rw [hV.shift_second u hu _ (mem_image_of_mem _ hw) t
        ⟨by linarith [ht.1], by linarith [ht.2]⟩]
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [this]

/-- **The balls of a path exchanging the saddles** are carried by the shift. -/
theorem mem_image_iff (hV : X.IsExchangeShift V) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    {B₀ B : Set (ℂ × ℝ)} (h₀ : X.IsBandBall (3 / 2) (-(3 / 2)) B₀)
    (h : X.IsBandBall (3 / 2 - 3 * u) (-(3 / 2) + 3 * u) B)
    (hout : ∀ p, 4 < |X.relHeight p| → (p ∈ B ↔ p ∈ B₀)) (p : ℂ × ℝ) : V u p ∈ B ↔ p ∈ B₀ := by
  rcases le_or_gt |X.relHeight p| 4 with hp | hp
  · rw [h.2 _ (hV.abs_relHeight_le u (by norm_num) hp), hV.slabFun_apply hu, h₀.2 p hp]
  · rw [hV.eq_self u p (.inr (by linarith)), hout p hp]

end IsExchangeShift

/-- Near the levels of the band the boundary is vertical. -/
theorem IsSlabBall.frontier_iff_band {r : ℝ} (hB : X.IsSlabBall 4 r (-r) B)
    (hr : r = 3 / 2 ∨ r = -(3 / 2)) {a : ℝ} (ha : a ∈ X.bandLevels) (x : ℂ) {z : ℝ}
    (hz : |z - a| ≤ |X.unit| / 4) : (x, z) ∈ frontier B ↔ (x, a) ∈ frontier B := by
  have hu := abs_pos.2 X.unit_ne_zero
  obtain ⟨t, ht, rfl⟩ : ∃ t : ℝ, (t = 0 ∨ t = 3 ∨ t = -3 ∨ t = 7 / 2 ∨ t = -(7 / 2)) ∧
      a = X.level + X.unit * t := by
    simp only [bandLevels, levels, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton] at ha
    rcases ha with (rfl | rfl | rfl) | rfl | rfl
    exacts [⟨-3, by norm_num, by ring⟩, ⟨0, by norm_num, by ring⟩, ⟨3, by norm_num, by ring⟩,
      ⟨-(7 / 2), by norm_num, by ring⟩, ⟨7 / 2, by norm_num, by ring⟩]
  have ht0 : X.relHeight (x, X.level + X.unit * t) = t := by simp [relHeight, X.unit_ne_zero]
  obtain ⟨h1, h2⟩ : t - 1 / 4 ≤ X.relHeight (x, z) ∧ X.relHeight (x, z) ≤ t + 1 / 4 := by
    have h : |X.relHeight (x, z) - t| ≤ 1 / 4 := by
      rw [show X.relHeight (x, z) - t = (z - (X.level + X.unit * t)) / X.unit by
        rw [show z - (X.level + X.unit * t) = z - X.level - X.unit * t by ring, sub_div,
          mul_div_cancel_left₀ _ X.unit_ne_zero, relHeight], abs_div, div_le_iff₀ hu]
      linarith
    obtain ⟨h1, h2⟩ := abs_le.1 h
    exact ⟨by linarith, by linarith⟩
  have hsat : ∀ c : ℝ, (c = 3 / 2 ∨ c = -(3 / 2)) →
      saddleWeight (X.relHeight (x, z) - c) = saddleWeight (t - c) := fun c hc => by
    rcases le_or_gt t c with h | h
    · rw [saddleWeight_of_le, saddleWeight_of_le] <;>
        rcases hc with rfl | rfl <;> rcases ht with rfl | rfl | rfl | rfl | rfl <;> linarith
    · rw [saddleWeight_of_ge, saddleWeight_of_ge] <;>
        rcases hc with rfl | rfl <;> rcases ht with rfl | rfl | rfl | rfl | rfl <;> linarith
  have hlt : |X.relHeight (x, z)| < 4 ∧ |t| < 4 := by
    constructor <;> rw [abs_lt] <;> rcases ht with rfl | rfl | rfl | rfl | rfl <;>
      constructor <;> linarith
  rw [hB.mem_frontier_iff hlt.1, hB.mem_frontier_iff (by rw [ht0]; exact hlt.2),
    X.slabFun_eq_of_weights (r := r) (r' := r) (q := -r) (q' := -r)
      (z' := X.level + X.unit * t) ?_ ?_]
  · show saddleWeight (X.relHeight (x, z) - r) =
      saddleWeight (X.relHeight (x, X.level + X.unit * t) - r)
    rw [ht0, hsat r hr]
  · show saddleWeight (X.relHeight (x, z) - -r) =
      saddleWeight (X.relHeight (x, X.level + X.unit * t) - -r)
    rw [ht0, hsat (-r) (by rcases hr with rfl | rfl <;> norm_num)]

/-- The levels of the band are regular. -/
theorem IsSlabBall.isRegularLevel_band {r : ℝ} (hB : X.IsSlabBall 4 r (-r) B)
    (hr : r = 3 / 2 ∨ r = -(3 / 2)) {a : ℝ} (ha : a ∈ X.bandLevels) : IsRegularLevel B a := by
  rintro y τ ht rfl
  have hζ : X.relHeight y = 0 ∨ |X.relHeight y| = 3 ∨ |X.relHeight y| = 7 / 2 := by
    simp only [bandLevels, levels, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton] at ha
    rcases ha with (h | h | h) | h | h <;>
      simp [relHeight, h, X.unit_ne_zero, abs_div, abs_mul, abs_neg]
  have hlt : |X.relHeight y| < 4 := by rcases hζ with h | h | h <;> rw [h] <;> norm_num
  have hy : |X.relHeight y| = 3 / 2 := by
    rcases hB.isTangency_cases hlt ht with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;>
      rcases hr with rfl | rfl <;> rw [h] <;> norm_num
  rcases hζ with h | h | h <;> rw [h] at hy <;> norm_num at hy

/-- A slab ball changed only in the inner slab from one with admissible levels has them too. -/
theorem IsSlabBall.isAdmissible_image {L : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)}
    (hB : X.IsSlabBall 4 (-(3 / 2)) (3 / 2) (L '' B))
    (hL : ∀ p, 14 / 5 ≤ |X.relHeight p| → L p = p) (hlev : X.levels ⊆ A)
    (hA : ∀ a ∈ A, a ∈ X.bandLevels ∨ 4 < |(a - X.level) / X.unit|) (h : IsAdmissible A B) :
    IsAdmissible A (L '' B) := by
  have hu := abs_pos.2 X.unit_ne_zero
  have hB' : X.IsSlabBall 4 (-(3 / 2)) (-(-(3 / 2))) (L '' B) := by rwa [neg_neg]
  have hζ : ∀ p : ℂ × ℝ, |p.2 - X.level| = |X.relHeight p| * |X.unit| := fun p => by
    rw [relHeight, ← abs_mul, div_mul_cancel₀ _ X.unit_ne_zero]
  have hends := X.sides_mem hlev
  refine h.of_band (o := X.level) (h := 14 / 5 * |X.unit|) (w := 3 * |X.unit|) (by linarith)
    (fun p hp => hL p ?_) hends.1 hends.2 (fun _ _ => Iff.rfl) (fun a ha haw => ?_)
    fun y τ y' τ' hy hy' hyw hyw' hsheet => ?_
  · rw [hζ] at hp
    exact le_of_mul_le_mul_right hp hu
  · rcases hA a ha with h1 | h1
    · exact hB'.isRegularLevel_band (.inr rfl) h1
    · rw [abs_div, lt_div_iff₀ hu] at h1
      exfalso
      linarith
  have hlt : ∀ {q : ℂ × ℝ}, |q.2 - X.level| < 3 * |X.unit| → |X.relHeight q| < 4 := fun hq => by
    rw [hζ] at hq
    nlinarith
  have hcross : ∀ {q q' : ℂ × ℝ}, X.relHeight q ≤ 0 → 0 ≤ X.relHeight q' →
      X.level ∈ uIcc q.2 q'.2 := fun hq hq' => by
    simpa using X.mem_uIcc_of_relHeight hq hq'
  have hmid : X.level ∈ A := hlev (by simp [levels])
  rcases hB.isTangency_cases (hlt hyw) hy with ⟨-, e, s⟩ | ⟨-, e, s⟩ <;>
    rcases hB.isTangency_cases (hlt hyw') hy' with ⟨-, e', s'⟩ | ⟨-, e', s'⟩
  · exact mul_pos_of_mul_pos s s'
  · exact absurd hmid (notMem_uIcc_of_mem_sheet hsheet (hcross (by linarith) (by linarith)))
  · exact absurd hmid (notMem_uIcc_of_mem_sheet hsheet
      (uIcc_comm y'.2 y.2 ▸ hcross (by linarith) (by linarith)))
  · exact mul_pos_of_mul_pos (s := -(X.side * X.unit)) (by linarith) (by linarith)

variable (X) in
/-- **The exchange of two saddles.** -/
theorem markingEquiv_exchange
    (hconn : X.chart 1 0 ∈ connectedComponentIn {v | X.planeFun v = 0} (X.chart 0 0))
    {Φ : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} (hΦ : IsDiffeoPath Φ)
    (hband : ∀ u ∈ Icc (0 : ℝ) 1,
      X.IsBandBall (3 / 2 - 3 * u) (-(3 / 2) + 3 * u) (Φ u '' unitBall))
    (hout : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p, 4 < |X.relHeight p| →
      (p ∈ Φ u '' unitBall ↔ p ∈ Φ 0 '' unitBall))
    {A : Finset ℝ} (hlev : X.levels ⊆ A)
    (hA : ∀ a ∈ A, a ∈ X.levels ∨ 4 < |(a - X.level) / X.unit|)
    (hs : IsStraight A (Φ 0 '' unitBall)) (hv : IsValid A (Φ 0 '' unitBall))
    {φ φ' : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} (h : IsValue A (Φ 0 '' unitBall) φ)
    (h' : IsValue A (Φ 1 '' unitBall) φ') :
    MarkingEquiv (φ.trans ((Φ 0).symm.trans (Φ 1))) φ' := by
  classical
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  set B₀ := Φ 0 '' unitBall
  set B₁ := Φ 1 '' unitBall
  have hb₀ : X.IsBandBall (3 / 2) (-(3 / 2)) B₀ := by simpa using hband 0 h01.1
  have hb₁ : X.IsSlabBall 4 (-(3 / 2)) (3 / 2) B₁ := by
    have := hband 1 h01.2
    norm_num at this ⊢
    exact this
  -- both ends at the levels with the outer ones
  set A' := A ∪ X.bandLevels with hA'
  have hA'' : ∀ a ∈ A', a ∈ X.bandLevels ∨ 4 < |(a - X.level) / X.unit| := fun a ha =>
    (Finset.mem_union.1 ha).elim (fun ha => (hA a ha).imp_left (Finset.mem_union_left _)) .inl
  have hAband : ∀ a ∈ A, a ∈ X.bandLevels ∨ 4 < |(a - X.level) / X.unit| := fun a ha =>
    hA'' a (Finset.mem_union_left _ ha)
  have hv₀ : IsValid A' B₀ := hv.of_subset Finset.subset_union_left fun a ha hna =>
    IsSlabBall.isRegularLevel_band hb₀ (.inl rfl) ((Finset.mem_union.1 ha).resolve_left hna)
  obtain ⟨w, hw, hws⟩ := hs
  have hu := abs_pos.2 X.unit_ne_zero
  have hs₀ : IsStraight A' B₀ := ⟨min w (|X.unit| / 4), by positivity, fun a ha x z hz => by
    rcases Finset.mem_union.1 ha with ha | ha
    · exact hws a ha x z (hz.trans (min_le_left _ _))
    · exact IsSlabBall.frontier_iff_band hb₀ (.inl rfl) ha x (hz.trans (min_le_right _ _))⟩
  obtain ⟨V, hV⟩ := X.exists_isExchangeShift
  have himg : ∀ u ∈ Icc (0 : ℝ) 1, V u '' B₀ = Φ u '' unitBall := fun u hu => by
    ext p
    rw [← (V u).apply_symm_apply p, (EquivLike.injective (V u)).mem_set_image,
      hV.mem_image_iff hu hb₀ (hband u hu) (hout u hu)]
  have hB₁ : V 1 '' B₀ = B₁ := himg 1 h01.2
  have hrest : ∀ p, 14 / 5 ≤ |X.relHeight p| → V 1 p = p := fun p hp =>
    hV.eq_self 1 p (.inr hp)
  have ha₁ : IsAdmissible A B₁ := hB₁ ▸
    IsSlabBall.isAdmissible_image (hB₁.symm ▸ hb₁) hrest hlev hAband hv.isAdmissible
  have ha₁' : IsAdmissible A' B₁ := hB₁ ▸ IsSlabBall.isAdmissible_image (hB₁.symm ▸ hb₁) hrest
    (hlev.trans Finset.subset_union_left) hA'' hv₀.isAdmissible
  have hs₁ : IsStraight A' B₁ := ⟨min (min w |X.unit|) (|X.unit| / 4), by positivity,
    fun a ha x z hz => by
      rcases hA'' a ha with h1 | h1
      · exact IsSlabBall.frontier_iff_band (r := -(3 / 2)) (by rwa [neg_neg]) (.inr rfl) h1 x
          (hz.trans (min_le_right _ _))
      have hfar : ∀ {z'}, |z' - a| ≤ |X.unit| → V 1 (x, z') = (x, z') := fun {z'} hz' => by
        refine hrest _ ?_
        rw [abs_div, lt_div_iff₀ hu] at h1
        rw [relHeight, abs_div, le_div_iff₀ hu]
        have := abs_sub_abs_le_abs_sub (a - X.level) (z' - X.level)
        rw [sub_sub_sub_cancel_right, abs_sub_comm a z'] at this
        show _ ≤ |z' - X.level|
        linarith
      rw [← hB₁, mem_frontier_image_of_eq (hfar (hz.trans ((min_le_left _ _).trans
        (min_le_right _ _)))), mem_frontier_image_of_eq (hfar (by simp [hu.le]))]
      rcases Finset.mem_union.1 ha with h2 | h2
      · exact hws a h2 x z (hz.trans ((min_le_left _ _).trans (min_le_left _ _)))
      · exact IsSlabBall.frontier_iff_band hb₀ (.inl rfl) h2 x (hz.trans (min_le_right _ _))⟩
  obtain ⟨Y, ψ, e, hψ, hYc, hl, hun, he, hY⟩ := X.exists_loop hb₀ hconn
  have habs : ∀ p, |Y.relHeight p| = |X.relHeight p| := fun p => by
    rcases hun with hun | hun <;> simp [relHeight, hl, hun, abs_div]
  have hbl : Y.bandLevels = X.bandLevels := by
    rcases hun with hun | hun
    · simp [bandLevels, levels, hl, hun]
    · ext z
      simp only [bandLevels, levels, hl, hun, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, mul_neg, sub_neg_eq_add, ← sub_eq_add_neg]
      tauto
  have hYA : ∀ a ∈ A', a ∈ Y.bandLevels ∨ 4 < |(a - Y.level) / Y.unit| := fun a ha => by
    have hq : |(a - Y.level) / Y.unit| = |(a - X.level) / X.unit| := habs (0, a)
    rw [hbl, hq]
    exact hA'' a ha
  -- in the model with the loop, for the path in one direction or the other
  have main : ∀ {Ψ : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)}, IsDiffeoPath Ψ →
      (∀ u ∈ Icc (0 : ℝ) 1, Y.IsBandBall (3 / 2 - 3 * u) (-(3 / 2) + 3 * u) (Ψ u '' unitBall)) →
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ p, 4 < |Y.relHeight p| →
        (p ∈ Ψ u '' unitBall ↔ p ∈ Ψ 0 '' unitBall)) →
      IsAdmissible A (Ψ 0 '' unitBall) → IsAdmissible A' (Ψ 0 '' unitBall) →
      IsStraight A' (Ψ 0 '' unitBall) →
      IsAdmissible A (Ψ 1 '' unitBall) → IsAdmissible A' (Ψ 1 '' unitBall) →
      IsStraight A' (Ψ 1 '' unitBall) → ∀ {χ χ'}, IsValue A (Ψ 0 '' unitBall) χ →
      IsValue A (Ψ 1 '' unitBall) χ' → MarkingEquiv (χ.trans ((Ψ 0).symm.trans (Ψ 1))) χ' := by
    intro Ψ hΨ hYb hYout a₀ a₀' s₀ a₁ a₁' s₁ χ χ' hχ hχ'
    obtain ⟨W, hW⟩ := Y.exists_isExchangeShift
    have hY₀ : Y.IsBandBall (3 / 2) (-(3 / 2)) (Ψ 0 '' unitBall) := by simpa using hYb 0 h01.1
    have hWimg : ∀ u ∈ Icc (0 : ℝ) 1, W u '' (Ψ 0 '' unitBall) = Ψ u '' unitBall := fun u hu => by
      ext p
      rw [← (W u).apply_symm_apply p, (EquivLike.injective (W u)).mem_set_image,
        hW.mem_image_iff hu hY₀ (hYb u hu) (hYout u hu)]
    obtain ⟨χ₀, -, hχ₀⟩ :=
      exists_isValue hY₀.1 s₀ a₀'
    have hχ₁ := hψ.isValue_exchange hYc (by norm_num) hY₀
      (hbl ▸ Finset.subset_union_right) hYA s₀ a₀' hW hχ₀
    rw [hWimg 1 h01.2] at hχ₁
    have hpath : MarkingEquiv (Ψ 1) ((Ψ 0).trans (W 1)) :=
      markingEquiv_of_paths hΨ ((IsDiffeoPath.const (Ψ 0)).trans hW.isDiffeoPath)
        (fun t ht => by rw [image_trans, hWimg t ht]) (.of_eqOn fun p _ => (hW.zero _).symm)
    have hk : χ.trans (Ψ 0).symm '' unitBall = unitBall := by
      obtain ⟨n, hn⟩ := isValue_iff.1 hχ
      rw [image_trans, hn.image_eq, symm_image_image]
    refine ((MarkingEquiv.of_eqOn fun p _ => rfl).trans ((hpath.comp_right hk).trans
      ((MarkingEquiv.of_eqOn fun p _ => ?_).trans
        ((hχ.markingEquiv_of_subset Finset.subset_union_left s₀ a₀ a₀' hχ₀).comp_left
          (W 1))))).trans
      (hχ'.markingEquiv_of_subset Finset.subset_union_left s₁ a₁ a₁' hχ₁).symm
    show W 1 (Ψ 0 ((Ψ 0).symm (χ p))) = W 1 (χ p)
    rw [Diffeomorph.apply_symm_apply]
  rcases he with rfl | rfl
  · refine main hΦ (fun u hu => ?_) (fun u hu p hp => hout u hu p (habs p ▸ hp))
      hv.isAdmissible hv₀.isAdmissible hs₀ ha₁ ha₁' hs₁ h h'
    have := (hY (3 / 2 - 3 * u) _).1 (by convert hband u hu using 2; ring)
    convert this using 2 <;> ring
  · have hrev : IsDiffeoPath fun u => Φ (1 - u) :=
      hΦ.reparam (contDiff_const.sub contDiff_id)
    have e0 : Φ (1 - 0) = Φ 1 := by rw [sub_zero]
    have e1 : Φ (1 - 1) = Φ 0 := by rw [sub_self]
    have hm := main hrev (fun u hu => ?_) (fun u hu p hp => ?_) (by rw [e0]; exact ha₁)
      (by rw [e0]; exact ha₁') (by rw [e0]; exact hs₁) (by rw [e1]; exact hv.isAdmissible)
      (by rw [e1]; exact hv₀.isAdmissible) (by rw [e1]; exact hs₀)
      (χ := φ') (χ' := φ) (by rw [e0]; exact h') (by rw [e1]; exact h)
    · simp only [e0, e1] at hm
      refine ((hm.comp_left ((Φ 0).symm.trans (Φ 1))).symm).trans (.of_eqOn fun p _ => ?_)
      show Φ 1 ((Φ 0).symm (Φ 0 ((Φ 1).symm (φ' p)))) = φ' p
      simp
    · have hu' : 1 - u ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
      have := (hY (3 / 2 - 3 * (1 - u)) _).1 (by convert hband (1 - u) hu' using 2; ring)
      convert this using 2 <;> ring
    · have hu' : 1 - u ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
      have hp' : 4 < |X.relHeight p| := habs p ▸ hp
      rw [hout (1 - u) hu' p hp', sub_zero]
      exact (hout 1 h01.2 p hp').symm

end SaddlePair

end HandleCalculus.Gamma4

end
