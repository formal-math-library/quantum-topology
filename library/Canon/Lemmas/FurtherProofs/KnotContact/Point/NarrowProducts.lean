/-
Discs over a thin knot with two positive chords at one narrow slice.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Point.FlatProducts
import Canon.Lemmas.FurtherProofs.KnotContact.Point.ProductTrails
import Canon.Lemmas.FurtherProofs.KnotContact.Point.WideEnds

/-!
# Products at a narrow slice

A disc of the model with a chord from the origin to a thin knot at a narrow slice on top, and a
chord back to the origin from the same slice, has only short chords at this slice between them.  So
does a building of discs, if its letters are short.

## Main results

* `KnotContact.Thin.IsTame.eventually_narrow_ends`: the discs.
* `KnotContact.Thin.IsTame.eventually_narrow_product`: the buildings.
-/

open Filter Set Braid Braid.ClosedBraid
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace KnotContact

open Compactness LinkCoordinates

namespace Thin

variable {n m : ℕ}

/-- **Buildings over a short chord at a narrow slice** are this chord. -/
theorem IsTame.eventually_trail_eq (hm : 0 < m) (C : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}, IsTame m C ρ r z →
      ∀ (K : SpaceKnot) (i₀ : Fin n), (∀ a, K 0 a = point r z ε i₀ (n * a)) →
      HasMorseLinkChords K 0 → (∀ s, ‖K 0 s‖ ≤ 3) →
      ∀ (S : LinkCoordinates K 0) (Θ : (Fin 3 → ℝ) → ℝ), Continuous Θ →
      (∀ v, HasAngle (n * v 0) (Θ v) (torusPoint K S.normal (v 0) (v 1)).2) →
      ∀ F : LinkChord K 0 → S.FramedChord, (∀ c, (F c).IsOver (c.cylinder false)) →
      ∀ x L g, IsModelTrail n Θ F x L g → (∀ q ∈ L, q.2.1.IsPure ∧ q.2.2 = false) →
        x.1.length < 1 → Real.cos (2 * m * (n * (endFraming F x).left 0)) < 0 → L = [(0, x)] := by
  have hk : ContDiff ℝ ∞ fun a : ℝ => Real.smoothTransition (5 - a) := by fun_prop
  have hk₀ (a : ℝ) : Real.smoothTransition (5 - a) ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have h1 (a : ℝ) (ha : a ≤ 4) : Real.smoothTransition (5 - a) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  filter_upwards [IsTame.eventually_isTurned_trail (n := n) hm C,
    IsTame.eventually_eq_top (n := n) hm C hk hk₀ h1] with ε hpure htop ρ r z h K i₀ hK hnd hK3 S Θ
      hΘ hΘ' F hF x L g hL
  obtain ⟨ψ, -, hpure⟩ := hpure h K i₀ hK hnd hK3 S Θ hΘ hΘ' F hF
  obtain ⟨φ, hφ, -⟩ := exists_periods_prod S.isSeifertNormal hΘ hΘ'
  unfold IsModelTrail at hL
  induction hL with
  | letter x => exact fun _ _ _ => rfl
  | @disc x k e A l g mem trail ih =>
    intro hx hx1 hx2
    have h2 (i : Fin k) (q) (hq : q ∈ l i) : q.2.1.IsPure ∧ q.2.2 = false :=
      hx (Prod.map _ id q)
        (List.mem_flatten.2 ⟨_, List.mem_ofFn.2 ⟨i, rfl⟩, List.mem_map_of_mem hq⟩)
    have h3 (i : Fin k) := (hpure _ _ _ (trail i) (h2 i)).1
    obtain ⟨h4, h5⟩ := (hpure x _ _ (.disc mem trail) hx).1
    obtain ⟨x, _⟩ := x
    obtain rfl : _ = false := h5
    obtain ⟨e', rfl⟩ : ∃ e' : Fin k → LinkChord K 0, e = fun i => (e' i, false) :=
      ⟨fun i => (e i).1, funext fun i => Prod.ext rfl (h3 i).2⟩
    obtain ⟨y, u, hu, hA⟩ := isDiscClass_of_isPure hF mem h4 fun i => (h3 i).1
    obtain ⟨rfl, h6⟩ := htop h K 0 i₀ hK S Θ hΘ hΘ' (fun c => F (c.toReebChord.toLinkChord 0))
      (fun c => hF _) _ _ _ y u A hu hA hx2 (.inl hx1)
    have h7 : e' = fun _ => x := funext fun i =>
      LinkChord.ext (congrArg Chord.start (h6 i)) (congrArg Chord.length (h6 i))
    subst h7
    have h8 := mem.eq_zero isCylindrical_modelStructure 0
    have h9 : φ (A 0 0, A 0 1) = 0 := by rw [h8.1, h8.2]; exact map_zero φ
    rw [List.ofFn_succ, List.ofFn_zero, List.flatten_singleton, ih 0 (h2 0) hx1 hx2,
      show Finset.Iic (Fin.castSucc (0 : Fin 1)) = {0} from rfl, Finset.sum_singleton,
      show Finset.Iio (0 : Fin 1) = ∅ from rfl, Finset.sum_empty, arcChange, hφ, h9]
    simp

/-- **Discs with both positive chords at one narrow slice** have no long chords, and their other
chords are at this slice, too. -/
theorem IsTame.eventually_narrow_ends (hm : 0 < m) (C : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}, IsTame m C ρ r z →
      (∀ i t, ⟪point r z ε i t, deriv (point r z ε i) t⟫ = 0 → Real.sin (2 * m * t) = 0) →
      ∀ (K : SpaceKnot) (i₀ : Fin n), (∀ a, K 0 a = point r z ε i₀ (n * a)) →
      HasMorseLinkChords K 0 → (∀ s, ‖K 0 s‖ < 2) →
      ∀ (S : LinkCoordinates K 0) (Θ : (Fin 3 → ℝ) → ℝ), Continuous Θ →
      (∀ v, HasAngle (n * v 0) (Θ v) (torusPoint K S.normal (v 0) (v 1)).2) →
      ∀ F : LinkChord K 0 → S.FramedChord, (∀ c, (F c).IsOver (c.cylinder false)) →
      ∀ (c : LinkChord K 0) (l : ℕ) (e : Fin (l + 1) → LinkChord K 0 × Bool)
        (A : Fin (l + 2) → Fin 3 → ℤ), S.IsLinkClass modelStructure F (c, false) (l + 1) e A →
      c.IsToKnot → (∀ i : Fin l, (e i.castSucc).1.IsPure ∧ (e i.castSucc).2 = false) →
      (e (Fin.last l)).1.IsFromKnot → (e (Fin.last l)).2 = true →
      Real.cos (2 * m * (n * (F c).left 0)) < 0 →
      (∃ q : ℤ, n * (F (e (Fin.last l)).1).right 0 = n * (F c).left 0 + q * (2 * Real.pi)) →
      ∀ s t : Fin (l + 1) → Fin 3 → ℝ,
      s = Fin.cons (F c).left (fun i : Fin l => (endFraming F (e i.castSucc)).right) →
      t = (fun j => (endFraming F (e j)).left + turns (A j.castSucc)) →
      (∀ i : Fin l, (e i.castSucc).1.length < 1) ∧
        (∀ i, t i 0 = s i 0 ∧ Real.cos (2 * m * (n * t i 0)) < 0) ∧
        ∃ δ : ℤˣ, |∑ j, (Θ (t j) - Θ (s j)) - δ * Real.pi| < 1 := by
  have hk : ContDiff ℝ ∞ fun a : ℝ => Real.smoothTransition (5 - a) := by fun_prop
  have hk₀ (a : ℝ) : Real.smoothTransition (5 - a) ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have h1 (a : ℝ) (ha : a ≤ 4) : Real.smoothTransition (5 - a) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  obtain ⟨B, hB⟩ := IsSteep.eventually_mixed_turns (n := n) hm C hk hk₀ h1
  filter_upwards [hB, IsSteep.eventually_flat_turns (n := n) hm C hk hk₀ h1,
    IsTame.eventually_sum_eq_zero (n := n) hm C hk hk₀ h1,
    IsSteep.eventually_ends (n := n) hm C one_pos] with ε hturn hflat hsum hends ρ r z h hcrit K i₀
      hK hnd hK2 S Θ hΘ hΘ' F hF c l e A hA hc he hlast hlast' hnarrow hslice s t hs ht
  obtain ⟨x, u, hu, hA⟩ := hA
  have hover i := isOver_endFraming hF (e i)
  have hR : ∀ x ∈ conormalCone K ∪ fibreCone 0, ‖x.1‖ ≤ 3 := by
    rintro x (⟨-, s, hs, -⟩ | hx)
    · rw [← hs]
      linarith [hK2 s]
    · rw [hx.1, norm_zero]
      norm_num
  -- the lengths
  have hlen := hu.sum_action_le isCylindrical_modelStructure (fun y hy hy' =>
    modelStructure_apply hy hy'.le) hR hnd
  have hnorm (x : LinkChord K 0) : x.length = ‖x.finish.1 - x.start.1‖ := by
    show _ = ‖x.start.1 + x.length • x.start.2 - x.start.1‖
    rw [add_sub_cancel_left, norm_smul, x.norm_start, mul_one, Real.norm_of_nonneg x.length_pos.le]
  have hc2 : c.length < 2 := by
    obtain ⟨a, ha, -⟩ := hc.2
    rw [hnorm, hc.1.1, sub_zero, ← ha]
    exact hK2 a
  have hu2 : (e (Fin.last l)).1.length < 2 := by
    obtain ⟨a, ha, -⟩ := hlast.1
    rw [hnorm, hlast.2.1, zero_sub, norm_neg, ← ha]
    exact hK2 a
  have hlong (i : Fin l) (hi : ¬ (e i.castSucc).1.length < 1) : 2 ≤ (e i.castSucc).1.length := by
    obtain ⟨-, -, ⟨h2, -⟩ | ⟨h2, -⟩⟩ := hends h.toIsSteep K 0 i₀ hK S Θ hΘ'
      (.ofReebChord ((e i.castSucc).1.toReebChord (he i).1)) (F (e i.castSucc).1) (hF _)
    exacts [absurd h2 hi, h2.1]
  -- the jumps at the short and the long chords
  have hjump (i : Fin l) : ∃ q : ℤ, n * s i.succ 0 - n * t i.castSucc 0 = q * (2 * Real.pi) +
      if (e i.castSucc).1.length < 1 then 0 else Real.pi := by
    have h2 : endFraming F (e i.castSucc) = F (e i.castSucc).1 := by
      rw [endFraming, (he i).2, cond_false]
    obtain ⟨k, ⟨q, hq⟩, h3⟩ := hends h.toIsSteep K 0 i₀ hK S Θ hΘ'
      (.ofReebChord ((e i.castSucc).1.toReebChord (he i).1)) (F (e i.castSucc).1) (hF _)
    simp only [hs, ht, Fin.cons_succ, Pi.add_apply, turns, h2]
    obtain ⟨h3, ⟨q', hq'⟩, -⟩ | ⟨h3, ⟨q', hq'⟩, -⟩ := h3
    · refine ⟨q - q' - n * A i.castSucc.castSucc 0, ?_⟩
      rw [if_pos (show (e i.castSucc).1.length < 1 from h3)]
      push_cast
      linear_combination hq - hq'
    · refine ⟨q - q' - 1 - n * A i.castSucc.castSucc 0, ?_⟩
      rw [if_neg (show ¬ (e i.castSucc).1.length < 1 from not_lt.2 (one_le_two.trans h3.1))]
      push_cast
      linear_combination hq - hq'
  have htotal : ∃ q : ℤ, ∑ j, n * (t j 0 - s j 0) = q * (2 * Real.pi) +
      ∑ i : Fin l, if (e i.castSucc).1.length < 1 then 0 else Real.pi := by
    choose q hq using hjump
    obtain ⟨q₀, hq₀⟩ := hslice
    refine ⟨q₀ + n * A (Fin.last l).castSucc 0 - ∑ i, q i - ∑ i : Fin l,
      if (e i.castSucc).1.length < 1 then 0 else 1, ?_⟩
    have h2 : n * t (Fin.last l) 0 - n * s 0 0 =
        (q₀ + n * A (Fin.last l).castSucc 0) * (2 * Real.pi) := by
      simp only [hs, ht, Fin.cons_zero, Pi.add_apply, turns, endFraming, hlast', cond_true]
      change n * ((F (e (Fin.last l)).1).right 0 + _) - _ = _
      linear_combination hq₀
    have h3 : ∑ i : Fin l, (n * s i.succ 0 - n * t i.castSucc 0) = (∑ i, q i : ℤ) * (2 * Real.pi) +
        ∑ i : Fin l, if (e i.castSucc).1.length < 1 then 0 else Real.pi := by
      rw [Finset.sum_congr rfl fun i _ => hq i, Finset.sum_add_distrib, Int.cast_sum,
        Finset.sum_mul]
    have h4 : ∑ i : Fin l, (if (e i.castSucc).1.length < 1 then 0 else Real.pi) =
        (∑ i : Fin l, if (e i.castSucc).1.length < 1 then 0 else 1 : ℤ) * Real.pi := by
      rw [Int.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp
    simp only [mul_sub, Finset.sum_sub_distrib] at h3 ⊢
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ fun j => n * s j 0]
    push_cast at h3 h4 ⊢
    linear_combination h2 - h3 - 2 * h4
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hstep : Real.pi / (2 * m) ≤ Real.pi / 2 := by
    have h2 : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
    gcongr
    linarith
  have hpi := Real.pi_pos
  have htop (f : Fin (l + 1) → ℝ) : ∑ j ∈ Finset.Icc 0 (Fin.last l), f j = ∑ j, f j := by
    congr 1
    ext i
    simp [Fin.le_last]
  obtain ⟨q, hq⟩ := htotal
  have hshort (i : Fin l) : (e i.castSucc).1.length < 1 := by
    by_contra hi
    -- the other ones are short
    have h2 (j : Fin l) (hj : j ≠ i) : (e j.castSucc).1.length < 1 := by
      by_contra hj'
      have h3 : ∑ k ∈ {i, j}, LinkChord.action (e (Fin.castSucc k)) ≤
          ∑ k : Fin l, LinkChord.action (e k.castSucc) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => by
          rw [LinkChord.action, (he k).2]
          exact (e k.castSucc).1.length_pos.le
      rw [Finset.sum_pair hj.symm] at h3
      rw [Fin.sum_univ_castSucc] at hlen
      simp only [LinkChord.action, (he _).2, hlast', cond_true, cond_false] at h3 hlen
      linarith [hlong i hi, hlong j hj']
    rw [Fintype.sum_eq_single i fun j hj => if_pos (h2 j hj), if_neg hi] at hq
    obtain ⟨h3, -⟩ := hflat h.toIsSteep hcrit K i₀ hK S Θ hΘ hΘ' l x u c (fun i => (e i).1)
      (fun i => (e i).2) hu hc he hlast' hlast (F c) (fun i => endFraming F (e i)) A (hF c) hover hA
      s t hs ht ⟨i, not_lt.1 hi⟩
    have h4 := h3 0 (Fin.last l)
    rw [htop, hq, abs_le] at h4
    obtain h5 | h5 := lt_or_ge q 0
    · have h6 : (q : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h5
      nlinarith [h4.1]
    · have h6 : (0 : ℝ) ≤ q := by exact_mod_cast h5
      nlinarith [h4.2]
  obtain ⟨_, _, _, _, -, -, -, -, -, -, h2, -⟩ := hturn h.toIsSteep hcrit K i₀ hK S Θ hΘ hΘ' l x u c
    (fun i => (e i).1) (fun i => (e i).2) hu hc he (by rwa [if_pos hlast']) (F c)
    (fun i => endFraming F (e i)) A (hF c) hover hA s t hs ht
  obtain ⟨σ, δ, hδ, h3, h4⟩ := h2 hlast' hshort
  have hzero : ∑ j, n * (t j 0 - s j 0) = 0 := by
    have h5 := h3 0 (Fin.last l)
    have h6 := h4 (Fin.last l)
    rw [← Fin.top_eq_last, Finset.Iic_top] at h6
    rw [htop] at h5
    rw [Finset.sum_eq_zero fun i _ => if_pos (hshort i), add_zero] at hq
    rw [hq] at h5 h6 ⊢
    obtain rfl : q = 0 := by
      by_contra h7
      obtain h7 | h7 := lt_or_gt_of_ne h7
      · have h8 : (q : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h7
        obtain rfl | rfl := Int.units_eq_one_or σ <;> simp at h5 h6 <;> nlinarith
      · have h8 : (1 : ℝ) ≤ q := by exact_mod_cast h7
        obtain rfl | rfl := Int.units_eq_one_or σ <;> simp at h5 h6 <;> nlinarith
    simp
  replace hsum := hsum h hcrit K i₀ hK S Θ hΘ hΘ' l x u c (fun i => (e i).1) (fun i => (e i).2) hu
    hc (fun i => ⟨(he i).1, (he i).2, hshort i⟩) hlast' hlast (F c) (fun i => endFraming F (e i)) A
    (hF c) hover hA s t hs ht (by rwa [hs, Fin.cons_zero]) hzero
  have heq (i) : t i 0 = s i 0 := by
    have h2 : n * (t i 0 - s i 0) = 0 := by
      induction i using Fin.cases with
      | zero => exact (Blocks.sum_Iic_zero _).symm.trans (hsum 0)
      | succ i =>
        have h3 := hsum i.succ
        rwa [Blocks.sum_Iic_succ, hsum, zero_add] at h3
    exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left (Nat.cast_ne_zero.2 i₀.pos.ne'))
  refine ⟨hshort, fun i => ⟨heq i, ?_⟩, δ, hδ⟩
  induction i using Fin.induction with
  | zero => rwa [heq, hs, Fin.cons_zero]
  | succ i ih =>
    obtain ⟨q, hq⟩ := hjump i
    rw [if_pos (hshort i), add_zero] at hq
    rw [heq, show 2 * m * (n * s i.succ 0) = 2 * m * (n * t i.castSucc 0) +
      (2 * m * q : ℤ) * (2 * Real.pi) by push_cast; linear_combination 2 * m * hq,
      Real.cos_add_int_mul_two_pi]
    exact ih

/-- The changes up to a puncture of a disc with a last one, from the ends of its arcs. -/
theorem sum_arcChange {X : Type} {G : Type*} [AddCommGroup G] (f : (Fin 3 → ℝ) → G)
    {left right : X → Fin 3 → ℝ} {c : X} {l : ℕ} {e : Fin (l + 1) → X}
    {A : Fin (l + 2) → Fin 3 → ℤ} (i : Fin (l + 1)) :
    ∑ j ∈ Finset.Iic i.castSucc, arcChange f left right c e A j = ∑ j ∈ Finset.Iic i,
      (f (left (e j) + turns (A j.castSucc)) - f ((Fin.cons (left c) fun i : Fin l =>
        right (e i.castSucc) : Fin (l + 1) → Fin 3 → ℝ) j)) := by
  rw [← Fin.map_castSuccEmb_Iic, Finset.sum_map]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fin.coe_castSuccEmb, arcChange, Fin.snoc_castSucc]
  induction j using Fin.cases with
  | zero => rfl
  | succ j => rfl

/-- **Buildings with both positive chords at one narrow slice** are discs, with all letters at this
slice, if these are short. -/
theorem IsTame.eventually_narrow_product (hm : 0 < m) (C : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}, IsTame m C ρ r z →
      (∀ i t, ⟪point r z ε i t, deriv (point r z ε i) t⟫ = 0 → Real.sin (2 * m * t) = 0) →
      ∀ (K : SpaceKnot) (i₀ : Fin n), (∀ a, K 0 a = point r z ε i₀ (n * a)) →
      HasMorseLinkChords K 0 → (∀ s, ‖K 0 s‖ < 2) →
      ∀ (S : LinkCoordinates K 0) (Θ : (Fin 3 → ℝ) → ℝ), Continuous Θ →
      (∀ v, HasAngle (n * v 0) (Θ v) (torusPoint K S.normal (v 0) (v 1)).2) →
      ∀ F : LinkChord K 0 → S.FramedChord, (∀ c, (F c).IsOver (c.cylinder false)) →
      ∀ (c d : LinkChord K 0) L, c.IsToKnot → IsProductTrail n Θ F c L →
      (∀ q ∈ L, q.2.1.IsPure ∧ q.2.2 = false ∨ q.2 = (d, true)) →
      L.Pairwise (fun q q' => q.2.1.IsPure ∨ q'.2.1.IsPure) →
      Real.cos (2 * m * (n * (F c).left 0)) < 0 →
      (∃ q : ℤ, n * (F d).right 0 = n * (F c).left 0 + q * (2 * Real.pi)) →
      ∃ (l : ℕ) (e : Fin (l + 1) → LinkChord K 0 × Bool) (A : Fin (l + 2) → Fin 3 → ℤ),
        S.IsLinkClass modelStructure F (c, false) (l + 1) e A ∧
        (∀ i : Fin l, (e i.castSucc).1.IsPure ∧ (e i.castSucc).2 = false ∧
          (e i.castSucc).1.length < 1) ∧ e (Fin.last l) = (d, true) ∧
        ∀ s t : Fin (l + 1) → Fin 3 → ℝ,
        s = Fin.cons (F c).left (fun i : Fin l => (endFraming F (e i.castSucc)).right) →
        t = (fun j => (endFraming F (e j)).left + turns (A j.castSucc)) →
        L = List.ofFn (fun i => ((0, ∑ j ∈ Finset.Iic i, (Θ (t j) - Θ (s j))), e i)) ∧
          (∀ i, t i 0 = s i 0) ∧ ∃ δ : ℤˣ, |∑ j, (Θ (t j) - Θ (s j)) - δ * Real.pi| < 1 := by
  filter_upwards [IsTame.eventually_trail_eq (n := n) hm C,
    IsTame.eventually_isTurned_trail (n := n) hm C,
    IsTame.eventually_narrow_ends (n := n) hm C] with ε htrail hpure hends ρ r z h hcrit K i₀ hK hnd
      hK2 S Θ hΘ hΘ' F hF c d L hc hL hL₁ hL₂ hnarrow hslice
  replace htrail := htrail h K i₀ hK hnd (fun s => by linarith [hK2 s]) S Θ hΘ hΘ' F hF
  obtain ⟨ψ, -, hpure⟩ := hpure h K i₀ hK hnd (fun s => by linarith [hK2 s]) S Θ hΘ hΘ' F hF
  obtain ⟨l, e, A, M, g, mem, he, hlast, hlast', hM, rfl⟩ := hL
  -- the letters
  have hmem {i : Fin (l + 1)} {q} (hq : q ∈ M i) : q.2.1.IsPure ∧ q.2.2 = false ∨ q.2 = (d, true) :=
    hL₁ (Prod.map _ id q)
      (List.mem_flatten.2 ⟨_, List.mem_ofFn.2 ⟨i, rfl⟩, List.mem_map_of_mem hq⟩)
  have hnot : ¬ (e (Fin.last l)).1.IsPure :=
    LinkChord.LeavesKnot.not_isPure (x := e (Fin.last l))
      (by rw [LinkChord.LeavesKnot, hlast']; exact hlast) S.ne
  have hd : e (Fin.last l) = (d, true) :=
    (hmem (i := Fin.last l) (q := (0, e (Fin.last l))) (by simp [hM])).resolve_left
      fun h => hnot h.1
  rw [List.pairwise_flatten] at hL₂
  have h2 (i : Fin l) : ∀ q ∈ M i.castSucc, q.2.1.IsPure ∧ q.2.2 = false := fun q hq => by
    refine (hmem hq).resolve_right fun h3 => ?_
    obtain h4 | h4 := List.pairwise_ofFn.1 hL₂.2 (Fin.castSucc_lt_last i) _
      (List.mem_map_of_mem hq) _
      (List.mem_map_of_mem (a := (0, e (Fin.last l))) (hM ▸ List.mem_singleton_self _))
    · refine hnot ?_
      rw [hd, ← h3]
      exact h4
    · exact hnot h4
  obtain ⟨hshort, heq, hδ⟩ := hends h hcrit K i₀ hK hnd hK2 S Θ hΘ hΘ' F hF c l e A mem hc
    (fun i => ⟨(he i).1, (he i).2.1⟩) hlast hlast' hnarrow (by rwa [hd]) _ _ rfl rfl
  have h3 (i : Fin l) : M i.castSucc = [(0, e i.castSucc)] := by
    refine htrail _ _ _ (he i).2.2 (h2 i) (hshort i) ?_
    have h3 := (heq i.castSucc).2
    rwa [show 2 * m * (n * ((endFraming F (e i.castSucc)).left + turns (A i.castSucc.castSucc)) 0) =
      2 * m * (n * (endFraming F (e i.castSucc)).left 0) +
        (2 * m * n * A i.castSucc.castSucc 0 : ℤ) * (2 * Real.pi) by simp [turns]; ring,
      Real.cos_add_int_mul_two_pi] at h3
  have h4 (i) : M i = [(0, e i)] := by
    induction i using Fin.lastCases with
    | last => exact hM
    | cast i => exact h3 i
  have h5 (i : Fin (l + 1)) : ∑ j ∈ Finset.Iio i, g j = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2
      ((Finset.mem_Iio.1 hj).trans_le (Fin.le_last i)).ne
    exact ((hpure _ _ _ (he j).2.2 (h2 j)).2.1.of_not_long (not_le.2 (hshort j))).2.1
  refine ⟨l, e, A, mem, fun i => ⟨(he i).1, (he i).2.1, hshort i⟩, hd, fun s t hs ht => ?_⟩
  subst hs ht
  refine ⟨?_, fun i => (heq i).1, hδ⟩
  simp only [h4, h5, add_zero, List.map_singleton]
  refine Eq.trans ?_ (List.flatMap_singleton' _)
  rw [List.flatMap_def, List.map_ofFn]
  refine congrArg (List.flatten ∘ List.ofFn) (funext fun i => ?_)
  rw [sum_arcChange]
  refine congrArg (fun p => [(p, e i)]) ((add_zero _).trans (Prod.ext ?_ ?_))
  · rw [Prod.fst_sum]
    exact Finset.sum_eq_zero fun j _ => sub_eq_zero.2 (congrArg ((n : ℝ) * ·) (heq j).1)
  · exact Prod.snd_sum

end Thin

end KnotContact
