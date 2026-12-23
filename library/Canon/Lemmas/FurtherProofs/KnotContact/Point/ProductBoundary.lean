/-
The boundaries of discs over a thin knot with two positive ends at one slice.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Point.MixedBoundary
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.MixedStructures

/-!
# The boundaries of product discs over a thin knot

A disc of the quadric with a chord from the centre to a thin knot at infinity and one back at its
last puncture, both at one slice, does not turn round the axis.  So its other chords are short, and
its boundary lies over the centre or near this slice.

## Main result

* `KnotContact.Thin.IsSteep.eventually_product_boundary_mem`
-/

open Filter Set
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace KnotContact.Thin

open Compactness (stripCylinder)

variable {n m : ℕ}

/-- The arcs and the jumps between them make up the way from the first to the last end. -/
private theorem exists_sum_sub_eq {l : ℕ} {a b : Fin (l + 1) → ℝ} {c : Fin l → ℝ}
    (h : ∀ i : Fin l, ∃ q : ℤ, a i.succ - b i.castSucc = c i + q * (2 * Real.pi)) :
    ∃ q : ℤ, ∑ j, (b j - a j) + ∑ i, c i = b (Fin.last l) - a 0 + q * (2 * Real.pi) := by
  choose q hq using h
  refine ⟨-∑ i, q i, ?_⟩
  have h1 := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => hq i
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul] at h1
  rw [Finset.sum_sub_distrib, Fin.sum_univ_castSucc b, Fin.sum_univ_succ a]
  push_cast
  linarith

/-- **Where the boundaries of product discs lie.**  If both mixed chords are at one slice, the other
chords are short, and the boundary stays over the origin or within one slice. -/
theorem IsSteep.eventually_product_boundary_mem (hm : 0 < m) (C : ℝ) {k₀ : ℝ → ℝ}
    (hk : ContDiff ℝ ∞ k₀) (hk₀ : ∀ a, k₀ a ∈ Icc (0 : ℝ) 1) (h1 : ∀ a ≤ 4, k₀ a = 1) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}, IsSteep m C ρ r z →
      (∀ i t, ⟪point r z ε i t, deriv (point r z ε i) t⟫ = 0 → Real.sin (2 * m * t) = 0) →
      ∀ K : SpaceKnot, IsKnot r z ε K →
      ∀ (l : ℕ) (x : Fin (l + 1) → ℝ) (u : ℂ → Phase) (c : LinkChord K 0)
        (e : Fin (l + 1) → LinkChord K 0) (b : Fin (l + 1) → Bool),
      IsDisc (conormalCone K ∪ fibreCone 0) (quadricStructure fun q => k₀ (‖q‖ ^ 2)) x u
        (c.cylinder false) (fun i => (e i).cylinder (b i)) →
      c.IsToKnot → (∀ i : Fin l, (e i.castSucc).IsPure ∧ b i.castSucc = false) →
      b (Fin.last l) = true → (e (Fin.last l)).IsFromKnot →
      ∑ i : Fin l, (e i.castSucc).length < 4 →
      ∀ (i j : Fin n) (θ : ℝ), point r z ε i θ = c.finish.1 →
        point r z ε j θ = (e (Fin.last l)).start.1 →
      (∀ i : Fin l, (e i.castSucc).length < 1) ∧ ∀ y : ℝ, (∀ j, y ≠ x j) →
        (u y).1 = 0 ∨ (u y).1 ∈
          strandsOver r z ε (Icc (θ - Real.pi / (2 * m)) (θ + Real.pi / (2 * m))) := by
  obtain ⟨B, hB⟩ := IsSteep.eventually_mixed_turns (n := n) hm C hk hk₀ h1
  filter_upwards [self_mem_nhdsWithin, hB, IsSteep.eventually_ends (n := n) hm C one_pos]
    with ε (hε : 0 < ε) hturn hends ρ r z h hcrit K ⟨i₀, hK⟩ l x u c e b hu hc hpure hb hlast hsum i
      j θ hθ hθ'
  obtain ⟨S, Θ, F, hΘ, hΘ', hF⟩ := exists_linkCoordinates h.toIsConfLoop hε hK
  obtain ⟨g, hg⟩ : ∃ g : Fin (l + 1) → S.FramedChord, ∀ i, (g i).IsOver ((e i).cylinder (b i)) :=
    ⟨_, fun i => LinkCoordinates.isOver_endFraming hF (e i, b i)⟩
  have hfr := hu.isFramedDisc (hF c) hg
  obtain ⟨A, hA⟩ := hfr.exists_hasClasses hu.strictMono
  obtain ⟨s, hs⟩ : ∃ s : Fin (l + 1) → Fin 3 → ℝ,
    s = Fin.cons (F c).left fun i : Fin l => (g i.castSucc).right := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : Fin (l + 1) → Fin 3 → ℝ,
    t = fun j => (g j).left + turns (A j.castSucc) := ⟨_, rfl⟩
  obtain ⟨w, lift, Λ, Ψ, hw, hang, hst, hw1, -, hflat, hprod, hwK, σ, hσ⟩ := hturn h hcrit K i₀ hK S
    Θ hΘ hΘ' l x u c e b hu hc hpure (by simpa [hb] using hlast) (F c) g A (hF c) hg hA s t hs ht
  have hw0 : 0 < Real.pi / (2 * m) := by positivity
  have hwπ : Real.pi / (2 * m) ≤ Real.pi / 2 := by
    have hm' : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
    exact div_le_div_of_nonneg_left Real.pi_pos.le two_pos (by linarith)
  -- the ends of the arcs
  have hne {q : Phase} (hq : q ∈ unitConormal K) : q.1 ≠ 0 := fun h0 => by
    obtain ⟨a, ha, -⟩ := hq
    exact S.ne a (ha.trans h0)
  have hpt {v : Fin 3 → ℝ} {q : Phase} (hv : torusPoint K S.normal (v 0) (v 1) = q) :
      point r z ε i₀ (n * v 0) = q.1 := (hK _).symm.trans (congrArg Prod.fst hv)
  have htop : point r z ε i₀ (n * s 0 0) = c.finish.1 := by
    have h2 := (F c).torusPoint_left ((hF c).curve_ends.1 ▸ hne hc.2) 0
    rw [turns_zero, add_zero, (hF c).curve_ends.1] at h2
    rw [hs, Fin.cons_zero]
    exact hpt h2
  have hbot : point r z ε i₀ (n * t (Fin.last l) 0) = (e (Fin.last l)).start.1 := by
    have h2 := (hg (Fin.last l)).curve_ends.1
    rw [hb, cond_true] at h2
    rw [ht]
    exact hpt (((g _).torusPoint_left (h2 ▸ hne hlast.1) _).trans h2)
  have hover (i : Fin l) : (g i.castSucc).IsOver (stripCylinder
      (.ofReebChord ((e i.castSucc).toReebChord (hpure i).1), false)) := by
    have h2 := hg i.castSucc
    rwa [(hpure i).2] at h2
  have hjump (i : Fin l) : ((e i.castSucc).length < 1 ∨ 2 ≤ (e i.castSucc).length) ∧
      ∃ q : ℤ, n * s i.succ 0 - n * t i.castSucc 0 =
        (if (e i.castSucc).length < 1 then 0 else Real.pi) + q * (2 * Real.pi) := by
    obtain ⟨k, ⟨a, ha⟩, ⟨h3, ⟨b, hb⟩, -⟩ | ⟨h3, ⟨b, hb⟩, -⟩⟩ :=
      hends h K 0 i₀ hK S Θ hΘ' _ _ (hover i)
    · replace h3 : (e i.castSucc).length < 1 := h3
      refine ⟨.inl h3, a - b - n * A i.castSucc.castSucc 0, ?_⟩
      rw [if_pos h3]
      simp only [hs, ht, Fin.cons_succ, Pi.add_apply, turns]
      push_cast
      linear_combination ha - hb
    · replace h3 : 2 ≤ (e i.castSucc).length := h3.1
      refine ⟨.inr h3, a - b - n * A i.castSucc.castSucc 0 - 1, ?_⟩
      rw [if_neg (not_lt.2 (one_le_two.trans h3))]
      simp only [hs, ht, Fin.cons_succ, Pi.add_apply, turns]
      push_cast
      linear_combination ha - hb
  obtain ⟨q, hq⟩ := exists_sum_sub_eq (a := fun j => n * s j 0) (b := fun j => n * t j 0)
    fun i => (hjump i).2
  obtain ⟨-, q₀, hq₀⟩ := eq_of_point_eq h.toIsConfLoop hε (htop.trans hθ.symm)
  obtain ⟨-, q₁, hq₁⟩ := eq_of_point_eq h.toIsConfLoop hε (hbot.trans hθ'.symm)
  have htotal : ∃ q : ℤ, ∑ j, n * (t j 0 - s j 0) =
      q * (2 * Real.pi) - ∑ i : Fin l, if (e i.castSucc).length < 1 then 0 else Real.pi := by
    refine ⟨q₁ - q₀ + q, ?_⟩
    simp only [mul_sub]
    push_cast
    linear_combination hq + hq₁ - hq₀
  have hshort (i : Fin l) : (e i.castSucc).length < 1 := by
    by_contra hi
    obtain ⟨-, -, h2, -⟩ := hflat (.inr ⟨i, not_lt.1 hi⟩)
    replace h2 := h2 (Fin.last l)
    have h3 : ∑ i : Fin l, (if (e i.castSucc).length < 1 then 0 else Real.pi) = Real.pi := by
      refine (Finset.sum_eq_single i (fun i' _ hne' => if_pos ?_) (by simp)).trans (if_neg hi)
      by_contra hi'
      have h4 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {i, i'})
        (f := fun i : Fin l => (e i.castSucc).length) fun i _ _ => (e i.castSucc).length_pos.le
      rw [Finset.sum_pair hne'.symm] at h4
      linarith [(hjump i).1.resolve_left hi, (hjump i').1.resolve_left hi']
    obtain ⟨q, hq⟩ := htotal
    rw [← Fin.top_eq_last, Finset.Iic_top, hq, h3] at h2
    have h5 := abs_le.1 (h2.trans hwπ)
    have hpi := Real.pi_pos
    have h6 : (0 : ℝ) < q := by by_contra! h6; nlinarith
    have h7 : (q : ℝ) < 1 := by by_contra! h7; nlinarith
    have h8 : 0 < q := by exact_mod_cast h6
    have h9 : q < 1 := by exact_mod_cast h7
    omega
  have hzero : ∑ j, n * (t j 0 - s j 0) = 0 := by
    obtain ⟨σ, -, -, h2, h3⟩ := hprod hb hshort
    obtain ⟨q, hq⟩ := htotal
    replace h2 := h2 0 (Fin.last l)
    replace h3 := h3 (Fin.last l)
    rw [← Fin.top_eq_last, Finset.Iic_top] at h3
    rw [show Finset.Icc 0 (Fin.last l) = Finset.univ by ext; simp [Fin.le_last]] at h2
    simp only [hshort, if_true, Finset.sum_const_zero, sub_zero] at hq
    have hpi := Real.pi_pos
    have h4 : -1 < (q : ℝ) ∧ (q : ℝ) < 1 := by
      rw [hq] at h2 h3
      obtain rfl | rfl := Int.units_eq_one_or σ <;> push_cast at h2 h3 <;>
        constructor <;> by_contra! h5 <;> nlinarith
    have h5 : -1 < q := by exact_mod_cast h4.1
    have h6 : q < 1 := by exact_mod_cast h4.2
    obtain rfl : q = 0 := by omega
    rw [hq, Int.cast_zero, zero_mul]
  refine ⟨hshort, fun y hy => ?_⟩
  obtain hyl | hyl := (hy (Fin.last l)).lt_or_gt
  swap
  · refine .inl (hfr.mem_fibreCone (fun j => hu.strictMono.monotone (Fin.le_last j)) ?_ hyl).1
    rw [(hg _).curve_ends.2, hb, cond_true]
    exact hlast.2.1
  obtain ⟨i', hi'⟩ := exists_mem_cutArc hu.strictMono hy
  obtain ⟨j', rfl⟩ : ∃ j' : Fin (l + 1), j'.castSucc = i' := Fin.exists_castSucc_eq.2 fun h2 => by
    have h3 := hi' (Fin.last l)
    rw [h2, if_pos (Fin.castSucc_lt_last _)] at h3
    exact h3.not_gt hyl
  have hj := hσ j' y hi'
  obtain ⟨q, hq, hq'⟩ := start_sub_sum (a := fun j => n * s j 0) (b := fun j => n * t j 0)
    (P := fun _ => True) (fun i => by
      obtain ⟨-, q, hq⟩ := hjump i
      rw [if_pos (hshort i)] at hq
      exact ⟨2 * q, fun _ => even_two_mul _, by push_cast; linear_combination hq⟩) j'
  obtain ⟨q, rfl⟩ := hq fun _ => trivial
  have h2 (i) := (sin_slice_eq_zero_iff hm).1 (hst i).1
  have h3 (i) := (sin_slice_eq_zero_iff hm).1 (hst i).2
  have h4 := AddSubgroup.mem_zmultiples (Real.pi / (2 * m))
  have h5 := mem_Icc_of_abs_sub_le hm (σ := σ) (neg_mem h4) h4
    (sub_mem (h2 j') (sum_mem fun i (_ : i ∈ Finset.Iio j') => sub_mem (h3 i) (h2 i)))
    (hang.abs_sub_le (lift y)) (by
      rw [hzero, mul_zero, zero_add] at hj
      convert hj using 2
      simp only [mul_sub]
      ring)
  rw [hq'] at h5
  refine .inr (mem_strandsOver_of_eq h.toIsConfLoop ((hK _).symm.trans (hwK y hyl hy)) (q + q₀)
    (a := θ + (n * lift y 0 - (n * s 0 0 + ↑(q + q) * Real.pi))) ?_ ?_)
  · push_cast
    linear_combination hq₀
  · obtain rfl | rfl := Int.units_eq_one_or σ <;> push_cast at h5 ⊢ <;>
      exact ⟨by linarith [h5.1, h5.2], by linarith [h5.1, h5.2]⟩

end KnotContact.Thin
