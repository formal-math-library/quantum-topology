/-
Discs of the quadric over a thin knot whose top is a chord at a narrow slice.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.DiscLengths
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.DiscTurns
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.NarrowSlices
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.OneCycle
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.TameFamilies

/-!
# Narrow slices bound nothing

A disc of the quadric over a thin knot without a turn joins its top to chords near the same slice,
which form a detour between the ends of the top.  At a narrow slice there is no such detour.

## Main result

* `KnotContact.Thin.IsTame.eventually_eq_top`: for all strands with a given bound at once.
-/

open Filter Set Braid
open scoped ContDiff Topology

noncomputable section

namespace KnotContact.Thin

variable {n : ℕ} {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ} {ε : ℝ}

open Compactness (Chord stripCylinder)

/-- A chord is determined by its ends. -/
private theorem chord_eq {L : Set Phase} {c d : Chord L} (h1 : c.start.1 = d.start.1)
    (h2 : c.start.1 + c.length • c.start.2 = d.start.1 + d.length • d.start.2) : c = d := by
  rw [h1, add_right_inj] at h2
  have h3 : c.length = d.length := by
    simpa [norm_smul, c.norm_start, d.norm_start, abs_of_pos c.length_pos, abs_of_pos d.length_pos]
      using congrArg norm h2
  rw [h3] at h2
  exact Chord.ext (Prod.ext h1 (smul_right_injective Space d.length_pos.ne' h2)) h3

/-- The coordinates of the ends of a chord. -/
private theorem apply_coordinates {K : SpaceKnot} {p : Space} {S : LinkCoordinates K p}
    {c : Chord (conormalCone K)} {f : S.FramedChord} (hf : f.IsOver (stripCylinder (c, false))) :
    K 0 (f.right 0) = c.start.1 ∧ K 0 (f.left 0) = c.start.1 + c.length • c.start.2 := by
  have h1 {x : Phase} {g} {v : Fin 3 → ℝ} (hx : x.1 ∈ range (K 0)) (h : S.HasCoordinates x g v) :
      K 0 (v 0) = x.1 := by
    obtain ⟨h2, -⟩ | ⟨h2, -⟩ := h
    · obtain ⟨s, hs⟩ := hx
      exact absurd (hs.trans h2) (S.ne s)
    · exact congrArg Prod.fst h2
  have h2 : (f.curve 0).1 = c.start.1 := by
    have := congrArg Prod.fst (hf 0 (by simp [endStrip, Real.pi_pos.le])).2
    simpa [stripCylinder, flowCylinder, unitCovector] using this.symm
  have h3 : (f.curve Real.pi).1 = c.start.1 + c.length • c.start.2 := by
    have := congrArg Prod.fst (hf (Real.pi * Complex.I) (by simp [endStrip, Real.pi_pos.le])).2
    simpa [stripCylinder, flowCylinder, unitCovector, Real.pi_ne_zero] using this.symm
  obtain ⟨-, s, hs, -⟩ := c.start_mem
  obtain ⟨-, t, ht, -⟩ := c.finish_mem
  exact ⟨(h1 ⟨s, hs.trans h2.symm⟩ f.right_mem).trans h2,
    (h1 ⟨t, ht.trans h3.symm⟩ f.left_mem).trans h3⟩

variable {m : ℕ}

/-- The angles at the ends of a chord. -/
private theorem angle_ends (hm : 0 < m) (h : IsConfLoop ρ r z) (hε : 0 < ε) {i : Fin n} {a b : ℝ}
    {x : ChordName n m} (ha : point r z ε i a = x.start r z ε)
    (hb : point r z ε i b = x.finish r z ε) :
    Real.sin (2 * m * b) = 0 ∧ ∃ q : ℤ, a = b + q * Real.pi := by
  obtain ⟨k, q, hq⟩ : ∃ (k : Fin (4 * m)) (q : ℤ), b = k * (Real.pi / (2 * m)) + q * Real.pi ∧
      ∃ q' : ℤ, a = k * (Real.pi / (2 * m)) + q' * (2 * Real.pi) := by
    rcases x with ⟨k, p⟩ | ⟨k, j, l⟩
    · obtain ⟨-, q, hq⟩ := eq_of_point_eq h hε ha
      obtain ⟨-, q', hq'⟩ := eq_of_point_eq h hε hb
      exact ⟨k, 2 * q', by push_cast; linarith, q, by linarith⟩
    · obtain ⟨-, q, hq⟩ := eq_of_point_eq h hε ha
      obtain ⟨-, q', hq'⟩ := eq_of_point_eq h hε hb
      exact ⟨k, 2 * q' + 1, by push_cast; linarith, q, by linarith⟩
  obtain ⟨hb', q', ha'⟩ := hq
  refine ⟨?_, 2 * q' - q, ?_⟩
  · rw [hb', mul_add, angle_mul hm]
    have h1 : (k : ℝ) * Real.pi + 2 * m * (q * Real.pi) = ((k : ℕ) + 2 * m * q : ℤ) * Real.pi := by
      push_cast
      ring
    rw [h1, Real.sin_int_mul_pi]
  · rw [ha', hb']
    push_cast
    ring

/-- The angles along a boundary, when it jumps by multiples of a period between the arcs. -/
theorem exists_jumps {k : ℕ} {L p : ℝ} (hp : p ≠ 0) (α β : Fin (k + 1) → ℝ) (h0 : α 0 = L)
    (h : ∀ i : Fin k, ∃ q : ℤ, α i.succ = β i.castSucc + q * p) :
    ∃ l : Fin (k + 1) → ℤ, l 0 = 0 ∧
      (∀ j, β j = L + ∑ i ∈ Finset.Iic j, (β i - α i) + l j * p) ∧
      ∀ i : Fin k, α i.succ = L + ∑ i ∈ Finset.Iic i.castSucc, (β i - α i) + l i.succ * p := by
  have h1 (i : Fin k) : ∑ i ∈ Finset.Iic i.succ, (β i - α i) =
      β i.succ - α i.succ + ∑ i ∈ Finset.Iic i.castSucc, (β i - α i) := by
    have h2 : Finset.Iic i.succ = insert i.succ (Finset.Iic i.castSucc) := by
      ext j
      simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_def, Fin.ext_iff, Fin.val_succ,
        Fin.val_castSucc]
      omega
    rw [h2, Finset.sum_insert (by simp [Fin.le_def])]
  have h2 (j : Fin (k + 1)) :
      ∃ l : ℤ, β j = L + ∑ i ∈ Finset.Iic j, (β i - α i) + l * p := by
    induction j using Fin.induction with
    | zero => exact ⟨0, by simp [show Finset.Iic (0 : Fin (k + 1)) = {0} from rfl, h0]⟩
    | succ i ih =>
      obtain ⟨l, hl⟩ := ih
      obtain ⟨q, hq⟩ := h i
      refine ⟨l + q, ?_⟩
      rw [h1]
      push_cast
      linarith
  choose l hl using h2
  refine ⟨l, ?_, hl, fun i => ?_⟩
  · have h3 := hl 0
    rw [show Finset.Iic (0 : Fin (k + 1)) = {0} from rfl, Finset.sum_singleton, h0] at h3
    have h4 : (l 0 : ℝ) * p = 0 := by linarith
    exact_mod_cast (mul_eq_zero.1 h4).resolve_right hp
  · have h3 := hl i.succ
    rw [h1] at h3
    linarith

/-- **Narrow slices bound nothing.**  A disc of the quadric whose top is a chord at a narrow slice
is the cylinder over it, unless it joins a long chord to short ones. -/
theorem IsTame.eventually_eq_top (hm : 0 < m) (C : ℝ) {k₀ : ℝ → ℝ} (hk : ContDiff ℝ ∞ k₀)
    (hk₀ : ∀ a, k₀ a ∈ Icc (0 : ℝ) 1) (h1 : ∀ a ≤ 4, k₀ a = 1) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}, IsTame m C ρ r z →
      ∀ (K : SpaceKnot) (p : Space) (i₀ : Fin n), (∀ a, K 0 a = point r z ε i₀ (n * a)) →
      ∀ (S : LinkCoordinates K p) (Θ : (Fin 3 → ℝ) → ℝ), Continuous Θ →
      (∀ v, HasAngle (n * v 0) (Θ v) (torusPoint K S.normal (v 0) (v 1)).2) →
      ∀ F : Chord (conormalCone K) → S.FramedChord,
      (∀ c, (F c).IsOver (stripCylinder (c, false))) →
      ∀ (c : Chord (conormalCone K)) (k : ℕ) (e : Fin k → Chord (conormalCone K)) (x : Fin k → ℝ)
        (u : ℂ → Phase) (A : Fin (k + 1) → Fin 3 → ℤ),
      IsDisc (conormalCone K) (quadricStructure fun q => k₀ (‖q‖ ^ 2)) x u
        (stripCylinder (c, false)) (fun i => stripCylinder (e i, false)) →
      S.HasClasses u x (fun i => F (e i)) (F c) A →
      Real.cos (2 * m * (n * (F c).left 0)) < 0 → (c.length < 1 ∨ ∃ i, 1 ≤ (e i).length) →
        k = 1 ∧ ∀ i, e i = c := by
  filter_upwards [self_mem_nhdsWithin, IsSteep.eventually_turns hm C hk hk₀ h1,
    IsSteep.eventually_exists_name hm C, IsTame.eventually_exists_chords hm C,
    IsTame.eventually_eq_one hm C] with ε (hε : 0 < ε) hturn hname hch hone ρ r z h K p i₀ hK S Θ hΘ
      hΘ' F hF c k e x u A hu hA hcos hlen
  have hend (d : Chord (conormalCone K)) := apply_coordinates (hF d)
  have hangle (d : Chord (conormalCone K)) : Real.sin (2 * m * (n * (F d).left 0)) = 0 ∧
      ∃ q : ℤ, n * (F d).right 0 = n * (F d).left 0 + q * Real.pi := by
    obtain ⟨y, hy, hy'⟩ := hname h.toIsSteep K ⟨i₀, hK⟩ ⟨d.start, d.length, d.length_pos,
      Compactness.mem_unitConormal d.start_mem d.norm_start,
      Compactness.mem_unitConormal d.finish_mem d.norm_start⟩
    exact angle_ends hm h.toIsConfLoop hε ((hK _).symm.trans ((hend d).1.trans hy))
      ((hK _).symm.trans ((hend d).2.trans hy'))
  set s : Fin (k + 1) → Fin 3 → ℝ := Fin.cons (F c).left fun i => (F (e i)).right
  set t : Fin (k + 1) → Fin 3 → ℝ := fun j =>
    (Fin.snoc (fun i => (F (e i)).left) (F c).right : Fin (k + 1) → Fin 3 → ℝ) j + turns (A j)
  obtain ⟨-, htot, hpart, -⟩ :=
    (hturn h.toIsSteep K p i₀ hK S Θ hΘ hΘ' F hF c k e x u A hu hA s t rfl rfl).1 hlen
  simp only [mul_sub] at htot hpart
  have hper (a : ℝ) (b : ℤ) : K 0 (a + 2 * Real.pi * b) = K 0 a := by
    rw [mul_comm]
    exact (K.periodic 0).int_mul b a
  have ht (i : Fin k) : t i.castSucc 0 = (F (e i)).left 0 + 2 * Real.pi * A i.castSucc 0 := by
    simp [t, turns]
  have ht' : t (Fin.last k) 0 = (F c).right 0 + 2 * Real.pi * A (Fin.last k) 0 := by
    simp [t, turns]
  obtain ⟨l, hl0, hl, hl'⟩ := exists_jumps Real.pi_ne_zero (fun j => n * s j 0)
    (fun j => n * t j 0) rfl fun i => by
      obtain ⟨q, hq⟩ := (hangle (e i)).2
      refine ⟨q - 2 * n * A i.castSucc 0, ?_⟩
      simp only [s, Fin.cons_succ, ht, hq]
      push_cast
      ring
  set P : Fin (k + 1) → ℝ := fun j => ∑ i ∈ Finset.Iic j, (n * t i 0 - n * s i 0)
  have hP : P (Fin.last k) = 0 := by
    rw [← htot]
    exact Finset.sum_congr (Finset.ext fun i => by simp [Fin.le_last]) fun _ _ => rfl
  set L : ℝ := n * (F c).left 0
  have h2 (i : Fin k) : point r z ε i₀ (L + P i.castSucc + l i.castSucc * Real.pi) =
      (e i).start.1 + (e i).length • (e i).start.2 := by
    rw [← (hend (e i)).2, ← hper _ (A i.castSucc 0), ← ht, hK]
    exact congrArg _ (hl i.castSucc).symm
  have h3 (i : Fin k) : point r z ε i₀ (L + P i.castSucc + l i.succ * Real.pi) = (e i).start.1 := by
    rw [← (hend (e i)).1, hK]
    exact congrArg _ (hl' i).symm
  have h4 : point r z ε i₀ (L + l 0 * Real.pi) = c.start.1 + c.length • c.start.2 := by
    rw [← (hend c).2, hK, hl0, Int.cast_zero, zero_mul, add_zero]
  have h5 : point r z ε i₀ (L + l (Fin.last k) * Real.pi) = c.start.1 := by
    rw [← (hend c).1, ← hper _ (A (Fin.last k) 0), ← ht', hK]
    refine congrArg _ ((hl (Fin.last k)).trans ?_).symm
    change L + P (Fin.last k) + _ = _
    rw [hP, add_zero]
  have h6 (d : Chord (conormalCone K)) :
      dist (d.start.1 + d.length • d.start.2) d.start.1 = d.length := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, d.norm_start, mul_one,
      Real.norm_of_nonneg d.length_pos.le]
  have h7 (d : Chord (conormalCone K)) : d.start.1 + d.length • d.start.2 ≠ d.start.1 :=
    dist_pos.1 ((h6 d).symm ▸ d.length_pos)
  have h8 (i : Fin k) : Real.sin (2 * m * (L + P i.castSucc)) = 0 := by
    rw [← (slice_add _ (l i.castSucc)).1]
    have h9 : L + P i.castSucc + l i.castSucc * Real.pi =
        n * (F (e i)).left 0 + (2 * n * A i.castSucc 0 : ℤ) * Real.pi := by
      refine (hl i.castSucc).symm.trans ?_
      rw [ht]
      push_cast
      ring
    rw [h9, (slice_add _ _).1, (hangle (e i)).1]
  obtain ⟨hk1, hP0⟩ := hone h i₀ L (hangle c).1 hcos k (fun i => P i.castSucc) l
    (fun i => ⟨hpart i.castSucc, h8 i⟩)
    (fun i => by rw [h2, h3]; exact h7 _) (by rw [h4, h5]; exact h7 _) (by
      simp only [h2, h3, h4, h5, h6]
      exact hu.sum_length_le (hch h (IsKnot.sameCycle h.toIsConfLoop ⟨i₀, hK⟩) K ⟨i₀, hK⟩).1 hk hk₀)
  subst hk1
  refine ⟨rfl, fun i => ?_⟩
  obtain rfl := Subsingleton.elim i 0
  have h9 := h2 0
  have h10 := h3 0
  rw [hP0, add_zero] at h9 h10
  exact chord_eq (h10.symm.trans h5) (h9.symm.trans h4)

/-- The same for given strands. -/
theorem IsSliced.eventually_eq_top (hm : 0 < m) (h : IsSliced m ρ r z) {k₀ : ℝ → ℝ}
    (hk : ContDiff ℝ ∞ k₀) (hk₀ : ∀ a, k₀ a ∈ Icc (0 : ℝ) 1) (h1 : ∀ a ≤ 4, k₀ a = 1) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (K : SpaceKnot) (p : Space) (i₀ : Fin n),
      (∀ a, K 0 a = point r z ε i₀ (n * a)) →
      ∀ (S : LinkCoordinates K p) (Θ : (Fin 3 → ℝ) → ℝ), Continuous Θ →
      (∀ v, HasAngle (n * v 0) (Θ v) (torusPoint K S.normal (v 0) (v 1)).2) →
      ∀ F : Chord (conormalCone K) → S.FramedChord,
      (∀ c, (F c).IsOver (stripCylinder (c, false))) →
      ∀ (c : Chord (conormalCone K)) (k : ℕ) (e : Fin k → Chord (conormalCone K)) (x : Fin k → ℝ)
        (u : ℂ → Phase) (A : Fin (k + 1) → Fin 3 → ℤ),
      IsDisc (conormalCone K) (quadricStructure fun q => k₀ (‖q‖ ^ 2)) x u
        (stripCylinder (c, false)) (fun i => stripCylinder (e i, false)) →
      S.HasClasses u x (fun i => F (e i)) (F c) A →
      Real.cos (2 * m * (n * (F c).left 0)) < 0 → (c.length < 1 ∨ ∃ i, 1 ≤ (e i).length) →
        k = 1 ∧ ∀ i, e i = c := by
  obtain ⟨C, -, hC⟩ := h.exists_isTame hm
  filter_upwards [IsTame.eventually_eq_top hm C hk hk₀ h1] with ε hε
  exact hε hC

end KnotContact.Thin
