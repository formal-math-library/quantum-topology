/-
The two diagonals of a flip cross.
-/
import Canon.Lemmas.FurtherTheory.ThreeDIndex.DeckVertices
import Mathlib.Analysis.Convex.Radon

/-!
# The diagonals of a layered tetrahedron cross

A layered tetrahedron has its four vertices on a circle at infinity, and the diagonal that it
removes crosses the one that it adds.  As an ideal tetrahedron it has the angle `π` at these two
opposite edges and the angle `0` at the other four.

## Main results

* `FurtherTheory.kleinPoint_injective`: a point at infinity is determined by its Klein point.
* `FurtherTheory.diagonals_cross`: the two diagonals of a flip cross.
-/

noncomputable section

open Set
open scoped Manifold OnePoint
open Hyperbolic TuraevViro TuraevViro.GluedTetrahedra TuraevViro.IdealDeveloping

namespace FurtherTheory

open OctahedralKnot

/-- A point at infinity is determined by its point in the Klein model. -/
theorem kleinPoint_injective : Function.Injective kleinPoint := fun p q h => by
  have hk : ∀ r, kleinPoint r = (nullVector r 0)⁻¹ • ![nullVector r 1, nullVector r 2,
      nullVector r 3] := fun r => by
    conv_lhs => rw [← idealPoint_nullVector r]
    exact kleinPoint_idealPoint (minkowskiPairing_nullVector_self r) (nullVector_zero_pos r)
  have hp := (nullVector_zero_pos p).ne'
  have hq := (nullVector_zero_pos q).ne'
  rw [hk, hk] at h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at h0 h1 h2
  refine eq_of_nullVector_eq_smul (c := nullVector p 0 / nullVector q 0) (funext fun i => ?_)
  fin_cases i <;> simp <;> field_simp at * <;> linarith

/-- The Klein point of a point at infinity has norm one. -/
theorem sum_sq_kleinPoint (p : OnePoint ℂ) :
    kleinPoint p 0 ^ 2 + kleinPoint p 1 ^ 2 + kleinPoint p 2 ^ 2 = 1 := by
  induction p using OnePoint.rec with
  | infty => simp [kleinPoint, idealPointMatrix]
  | coe x =>
    have h : Complex.normSq x + 1 ≠ 0 := by nlinarith [Complex.normSq_nonneg x]
    simp [kleinPoint, idealPointMatrix]
    field_simp
    rw [Complex.normSq_apply]
    ring

variable {k : Fin 4 → Fin 3 → ℝ}

/-- A point of the sphere is not in the convex hull of other points of it. -/
theorem notMem_convexHull_sphere (hs : ∀ i, k i 0 ^ 2 + k i 1 ^ 2 + k i 2 ^ 2 = 1)
    (hk : Function.Injective k) {i : Fin 4} {J : Set (Fin 4)} (hi : i ∉ J) :
    k i ∉ convexHull ℝ (k '' J) := by
  intro h
  let f : (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x => k i 0 * x 0 + k i 1 * x 1 + k i 2 * x 2
      map_add' := fun x y => by simp; ring
      map_smul' := fun c x => by simp; ring }
  have hlt : k '' J ⊆ {x | f x < 1} := by
    rintro _ ⟨j, hj, rfl⟩
    have hne : k j ≠ k i := fun e => hi (hk e ▸ hj)
    show k i 0 * k j 0 + k i 1 * k j 1 + k i 2 * k j 2 < 1
    by_contra hle
    refine hne (funext fun c => ?_)
    have := hs i
    have := hs j
    have h0 : (k i 0 - k j 0) ^ 2 + (k i 1 - k j 1) ^ 2 + (k i 2 - k j 2) ^ 2 ≤ 0 := by nlinarith
    fin_cases c <;> simp <;>
      nlinarith [sq_nonneg (k i 0 - k j 0), sq_nonneg (k i 1 - k j 1), sq_nonneg (k i 2 - k j 2)]
  have h1 := convexHull_min hlt (convex_halfSpace_lt f.isLinear 1) h
  have := hs i
  simp [f] at h1
  nlinarith

/-- Two chords of the sphere with a common end meet only in that end. -/
theorem eq_of_mem_segment_segment (hs : ∀ i, k i 0 ^ 2 + k i 1 ^ 2 + k i 2 ^ 2 = 1)
    (hk : Function.Injective k) {p b c : Fin 4} (hpb : p ≠ b) (hpc : p ≠ c) (hbc : b ≠ c)
    {x : Fin 3 → ℝ} (h1 : x ∈ segment ℝ (k p) (k b)) (h2 : x ∈ segment ℝ (k b) (k c)) :
    x = k b := by
  obtain ⟨s, s', hs0, -, hss, rfl⟩ := h1
  obtain ⟨u, u', -, -, huu, e⟩ := h2
  obtain rfl : s' = 1 - s := by linarith
  obtain rfl : u = 1 - u' := by linarith
  rcases hs0.lt_or_eq with hs0 | hs0
  swap
  · rw [← hs0]; simp
  exfalso
  set r := u' / s
  have hp : ∀ i, k p i = k b i + r * (k c i - k b i) := fun i => by
    have := congrFun e i
    simp at this
    simp only [r]
    field_simp
    linarith
  have hrr : r * (r - 1) * ((k c 0 - k b 0) ^ 2 + (k c 1 - k b 1) ^ 2 + (k c 2 - k b 2) ^ 2) = 0 := by
    have := hs p
    rw [hp, hp, hp] at this
    linear_combination this - (1 - r) * hs b - r * hs c
  rcases mul_eq_zero.1 hrr with h | h
  · rcases mul_eq_zero.1 h with h | h
    · exact hpb (hk (funext fun i => by rw [hp, h]; ring))
    · exact hpc (hk (funext fun i => by rw [hp, sub_eq_zero.1 h]; ring))
  · refine hbc (hk (funext fun i => ?_))
    fin_cases i <;> simp <;>
      nlinarith [sq_nonneg (k c 0 - k b 0), sq_nonneg (k c 1 - k b 1), sq_nonneg (k c 2 - k b 2)]

/-- Four points of a circle whose triangles on `b c` meet only in that chord have crossing
chords `b c` and `a a'`. -/
theorem chords_cross (hs : ∀ i, k i 0 ^ 2 + k i 1 ^ 2 + k i 2 ^ 2 = 1) (hk : Function.Injective k)
    (hdep : ¬AffineIndependent ℝ k) {a a' b c : Fin 4} (haa' : a ≠ a') (hab : a ≠ b)
    (hac : a ≠ c) (ha'b : a' ≠ b) (ha'c : a' ≠ c) (hbc : b ≠ c)
    (hI : convexHull ℝ (k '' {i | i ≠ a}) ∩ convexHull ℝ (k '' {i | i ≠ a'}) ⊆
      segment ℝ (k b) (k c)) :
    (segment ℝ (k b) (k c) ∩ segment ℝ (k a) (k a')).Nonempty := by
  classical
  obtain ⟨I, x, hx, hx'⟩ := Convex.radon_partition hdep
  obtain ⟨J, rfl⟩ : ∃ J : Finset (Fin 4), (↑J : Set (Fin 4)) = I :=
    ⟨I.toFinset, coe_toFinset I⟩
  rw [← Finset.coe_compl] at hx'
  have hsingle : ∀ (i : Fin 4) (K : Finset (Fin 4)), i ∉ K → x ∈ convexHull ℝ (k '' {i}) →
      x ∈ convexHull ℝ (k '' K) → False := fun i K hi h h' => by
    rw [image_singleton, convexHull_singleton, mem_singleton_iff] at h
    exact notMem_convexHull_sphere hs hk (fun hm => hi (Finset.mem_coe.1 hm)) (h ▸ h')
  have hpair : ∀ p q : Fin 4, convexHull ℝ (k '' ({p, q} : Finset (Fin 4))) =
      segment ℝ (k p) (k q) := fun p q => by
    rw [Finset.coe_pair, image_pair, convexHull_pair]
  -- the chords from the two apexes to the ends of the common chord
  have hmixed : ∀ p q : Fin 4, p ≠ q → ({p, q} : Finset (Fin 4)) = {b, c} →
      x ∈ segment ℝ (k a) (k p) → x ∈ segment ℝ (k a') (k q) → False := fun p q hpq he h h' => by
    have hm : ∀ i j, j ∈ ({p, q} : Finset (Fin 4)) → i ≠ j → i = a ∨ i = a' →
        ∀ i', i' ≠ i → (i' = a ∨ i' = a') → segment ℝ (k i) (k j) ⊆
          convexHull ℝ (k '' {l | l ≠ i'}) := fun i j hj _ _ i' hi' hi'' => by
      rw [he, Finset.mem_insert, Finset.mem_singleton] at hj
      rw [← convexHull_pair (𝕜 := ℝ), ← image_pair]
      refine convexHull_mono (image_mono ?_)
      rintro l (rfl | rfl)
      · exact hi'.symm
      · rcases hi'' with rfl | rfl <;> rcases hj with rfl | rfl <;>
          first | exact hab.symm | exact hac.symm | exact ha'b.symm | exact ha'c.symm
    have hpm : p ∈ ({b, c} : Finset (Fin 4)) := he ▸ Finset.mem_insert_self _ _
    have hqm : q ∈ ({b, c} : Finset (Fin 4)) := he ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hap : a ≠ p ∧ a ≠ q ∧ a' ≠ p ∧ a' ≠ q := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpm hqm
      rcases hpm with rfl | rfl <;> rcases hqm with rfl | rfl <;> simp_all
    have hseg : x ∈ segment ℝ (k p) (k q) := by
      rw [← hpair, he, hpair]
      exact hI ⟨hm a' q (by simp) hap.2.2.2 (.inr rfl) a haa' (.inl rfl) h',
        hm a p (by simp) hap.1 (.inl rfl) a' haa'.symm (.inr rfl) h⟩
    have hxp := eq_of_mem_segment_segment hs hk hap.1 hap.2.1 hpq h hseg
    refine notMem_convexHull_sphere hs hk (i := p) (J := {a', q}) ?_ ?_
    · rintro (rfl | rfl)
      exacts [hap.2.2.1 rfl, hpq rfl]
    · rwa [image_pair, convexHull_pair, ← hxp]
  have key : ∀ (J : Finset (Fin 4)) (a a' b c : Fin 4), a ≠ a' → a ≠ b → a ≠ c → a' ≠ b →
      a' ≠ c → b ≠ c → J = ∅ ∨ Jᶜ = ∅ ∨ (∃ i, J = {i}) ∨ (∃ i, Jᶜ = {i}) ∨
        (J = {b, c} ∧ Jᶜ = {a, a'}) ∨ (J = {a, a'} ∧ Jᶜ = {b, c}) ∨
        (J = {a, b} ∧ Jᶜ = {a', c}) ∨ (J = {a', c} ∧ Jᶜ = {a, b}) ∨
        (J = {a, c} ∧ Jᶜ = {a', b}) ∨ (J = {a', b} ∧ Jᶜ = {a, c}) := by
    decide +kernel
  rcases key J a a' b c haa' hab hac ha'b ha'c hbc with h | h | ⟨i, h⟩ | ⟨i, h⟩ | h | h | h | h |
    h | h
  · rw [h] at hx; simp at hx
  · rw [h] at hx'; simp at hx'
  · rw [h] at hx hx'; exact (hsingle i _ (by simp) (by simpa using hx) hx').elim
  · refine (hsingle i J (fun hi => ?_) (by simpa [h] using hx') hx).elim
    have := Finset.mem_singleton_self i
    rw [← h, Finset.mem_compl] at this
    exact this hi
  · rw [h.1, hpair] at hx; rw [h.2, hpair] at hx'; exact ⟨x, hx, hx'⟩
  · rw [h.1, hpair] at hx; rw [h.2, hpair] at hx'; exact ⟨x, hx', hx⟩
  · rw [h.1, hpair] at hx; rw [h.2, hpair] at hx'; exact (hmixed b c hbc rfl hx hx').elim
  · rw [h.1, hpair] at hx; rw [h.2, hpair] at hx'; exact (hmixed b c hbc rfl hx' hx).elim
  · rw [h.1, hpair] at hx; rw [h.2, hpair] at hx'
    exact (hmixed c b hbc.symm (Finset.pair_comm _ _) hx hx').elim
  · rw [h.1, hpair] at hx; rw [h.2, hpair] at hx'
    exact (hmixed c b hbc.symm (Finset.pair_comm _ _) hx' hx).elim

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  {T : GluedTetrahedra M} {S : CompleteStructure ↥((𝓡∂ 3).interior M)}

/-- **The diagonal that a layered tetrahedron removes crosses the one that it adds.** -/
theorem diagonals_cross {v : T.Lift S → Fin 4 → OnePoint ℂ} {F : Set (OnePoint ℂ)}
    {X Y : Set (T.Lift S × Fin 4)} {l : List (T.Lift S)} (h : IsLayered v F X l Y)
    {L : T.Lift S} (hL : L ∈ l) :
    ∃ a a' b c : Fin 4, [a, a', b, c].Nodup ∧ Function.Injective (v L) ∧
      (segment ℝ (kleinPoint (v L b)) (kleinPoint (v L c)) ∩
        segment ℝ (kleinPoint (v L a)) (kleinPoint (v L a'))).Nonempty := by
  induction h with
  | nil => simp at hL
  | @cons X Y K l s s' a a' hX hs hs' hne hg hg' hl ih =>
    rcases List.mem_cons.1 hL with rfl | hL
    swap
    · exact ih hL
    have hrange := range_subset_of_mem
      (IsLayered.cons hX hs hs' hne hg hg' hl) (List.mem_cons_self)
    have h3 : ∀ d, d = a ∨ d = a' → (v L '' {i | i ≠ d}).ncard = 3 := by
      rintro d (rfl | rfl)
      exacts [(congrArg Set.ncard hg.2.2).symm.trans (hX.2.2.1 s hs).2,
        (congrArg Set.ncard hg'.2.2).symm.trans (hX.2.2.1 s' hs').2]
    have hoff : ∀ d, d = a ∨ d = a' → InjOn (v L) {i | i ≠ d} := fun d hd =>
      injOn_of_ncard_image_eq ((h3 d hd).trans (ncard_ne d).symm) (toFinite _)
    have hss : s ≠ s' := fun e => hne (hg.2.1.symm.trans (e ▸ hg'.2.1))
    have hpair : v L a ≠ v L a' := fun e => hss <| hX.2.1 hs hs' <| by
      rw [hg.2.2, hg'.2.2]
      ext z
      constructor <;> rintro ⟨i, hi, rfl⟩
      · by_cases hia : i = a'
        exacts [⟨a, hne, hia ▸ e⟩, ⟨i, hia, rfl⟩]
      · by_cases hia : i = a
        exacts [⟨a', hne.symm, hia ▸ e.symm⟩, ⟨i, hia, rfl⟩]
    have hinj : Function.Injective (v L) := fun i j e => by
      by_contra hij
      by_cases h1 : i ≠ a ∧ j ≠ a
      · exact hij (hoff a (.inl rfl) h1.1 h1.2 e)
      by_cases h2 : i ≠ a' ∧ j ≠ a'
      · exact hij (hoff a' (.inr rfl) h2.1 h2.2 e)
      rcases not_and_or.1 h1 with h1 | h1 <;> rcases not_and_or.1 h2 with h2 | h2 <;>
        simp only [ne_eq, not_not] at h1 h2
      · exact hne (h1.symm.trans h2)
      · exact hpair (h1 ▸ h2 ▸ e)
      · exact hpair (h1 ▸ h2 ▸ e.symm)
      · exact hne (h1.symm.trans h2)
    obtain ⟨b, c, hnd, hbc⟩ : ∃ b c, [a, a', b, c].Nodup ∧
        ∀ i, (i ≠ a ∧ i ≠ a') ↔ (i = b ∨ i = c) := by
      clear * - hne
      revert a a'
      decide +kernel
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    obtain ⟨⟨-, hab, hac⟩, ⟨ha'b, ha'c⟩, hbc', -⟩ := hnd
    refine ⟨a, a', b, c, by simp [hne, hab, hac, ha'b, ha'c, hbc'], hinj, ?_⟩
    refine chords_cross (k := kleinPoint ∘ v L) (fun i => sum_sq_kleinPoint _)
      (kleinPoint_injective.comp hinj) (fun hind => affineSpan_ne_top hX (top_unique ?_))
      hne hab hac ha'b ha'c hbc' ?_
    · rw [← hind.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by simp), range_comp]
      exact affineSpan_mono ℝ (image_mono hrange)
    · have hmeet := hX.2.2.2.2 s hs s' hs'
      rw [hg.2.2, hg'.2.2] at hmeet
      simp only [sideVertices, ← image_inter hinj, ← image_comp] at hmeet
      refine hmeet.trans ?_
      rw [← convexHull_pair, ← image_pair]
      exact convexHull_mono (image_mono fun i hi => (hbc i).1 hi)

end FurtherTheory

end
