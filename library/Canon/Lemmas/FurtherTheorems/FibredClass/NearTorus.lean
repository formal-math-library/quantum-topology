/-
Mapping tori of homeomorphisms joined by a small isotopy.
-/
import Canon.Lemmas.Topology.MappingTorus.Quotient
import Canon.Lemmas.TopologicalFour.Skyscraper.Pattern.MappingTorus

/-!
# Mapping tori of homeomorphisms joined by an isotopy

An isotopy between two homeomorphisms of a compact space identifies their mapping tori, level by
level.  If the isotopy is small, the orbits of the two stay near each other for a long time.

## Main results

* `FurtherTheorems.FibredClass.exists_homeomorph_of_isotopies`
* `FurtherTheorems.FibredClass.exists_forall_isPresentation_near`
-/

open Set Function Topology MappingTorusB
open scoped unitInterval

namespace FurtherTheorems.FibredClass

variable {S M M' : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S] [TopologicalSpace M]
  [TopologicalSpace M'] {φ ψ : S ≃ₜ S} {q : S × ℝ → M} {q' : S × ℝ → M'}

omit [T2Space S] [CompactSpace S] in
/-- An isotopy on the cylinder still covers the mapping torus. -/
theorem IsPresentation.surjective_isotopy (hq : IsPresentation φ q) {A : C(I × S, S)}
    (hA : ∀ s, Surjective fun x => A (s, x)) : Surjective fun a : I × S => q (A a, a.1) := fun m => by
  obtain ⟨x, t, ht, rfl⟩ := hq.exists_mem_Icc m
  obtain ⟨y, rfl⟩ := hA ⟨t, ht⟩ x
  exact ⟨(⟨t, ht⟩, y), rfl⟩

/-- **Mapping tori along isotopies.**  The mapping tori of two homeomorphisms are identified by two
isotopies on the cylinder that glue its ends in the same way. -/
theorem exists_homeomorph_of_isotopies (hq : IsPresentation φ q) (hq' : IsPresentation ψ q')
    {A B : C(I × S, S)} (hA : ∀ s, Bijective fun x => A (s, x))
    (hB : ∀ s, Bijective fun x => B (s, x))
    (h : ∀ x y, A (1, y) = φ (A (0, x)) ↔ B (1, y) = ψ (B (0, x))) :
    ∃ e : M ≃ₜ M', ∀ (t : I) x, e (q (A (t, x), t)) = q' (B (t, x), t) := by
  have := hq.t2Space
  have := hq'.t2Space
  obtain ⟨e, he⟩ := TopologicalFour.Skyscraper.exists_homeomorph_of_fibres_eq
    (f := fun a : I × S => q (A a, a.1)) (g := fun a : I × S => q' (B a, a.1))
    (hq.continuous.comp (by fun_prop)) (hq'.continuous.comp (by fun_prop))
    (IsPresentation.surjective_isotopy hq fun s => (hA s).2)
    (IsPresentation.surjective_isotopy hq' fun s => (hB s).2) (by
      rintro ⟨t, x⟩ ⟨s, y⟩
      rw [hq.apply_eq_iff_of_mem_Icc t.2 s.2, hq'.apply_eq_iff_of_mem_Icc t.2 s.2]
      refine or_congr (and_congr_left fun hts => ?_) (or_congr
        (and_congr_right fun ht => and_congr_right fun hs => ?_)
        (and_congr_right fun ht => and_congr_right fun hs => ?_))
      · obtain rfl : t = s := Subtype.ext hts
        exact (hA t).1.eq_iff.trans (hB t).1.eq_iff.symm
      · obtain rfl : t = 0 := Subtype.ext ht
        obtain rfl : s = 1 := Subtype.ext hs
        exact h x y
      · obtain rfl : t = 1 := Subtype.ext ht
        obtain rfl : s = 0 := Subtype.ext hs
        exact h y x)
  exact ⟨e, fun t x => he (t, x)⟩

section near

variable {S M : Type*} [MetricSpace S] [CompactSpace S]

/-- Maps near a continuous map of a compact space have iterates near its iterates. -/
theorem exists_forall_dist_iterate_lt {g : S → S} (hg : Continuous g) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ g' : S → S, (∀ x, dist (g' x) (g x) < δ) → ∀ k ≤ n, ∀ x,
      dist (g'^[k] x) (g^[k] x) < ε := by
  induction n generalizing ε with
  | zero => exact ⟨1, one_pos, fun g' _ k hk x => by
      rw [Nat.le_zero.1 hk]
      simpa using hε⟩
  | succ n ih =>
    obtain ⟨η, hη, hgη⟩ := Metric.uniformContinuous_iff.1
      (CompactSpace.uniformContinuous_of_continuous hg) _ (half_pos hε)
    obtain ⟨δ, hδ, h⟩ := ih hη
    refine ⟨min δ (ε / 2), lt_min hδ (half_pos hε), fun g' hg' k hk x => ?_⟩
    cases k with
    | zero => simpa using hε
    | succ k =>
      rw [iterate_succ_apply', iterate_succ_apply']
      have h1 := hgη (h g' (fun x => (hg' x).trans_le (min_le_left _ _)) k (by omega) x)
      have h2 := (hg' (g'^[k] x)).trans_le (min_le_right _ _)
      linarith [dist_triangle (g' (g'^[k] x)) (g (g'^[k] x)) (g (g^[k] x))]

variable [MetricSpace M] {φ : S ≃ₜ S} {q : S × ℝ → M}

/-- Going once around a mapping torus. -/
theorem IsPresentation.apply_add_natCast {S M : Type*} [TopologicalSpace S] [TopologicalSpace M]
    {φ : S ≃ₜ S} {q : S × ℝ → M} (hq : IsPresentation φ q) (x : S) (t : ℝ) (k : ℕ) :
    q (x, t + k) = q (φ.symm^[k] x, t) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply, ← ih, ← hq.apply_apply_add_one (φ.symm x), φ.apply_symm_apply,
      add_assoc, Nat.cast_succ]

/-- The orbits of a mapping torus are followed, for a given time, by those of all homeomorphisms
that are reached by a small isotopy. -/
theorem exists_forall_isPresentation_near (hq : IsPresentation φ q) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (ψ : S ≃ₜ S) (F : C(I × S, S)), (∀ s, Bijective fun x => F (s, x)) →
      (∀ x, F (0, x) = φ x) → (∀ x, F (1, x) = ψ x) → (∀ s x, dist (F (s, x)) (φ x) < δ) →
      ∀ {M' : Type*} [TopologicalSpace M'] {q' : S × ℝ → M'}, IsPresentation ψ q' →
      ∃ e : M ≃ₜ M', ∀ x, ∀ t ∈ Icc (0 : ℝ) n, dist (e.symm (q' (x, t))) (q (x, t)) < ε := by
  obtain ⟨η, hη, hqη⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous
    (hq.continuous.comp (by fun_prop : Continuous fun a : S × I => (a.1, (a.2 : ℝ))))) ε hε
  obtain ⟨δ₁, hδ₁, hit⟩ := exists_forall_dist_iterate_lt φ.symm.continuous n (half_pos hη)
  obtain ⟨δ₂, hδ₂, hφ⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous φ.symm.continuous) δ₁ hδ₁
  refine ⟨min (η / 2) δ₂, lt_min (half_pos hη) hδ₂, fun ψ F hF h0 h1 hFφ M' _ q' hq' => ?_⟩
  obtain ⟨e, he⟩ := exists_homeomorph_of_isotopies hq hq' (A := (φ : C(S, S)).comp .snd)
    (fun _ => φ.bijective) hF fun x y => by
      rw [h0, h1, ψ.injective.eq_iff]
      exact φ.injective.eq_iff
  refine ⟨e, fun x t ht => ?_⟩
  have hψ : ∀ x, dist (ψ.symm x) (φ.symm x) < δ₁ := fun x => by
    have h2 := hφ ((hFφ 1 (ψ.symm x)).trans_le (min_le_right _ _))
    rwa [h1, ψ.apply_symm_apply, φ.symm_apply_apply, dist_comm] at h2
  let s : I := ⟨Int.fract t, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  have hts : t = s + (⌊t⌋₊ : ℝ) := by
    rw [natCast_floor_eq_intCast_floor ht.1]
    exact (Int.fract_add_floor t).symm
  obtain ⟨y, hy⟩ := (hF s).2 (ψ.symm^[⌊t⌋₊] x)
  dsimp only at hy
  rw [hts, IsPresentation.apply_add_natCast hq', IsPresentation.apply_add_natCast hq, ← hy, ← he,
    e.symm_apply_apply]
  refine hqη (a := (φ y, s)) (b := (φ.symm^[⌊t⌋₊] x, s)) ?_
  have h2 := (hFφ s y).trans_le (min_le_left _ _)
  have h3 := hit ψ.symm hψ ⌊t⌋₊ (Nat.floor_le_of_le ht.2) x
  rw [← hy] at h3
  rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
  linarith [dist_triangle_left (φ y) (φ.symm^[⌊t⌋₊] x) (F (s, y))]

end near

end FurtherTheorems.FibredClass
