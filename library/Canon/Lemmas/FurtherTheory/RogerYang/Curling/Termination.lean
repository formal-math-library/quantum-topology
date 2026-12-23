/-
Curls can be taken off a curve only finitely often.
-/
import Canon.Lemmas.FurtherTheory.RogerYang.Curling.Curl
import Canon.Lemmas.FurtherTheory.RogerYang.Shadow
import Canon.Lemmas.Teichmuller.CutArc

/-!
# Termination of the one-way moves

A curve in general position passes finitely many points twice, and every curl that is taken off uses
one of them up.  So the number of one-way Reidemeister moves I that can be made one after another is
bounded, and there is a greatest one.

## Main results

* `FurtherTheory.RogerYang.IsGeneric.bddAbove_loopCurl`: the moves of a closed curve.
* `FurtherTheory.RogerYang.IsGeneric.bddAbove_arcCurl`: the moves of an arc.
-/

open scoped Manifold ContDiff
open Set Skein.KRel Skein.RogerYang Teichmuller

namespace FurtherTheory.RogerYang

/-- A part that can be shrunk to a point is closed. -/
theorem IsNullPart.eq {S Sbar : Type*} [TopologicalSpace S] {ι : S → Sbar} {k : ℝ → Sbar} {s t : ℝ}
    (h : IsNullPart ι k s t) : k s = k t := by
  obtain ⟨β, -, hβ⟩ := h
  have h0 := hβ 0 (left_mem_Icc.2 zero_le_one)
  have h1 := hβ 1 (right_mem_Icc.2 zero_le_one)
  rw [zero_mul, add_zero] at h0
  rw [one_mul, add_sub_cancel] at h1
  rw [← h0, ← h1, AddCircle.coe_period]
  rfl

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] {V : Set Sbar} {n m : ℕ}
  {K : Fin n ⊕ Fin m → ℝ → Sbar}

/-- A curve in general position has finitely many double points. -/
theorem IsGeneric.finite_doubleTimes (hgen : IsGeneric V K) (hK : IsShadow V K)
    (κ : Fin n ⊕ Fin m) : (doubleTimes (K κ)).Finite := by
  have hI : Ico (0 : ℝ) 1 ⊆ coreDom (n := n) (m := m) κ := Ico_subset_Icc_self.trans <|
    Icc_subset_coreDom κ
  have hs : ∀ t ∈ Ico (0 : ℝ) 1, ∀ t' ∈ Ico (0 : ℝ) 1, SameParam κ κ t t' → t = t' := by
    rintro t ht t' ht' ⟨-, rfl | ⟨-, z, rfl⟩⟩
    · rfl
    · have h1 : (-1 : ℝ) < z := by linarith [ht.2, ht'.1]
      have h2 : (z : ℝ) < 1 := by linarith [ht.1, ht'.2]
      norm_cast at h1 h2
      simp [show z = 0 by omega]
  have hV : ∀ q ∈ doubleTimes (K κ), K κ q.1 ∉ V := by
    rintro q ⟨h1, h2, hne, he⟩ hv
    cases κ with
    | inl i => exact hK.notMem i _ hv
    | inr j =>
      have h3 := ((hK.arcs.mem_iff j _ (Ico_subset_Icc_self h1)).1 hv).resolve_right h1.2.ne
      have h4 := ((hK.arcs.mem_iff j _ (Ico_subset_Icc_self h2)).1 (he ▸ hv)).resolve_right h2.2.ne
      exact hne (h3.trans h4.symm)
  refine Finite.of_finite_fibers (fun q => K κ q.1) (hgen.finite.subset ?_) ?_
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨h1, h2, hne, he⟩ := hq
    exact ⟨hV q ⟨h1, h2, hne, he⟩, κ, κ, _, hI h1, _, hI h2, rfl, he.symm,
      fun h => hne (hs _ h1 _ h2 h)⟩
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨h1, h2, hne, he⟩ := id hq
    have h3 : ∀ t ∈ Ico (0 : ℝ) 1, K κ t = K κ q.1 → t ∈ ({q.1, q.2} : Set ℝ) := fun t ht e =>
      (hgen.double κ κ _ (hI h1) _ (hI h2) he (fun h => hne (hs _ h1 _ h2 h)) (hV q hq) κ t (hI ht)
        e).imp (hs t ht _ h1) (hs t ht _ h2)
    refine (((finite_singleton q.2).insert q.1).prod ((finite_singleton q.2).insert q.1)).subset ?_
    rintro r ⟨⟨h4, h5, -, he'⟩, h6⟩
    exact ⟨h3 _ h4 h6, h3 _ h5 (he'.symm.trans h6)⟩

/-- **The number of one-way moves of a closed curve is bounded**, if the curve is in general
position. -/
theorem IsGeneric.bddAbove_loopCurl (hgen : IsGeneric V K) (hK : IsShadow V K) (ι : S → Sbar)
    (i : Fin n) :
    BddAbove {l | ∃ p : RelSeries (loopCurl ι), p.head = K (.inl i) ∧ p.length = l} := by
  refine ⟨(doubleTimes (K (.inl i))).ncard, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  rw [← hp]
  refine length_le_ncard_doubleTimes (fun c d h => ?_) p (hp ▸ hK.periodic i)
    (hp ▸ hgen.finite_doubleTimes hK _)
  obtain ⟨s, t, h1, h2, h3, h4⟩ := h
  exact ⟨s, t, h1, h2, h3.eq, h4⟩

/-- **The number of one-way moves of an arc is bounded**, if the arc is in general position. -/
theorem IsGeneric.bddAbove_arcCurl (hgen : IsGeneric V K) (hK : IsShadow V K) (ι : S → Sbar)
    (j : Fin m) :
    BddAbove {l | ∃ p : RelSeries (arcCurl ι), p.head = K (.inr j) ∧ p.length = l} := by
  refine ⟨(doubleTimes (K (.inr j))).ncard, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  rw [← hp]
  refine length_le_ncard_doubleTimes_of_cutArc (fun c d h => ?_) p
    (hp ▸ hgen.finite_doubleTimes hK _)
  obtain ⟨s, t, h1, h2, h3, h4, h5⟩ := h
  exact ⟨s, t, h1, h2, h3, h4.eq, h5⟩

end FurtherTheory.RogerYang
