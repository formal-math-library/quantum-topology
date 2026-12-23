/-
Simple closed polygons in the proofs and officially.
-/
import Canon.Lemmas.Links2.Proofs.PlanePolygon.Winding
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.Polygon
import Canon.Published2.Polygon.Simple

/-!
# Simple closed polygons

The proofs ask of a simple closed polygon, given by a periodic sequence of vertices, that its points
have one parameter each.  The official notion `Published2.Polygon.IsSimple` asks that the vertices
are distinct and that different edges meet at most in a common end point.  The two agree.

## Main results

* `Published2.Links.PlanePolygon.isSimple_iff`: for every sequence of points of the plane.
-/

open Set

namespace Published2.Links.PlanePolygon

variable {n : ℕ} {P : ℤ → ℂ}

/-- The edges of a closed polygon are the official ones. -/
theorem edgeSet_toPolygon (hP : P n = P 0) (k : Fin n) :
    (toPolygon n P).edgeSet ℝ k = Canon.PlanePolygon.edge P k := by
  rw [Polygon.edgeSet, toPolygon_finRotate hP, affineSegment_eq_segment,
    Canon.PlanePolygon.edge_eq_segment]
  rfl

/-- **Simple closed polygons of the proofs are the official ones**: a sequence of points of the
plane is a simple closed polygon with `n` vertices in the proofs exactly when it has period `n` and
its first `n` points are the vertices of an official simple polygon. -/
theorem isSimple_iff : Canon.PlanePolygon.IsSimple n P ↔
    (∀ i, P (i + n) = P i) ∧ Published2.Polygon.IsSimple (toPolygon n P) := by
  constructor
  · intro h
    have hP : P n = P 0 := by simpa using h.periodic 0
    have hval : ∀ {i j : Fin n}, (n : ℤ) ∣ j - i → i = j := fun {i j} hd => by
      have := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; omega)
      exact Fin.ext (by omega)
    refine ⟨h.periodic, h.three_le, fun i j hij => hval (h.dvd_of_apply_eq hij),
      fun i j hne q hq => ?_⟩
    rw [edgeSet_toPolygon hP, edgeSet_toPolygon hP] at hq
    rw [toPolygon_finRotate hP, toPolygon_finRotate hP]
    rcases h.edge_inter hq.1 hq.2 with hd | ⟨hd, rfl⟩ | ⟨hd, rfl⟩
    · exact absurd (hval hd) hne
    · exact ⟨.inr rfl, .inl (h.apply_eq_apply_of_dvd hd).symm⟩
    · exact ⟨.inl rfl, .inr (h.apply_eq_apply_of_dvd hd).symm⟩
  · rintro ⟨hper, h⟩
    have hP : P n = P 0 := by simpa using hper 0
    have h3 := h.three_le
    have hne : ∀ k : Fin n, P (k + 1) - P k ≠ 0 := fun k hk => by
      have h1 := h.injective ((toPolygon_finRotate hP k).trans (sub_eq_zero.1 hk))
      obtain _ | m := n
      · exact k.elim0
      · have h2 := congrArg Fin.val h1
        rw [coe_finRotate] at h2
        split_ifs at h2 with hl
        · rw [hl] at h2
          simp at h2
          omega
        · omega
    have hfst : ∀ k : Fin n, ∀ s ∈ Ico (0 : ℝ) 1, Canon.PlanePolygon.pt P k s ∈
        ({toPolygon n P k, toPolygon n P (finRotate n k)} : Set ℂ) →
          Canon.PlanePolygon.pt P k s = P k := fun k s hs hq => by
      rw [toPolygon_finRotate hP] at hq
      refine hq.resolve_right fun hq => hs.2.ne ?_
      have h1 : ((s : ℂ) - 1) * (P (k + 1) - P k) = 0 := by
        rw [mem_singleton_iff, Canon.PlanePolygon.pt] at hq
        linear_combination hq
      exact_mod_cast sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right (hne k))
    refine ⟨h3, hper, fun i j hi0 hin hj0 hjn s hs t ht he => ?_⟩
    lift i to ℕ using hi0
    lift j to ℕ using hj0
    obtain ⟨i, rfl⟩ : ∃ i' : Fin n, (i' : ℕ) = i := ⟨⟨i, by exact_mod_cast hin⟩, rfl⟩
    obtain ⟨j, rfl⟩ : ∃ j' : Fin n, (j' : ℕ) = j := ⟨⟨j, by exact_mod_cast hjn⟩, rfl⟩
    by_cases hij : i = j
    · subst hij
      refine ⟨rfl, ?_⟩
      have h1 : ((s : ℂ) - t) * (P (i + 1) - P i) = 0 := by
        simp only [Canon.PlanePolygon.pt] at he
        linear_combination he
      exact_mod_cast sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right (hne i))
    · have hi : Canon.PlanePolygon.pt P i s ∈ (toPolygon n P).edgeSet ℝ i := by
        rw [edgeSet_toPolygon hP]
        exact ⟨s, Ico_subset_Icc_self hs, rfl⟩
      have hj : Canon.PlanePolygon.pt P i s ∈ (toPolygon n P).edgeSet ℝ j := by
        rw [edgeSet_toPolygon hP]
        exact ⟨t, Ico_subset_Icc_self ht, he.symm⟩
      have hq := h.inter_subset i j hij ⟨hi, hj⟩
      refine absurd (h.injective ?_) hij
      exact (hfst i s hs hq.1).symm.trans (he.trans (hfst j t ht (he ▸ hq.2)))

end Published2.Links.PlanePolygon
