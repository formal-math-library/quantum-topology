/-
Crossings of a curve in a disc with a path that turns a corner.
-/
import Canon.Other.Proofs.Lemmas.Knot.Closure.ArcIntersection

/-!
# Crossings with a path that turns a corner

A path in a round disc runs along one smooth curve up to a corner and then along another one.  Its
ends, and those of a third smooth curve in the disc, lie on the boundary circle.  The parity of the
number of crossings of the third curve with the path depends on the four ends only.

## Main result

* `Published2.Links.TangleBox.exists_parity_corner`
-/

open Canon Set Filter
open scoped Topology

noncomputable section

namespace Published2.Links.TangleBox

/-- A sum of signs has the parity of the number of its terms. -/
theorem exists_sum_sign_eq {ι : Type*} (S : Finset ι) (f : ι → ℝ) (hf : ∀ s ∈ S, f s ≠ 0) :
    ∃ k : ℤ, ∑ s ∈ S, Real.sign (f s) = k ∧ (Even k ↔ Even S.card) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a S ha ih =>
    obtain ⟨k, hk, hk'⟩ := ih fun s hs => hf s (Finset.mem_insert_of_mem hs)
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, hk]
    rcases Real.sign_apply_eq_of_ne_zero (f a) (hf a (Finset.mem_insert_self a S)) with h | h
    · refine ⟨k - 1, by rw [h]; push_cast; ring, ?_⟩
      rw [Int.even_sub_one, Nat.even_add_one, hk']
    · refine ⟨k + 1, by rw [h]; push_cast; ring, ?_⟩
      rw [Int.even_add_one, Nat.even_add_one, hk']

/-- The number of crossings of a curve `R` in a disc with the path along `P` up to a corner and then
along `Q` has a parity that depends on the ends only. -/
theorem exists_parity_corner {c : ℝ × ℝ} {r : ℝ} {P Q R : ℝ → ℝ × ℝ} {p₀ x y q₁ r₀ r₁ : ℝ}
    (hx : p₀ ≤ x) (hy : y ≤ q₁) (hr : r₀ ≤ r₁) (hP : Differentiable ℝ P) (hQ : Differentiable ℝ Q)
    (hR : Differentiable ℝ R) (hPd : ∀ t ∈ Icc p₀ x, P t ∈ roundDisc c r)
    (hQd : ∀ t ∈ Icc y q₁, Q t ∈ roundDisc c r) (hRd : ∀ t ∈ Icc r₀ r₁, R t ∈ roundDisc c r)
    (hPe : P p₀ ∉ openRoundDisc c r) (hQe : Q q₁ ∉ openRoundDisc c r)
    (hRe : ∀ u ∈ ({r₀, r₁} : Set ℝ), R u ∉ openRoundDisc c r) (hxy : P x = Q y)
    {A B : Finset (ℝ × ℝ)}
    (hA : ∀ s ∈ A, s ∈ Ioo p₀ x ×ˢ Ioo r₀ r₁ ∧ Link.planeCross (deriv P s.1) (deriv R s.2) ≠ 0)
    (hB : ∀ s ∈ B, s ∈ Ioo y q₁ ×ˢ Ioo r₀ r₁ ∧ Link.planeCross (deriv Q s.1) (deriv R s.2) ≠ 0)
    (hA' : ∀ t ∈ Icc p₀ x, ∀ u ∈ Icc r₀ r₁, P t = R u ↔ (t, u) ∈ A)
    (hB' : ∀ t ∈ Icc y q₁, ∀ u ∈ Icc r₀ r₁, Q t = R u ↔ (t, u) ∈ B) :
    ∃ k : ℤ, arcSide c (R r₀) (R r₁) (P p₀) - arcSide c (R r₀) (R r₁) (Q q₁) = k ∧
      (Even k ↔ Even (A.card + B.card)) := by
  classical
  obtain ⟨d, hd⟩ : ∃ d, d = y - x := ⟨_, rfl⟩
  let M : ℝ → ℝ × ℝ := fun t => if t ≤ x then P t else Q (t + d)
  have hM : Continuous M := by
    refine Continuous.if_le hP.continuous (hQ.continuous.comp (by fun_prop)) continuous_id
      continuous_const fun t ht => ?_
    rw [ht, hxy, hd, add_sub_cancel]
  have hM₁ {t : ℝ} (ht : t < x) : M =ᶠ[𝓝 t] P :=
    mem_of_superset (Iio_mem_nhds ht) fun v hv => if_pos (le_of_lt hv)
  have hM₂ {t : ℝ} (ht : x < t) : M =ᶠ[𝓝 t] fun v => Q (v + d) :=
    mem_of_superset (Ioi_mem_nhds ht) fun v hv => if_neg (not_le.2 hv)
  let f : ℝ × ℝ → ℝ × ℝ := fun s => (s.1 - d, s.2)
  have hf : Function.Injective f := fun s s' h => by
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
    exact Prod.ext (sub_left_injective h₁) h₂
  have hfB {t u : ℝ} : (t, u) ∈ B.image f ↔ (t + d, u) ∈ B := by
    rw [Finset.mem_image]
    constructor
    · rintro ⟨s, hs, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
      simpa [f] using hs
    · exact fun h => ⟨_, h, by simp [f]⟩
  have hdisj : Disjoint A (B.image f) := by
    refine Finset.disjoint_left.2 fun s hs hs' => ?_
    have h₁ := (hA s hs).1.1.2
    have h₂ := (hB _ (hfB.1 hs')).1.1.1
    rw [hd] at h₂
    linarith
  have hS (s : ℝ × ℝ) (hs : s ∈ A ∪ B.image f) : s ∈ Ioo p₀ (q₁ - d) ×ˢ Ioo r₀ r₁ ∧
      DifferentiableAt ℝ M s.1 ∧ DifferentiableAt ℝ R s.2 ∧
        Link.planeCross (deriv M s.1) (deriv R s.2) ≠ 0 := by
    rcases Finset.mem_union.1 hs with hs | hs
    · obtain ⟨h, hne⟩ := hA s hs
      have e := hM₁ h.1.2
      refine ⟨⟨⟨h.1.1, by linarith [h.1.2]⟩, h.2⟩, e.differentiableAt_iff.2 (hP _), hR _, ?_⟩
      rwa [e.deriv_eq]
    · obtain ⟨h, hne⟩ := hB _ (hfB.1 hs)
      have e := hM₂ (t := s.1) (by linarith [h.1.1])
      refine ⟨⟨⟨by linarith [h.1.1], by linarith [h.1.2]⟩, h.2⟩, e.differentiableAt_iff.2
        ((hQ _).comp _ (by fun_prop)), hR _, ?_⟩
      rwa [e.deriv_eq, deriv_comp_add_const]
  have hz (t : ℝ) (ht : t ∈ Icc p₀ (q₁ - d)) (u : ℝ) (hu : u ∈ Icc r₀ r₁) :
      M t = R u ↔ (t, u) ∈ A ∪ B.image f := by
    rw [Finset.mem_union, hfB]
    by_cases htx : t ≤ x
    · rw [show M t = P t from if_pos htx, hA' t ⟨ht.1, htx⟩ u hu]
      refine ⟨Or.inl, fun h => h.resolve_right fun h' => ?_⟩
      have := (hB _ h').1.1.1
      rw [hd] at this
      linarith
    · rw [show M t = Q (t + d) from if_neg htx, hB' (t + d) ⟨by linarith, by linarith [ht.2]⟩ u hu]
      refine ⟨Or.inr, fun h => h.resolve_left fun h' => htx (hA _ h').1.1.2.le⟩
  have h₀ : M p₀ = P p₀ := if_pos hx
  have h₁ : M (q₁ - d) = Q q₁ := by
    by_cases h : q₁ - d ≤ x
    · obtain rfl : y = q₁ := by linarith
      rw [show M (y - d) = P (y - d) from if_pos h, hd, sub_sub_cancel, hxy]
    · rw [show M (q₁ - d) = Q (q₁ - d + d) from if_neg h, sub_add_cancel]
  have hMd (t : ℝ) (ht : t ∈ Icc p₀ (q₁ - d)) : M t ∈ roundDisc c r := by
    by_cases htx : t ≤ x
    · rw [show M t = P t from if_pos htx]
      exact hPd t ⟨ht.1, htx⟩
    · rw [show M t = Q (t + d) from if_neg htx]
      exact hQd _ ⟨by linarith, by linarith [ht.2]⟩
  have hMe (t : ℝ) (ht : t ∈ ({p₀, q₁ - d} : Set ℝ)) : M t ∉ openRoundDisc c r := by
    rcases ht with rfl | rfl
    · rwa [h₀]
    · rwa [h₁]
  have hsum := sum_sign_crossings (by linarith) hr hM.continuousOn hR.continuous.continuousOn hMd
    hRd hMe hRe hS hz
  obtain ⟨k, hk, hk'⟩ := exists_sum_sign_eq (A ∪ B.image f)
    (fun s => Link.planeCross (deriv M s.1) (deriv R s.2)) fun s hs => (hS s hs).2.2.2
  refine ⟨k, by rw [← hk, hsum, h₀, h₁], ?_⟩
  rw [hk', Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hf]

end Published2.Links.TangleBox
