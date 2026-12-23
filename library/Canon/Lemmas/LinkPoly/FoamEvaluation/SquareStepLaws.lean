import Canon.Lemmas.LinkPoly.FoamEvaluation.MembraneWebs

/-!
# The laws of a step around a quadrilateral

Two webs differ by a unit of flow around a convex quadrilateral. Then their segments coincide or
meet at most in common ends, and none runs against another, since this is so within each web.

* `GlFoam.IsSquareStep.of_step`: the laws `meet` and `not_against` follow from the others.
-/

namespace GlFoam

variable {Δ Δ' : PlaneWeb} {P : Fin 4 → ℝ × ℝ}

namespace PlaneWeb

theorem netFlow_swap (p q : ℝ × ℝ) : Δ.netFlow q p = -Δ.netFlow p q := (neg_sub _ _).symm

theorem exists_of_netFlow_pos {p q : ℝ × ℝ} (h : 0 < Δ.netFlow p q) :
    ∃ e, Δ.tail e = p ∧ Δ.head e = q := by
  classical
  by_contra! hne
  refine h.not_ge ?_
  unfold netFlow
  rw [Finset.filter_false_of_mem fun e _ he ↦ hne e he.1 he.2, Finset.sum_empty, zero_sub,
    neg_nonpos]
  exact Finset.sum_nonneg fun _ _ ↦ Int.natCast_nonneg _

theorem netFlow_pos (e : Fin Δ.numEdges) : 0 < Δ.netFlow (Δ.tail e) (Δ.head e) := by
  rw [Δ.netFlow_eq rfl rfl]
  exact_mod_cast Δ.thickness_pos e

end PlaneWeb

section Quadrilateral

variable (h : (∀ j, 0 < det2 (P (j + 1) - P j) (P (j + 2) - P (j + 1))) ∨
  ∀ j, det2 (P (j + 1) - P j) (P (j + 2) - P (j + 1)) < 0)
include h

/-- The next two corners lie on the same side of a side of a convex quadrilateral. -/
theorem turn_pos_or_neg (i : Fin 4) :
    (0 < det2 (P (i + 1) - P i) (P (i + 2) - P i) ∧
      0 < det2 (P (i + 1) - P i) (P (i + 3) - P i)) ∨
    (det2 (P (i + 1) - P i) (P (i + 2) - P i) < 0 ∧
      det2 (P (i + 1) - P i) (P (i + 3) - P i) < 0) := by
  have h₁ : det2 (P (i + 1) - P i) (P (i + 2) - P i) =
      det2 (P (i + 1) - P i) (P (i + 2) - P (i + 1)) := by
    simp only [det2, Prod.fst_sub, Prod.snd_sub]
    ring
  have h₂ : det2 (P (i + 1) - P i) (P (i + 3) - P i) =
      det2 (P (i + 3 + 1) - P (i + 3)) (P (i + 3 + 2) - P (i + 3 + 1)) := by
    rw [show i + 3 + 1 = i by omega, show i + 3 + 2 = i + 1 by omega]
    simp only [det2, Prod.fst_sub, Prod.snd_sub]
    ring
  rw [h₁, h₂]
  exact h.imp (fun h ↦ ⟨h i, h (i + 3)⟩) fun h ↦ ⟨h i, h (i + 3)⟩

/-- Two sides of a convex quadrilateral meet at most in a common corner. -/
theorem segment_side_inter_subset {i j : Fin 4} (hij : i ≠ j) :
    segment ℝ (P i) (P (i + 1)) ∩ segment ℝ (P j) (P (j + 1)) ⊆
      ({P i, P (i + 1)} : Set (ℝ × ℝ)) ∩ {P j, P (j + 1)} := by
  rintro z ⟨⟨a, b, ha, hb, hab, rfl⟩, c, d, hc, hd, hcd, e⟩
  let f (z : ℝ × ℝ) := det2 (P (i + 1) - P i) (z - P i)
  have hf {s t : ℝ} (hst : s + t = 1) (z w : ℝ × ℝ) : f (s • z + t • w) = s * f z + t * f w := by
    obtain rfl := eq_sub_of_add_eq hst
    simp only [f, det2, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul]
    ring
  have h₀ : f (P i) = 0 := by simp [f, det2]
  have h₁ : f (P (i + 1)) = 0 := by
    simp only [f, det2]
    ring
  have h₂ : c * f (P j) + d * f (P (j + 1)) = 0 := by
    rw [← hf hcd, e, hf hab, h₀, h₁, mul_zero, mul_zero, add_zero]
  have h₃ := turn_pos_or_neg h i
  change (0 < f (P (i + 2)) ∧ 0 < f (P (i + 3))) ∨ f (P (i + 2)) < 0 ∧ f (P (i + 3)) < 0 at h₃
  rw [← e]
  obtain rfl | rfl | rfl : j = i + 1 ∨ j = i + 2 ∨ j = i + 3 := by omega
  · rw [h₁, mul_zero, zero_add, show i + 1 + 1 = i + 2 by omega] at h₂
    obtain rfl := (mul_eq_zero.1 h₂).resolve_right (h₃.elim (·.1.ne') (·.1.ne))
    obtain rfl := (add_zero c).symm.trans hcd
    simp
  · rw [show i + 2 + 1 = i + 3 by omega] at h₂
    exact absurd h₂ (h₃.elim (fun h ↦ (convex_Ioi 0 h.1 h.2 hc hd hcd).ne')
      fun h ↦ (convex_Iio 0 h.1 h.2 hc hd hcd).ne)
  · rw [show i + 3 + 1 = i by omega, h₀, mul_zero, add_zero] at h₂
    obtain rfl := (mul_eq_zero.1 h₂).resolve_right (h₃.elim (·.2.ne') (·.2.ne))
    obtain rfl := (zero_add d).symm.trans hcd
    simp [show i + 3 + 1 = i by omega]

/-- A convex quadrilateral runs at most once from one point straight to another. -/
theorem card_side_le_one (p q : ℝ × ℝ) :
    (Finset.univ.filter fun j ↦ P j = p ∧ P (j + 1) = q).card ≤ 1 := by
  refine Finset.card_le_one.2 fun i hi j hj ↦ ?_
  by_contra hij
  have e : P j = P i := (Finset.mem_filter.1 hj).2.1.trans (Finset.mem_filter.1 hi).2.1.symm
  have h₃ := turn_pos_or_neg h i
  obtain rfl | rfl | rfl : j = i + 1 ∨ j = i + 2 ∨ j = i + 3 := by omega
  all_goals simp [e, det2] at h₃

end Quadrilateral

/-- A segment of one web meets those of another one as it should, if this web also has it. -/
theorem meet_of_exists {e : Fin Δ.numEdges} {p q : ℝ × ℝ} (h : ∃ x, Δ.tail x = p ∧ Δ.head x = q) :
    (Δ.tail e = p ∧ Δ.head e = q) ∨ segment ℝ (Δ.tail e) (Δ.head e) ∩ segment ℝ p q ⊆
      ({Δ.tail e, Δ.head e} : Set (ℝ × ℝ)) ∩ {p, q} := by
  obtain ⟨x, rfl, rfl⟩ := h
  obtain rfl | hx := eq_or_ne e x
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr (Δ.meet e x hx)

/-- Segments of two webs that differ by a unit of flow around a convex quadrilateral coincide or
meet at most in common ends, and none runs against another: two laws of a step follow from the
others. -/
theorem IsSquareStep.of_step {Γ Γ' : PlaneWeb}
    (convex : (∀ j, 0 < det2 (P (j + 1) - P j) (P (j + 2) - P (j + 1))) ∨
      ∀ j, det2 (P (j + 1) - P j) (P (j + 2) - P (j + 1)) < 0)
    (step : ∀ p q, Γ'.netFlow p q = Γ.netFlow p q +
      ((Finset.univ.filter fun j ↦ P j = p ∧ P (j + 1) = q).card : ℤ) -
        (Finset.univ.filter fun j ↦ P j = q ∧ P (j + 1) = p).card)
    (quad : ∀ x, (∃ j, ({unionTail Γ Γ' x, unionHead Γ Γ' x} : Set (ℝ × ℝ)) = {P j, P (j + 1)}) ∨
      convexHull ℝ (Set.range P) ∩ segment ℝ (unionTail Γ Γ' x) (unionHead Γ Γ' x) ⊆
        Set.range P ∩ {unionTail Γ Γ' x, unionHead Γ Γ' x})
    (valence : ∀ p, Set.ncard {q | ∃ x, (unionTail Γ Γ' x = p ∧ unionHead Γ Γ' x = q) ∨
      (unionTail Γ Γ' x = q ∧ unionHead Γ Γ' x = p)} ≤ 3) : IsSquareStep Γ Γ' P := by
  have against (e : Fin Γ.numEdges) (e' : Fin Γ'.numEdges) :
      ¬ (Γ.tail e = Γ'.head e' ∧ Γ.head e = Γ'.tail e') := by
    rintro ⟨h₁, h₂⟩
    have h₃ := Γ.netFlow_pos e
    have h₄ := Γ'.netFlow_pos e'
    rw [← h₁, ← h₂, PlaneWeb.netFlow_swap, step] at h₄
    have h₅ := card_side_le_one convex (Γ.head e) (Γ.tail e)
    omega
  have same {p q} (h : ∀ j, ({p, q} : Set (ℝ × ℝ)) ≠ {P j, P (j + 1)}) :
      Γ'.netFlow p q = Γ.netFlow p q := by
    rw [step, Finset.filter_false_of_mem, Finset.filter_false_of_mem]
    · simp
    · rintro j - ⟨rfl, rfl⟩
      exact h j (Set.pair_comm _ _)
    · rintro j - ⟨rfl, rfl⟩
      exact h j rfl
  have meet (e : Fin Γ.numEdges) (e' : Fin Γ'.numEdges) :
      (Γ.tail e = Γ'.tail e' ∧ Γ.head e = Γ'.head e') ∨
        segment ℝ (Γ.tail e) (Γ.head e) ∩ segment ℝ (Γ'.tail e') (Γ'.head e') ⊆
          ({Γ.tail e, Γ.head e} : Set (ℝ × ℝ)) ∩ {Γ'.tail e', Γ'.head e'} := by
    by_cases h' : ∃ j, ({Γ'.tail e', Γ'.head e'} : Set (ℝ × ℝ)) = {P j, P (j + 1)}
    · by_cases h : ∃ j, ({Γ.tail e, Γ.head e} : Set (ℝ × ℝ)) = {P j, P (j + 1)}
      · obtain ⟨i, h⟩ := h
        obtain ⟨j, h'⟩ := h'
        obtain rfl | hij := eq_or_ne i j
        · exact .inl ((Set.pair_eq_pair_iff.1 (h.trans h'.symm)).resolve_right (against e e'))
        · rw [← convexHull_pair, ← convexHull_pair, h, h', convexHull_pair, convexHull_pair]
          exact .inr (segment_side_inter_subset convex hij)
      · rw [not_exists] at h
        have := meet_of_exists (e := e') (PlaneWeb.exists_of_netFlow_pos
          ((Γ.netFlow_pos e).trans_eq (same h).symm))
        rw [Set.inter_comm, Set.inter_comm {Γ.tail e, _}]
        exact this.imp_left (And.imp Eq.symm Eq.symm)
    · rw [not_exists] at h'
      exact meet_of_exists (PlaneWeb.exists_of_netFlow_pos
        ((Γ'.netFlow_pos e').trans_eq (same h')))
  refine ⟨convex, step, ?_, ?_, quad, valence⟩
  · rintro (e | e) (e' | e')
    · exact meet_of_exists ⟨e', rfl, rfl⟩
    · exact meet e e'
    · exact (meet e' e).imp (And.imp Eq.symm Eq.symm) fun h ↦ by
        rwa [Set.inter_comm, Set.inter_comm {_, _}]
    · exact meet_of_exists ⟨e', rfl, rfl⟩
  · have own {Δ : PlaneWeb} (e e' : Fin Δ.numEdges) :
        ¬ (Δ.tail e = Δ.head e' ∧ Δ.head e = Δ.tail e') := by
      rintro ⟨h₁, h₂⟩
      have h₃ := Δ.netFlow_pos e
      rw [h₁, h₂, PlaneWeb.netFlow_swap] at h₃
      exact (neg_pos.1 h₃).not_gt (Δ.netFlow_pos e')
    rintro (e | e) (e' | e')
    exacts [own e e', against e e', fun h ↦ against e' e ⟨h.2.symm, h.1.symm⟩, own e e']

end GlFoam
