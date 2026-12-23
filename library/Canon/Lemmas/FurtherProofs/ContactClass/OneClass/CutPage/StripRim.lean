/-
The cyclic order of the strips along a connected rim.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.CutPage.StripFrame
import Mathlib.Logic.Equiv.Bool

/-!
# The rim of the surface off the strips

The rim of a surface off its strips consists of the edges of the strips and of the gaps between
their ends.  If it is connected, then every circle has an end, and edges and gaps follow each other
in one cycle.

## Main definitions

* `FurtherProofs.ContactClass.stripRim`: the rim.

## Main results

* `FurtherProofs.ContactClass.IsStripFrame.eq_univ`: the cycle.
-/

open Set Function Complex
open scoped Topology ContDiff Manifold

noncomputable section

namespace FurtherProofs.ContactClass

variable {X : Type*} {κ : Type*} {d : ℕ}

/-- The edge of a strip of three quarters of the width that starts the gap after the end `p`. -/
def stripEdge (S : Fin d → ℂ → X) (p : Fin d × Bool) : Set X :=
  (fun s : ℝ => S p.1 (stripTurn p.2 ⟨s, 3 / 4⟩)) '' Icc 0 1

/-- The gap after the end `p`. -/
def stripGap (C : κ → ℂ → X) (J : Fin d × Bool → κ) (m c : Fin d × Bool → ℝ)
    (ν : Equiv.Perm (Fin d × Bool)) (r : Fin d × Bool → ℤ) (p : Fin d × Bool) : Set X :=
  (fun t : ℝ => C (J p) t) '' Icc (m p + 3 / 4 * c p) (gapStop m c ν r p)

/-- The circles off the open strips of three quarters of the width, and the edges of those. -/
def stripRim (C : κ → ℂ → X) (S : Fin d → ℂ → X) : Set X :=
  {x | (∃ (j : κ) (t : ℝ), C j t = x) ∧
    ∀ i, x ∉ S i '' (Icc (0 : ℝ) 1 ×ℂ Ioo (-(3 / 4) : ℝ) (3 / 4))} ∪
  ⋃ p : Fin d × Bool, stripEdge S p

variable [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  {C : κ → ℂ → X} {S : Fin d → ℂ → X} {J : Fin d × Bool → κ} {m c k : Fin d × Bool → ℝ}
  (h : IsStripFrame C S J m c k) {ν : Equiv.Perm (Fin d × Bool)} {r : Fin d × Bool → ℤ}

namespace IsStripFrame

include h

/-- A point of an edge on a circle is an end of the edge. -/
theorem edge_eq {q : Fin d × Bool} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {j : κ} {t : ℝ}
    (he : C j t = S q.1 (stripTurn q.2 ⟨s, 3 / 4⟩)) :
    (J q = j ∧ ∃ l : ℤ, t = m q + c q * (3 / 4) + l * (2 * Real.pi)) ∨
      J (q.1, !q.2) = j ∧ ∃ l : ℤ,
        t = m (q.1, !q.2) + c (q.1, !q.2) * (-(3 / 4)) + l * (2 * Real.pi) := by
  have hm : stripTurn q.2 ⟨s, 3 / 4⟩ ∈ Icc (0 : ℝ) 1 ×ℂ Icc (-1 : ℝ) 1 :=
    stripTurn_mem ⟨hs, by norm_num⟩
  have hs' : s = 0 ∨ s = 1 := by
    have h1 := h.re_eq q.1 _ hm j t he.symm
    cases hq : q.2 <;> simp only [hq, stripTurn, Bool.false_eq_true, if_false, if_true, sub_re,
      one_re] at h1
    · exact h1.symm.imp (fun h => by linarith) fun h => by linarith
    · exact h1
  rcases hs' with rfl | rfl
  · have h1 : stripTurn q.2 ⟨0, 3 / 4⟩ = stripTurn (!q.2) ⟨1, -(3 / 4)⟩ := by
      rw [stripTurn_not]
      congr 1
      exact Complex.ext (by simp) (by simp)
    rw [h1, h.strip_one (q.1, !q.2) (by norm_num)] at he
    obtain ⟨h2, l, h3⟩ := h.collar_eq_iff.1 he
    exact Or.inr ⟨h2.symm, l, by exact_mod_cast h3⟩
  · rw [h.strip_one q (by norm_num)] at he
    obtain ⟨h2, l, h3⟩ := h.collar_eq_iff.1 he
    exact Or.inl ⟨h2.symm, l, by exact_mod_cast h3⟩

/-- A gap meets the edge at its start and the edge at its end. -/
theorem eq_or_of_gap_edge (hν : IsNext J m c ν r) {p q : Fin d × Bool} {s t : ℝ}
    (ht : t ∈ Icc (m p + 3 / 4 * c p) (gapStop m c ν r p)) (hs : s ∈ Icc (0 : ℝ) 1)
    (he : C (J p) t = S q.1 (stripTurn q.2 ⟨s, 3 / 4⟩)) :
    q = p ∨ q = ((ν p).1, !(ν p).2) := by
  rcases h.edge_eq hs he with ⟨h1, l, h2⟩ | ⟨h1, l, h2⟩
  · rcases h.eq_of_mem_gap hν ht (by norm_num) h1 h2 with ⟨h3, -⟩ | ⟨-, h3, -⟩
    · exact Or.inl h3
    · norm_num at h3
  · rcases h.eq_of_mem_gap hν ht (by norm_num) h1 h2 with ⟨-, h3, -⟩ | ⟨h3, -⟩
    · norm_num at h3
    · rw [← h3]
      exact Or.inr (Prod.ext rfl (Bool.not_not _).symm)

/-- **The rim consists of edges, gaps and circles without ends.** -/
theorem exists_mem_of_mem_stripRim (hν : IsNext J m c ν r) {x : X} (hx : x ∈ stripRim C S) :
    (∃ p, x ∈ stripEdge S p ∪ stripGap C J m c ν r p) ∨
      ∃ j, (∀ p, J p ≠ j) ∧ x ∈ range fun t : ℝ => C j t := by
  rcases hx with ⟨⟨j, t, rfl⟩, hx⟩ | hx
  · by_cases hj : ∃ p, J p = j
    · obtain ⟨p₀, rfl⟩ := hj
      refine Or.inl ?_
      obtain ⟨p, l, hp, ht1, ht2⟩ := hν.exists_mem p₀ t
      have h1 : C (J p₀) t = C (J p) ((t + l * (2 * Real.pi) : ℝ) : ℂ) :=
        h.collar_eq_iff.2 ⟨hp.symm, -l, by push_cast; ring⟩
      rcases le_or_gt (m p + 3 / 4 * c p) (t + l * (2 * Real.pi)) with h2 | h2
      · exact ⟨p, Or.inr ⟨_, ⟨h2, ht2.le⟩, h1.symm⟩⟩
      · obtain ⟨h3, h4⟩ := coord_mem (m := m p) (η := 3 / 4) (h.width_pos p) (by norm_num)
          ⟨ht1, h2.le⟩
        obtain ⟨v, hv⟩ : ∃ v, v = (t + l * (2 * Real.pi) - m p) / c p := ⟨_, rfl⟩
        rw [← hv] at h3 h4
        have hc := h.width_pos p
        rw [← h4, ← h.strip_one p h3] at h1
        have h5 : v < 3 / 4 := by
          by_contra! h6
          nlinarith
        have h6 : -(3 / 4) ≤ v := by
          by_contra! h6
          nlinarith
        rcases h6.lt_or_eq with h7 | h7
        · refine absurd ?_ (hx p.1)
          refine ⟨stripTurn p.2 ⟨1, v⟩, ?_, h1.symm⟩
          cases p.2
          · exact ⟨by simp [stripTurn], by
              simp only [stripTurn, Bool.false_eq_true, if_false, mem_preimage, sub_im, one_im]
              constructor <;> linarith⟩
          · exact ⟨⟨zero_le_one, le_rfl⟩, h7, h5⟩
        · refine ⟨(p.1, !p.2), Or.inl ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩⟩
          rw [h1, ← h7]
          show S p.1 (stripTurn (!p.2) _) = _
          rw [stripTurn_not]
          congr 2
          exact Complex.ext (by simp) (by simp)
    · push Not at hj
      exact Or.inr ⟨j, hj, t, rfl⟩
  · obtain ⟨p, hp⟩ := mem_iUnion.1 hx
    exact Or.inl ⟨p, Or.inl hp⟩

/-- **Edges and gaps of a connected rim form one cycle.** -/
theorem eq_univ [T2Space X] [Finite κ] (hν : IsNext J m c ν r)
    (hZ : IsPreconnected (stripRim C S)) {A : Set (Fin d × Bool)} (hA : A.Nonempty)
    (hτ : (fun p => ((ν p).1, !(ν p).2)) '' A = A) : A = univ ∧ ∀ j, ∃ p, J p = j := by
  let edge : Fin d × Bool → Set X := stripEdge S
  let gap : Fin d × Bool → Set X := stripGap C J m c ν r
  have hC : ∀ j, Continuous fun t : ℝ => C j t := fun j =>
    (h.isLocalDiffeomorph_collar j).contMDiff.continuous.comp continuous_ofReal
  have hcirc : ∀ j, range (fun t : ℝ => C j t) = (fun t : ℝ => C j t) '' Icc 0 (2 * Real.pi) := by
    intro j
    refine (Subset.antisymm ?_ (image_subset_range _ _))
    rintro _ ⟨t, rfl⟩
    refine ⟨toIcoMod Real.two_pi_pos 0 t, ?_, h.collar_eq_iff.2 ⟨rfl, -toIcoDiv Real.two_pi_pos 0 t,
      ?_⟩⟩
    · have := toIcoMod_mem_Ico Real.two_pi_pos 0 t
      rw [zero_add] at this
      exact Ico_subset_Icc_self this
    · rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul]
      push_cast
      ring
  have hedge : ∀ p, IsCompact (edge p) := fun p => by
    refine isCompact_Icc.image_of_continuousOn fun s hs => ContinuousAt.continuousWithinAt ?_
    have h1 : stripTurn p.2 ⟨s, 3 / 4⟩ ∈ Icc (0 : ℝ) 1 ×ℂ Icc (-(3 / 4) : ℝ) (3 / 4) :=
      stripTurn_mem ⟨hs, by norm_num⟩
    refine ContinuousAt.comp (g := S p.1) (f := fun s : ℝ => stripTurn p.2 ⟨s, 3 / 4⟩)
      (h.isLocalDiffeomorphAt_strip p.1 _ ⟨h1.1, by linarith [h1.2.1],
        by linarith [h1.2.2]⟩).contMDiffAt.continuousAt
      ((continuous_stripTurn p.2).comp ?_).continuousAt
    exact equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk continuous_const)
  have hgap : ∀ p, IsCompact (gap p) := fun p => isCompact_Icc.image (hC _)
  let P : Set (Fin d × Bool) → Set X := fun A => ⋃ p ∈ A, edge p ∪ gap p
  let Q : Set X := ⋃ j ∈ {j | ∀ p, J p ≠ j}, range fun t : ℝ => C j t
  have hP : ∀ A, IsClosed (P A) := fun A => (toFinite A).isClosed_biUnion fun p _ =>
    (hedge p).isClosed.union (hgap p).isClosed
  have hQ : IsClosed Q := (toFinite _).isClosed_biUnion fun j _ => by
    rw [hcirc]
    exact (isCompact_Icc.image (hC j)).isClosed
  have hcov : stripRim C S ⊆ P A ∪ (P Aᶜ ∪ Q) := by
    have h0 : ∀ p, edge p ∪ gap p ⊆ P A ∪ (P Aᶜ ∪ Q) := fun p x hx => by
      by_cases hp : p ∈ A
      · exact Or.inl (mem_biUnion hp hx)
      · exact Or.inr (Or.inl (mem_biUnion (show p ∈ Aᶜ from hp) hx))
    intro x hx
    rcases h.exists_mem_of_mem_stripRim hν hx with ⟨p, hp⟩ | ⟨j, hj, hx⟩
    · exact h0 p hp
    · exact Or.inr (Or.inr (mem_biUnion (show j ∈ {j | ∀ p, J p ≠ j} from hj) hx))
  -- different pieces are disjoint
  have hτi : ∀ p q : Fin d × Bool, ((ν p).1, !(ν p).2) = ((ν q).1, !(ν q).2) → p = q :=
    fun p q hpq => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj hpq
      exact ν.injective (Prod.ext h1 (by simpa using h2))
  have hdisj : Disjoint (P A) (P Aᶜ ∪ Q) := by
    refine disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨p, hp, hx⟩ := mem_iUnion₂.1 hx
    rcases hx' with hx' | hx'
    · obtain ⟨q, hq, hx'⟩ := mem_iUnion₂.1 hx'
      rcases hx with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩ <;> rcases hx' with ⟨t, ht, hst⟩ | ⟨t, ht, hst⟩
      · have hm : ∀ {p : Fin d × Bool} {s : ℝ}, s ∈ Icc (0 : ℝ) 1 →
            stripTurn p.2 ⟨s, 3 / 4⟩ ∈ Icc (0 : ℝ) 1 ×ℂ Icc (-1 : ℝ) 1 := fun hs =>
          stripTurn_mem ⟨hs, by norm_num⟩
        obtain ⟨h1, h2⟩ := h.eq_of_strip_eq _ (hm ht) _ (hm hs) hst
        have h3 : q.2 = p.2 := by
          have h4 := congrArg im h2
          cases h5 : p.2 <;> cases h6 : q.2 <;> simp [stripTurn, h5, h6] at h4 ⊢ <;> norm_num at h4
        exact hq (Prod.ext h1 h3 ▸ hp)
      · rcases h.eq_or_of_gap_edge hν ht hs hst with h1 | h1
        · exact hq (h1 ▸ hp)
        · rw [h1, ← hτ] at hp
          obtain ⟨p', hp', h2⟩ := hp
          exact hq (hτi _ _ h2 ▸ hp')
      · rcases h.eq_or_of_gap_edge hν hs ht hst.symm with h1 | h1
        · exact hq (h1 ▸ hp)
        · exact hq (h1 ▸ hτ.subset (mem_image_of_mem _ hp))
      · obtain ⟨h1, l, h2⟩ := h.collar_eq_iff.1 hst
        exact hq ((h.eq_of_gap_eq hν ht hs h1 (by exact_mod_cast h2)).1 ▸ hp)
    · obtain ⟨j, hj, t, rfl⟩ := mem_iUnion₂.1 hx'
      rcases hx with ⟨s, hs, hst⟩ | ⟨s, hs, hst⟩
      · exact (h.edge_eq hs hst.symm).elim (fun h => hj _ h.1) fun h => hj _ h.1
      · exact hj _ (h.collar_eq_iff.1 hst).1
  have hmem : ∀ p, S p.1 (stripTurn p.2 ⟨0, 3 / 4⟩) ∈ stripRim C S ∩ edge p := fun p =>
    ⟨Or.inr (mem_iUnion.2 ⟨p, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩), 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  obtain ⟨p₀, hp₀⟩ := hA
  have key : ∀ x ∈ stripRim C S, x ∉ P Aᶜ ∪ Q := fun x hx hx' => by
    obtain ⟨y, -, hy⟩ := isPreconnected_closed_iff.1 hZ _ _ (hP A) ((hP Aᶜ).union hQ) hcov
      ⟨_, (hmem p₀).1, mem_biUnion hp₀ (Or.inl (hmem p₀).2)⟩ ⟨x, hx, hx'⟩
    exact disjoint_left.1 hdisj hy.1 hy.2
  refine ⟨eq_univ_of_forall fun p => ?_, fun j => ?_⟩
  · by_contra hp
    exact key _ (hmem p).1 (Or.inl (mem_biUnion (show p ∈ Aᶜ from hp) (Or.inl (hmem p).2)))
  · by_contra! hj
    refine key (C j (0 : ℝ)) (Or.inl ⟨⟨j, 0, rfl⟩, fun i => ?_⟩)
      (Or.inr (mem_biUnion (show j ∈ {j | ∀ p, J p ≠ j} from hj) ⟨0, rfl⟩))
    rintro ⟨w, hw, hwj⟩
    have hw' : w ∈ Icc (0 : ℝ) 1 ×ℂ Icc (-1 : ℝ) 1 :=
      ⟨hw.1, by linarith [hw.2.1], by linarith [hw.2.2]⟩
    obtain ⟨b, hb⟩ := h.exists_end hw' hwj
    have h1 := h.strip_one (i, b) (stripTurn_mem (b := b) hw').2
    rw [show (⟨1, (stripTurn b w).im⟩ : ℂ) = stripTurn b w from Complex.ext hb.symm rfl,
      stripTurn_stripTurn, hwj] at h1
    exact hj _ (h.collar_eq_iff.1 h1).1.symm

/-- **The ends of strips with a connected rim are paired with the ends of a disc.** -/
theorem exists_pairedEnds [T2Space X] [Finite κ] (hd : 0 < d)
    (hZ : IsPreconnected (stripRim C S)) :
    ∃ (ν : Equiv.Perm (Fin d × Bool)) (r : Fin d × Bool → ℤ) (e : Fin d × Bool → Fin (2 * d)),
      IsNext J m c ν r ∧ Injective e ∧
      (∀ p, (e ((ν p).1, !(ν p).2) : ℕ) = (e p + 1) % (2 * d)) ∧ ∀ j, ∃ p, J p = j := by
  obtain ⟨ν, r, hν⟩ := h.exists_isNext
  obtain ⟨e, he, heν⟩ := exists_pairing hd
    (ν.trans ((Equiv.refl (Fin d)).prodCongr Equiv.boolNot)) fun A hA hτ =>
      (h.eq_univ hν hZ hA hτ).1
  refine ⟨ν, r, e, hν, he, heν, (h.eq_univ hν hZ (A := univ) ⟨(⟨0, hd⟩, true), mem_univ _⟩ ?_).2⟩
  rw [image_univ]
  exact (ν.trans ((Equiv.refl (Fin d)).prodCongr Equiv.boolNot)).surjective.range_eq

end IsStripFrame

end FurtherProofs.ContactClass
