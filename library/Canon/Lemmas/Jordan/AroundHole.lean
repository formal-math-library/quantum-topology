/-
A curve around the hole of an annulus among the zeros of a function.
-/
import Canon.Lemmas.Jordan.Components
import Canon.Lemmas.Jordan.Eilenberg

/-!
# A curve around the hole of an annulus

A continuous function on an annulus of the plane is negative on the inner circle and positive on the
outer one.  If its zeros are the points of finitely many disjoint compact sets, the hole of the
annulus lies inside one of these sets.  For otherwise no zero separates the two circles, by the
theorem of Eilenberg on disjoint compact sets.

## Main result

* `Jordan.exists_zero_mem_inside`.
-/

open Set Metric Function

namespace Jordan

/-- A point outside two disjoint compact sets is outside their union. -/
theorem mem_outside_union {K L : Set ℂ} (hK : IsCompact K) (hL : IsCompact L) (hd : Disjoint K L)
    {a : ℂ} (haK : a ∈ outside K) (haL : a ∈ outside L) : a ∈ outside (K ∪ L) := by
  obtain ⟨R, hR⟩ := (hK.union hL).isBounded.subset_closedBall (0 : ℂ)
  obtain ⟨b, hb⟩ := nonempty_compl_closedBall 0 R
  have hbK := compl_closedBall_subset_outside (subset_union_left.trans hR) hb
  have hbL := compl_closedBall_subset_outside (subset_union_right.trans hR) hb
  rw [outside_eq_connectedComponentIn hK haK] at hbK
  rw [outside_eq_connectedComponentIn hL haL] at hbL
  have h := mem_connectedComponentIn_union hK hL (hd.inter_eq ▸ isPreconnected_empty) hbK hbL
  refine connectedComponentIn_subset_outside (compl_closedBall_subset_outside hR hb) ?_
  rw [← connectedComponentIn_eq h]
  exact mem_connectedComponentIn fun h => h.elim haK.1 haL.1

/-- A point outside finitely many disjoint compact sets is outside their union. -/
theorem mem_outside_biUnion {ι : Type*} {c : ι → Set ℂ} (hc : ∀ i, IsCompact (c i))
    (hd : Pairwise (Disjoint on c)) {a : ℂ} (ha : ∀ i, a ∈ outside (c i)) (s : Finset ι) :
    a ∈ outside (⋃ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simp, ?_⟩
    simpa [connectedComponentIn_univ] using NormedSpace.unbounded_univ ℝ ℂ
  | insert i s hi ih =>
    rw [Finset.set_biUnion_insert]
    refine mem_outside_union (hc i) (s.isCompact_biUnion fun j _ => hc j) ?_ (ha i) ih
    exact disjoint_iUnion₂_right.2 fun j hj => hd fun hij => hi (hij ▸ hj)

/-- **A curve around the hole.**  A function on the punctured plane is negative on a circle about
the origin and positive on a larger one, and between them it vanishes on finitely many disjoint
compact sets.  The origin lies inside one of these sets. -/
theorem exists_zero_mem_inside {n : ℕ} {c : Fin n → Set ℂ} (hc : ∀ i, IsCompact (c i))
    (hd : Pairwise (Disjoint on c)) {v : ℂ → ℝ} (hv : ContinuousOn v {0}ᶜ) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) (hva : ∀ z : ℂ, ‖z‖ = a → v z < 0) (hvb : ∀ z : ℂ, ‖z‖ = b → 0 < v z)
    (h : ∀ z, z ∈ ⋃ i, c i ↔ ‖z‖ ∈ Icc a b ∧ v z = 0) : ∃ i, (0 : ℂ) ∈ inside (c i) := by
  by_contra hcon
  push Not at hcon
  have h0 : ∀ i, (0 : ℂ) ∉ c i := fun i hi => by
    have := ((h 0).1 (mem_iUnion.2 ⟨i, hi⟩)).1.1
    rw [norm_zero] at this
    linarith
  have hout := mem_outside_biUnion hc hd
    (fun i => (mem_inside_or_mem_outside (h0 i)).resolve_left (hcon i)) Finset.univ
  simp only [Finset.mem_univ, iUnion_true] at hout
  set K := ⋃ i, c i with hK
  have hKc : IsCompact K := isCompact_iUnion hc
  have hKb : K ⊆ closedBall 0 b := fun z hz => mem_closedBall_zero_iff.2 ((h z).1 hz).1.2
  obtain ⟨w, hw⟩ := nonempty_compl_closedBall 0 b
  have hwb : b < ‖w‖ := by simpa using hw
  have hcomp : w ∈ connectedComponentIn Kᶜ 0 :=
    outside_eq_connectedComponentIn hKc hout ▸ compl_closedBall_subset_outside hKb hw
  have hopen : IsOpen ({0}ᶜ : Set ℂ) := isOpen_compl_singleton
  have hn : ∀ z : ℂ, a < ‖z‖ → z ∈ ({0}ᶜ : Set ℂ) := fun z hz => norm_pos_iff.1 (ha.trans hz)
  -- the two parts of the complement
  have hS : IsOpen (ball (0 : ℂ) a ∪ (({0}ᶜ ∩ v ⁻¹' Iio 0) ∩ ball 0 b)) :=
    isOpen_ball.union ((hv.isOpen_inter_preimage hopen isOpen_Iio).inter isOpen_ball)
  have hT : IsOpen ((closedBall (0 : ℂ) b)ᶜ ∪ (({0}ᶜ ∩ v ⁻¹' Ioi 0) ∩ (closedBall 0 a)ᶜ)) :=
    isClosed_closedBall.isOpen_compl.union
      ((hv.isOpen_inter_preimage hopen isOpen_Ioi).inter isClosed_closedBall.isOpen_compl)
  have hcov : connectedComponentIn Kᶜ 0 ⊆ (ball (0 : ℂ) a ∪ (({0}ᶜ ∩ v ⁻¹' Iio 0) ∩ ball 0 b)) ∪
      ((closedBall (0 : ℂ) b)ᶜ ∪ (({0}ᶜ ∩ v ⁻¹' Ioi 0) ∩ (closedBall 0 a)ᶜ)) := fun z hz => by
    have hzK : z ∉ K := connectedComponentIn_subset _ _ hz
    rcases lt_or_ge ‖z‖ a with h1 | h1
    · exact .inl (.inl (mem_ball_zero_iff.2 h1))
    rcases lt_or_ge b ‖z‖ with h2 | h2
    · exact .inr (.inl (by simpa using h2))
    have hz0 : z ∈ ({0}ᶜ : Set ℂ) := norm_pos_iff.1 (ha.trans_le h1)
    rcases lt_trichotomy (v z) 0 with h3 | h3 | h3
    · exact .inl (.inr ⟨⟨hz0, h3⟩, mem_ball_zero_iff.2 (h2.lt_of_ne fun h4 => by
        linarith [hvb z h4])⟩)
    · exact (hzK ((h z).2 ⟨⟨h1, h2⟩, h3⟩)).elim
    · exact .inr (.inr ⟨⟨hz0, h3⟩, fun h4 => by
        linarith [hva z (h1.antisymm' (mem_closedBall_zero_iff.1 h4))]⟩)
  obtain ⟨z, -, hzS, hzT⟩ := isPreconnected_connectedComponentIn (x := (0 : ℂ)) (F := Kᶜ) _ _ hS hT
    hcov ⟨0, mem_connectedComponentIn hout.1, .inl (mem_ball_self ha)⟩ ⟨w, hcomp, .inl hw⟩
  simp only [mem_union, mem_inter_iff, mem_ball_zero_iff, mem_compl_iff, mem_closedBall_zero_iff,
    not_le, mem_preimage, mem_Iio, mem_Ioi] at hzS hzT
  rcases hzS with h1 | h1 <;> rcases hzT with h2 | h2 <;> linarith [h1, h2]

end Jordan
