/-
Families of loops of a crossed pair in general position.
-/
import Canon.Lemmas.GordonLitherland.HomologyForm
import Canon.Lemmas.GordonLitherland.JumpProduct
import Canon.Lemmas.GordonLitherland.Loops.Position

/-!
# Families of loops in general position

Finitely many loops of the two surfaces of a crossed pair can be moved, each in its surface, into
general position to the circles and away from a given finite set.  This does not change their
linking numbers with closed curves off their surface, nor the transfer numbers.

## Main definitions

* `Knot.GordonLitherland.IsLoopHomotopicIn`: two closed curves are homotopic in a set through
  closed curves.

## Main results

* `Knot.GordonLitherland.IsCrossedPair.exists_isGenericFamily`
* `Knot.GordonLitherland.IsCrossedPair.exists_two_isGenericFamily`
* `Knot.GordonLitherland.IsLoopHomotopicIn.curveLinkingNumber_eq`
-/

open Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace Knot.GordonLitherland

/-- The closed curves `x` and `y` of period `2π` are homotopic in `F` through closed curves. -/
def IsLoopHomotopicIn (F : Set E3) (x y : ℝ → E3) : Prop :=
  ∃ H : ℝ → ℝ → E3,
    ContinuousOn (fun p : ℝ × ℝ => H p.1 p.2) (Icc 0 1 ×ˢ Icc 0 (2 * Real.pi)) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc 0 (2 * Real.pi), H s t ∈ F) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, H s 0 = H s (2 * Real.pi)) ∧
      EqOn (H 0) x (Icc 0 (2 * Real.pi)) ∧ EqOn (H 1) y (Icc 0 (2 * Real.pi))

variable {n m : ℕ} {L : Link (𝓡 3) E3 n} {c : Link (𝓡 3) E3 m} {F S B C : Set E3}
  {x y z : ℝ → E3} {ι κ J : Type*}

/-- A loop in one colour misses the first surface. -/
theorem IsColouring.isLoopIn_compl_left (hc : IsColouring F S B C) (hz : IsLoopIn C z) :
    IsLoopIn Fᶜ z :=
  ⟨hz.contDiff, hz.periodic, fun t hF =>
    (hc.union_eq.subset (Or.inr (hz.mem t)) : z t ∈ (F ∪ S)ᶜ) (Or.inl hF)⟩

/-- A loop in one colour misses the second surface. -/
theorem IsColouring.isLoopIn_compl_right (hc : IsColouring F S B C) (hz : IsLoopIn C z) :
    IsLoopIn Sᶜ z :=
  ⟨hz.contDiff, hz.periodic, fun t hS =>
    (hc.union_eq.subset (Or.inr (hz.mem t)) : z t ∈ (F ∪ S)ᶜ) (Or.inr hS)⟩

/-- Homotopic loops of a set link the closed curves off it alike. -/
theorem IsLoopHomotopicIn.curveLinkingNumber_eq (h : IsLoopHomotopicIn F x y) (hx : IsLoopIn F x)
    (hy : IsLoopIn F y) (hz : IsLoopIn Fᶜ z) :
    curveLinkingNumber y z = curveLinkingNumber x z := by
  obtain ⟨H, hH, hF, hcl, h0, h1⟩ := h
  exact (curveLinkingNumber_eq_of_homotopy hx hy hz hH hF hcl h0 h1).symm

/-- A loop in general position meets the circles in finitely many points. -/
theorem finite_range_inter_of_finite_times (hp : Function.Periodic y (2 * Real.pi)) {X : Set E3}
    (h : {t ∈ Icc (0 : ℝ) (2 * Real.pi) | y t ∈ X}.Finite) : (range y ∩ X).Finite := by
  refine (h.image y).subset ?_
  rintro _ ⟨⟨t, rfl⟩, ht⟩
  obtain ⟨s, hs, e⟩ := hp.exists_mem_Ico₀ Real.two_pi_pos t
  exact ⟨s, ⟨Ico_subset_Icc_self hs, by rw [← e]; exact ht⟩, e.symm⟩

/-- **Simultaneous general position.**  Loops `x j`, each of one of two surfaces `T j`, `T' j` of
a crossed pair, are homotopic to loops that meet the circles in finitely many points outside a
finite set, each of them passed once by one loop and not along the other surface. -/
theorem exists_loops_general_position [Finite J] (T T' : J → Set E3)
    (hT : ∀ j, IsCrossedPair L c (T j) (T' j)) (x : J → ℝ → E3) (hx : ∀ j, IsLoopIn (T j) (x j))
    {Q : Set E3} (hQ : Q.Finite) :
    ∃ y : J → ℝ → E3,
      (∀ j, IsLoopIn (T j) (y j) ∧ IsLoopHomotopicIn (T j) (x j) (y j) ∧
        (∀ t, y j t ∉ L.carrier) ∧
        ∀ t, y j t ∈ c.carrier → y j t ∉ Q ∧ deriv (y j) t ∉ tangentConeAt ℝ (T' j) (y j t)) ∧
      (∀ j j' t t', y j t ∈ c.carrier → y j' t' = y j t →
        j' = j ∧ ∃ k : ℤ, t' - t = k * (2 * Real.pi)) ∧
      (curveSupport y ∩ c.carrier).Finite := by
  classical
  have := Fintype.ofFinite J
  suffices hA : ∀ A : Finset J, ∃ y : J → ℝ → E3,
      (∀ j ∈ A, IsLoopIn (T j) (y j) ∧ IsLoopHomotopicIn (T j) (x j) (y j) ∧
        (∀ t, y j t ∉ L.carrier) ∧
        (∀ t, y j t ∈ c.carrier → y j t ∉ Q ∧ deriv (y j) t ∉ tangentConeAt ℝ (T' j) (y j t)) ∧
        (range (y j) ∩ c.carrier).Finite) ∧
      ∀ j ∈ A, ∀ j' ∈ A, ∀ t t', y j t ∈ c.carrier → y j' t' = y j t →
        j' = j ∧ ∃ k : ℤ, t' - t = k * (2 * Real.pi) by
    obtain ⟨y, hy, hu⟩ := hA Finset.univ
    refine ⟨y, fun j => ?_, fun j j' => hu j (Finset.mem_univ j) j' (Finset.mem_univ j'), ?_⟩
    · obtain ⟨h1, h2, h3, h4, -⟩ := hy j (Finset.mem_univ j)
      exact ⟨h1, h2, h3, h4⟩
    · rw [curveSupport, iUnion_inter]
      exact finite_iUnion fun j => (hy j (Finset.mem_univ j)).2.2.2.2
  intro A
  induction A using Finset.induction_on with
  | empty => exact ⟨x, by simp, by simp⟩
  | insert j₀ A hj₀ ih =>
    obtain ⟨y, hy, hu⟩ := ih
    obtain ⟨z, hz, ⟨H, hH, hHp, hHF, hH0, hH1⟩, hzL, hzc, hzu, hzfin⟩ :=
      (hT j₀).exists_loop_general_position (hx j₀)
        (hQ.union (A.finite_toSet.biUnion fun j hj => (hy j hj).2.2.2.2))
    have hhom : IsLoopHomotopicIn (T j₀) (x j₀) z :=
      ⟨fun s t => H (s, t), hH.continuousOn, fun s _ t _ => hHF (s, t),
        fun s _ => by simpa using (hHp s 0).symm, fun t _ => hH0 t, fun t _ => hH1 t⟩
    have hne : ∀ j ∈ A, j ≠ j₀ := fun j hj e => hj₀ (e ▸ hj)
    -- a hit of an earlier loop is not a hit of the new one
    have hsep : ∀ j ∈ A, ∀ s t, z t ∈ c.carrier → y j s ≠ z t := fun j hj s t ht e =>
      (hzc t ht).1 (Or.inr (mem_iUnion₂.2 ⟨j, hj, ⟨s, e⟩, ht⟩))
    refine ⟨Function.update y j₀ z, fun j hj => ?_, fun j hj j' hj' t t' ht e => ?_⟩
    · rcases Finset.mem_insert.1 hj with rfl | hj
      · rw [Function.update_self]
        exact ⟨hz, hhom, hzL, fun t ht => ⟨fun hQ' => (hzc t ht).1 (Or.inl hQ'), (hzc t ht).2⟩,
          finite_range_inter_of_finite_times hz.periodic hzfin⟩
      · rw [Function.update_of_ne (hne j hj)]
        exact hy j hj
    · rcases Finset.mem_insert.1 hj with e₁ | h₁ <;>
        rcases Finset.mem_insert.1 hj' with e₂ | h₂ <;> subst_vars
      · rw [Function.update_self] at ht e
        exact ⟨rfl, hzu t' t e ht⟩
      · rw [Function.update_self] at ht e
        rw [Function.update_of_ne (hne j' h₂)] at e
        exact absurd e (hsep j' h₂ t' t ht)
      · rw [Function.update_of_ne (hne j h₁)] at ht e
        rw [Function.update_self] at e
        exact absurd e.symm (hsep j h₁ t t' (by rw [e]; exact ht))
      · rw [Function.update_of_ne (hne j h₁)] at ht e
        rw [Function.update_of_ne (hne j' h₂)] at e
        exact hu j h₁ j' h₂ t t' ht e

/-- **Families in general position.**  Loops `a i` of the first surface and `b k` of the second
are homotopic in their surfaces to loops that form a generic family, miss the edge and cross the
circles outside a given finite set, not along the other surface. -/
theorem IsCrossedPair.exists_isGenericFamily [Finite ι] [Finite κ] (h : IsCrossedPair L c F S)
    {a : ι → ℝ → E3} {b : κ → ℝ → E3} (ha : ∀ i, IsLoopIn F (a i)) (hb : ∀ k, IsLoopIn S (b k))
    {Q : Set E3} (hQ : Q.Finite) :
    ∃ (a' : ι → ℝ → E3) (b' : κ → ℝ → E3),
      (∀ i, IsLoopIn F (a' i) ∧ IsLoopHomotopicIn F (a i) (a' i) ∧ (∀ t, a' i t ∉ L.carrier) ∧
        ∀ t, a' i t ∈ c.carrier → a' i t ∉ Q ∧ deriv (a' i) t ∉ tangentConeAt ℝ S (a' i t)) ∧
      (∀ k, IsLoopIn S (b' k) ∧ IsLoopHomotopicIn S (b k) (b' k) ∧ (∀ t, b' k t ∉ L.carrier) ∧
        ∀ t, b' k t ∈ c.carrier → b' k t ∉ Q ∧ deriv (b' k) t ∉ tangentConeAt ℝ F (b' k t)) ∧
      IsGenericFamily F S c.carrier (Sum.elim a' b') := by
  obtain ⟨y, hy, hu, hfin⟩ := exists_loops_general_position (L := L) (c := c)
    (Sum.elim (fun _ => F) fun _ : κ => S) (Sum.elim (fun _ : ι => S) fun _ => F)
    (Sum.rec (fun _ => h) fun _ => h.swap) (Sum.elim a b) (Sum.rec ha hb) hQ
  have e : Sum.elim (y ∘ Sum.inl) (y ∘ Sum.inr) = y := by ext (i | k) <;> rfl
  refine ⟨y ∘ Sum.inl, y ∘ Sum.inr, fun i => hy (Sum.inl i), fun k => hy (Sum.inr k), ?_⟩
  rw [e]
  exact ⟨fun j => (hy j).1.contDiff, fun j => (hy j).1.periodic,
    Sum.rec (fun i => Or.inl (hy (Sum.inl i)).1.mem) fun k => Or.inr (hy (Sum.inr k)).1.mem,
    hfin, hu, Sum.rec (fun i t ht hd => ((hy (Sum.inl i)).2.2.2 t ht).2 hd.2)
      fun k t ht hd => ((hy (Sum.inr k)).2.2.2 t ht).2 hd.1⟩

/-- **Two copies.**  There are two such replacements of the same loops that meet the circles in
disjoint sets of points outside the given one. -/
theorem IsCrossedPair.exists_two_isGenericFamily [Finite ι] [Finite κ] (h : IsCrossedPair L c F S)
    {a : ι → ℝ → E3} {b : κ → ℝ → E3} (ha : ∀ i, IsLoopIn F (a i)) (hb : ∀ k, IsLoopIn S (b k))
    {Q : Set E3} (hQ : Q.Finite) :
    ∃ (a₁ a₂ : ι → ℝ → E3) (b₁ b₂ : κ → ℝ → E3),
      (∀ i, IsLoopIn F (a₁ i) ∧ IsLoopHomotopicIn F (a i) (a₁ i) ∧ ∀ t, a₁ i t ∉ L.carrier) ∧
      (∀ i, IsLoopIn F (a₂ i) ∧ IsLoopHomotopicIn F (a i) (a₂ i) ∧ ∀ t, a₂ i t ∉ L.carrier) ∧
      (∀ k, IsLoopIn S (b₁ k) ∧ IsLoopHomotopicIn S (b k) (b₁ k) ∧ ∀ t, b₁ k t ∉ L.carrier) ∧
      (∀ k, IsLoopIn S (b₂ k) ∧ IsLoopHomotopicIn S (b k) (b₂ k) ∧ ∀ t, b₂ k t ∉ L.carrier) ∧
      IsGenericFamily F S c.carrier (Sum.elim a₁ b₁) ∧
      IsGenericFamily F S c.carrier (Sum.elim a₂ b₂) ∧
      Disjoint (curveSupport (Sum.elim a₁ b₁) ∩ c.carrier)
        (curveSupport (Sum.elim a₂ b₂) ∩ c.carrier) ∧
      Disjoint (curveSupport (Sum.elim a₁ b₁) ∩ c.carrier) Q ∧
      Disjoint (curveSupport (Sum.elim a₂ b₂) ∩ c.carrier) Q := by
  obtain ⟨a₁, b₁, ha₁, hb₁, hg₁⟩ := h.exists_isGenericFamily ha hb hQ
  obtain ⟨a₂, b₂, ha₂, hb₂, hg₂⟩ := h.exists_isGenericFamily ha hb (hQ.union hg₁.finite)
  have hoff : ∀ {Q' : Set E3} {a' : ι → ℝ → E3} {b' : κ → ℝ → E3},
      (∀ i t, a' i t ∈ c.carrier → a' i t ∉ Q') → (∀ k t, b' k t ∈ c.carrier → b' k t ∉ Q') →
      Disjoint (curveSupport (Sum.elim a' b') ∩ c.carrier) Q' := by
    intro Q' a' b' h1 h2
    refine disjoint_left.2 fun q hq hqQ => ?_
    obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hq.1
    rcases j with i | k
    · exact h1 i t hq.2 hqQ
    · exact h2 k t hq.2 hqQ
  have h2Q : Disjoint (curveSupport (Sum.elim a₂ b₂) ∩ c.carrier)
      (Q ∪ curveSupport (Sum.elim a₁ b₁) ∩ c.carrier) :=
    hoff (fun i t ht => ((ha₂ i).2.2.2 t ht).1) fun k t ht => ((hb₂ k).2.2.2 t ht).1
  rw [disjoint_union_right] at h2Q
  exact ⟨a₁, a₂, b₁, b₂, fun i => ⟨(ha₁ i).1, (ha₁ i).2.1, (ha₁ i).2.2.1⟩,
    fun i => ⟨(ha₂ i).1, (ha₂ i).2.1, (ha₂ i).2.2.1⟩,
    fun k => ⟨(hb₁ k).1, (hb₁ k).2.1, (hb₁ k).2.2.1⟩,
    fun k => ⟨(hb₂ k).1, (hb₂ k).2.1, (hb₂ k).2.2.1⟩, hg₁, hg₂, h2Q.2.symm,
    hoff (fun i t ht => ((ha₁ i).2.2.2 t ht).1) (fun k t ht => ((hb₁ k).2.2.2 t ht).1), h2Q.1⟩

end Knot.GordonLitherland
