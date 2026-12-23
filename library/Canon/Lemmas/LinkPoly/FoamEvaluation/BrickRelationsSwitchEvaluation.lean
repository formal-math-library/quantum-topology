/-
The evaluations of the webs of a switch.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickRelationsSwitchDegree
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Polynomial.Laurent

/-!
# The evaluations of the switch

The families of the lowered height are found by reflection, and the sums over the families of the
three webs of a switch are compared.

* `GlFoam.Brick.IsSwitchWindow.lowered`, `GlFoam.Brick.IsSwitchWindow.exists_lowered`: the families
  of the lowered height.
* `GlFoam.Brick.switchWeight`: the quantum integer of a switch.
* `GlFoam.Brick.IsSwitchWindow.moyEvaluation_switch`,
  `GlFoam.Brick.IsSwitchWindow.moyEvaluation_switch_empty`: the relations of the evaluations.
-/

namespace GlFoam

namespace Brick

variable {N : ℕ} {H : ℤ × ℤ →₀ ℤ} {p : ℤ × ℤ}

/-- The reflection of the bricks is its own inverse. -/
@[simp]
theorem mirrorBrick_mirrorBrick (q : ℤ × ℤ) : mirrorBrick (mirrorBrick q) = q :=
  mirrorBrick.left_inv q

/-- The reflection keeps below below and above above, and exchanges left and right. -/
theorem mirrorBrick_around (p : ℤ × ℤ) :
    mirrorBrick (below p) = below (mirrorBrick p) ∧ mirrorBrick (above p) = above (mirrorBrick p) ∧
      mirrorBrick (lowerLeft p) = lowerRight (mirrorBrick p) ∧
      mirrorBrick (lowerRight p) = lowerLeft (mirrorBrick p) := by
  obtain ⟨i, j⟩ := p
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [mirrorBrick, below, above, lowerLeft, lowerRight, Prod.ext_iff] <;> omega

namespace IsSwitchWindow

/-- A left mover is lowered to the family of the lowered height. -/
noncomputable def lowered (hw : IsSwitchWindow N H p) (hl : H (lowerRight p) < H p)
    (γ : HeightFamily H N) (q : leftMovers p γ.1) :
    HeightFamily (H + Finsupp.single p (-1)) N :=
  ⟨_, hw.lower_leftMover γ.2 hl q.2⟩

/-- The reflection of the lowered height is the raised one of the reflected height. -/
theorem mirror_lower (H : ℤ × ℤ →₀ ℤ) (p : ℤ × ℤ) :
    Brick.mirror (H + Finsupp.single p (-1)) =
      Brick.mirror H + Finsupp.single (mirrorBrick p) 1 := by
  rw [mirror_add, mirror_single, neg_neg]

/-- A family of the lowered height is a family of the height with a left mover lowered, or has
different heights below and above and comes by a step from one of the raised height. -/
theorem exists_lowered (hw : IsSwitchWindow N H p) (hl : H (lowerRight p) < H p)
    (hk : H (lowerLeft p) - H p < N) (b : HeightFamily (H + Finsupp.single p (-1)) N) :
    ((∀ x, b.1 x (below p) = b.1 x (above p)) ∧ ∃ γ q, b = hw.lowered hl γ q) ∨
      ((∃ x, b.1 x (below p) ≠ b.1 x (above p)) ∧
        ∃ a : HeightFamily (H + Finsupp.single p 1) N, IsStep p b.1 a.1) := by
  have hw' := hw.mirror hl hk
  set b' := mirrorEquiv (mirror_lower H p) b
  obtain ⟨c, d, hcd, hc, hd⟩ := hw'.exists_raised b'.2
  obtain ⟨m₁, m₂, m₃, m₄⟩ := mirrorBrick_around p
  have hb' : ∀ x q, b'.1 x (mirrorBrick q) = -b.1 x q := fun x q => by simp [b', mirrorEquiv]
  by_cases hcd' : c = d
  · subst hcd'
    obtain ⟨hγ', hmem, hrec⟩ := hw'.lower_raised_of_eq b'.2 hcd hc
    refine Or.inl ⟨fun x => ?_, (mirrorEquiv rfl).symm ⟨_, hγ'⟩, ⟨c, ?_⟩, Subtype.ext (funext
      fun x => ?_)⟩
    · have := hcd x
      simp only [← m₁, ← m₂, hb'] at this
      omega
    · simp only [rightMovers, leftMovers, Finset.mem_filter, Finset.mem_univ, true_and,
        mirrorEquiv, Equiv.coe_fn_symm_mk, mirror_apply, m₃, m₄] at hmem ⊢
      omega
    · have := congrArg Brick.mirror (congrFun hrec x)
      simp only [Brick.raise] at this
      rw [mirror_add, mirror_single, mirrorBrick_mirrorBrick] at this
      have hpi : (Pi.single c (-1) : Fin N → ℤ) x = -(Pi.single c 1 : Fin N → ℤ) x := by
        rw [← Pi.neg_apply (f := (Pi.single c 1 : Fin N → ℤ)), ← Pi.single_neg]
      show b.1 x = Brick.mirror _ + Finsupp.single p ((Pi.single c (-1) : Fin N → ℤ) x)
      rw [hpi]
      refine Eq.trans ?_ this.symm
      exact (mirror_mirror _).symm
  · obtain ⟨-, ha'⟩ := hw'.lower_raised_of_ne b'.2 hcd' hcd hd
    have e : Brick.mirror (H + Finsupp.single p 1) =
        Brick.mirror H + Finsupp.single (mirrorBrick p) (-1) := by
      rw [mirror_add, mirror_single]
    refine Or.inr ⟨⟨c, fun he => ?_⟩, (mirrorEquiv e).symm ⟨_, ha'⟩, fun x => ⟨fun q hq => ?_, ?_⟩⟩
    · have := hcd c
      simp only [← m₁, ← m₂, hb', he, if_true, if_neg hcd'] at this
      omega
    · have hne : mirrorBrick q ≠ mirrorBrick p := fun h => hq (mirrorBrick.injective h)
      simp only [mirrorEquiv, Equiv.coe_fn_symm_mk, mirror_apply]
      rw [raise_apply_of_ne _ _ x hne, hb', neg_neg]
    · simp only [mirrorEquiv, Equiv.coe_fn_symm_mk, mirror_apply, raise_apply_self, hb',
        Pi.sub_apply, Pi.neg_apply, Pi.single_apply]
      split_ifs <;> omega

/-- The steps from the families of the lowered height with different heights below and above
determine them. -/
theorem eq_of_step (hw : IsSwitchWindow N H p) (hl : H (lowerRight p) < H p)
    (hk : H (lowerLeft p) - H p < N) {b b' : HeightFamily (H + Finsupp.single p (-1)) N}
    {a : Fin N → ℤ × ℤ →₀ ℤ} (hb : IsStep p b.1 a) (hb' : IsStep p b'.1 a)
    (hne : ∃ x, b.1 x (below p) ≠ b.1 x (above p)) : b = b' := by
  obtain ⟨m₁, m₂, -, -⟩ := mirrorBrick_around p
  refine (mirrorEquiv (mirror_lower H p)).injective (Subtype.ext ((hw.mirror hl hk).eq_of_raised
    (mirrorEquiv (mirror_lower H p) b).2 (mirrorEquiv (mirror_lower H p) b').2 (fun x q hq => ?_)
    ?_))
  · simp only [mirrorEquiv, Equiv.coe_fn_mk, mirror_apply]
    have hne' : mirrorBrick q ≠ p := fun h => hq (by rw [← h, mirrorBrick_mirrorBrick])
    rw [← (hb x).1 _ hne', ← (hb' x).1 _ hne']
  · obtain ⟨x, hx⟩ := hne
    refine ⟨x, ?_⟩
    simp only [mirrorEquiv, Equiv.coe_fn_mk, mirror_apply, ← m₁, ← m₂, mirrorBrick_mirrorBrick]
    omega

variable {M : Type*} [AddCommMonoid M]

open Classical in
/-- A sum over the families of the raised height. -/
theorem sum_raised (hw : IsSwitchWindow N H p) (φ : ℤ → M) :
    ∑ a : HeightFamily (H + Finsupp.single p 1) N, φ (familyDegree a.1) =
      ∑ a ∈ (Finset.univ.filter fun a : HeightFamily (H + Finsupp.single p 1) N =>
          ∃ x, a.1 x (below p) ≠ a.1 x (above p)), φ (familyDegree a.1) +
        ∑ γ : HeightFamily H N, ∑ c ∈ rightMovers p γ.1,
          φ (familyDegree γ.1 + switchDegree (rightMovers p γ.1) (leftMovers p γ.1) c) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    fun a : HeightFamily (H + Finsupp.single p 1) N => ∃ x, a.1 x (below p) ≠ a.1 x (above p)]
  congr 1
  simp_rw [← Finset.sum_coe_sort (rightMovers p _)]
  rw [← Fintype.sum_sigma']
  refine (Finset.sum_bij (fun (x : Σ γ : HeightFamily H N, rightMovers p γ.1) _ =>
    hw.raised x.1 x.2) (fun x _ => ?_) (fun x _ y _ e => ?_) (fun a ha => ?_) fun x _ => ?_).symm
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_not]
    intro z
    rw [IsSwitchWindow.raised, raise_apply_of_ne _ _ z (by simp [below, Prod.ext_iff]),
      raise_apply_of_ne _ _ z (by simp [above, Prod.ext_iff]), (hw.flat x.1.2 z).1,
      (hw.flat x.1.2 z).2]
  · obtain ⟨γ, c⟩ := x
    obtain ⟨γ', c'⟩ := y
    obtain rfl : γ = γ' := by
      refine Subtype.ext (funext fun z => Finsupp.ext fun q => ?_)
      have h : ∀ r, r ≠ p → γ.1 z r = γ'.1 z r := fun r hr => by
        have := congrArg (fun a : HeightFamily (H + Finsupp.single p 1) N => a.1 z r) e
        simpa [IsSwitchWindow.raised, raise_apply_of_ne _ _ z hr] using this
      rcases eq_or_ne q p with rfl | hq
      · rw [← (hw.flat γ.2 z).1, ← (hw.flat γ'.2 z).1]
        exact h _ (by simp [below, Prod.ext_iff])
      · exact h q hq
    obtain rfl : c = c' := hw.raised_injective γ e
    rfl
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_not] at ha
    obtain ⟨c, d, hcd, hc, -⟩ := hw.exists_raised a.2
    obtain rfl : c = d := by
      by_contra h
      have := hcd c
      rw [if_pos rfl, if_neg h] at this
      have := ha c
      omega
    obtain ⟨hγ, hcm, hrec⟩ := hw.lower_raised_of_eq a.2 hcd hc
    exact ⟨⟨⟨_, hγ⟩, ⟨c, hcm⟩⟩, Finset.mem_univ _, Subtype.ext hrec⟩
  · rw [show (hw.raised x.1 x.2).1 = Brick.raise x.1.1 p (Pi.single x.2.1 1) from rfl,
      hw.familyDegree_move x.1.2 (Or.inl ⟨rfl, x.2.2⟩)]

open Classical in
/-- A sum over the families of the lowered height. -/
theorem sum_lowered (hw : IsSwitchWindow N H p) (hl : H (lowerRight p) < H p)
    (hk : H (lowerLeft p) - H p < N) (φ : ℤ → M) :
    ∑ b : HeightFamily (H + Finsupp.single p (-1)) N, φ (familyDegree b.1) =
      ∑ a ∈ (Finset.univ.filter fun a : HeightFamily (H + Finsupp.single p 1) N =>
          ∃ x, a.1 x (below p) ≠ a.1 x (above p)), φ (familyDegree a.1) +
        ∑ γ : HeightFamily H N, ∑ q ∈ leftMovers p γ.1,
          φ (familyDegree γ.1 + switchDegree (rightMovers p γ.1) (leftMovers p γ.1) q) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    fun b : HeightFamily (H + Finsupp.single p (-1)) N => ∃ x, b.1 x (below p) ≠ b.1 x (above p)]
  have hb : below p ≠ p := by simp [below, Prod.ext_iff]
  have hu : above p ≠ p := by simp [above, Prod.ext_iff]
  congr 1
  · have key : ∀ a : HeightFamily (H + Finsupp.single p 1) N,
        (∃ x, a.1 x (below p) ≠ a.1 x (above p)) →
          ∃ b : HeightFamily (H + Finsupp.single p (-1)) N, IsStep p b.1 a.1 := fun a hne => by
      obtain ⟨c, d, hcd, -, hd⟩ := hw.exists_raised a.2
      have hne' : c ≠ d := fun he => by
        subst he
        obtain ⟨x, hx⟩ := hne
        have := hcd x
        omega
      refine ⟨⟨_, (hw.lower_raised_of_ne a.2 hne' hcd hd).2⟩, fun x => ⟨fun q hq =>
        (raise_apply_of_ne _ _ x hq).symm, ?_⟩⟩
      simp only [raise_apply_self, Pi.sub_apply, Pi.neg_apply, Pi.single_apply]
      split_ifs <;> omega
    choose f hf using key
    refine (Finset.sum_bij (fun a ha => f a (Finset.mem_filter.1 ha).2) (fun a ha => ?_)
      (fun a ha a' ha' e => ?_) (fun b hb' => ?_) fun a ha => ?_).symm
    · obtain ⟨x, hx⟩ := (Finset.mem_filter.1 ha).2
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, x, ?_⟩
      rwa [← (hf a _ x).1 _ hb, ← (hf a _ x).1 _ hu]
    · refine Subtype.ext (hw.eq_of_raised a.2 a'.2 (fun x q hq => ?_) (Finset.mem_filter.1 ha).2)
      rw [(hf a (Finset.mem_filter.1 ha).2 x).1 q hq, e, ← (hf a' _ x).1 q hq]
    · obtain ⟨x, hx⟩ := (Finset.mem_filter.1 hb').2
      rcases hw.exists_lowered hl hk b with ⟨h, -⟩ | ⟨-, a, hstep⟩
      · exact absurd (h x) hx
      · have ha : ∃ x, a.1 x (below p) ≠ a.1 x (above p) :=
          ⟨x, by rwa [(hstep x).1 _ hb, (hstep x).1 _ hu]⟩
        exact ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩,
          (hw.eq_of_step hl hk hstep (hf a ha) ⟨x, hx⟩).symm⟩
    · rw [hw.familyDegree_of_step a.2 (f a _).2 (hf a _) (Finset.mem_filter.1 ha).2]
  · simp_rw [← Finset.sum_coe_sort (leftMovers p _)]
    rw [← Fintype.sum_sigma']
    refine (Finset.sum_bij (fun (x : Σ γ : HeightFamily H N, leftMovers p γ.1) _ =>
      hw.lowered hl x.1 x.2) (fun x _ => ?_) (fun x _ y _ e => ?_) (fun b hb' => ?_)
      fun x _ => ?_).symm
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_not]
      intro z
      rw [IsSwitchWindow.lowered, raise_apply_of_ne _ _ z hb, raise_apply_of_ne _ _ z hu,
        (hw.flat x.1.2 z).1, (hw.flat x.1.2 z).2]
    · obtain ⟨γ, c⟩ := x
      obtain ⟨γ', c'⟩ := y
      obtain rfl : γ = γ' := by
        refine Subtype.ext (funext fun z => Finsupp.ext fun q => ?_)
        have h : ∀ r, r ≠ p → γ.1 z r = γ'.1 z r := fun r hr => by
          have := congrArg (fun a : HeightFamily (H + Finsupp.single p (-1)) N => a.1 z r) e
          simpa [IsSwitchWindow.lowered, raise_apply_of_ne _ _ z hr] using this
        rcases eq_or_ne q p with rfl | hq
        · rw [← (hw.flat γ.2 z).1, ← (hw.flat γ'.2 z).1]
          exact h _ hb
        · exact h q hq
      have h := congrArg (fun a : HeightFamily (H + Finsupp.single p (-1)) N => a.1 c.1 p) e
      simp [IsSwitchWindow.lowered, Pi.single_apply] at h
      rw [h]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_not] at hb'
      rcases hw.exists_lowered hl hk b with ⟨-, γ, q, rfl⟩ | ⟨⟨x, hx⟩, -⟩
      · exact ⟨⟨γ, q⟩, Finset.mem_univ _, rfl⟩
      · exact absurd (hb' x) hx
    · rw [show (hw.lowered hl x.1 x.2).1 = Brick.raise x.1.1 p (Pi.single x.2.1 (-1)) from rfl,
        hw.familyDegree_move x.1.2 (Or.inr ⟨rfl, x.2.2⟩)]

/-- Where the lowered height is no state, no family has a left mover and none of the raised height
has different heights below and above. -/
theorem no_lowered (hw : IsSwitchWindow N H p)
    (hv : ¬ (H (lowerRight p) < H p ∧ H (lowerLeft p) - H p < N)) :
    (∀ γ : HeightFamily H N, leftMovers p γ.1 = ∅) ∧
      ∀ a : HeightFamily (H + Finsupp.single p 1) N,
        ¬ ∃ x, a.1 x (below p) ≠ a.1 x (above p) := by
  have hlow : ∀ b : HeightFamily (H + Finsupp.single p (-1)) N,
      H (lowerLeft p) - H p < N := fun b => by
    have h1 := hw.pos
    obtain ⟨i, j⟩ := p
    have h2 := natAbs_jump_le b ((i, j), 1)
    simp only [jump, leftBrick, rightBrick, lowerLeft, Finsupp.add_apply, Finsupp.single_apply,
      Prod.mk.injEq] at *
    simp at h2
    omega
  refine ⟨fun γ => Finset.eq_empty_iff_forall_notMem.2 fun q hq => ?_, fun a hne => ?_⟩
  · have hl : H (lowerRight p) < H p := hw.lt_of_leftMover γ.2 hq
    exact hv ⟨hl, hlow (hw.lowered hl γ ⟨q, hq⟩)⟩
  · obtain ⟨c, d, hcd, -, hd⟩ := hw.exists_raised a.2
    have hne' : c ≠ d := fun he => by
      subst he
      obtain ⟨x, hx⟩ := hne
      have := hcd x
      omega
    obtain ⟨hl, hB⟩ := hw.lower_raised_of_ne a.2 hne' hcd hd
    exact hv ⟨hl, hlow ⟨_, hB⟩⟩

end IsSwitchWindow

open LaurentPolynomial in
/-- The quantum integer `T (n - 1) + T (n - 3) + ⋯ + T (1 - n)`. -/
noncomputable def switchWeight (n : ℕ) : LaurentPolynomial ℤ :=
  ∑ t ∈ Finset.range n, T ((n : ℤ) - 1 - 2 * t)

namespace IsSwitchWindow

open LaurentPolynomial

/-- The two sums over the movers of a family differ by a quantum integer. -/
theorem sum_movers (hw : IsSwitchWindow N H p) (γ : HeightFamily H N) {n m : ℕ}
    (hn : (n : ℤ) - m = (H (lowerLeft p) - H p) - (H p - H (lowerRight p)))
    (h0 : n = 0 ∨ m = 0) :
    ∑ c ∈ rightMovers p γ.1,
        (T (familyDegree γ.1 + switchDegree (rightMovers p γ.1) (leftMovers p γ.1) c) :
          LaurentPolynomial ℤ) + switchWeight m * T (familyDegree γ.1) =
      ∑ c ∈ leftMovers p γ.1,
        T (familyDegree γ.1 + switchDegree (rightMovers p γ.1) (leftMovers p γ.1) c) +
          switchWeight n * T (familyDegree γ.1) := by
  have hc := hw.card_movers γ.2
  have hd := disjoint_movers p γ.1
  rcases h0 with rfl | rfl
  · have h := sum_switchDegree (fun z => (T (familyDegree γ.1 - z) : LaurentPolynomial ℤ)) hd.symm
      (n := m) (by omega)
    have hneg : ∀ a, switchDegree (leftMovers p γ.1) (rightMovers p γ.1) a =
        -switchDegree (rightMovers p γ.1) (leftMovers p γ.1) a := fun a => by
      simp [switchDegree]
    simp only [hneg, sub_neg_eq_add] at h
    rw [h, switchWeight, switchWeight, Finset.range_zero, Finset.sum_empty, zero_mul, add_zero,
      ← Finset.sum_range_reflect (fun t => T ((m : ℤ) - 1 - 2 * t)) m, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [← T_add]
    congr 1
    have := Finset.mem_range.1 ht
    omega
  · have h := sum_switchDegree (fun z => (T (familyDegree γ.1 + z) : LaurentPolynomial ℤ)) hd
      (n := n) (by omega)
    rw [h, switchWeight, switchWeight, Finset.range_zero, Finset.sum_empty, zero_mul, add_zero,
      Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← T_add, add_comm]

/-- **The relation of the evaluations of a switch**, for `n - m` the difference of the strands,
one of `n` and `m` being zero. -/
theorem moyEvaluation_switch (hw : IsSwitchWindow N H p) (hl : H (lowerRight p) < H p)
    (hk : H (lowerLeft p) - H p < N) {n m : ℕ}
    (hn : (n : ℤ) - m = (H (lowerLeft p) - H p) - (H p - H (lowerRight p)))
    (h0 : n = 0 ∨ m = 0) :
    (web (H + Finsupp.single p 1)).moyEvaluation N + switchWeight m * (web H).moyEvaluation N =
      (web (H + Finsupp.single p (-1))).moyEvaluation N +
        switchWeight n * (web H).moyEvaluation N := by
  classical
  rw [moyEvaluation_web, moyEvaluation_web, moyEvaluation_web, hw.sum_raised T,
    hw.sum_lowered hl hk T, add_assoc, add_assoc]
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun γ _ => hw.sum_movers γ hn h0

/-- The relation when the lowered height is no state: the raised web is a multiple of that of the
height. -/
theorem moyEvaluation_switch_empty (hw : IsSwitchWindow N H p)
    (hv : ¬ (H (lowerRight p) < H p ∧ H (lowerLeft p) - H p < N)) {n : ℕ}
    (hn : (n : ℤ) = (H (lowerLeft p) - H p) - (H p - H (lowerRight p))) :
    (web (H + Finsupp.single p 1)).moyEvaluation N =
      switchWeight n * (web H).moyEvaluation N := by
  classical
  obtain ⟨hQ, hoff⟩ := hw.no_lowered hv
  rw [moyEvaluation_web, moyEvaluation_web, hw.sum_raised T,
    Finset.filter_false_of_mem fun a _ => hoff a, Finset.sum_empty, zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  have h := hw.sum_movers γ (n := n) (m := 0) (by simpa using hn) (Or.inr rfl)
  simpa [switchWeight, hQ γ] using h

end IsSwitchWindow

end Brick

end GlFoam
