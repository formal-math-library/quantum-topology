/-
The module of the diagrams of a box beside other strands.
-/
import Canon.Lemmas.FurtherNotions.WebsterBox.Coordinate
import Canon.Lemmas.FurtherNotions.WebsterBox.Family

/-!
# The module of a box beside other strands

Some diagrams of the strands of a box are set to zero. The diagrams of all strands, below the box
and straight strands on its left, form a module in which no further diagrams of the box vanish.

## Main definitions

* `FurtherNotions.Webster.BoxModule`: the module.
* `FurtherNotions.Webster.boxAbove`: the action of what lies above the box.
* `FurtherNotions.Webster.boxStart`: the diagrams of the box.

## Main results

* `FurtherNotions.Webster.isBoxFamily_boxStart`: dots and crossings pass the height of the box.
* `FurtherNotions.Webster.boxStart_eq_zero_iff`: no further diagrams vanish.
-/

namespace FurtherNotions.Webster

open KLRAlgebra

variable {I k : Type*} [Field k] {Q : I → I → MvPolynomial (Fin 2) k} (ν : Multiset I)
  {g : Multiset I} (J : Ideal (KLRAlgebra Q g))

/-- The diagrams of all strands that vanish below a box, if those in `J` vanish in it. -/
noncomputable def belowIdeal : Ideal (KLRAlgebra Q (ν + g)) :=
  Ideal.span (juxtSecond Q ν g '' J ∪ {1 - splitIdem Q ν g})

/-- The diagrams of all strands below a box. -/
abbrev BoxModule : Type _ := KLRAlgebra Q (ν + g) ⧸ belowIdeal ν J

variable {ν J}

/-- Diagrams of the other strands above the box keep what vanishes. -/
theorem mul_juxtFirst_mem {x : KLRAlgebra Q (ν + g)} (hx : x ∈ belowIdeal ν J)
    (r : KLRAlgebra Q ν) : x * juxtFirst Q ν g r ∈ belowIdeal ν J := by
  unfold belowIdeal at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨b, hb, rfl⟩ | rfl
    · rw [← juxtFirst_commute_juxtSecond]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inl ⟨b, hb, rfl⟩))
    · rw [sub_mul, one_mul, splitIdem_mul_juxtFirst, sub_self]
      exact Ideal.zero_mem _
  | zero => rw [zero_mul]; exact Ideal.zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact Ideal.add_mem _ hx hy
  | smul a x _ hx => rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ _ hx

variable (ν J) in
/-- The diagrams of the other strands above the box. -/
noncomputable def boxAbove : KLRAlgebra Q ν →ₐ[k] Module.End k (BoxModule ν J) :=
  AlgHom.ofLinearMap
    { toFun := fun r => (Submodule.mapQ (belowIdeal ν J) (belowIdeal ν J)
        (LinearMap.toSpanSingleton _ _ (juxtFirst Q ν g (psi Q ν r)))
          fun _ hx => mul_juxtFirst_mem hx _).restrictScalars k
      map_add' := fun r r' => LinearMap.ext fun v => by
        obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ v
        exact congrArg Submodule.Quotient.mk (by simp [mul_add])
      map_smul' := fun c r => LinearMap.ext fun v => by
        obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ v
        exact congrArg Submodule.Quotient.mk (by simp) }
    (LinearMap.ext fun v => by
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ v
      have h := Ideal.mul_mem_left (belowIdeal ν J) (-v)
        (Ideal.subset_span (Or.inr (Set.mem_singleton (1 - splitIdem Q ν g))))
      refine (Submodule.Quotient.eq _).2 ?_
      rw [neg_mul, mul_sub, mul_one, neg_sub] at h
      simpa [psi_one, juxtFirst_one] using h)
    fun r r' => LinearMap.ext fun v => by
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ v
      exact congrArg Submodule.Quotient.mk (by simp [psi_mul, mul_assoc])

/-- The diagrams of all strands below the box act on what is above them. -/
theorem commute_boxAbove (x : KLRAlgebra Q (ν + g)) (y : KLRAlgebra Q ν) :
    Commute (Algebra.lsmul k k (BoxModule ν J) x) (boxAbove ν J y) :=
  LinearMap.ext fun v => by
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    exact congrArg Submodule.Quotient.mk (mul_assoc x v _).symm

variable (J) in
/-- The diagrams of the box, after vertical strands with the given labels. -/
noncomputable def boxStart (i : Seq ν) : KLRAlgebra Q g →ₗ[k] BoxModule ν J where
  toFun d := Submodule.Quotient.mk (juxtSecond Q ν g d * juxtFirst Q ν g (idem Q i))
  map_add' d d' := by rw [map_add, add_mul]; rfl
  map_smul' c d := by rw [map_smul, smul_mul_assoc]; rfl

/-- **Dots and crossings pass the height of the box.** -/
theorem isBoxFamily_boxStart : IsBoxFamily (Algebra.lsmul k k (BoxModule ν J)) (boxAbove ν J)
    (Multiset.card ν) (boxStart J) := by
  have hmk : ∀ {x y : KLRAlgebra Q (ν + g)}, x = y →
      (Submodule.Quotient.mk x : BoxModule ν J) = Submodule.Quotient.mk y := fun h => by rw [h]
  have hc : ∀ (y : KLRAlgebra Q ν) d, juxtSecond Q ν g d * juxtFirst Q ν g y =
      juxtFirst Q ν g y * juxtSecond Q ν g d := fun y d =>
    (juxtFirst_commute_juxtSecond Q _ _ y d).eq.symm
  refine ⟨fun i => ⟨fun s d => hmk ?_, fun c hc' d => hmk ?_, fun c _ d => hmk ?_⟩,
    fun i d => hmk ?_, fun i b hb d => hmk ?_, fun i b hb hbq d => hmk ?_⟩
  all_goals simp only [smul_eq_mul, LinearMap.toSpanSingleton_apply]
  · rw [insertSeq_card, ← juxt_idem_tmul_idem, juxt_tmul, mul_assoc, ← mul_assoc _ _
      (juxtFirst Q ν g _), ← map_mul, hc, ← mul_assoc, ← map_mul, idem_mul_idem]
  · have h := dotSum_posRight_mul_juxtSecond Q (ν := ν) ⟨c, hc'⟩ d
    rw [← mul_assoc, dotAt, dif_pos (by rw [Multiset.card_add]; omega), dotAt,
      dif_pos hc', ← h]
    rfl
  · rw [← mul_assoc, tau_mul_juxtSecond]
  · rw [mul_assoc, ← map_mul, psi_idem, idem_mul_idem]
  · have h := dotSum_posLeft_mul_juxtFirst Q (ν' := g) ⟨b, hb⟩ (idem Q i)
    rw [if_pos hb, mul_assoc, ← map_mul, hc, hc, ← mul_assoc, dotAt, dif_pos hb, psi_dotSum,
      ← dotSum_mul_idem_comm, ← h, dotAt, dif_pos (by rw [Multiset.card_add]; omega)]
    rfl
  · rw [if_pos (by omega), mul_assoc, ← map_mul, hc, hc, ← mul_assoc,
      tau_mul_juxtFirst Q (by omega), psi_tau, tau_of_lt Q hb, idem_mul_crossSum_comm]

variable (c : I → I → ℤ) [Fact (IsHomogeneous c Q)] (hpos : ∀ i, 0 < c i i)
  (hQ : ∀ a b, a ≠ b → Q a b ≠ 0 ∧ Q b a = MvPolynomial.rename (Equiv.swap 0 1) (Q a b))

include c hpos hQ in
/-- **No further diagrams vanish.** -/
theorem boxStart_eq_zero_iff (i : Seq ν) {d : KLRAlgebra Q g} : boxStart J i d = 0 ↔ d ∈ J := by
  refine (Submodule.Quotient.mk_eq_zero _).trans ⟨mem_of_juxtSecond_mul_mem c hpos hQ i,
    fun h => mul_juxtFirst_mem (Ideal.subset_span (Or.inl ⟨d, h, rfl⟩)) _⟩

end FurtherNotions.Webster
