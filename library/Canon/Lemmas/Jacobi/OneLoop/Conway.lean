/-
The Alexander–Conway weight system on open diagrams.
-/
import Canon.Jacobi.ChordSpace
import Canon.Lemmas.Jacobi.ConwayMul
import Canon.Lemmas.Jacobi.Product
import Canon.Lemmas.Jacobi.OneLoop.LoopPart
import Canon.RingTheory.GradedCompletionExp
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# The Alexander–Conway weight system of exponentials of connected diagrams

The state sum of a closed diagram with at most as many legs as trivalent vertices does not depend
on the order of the legs: an exchange of two neighbours costs a diagram with more vertices than
legs, on which it vanishes. So the weight system composed with the symmetrization is
multiplicative for the disjoint union on these diagrams, and of a connected diagram it sees only
the part with one loop, where it is `-2` on every even wheel. Hence it sends the exponential of a
series of connected diagrams with one-loop part `∑ a_d w_d` to `exp (-2 ∑ a_d h ^ d)`.

## Main definitions

* `Jacobi.openConwayWeight`: the weight system of the symmetrization of an open diagram.
* `Jacobi.legBounded`: the span of the open diagrams with at most as many legs as vertices.

## Main results

* `Jacobi.mk_conwayWeight_completedSymmetrization_exp`: the value on an exponential.
-/

noncomputable section

namespace Jacobi

open TangleSpace TangleDiagram

namespace TangleDiagram

variable (D : TangleDiagram Unit)

/-- The number of legs of a diagram with one site. -/
theorem card_legs_eq_length : Fintype.card D.L = (D.legs ()).length := by
  rw [← List.toFinset_card_of_nodup (D.legs_nodup ()), ← Finset.card_univ]
  congr 1
  ext l
  simpa using D.mem_legs_unit l

/-- The state sum of a diagram with more vertices than legs is zero. -/
theorem conwayState_eq_zero_of_card_lt (h : Fintype.card D.L < Fintype.card D.V) :
    D.conwayState = 0 := by
  obtain ⟨r, hr⟩ := D.even_card_halfEdge
  have hL := D.card_legs_eq_length
  have hdeg : 1 ≤ D.degree := by
    unfold degree
    omega
  obtain ⟨v, hv⟩ := D.exists_forall_pair_inl hdeg rfl (by
    unfold numLegs degree
    omega)
  exact conwayState_eq_zero_of_forall_pair_inl D v hv

/-- When there are at most as many legs as vertices, the state sum does not depend on the order
of the legs. -/
theorem conwayState_setLegs (h : Fintype.card D.L ≤ Fintype.card D.V) (l : List D.L)
    (hl : l.Perm (D.legs ())) : (D.setLegs () l).conwayState = D.conwayState := by
  have legs_set : ∀ m : List D.L, m.Perm (D.legs ()) → (D.setLegs () m).legs () = m := by
    intro m hm
    change Function.update D.legs () (D.reorder () m) () = m
    rw [Function.update_self, D.reorder_of_perm hm]
  have hswap : ∀ (pre : List D.L) (x y : D.L) (m : List D.L),
      (pre ++ y :: x :: m).Perm (D.legs ()) →
      (D.setLegs () (pre ++ y :: x :: m)).conwayState
        = (D.setLegs () (pre ++ x :: y :: m)).conwayState := by
    intro pre x y m hp
    have hnd : (pre ++ y :: x :: m).Nodup := hp.nodup_iff.mpr (D.legs_nodup ())
    have hyx : y ≠ x := by
      rintro rfl
      simp [List.nodup_append] at hnd
    set E := D.setLegs () (pre ++ y :: x :: m) with hE
    have hEl : E.legs () = pre ++ y :: x :: m := legs_set _ hp
    have hfuse := E.conwayState_fuse pre m y x hyx hEl
    have hzero : (E.fuse y x hyx).conwayState = 0 := by
      refine conwayState_eq_zero_of_card_lt _ ?_
      change Fintype.card {z : D.L // z ≠ x} < Fintype.card (Option D.V)
      have := Fintype.card_subtype_le fun z : D.L => z ≠ x
      rw [Fintype.card_option]
      omega
    rw [hzero, eq_comm, sub_eq_zero] at hfuse
    refine hfuse.trans (conwayState_iso ?_).symm
    refine Iso.of_same rfl (fun s => ?_) _ _ _ _ _ _ _ _
    change (D.setLegs () (pre ++ x :: y :: m)).legs s = ((E.legs s).map (Equiv.swap y x))
    cases s
    have hp' : (pre ++ x :: y :: m).Perm (D.legs ()) :=
      ((List.Perm.swap y x m).append_left pre).trans hp
    rw [legs_set _ hp', hEl]
    have hfix : ∀ z ∈ pre ++ m, Equiv.swap y x z = z := by
      intro z hz
      obtain ⟨-, hm, hpre⟩ := List.nodup_append.mp hnd
      simp only [List.nodup_cons, List.mem_cons, not_or] at hm
      refine Equiv.swap_apply_of_ne_of_ne ?_ ?_ <;> rintro rfl <;>
        rcases List.mem_append.mp hz with hz | hz
      · exact hpre z hz z List.mem_cons_self rfl
      · exact hm.1.2 hz
      · exact hpre z hz z (List.mem_cons_of_mem _ List.mem_cons_self) rfl
      · exact hm.2.1 hz
    simp only [List.map_append, List.map_cons, Equiv.swap_apply_left, Equiv.swap_apply_right]
    rw [List.map_congr_left (fun z hz => hfix z (List.mem_append_left _ hz)),
      List.map_congr_left (fun z hz => hfix z (List.mem_append_right _ hz))]
    simp only [List.map_id']
    rfl
  have key : ∀ {l l' : List D.L}, l.Perm l' → ∀ pre : List D.L,
      (pre ++ l).Perm (D.legs ()) →
      (D.setLegs () (pre ++ l)).conwayState = (D.setLegs () (pre ++ l')).conwayState := by
    intro l l' hll
    induction hll with
    | nil => exact fun _ _ => rfl
    | @cons x l l' _ ih =>
      intro pre hp
      have := ih (pre ++ [x]) (by simpa using hp)
      simpa using this
    | swap x y m => exact fun pre hp => hswap pre x y m hp
    | trans h₁ _ ih₁ ih₂ =>
      intro pre hp
      exact (ih₁ pre hp).trans (ih₂ pre ((h₁.append_left pre).symm.trans hp))
  refine (key hl [] hl).trans (conwayState_iso ?_).symm
  refine Iso.of_same rfl (fun s => ?_) _ _ _ _ _ _ _ _
  cases s
  exact (legs_set _ (List.Perm.refl _)).symm

end TangleDiagram

variable (k : Type*) [Field k] [CharZero k]

/-- The Alexander–Conway weight system read on open diagrams through the symmetrization. -/
def openConwayWeight : OpenSpace k →ₗ[k] k :=
  conwayWeight k ∘ₗ symmetrizationAt k () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
    (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht)

/-- The span of the open diagrams with at most as many legs as trivalent vertices. -/
def legBounded : Submodule k (OpenSpace k) :=
  Submodule.span k
    {y | ∃ D : TangleDiagram Unit, Fintype.card D.L ≤ Fintype.card D.V ∧ y = of k _ D}

variable {k}

/-- The value on a diagram with at most as many legs as vertices is its state sum. -/
theorem openConwayWeight_of (D : TangleDiagram Unit)
    (h : Fintype.card D.L ≤ Fintype.card D.V) :
    openConwayWeight k (of k _ D) = (D.conwayState : k) := by
  have hc : ∀ l ∈ (D.legs ()).permutations,
      conwayWeight k (of k _ (D.setLegs () l)) = (D.conwayState : k) := fun l hl => by
    rw [conwayWeight_of, D.conwayState_setLegs h l (List.mem_permutations.mp hl)]
  rw [openConwayWeight, LinearMap.comp_apply]
  refine (congrArg (conwayWeight k) (TangleSpace.lift_of _ _ _ _ _ _ D)).trans ?_
  rw [map_smul, map_list_sum, List.map_map]
  refine Eq.trans (congrArg (fun t : List k => _ • t.sum) (List.map_congr_left hc)) ?_
  rw [List.map_const', List.sum_replicate, List.length_permutations, smul_eq_mul, nsmul_eq_mul,
    ← mul_assoc, numLegs, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)),
    one_mul]

/-- The empty diagram is in the span of the diagrams with at most as many legs as vertices. -/
theorem one_mem_legBounded : (1 : OpenSpace k) ∈ legBounded k :=
  Submodule.subset_span ⟨empty Unit, le_rfl, rfl⟩

/-- The weight system is `1` on the empty diagram. -/
theorem openConwayWeight_one : openConwayWeight k 1 = 1 := by
  rw [OpenSpace.one_def, openConwayWeight_of _ le_rfl,
    conwayState_eq_one_of_card_eq_zero _ rfl, Int.cast_one]

/-- The diagrams with at most as many legs as vertices are closed under disjoint union, and
there the weight system is multiplicative. -/
theorem mul_mem_legBounded_and {x y : OpenSpace k} (hx : x ∈ legBounded k)
    (hy : y ∈ legBounded k) :
    x * y ∈ legBounded k ∧
      openConwayWeight k (x * y) = openConwayWeight k x * openConwayWeight k y := by
  induction hx using Submodule.span_induction with
  | mem _ hD =>
    obtain ⟨D, hD, rfl⟩ := hD
    induction hy using Submodule.span_induction with
    | mem _ hE =>
      obtain ⟨E, hE, rfl⟩ := hE
      have hu : Fintype.card (unionAt () D E).L ≤ Fintype.card (unionAt () D E).V := by
        change Fintype.card (D.L ⊕ E.L) ≤ Fintype.card (D.V ⊕ E.V)
        rw [Fintype.card_sum, Fintype.card_sum]
        omega
      rw [OpenSpace.of_mul_of]
      refine ⟨Submodule.subset_span ⟨_, hu, rfl⟩, ?_⟩
      rw [openConwayWeight_of _ hu, openConwayWeight_of _ hD, openConwayWeight_of _ hE,
        conwayState_unionAt, Int.cast_mul]
    | zero => simp
    | add a b _ _ ha hb =>
      rw [mul_add, map_add, map_add, ha.2, hb.2, mul_add]
      exact ⟨Submodule.add_mem _ ha.1 hb.1, rfl⟩
    | smul r a _ ha =>
      rw [OpenSpace.mul_def, map_smul, ← OpenSpace.mul_def, map_smul, map_smul, ha.2, smul_eq_mul, smul_eq_mul, mul_left_comm]
      exact ⟨Submodule.smul_mem _ _ ha.1, rfl⟩
  | zero => simp
  | add a b _ _ ha hb =>
    rw [add_mul, map_add, map_add, ha.2, hb.2, add_mul]
    exact ⟨Submodule.add_mem _ ha.1 hb.1, rfl⟩
  | smul r a _ ha =>
    rw [OpenSpace.mul_def, LinearMap.map_smul₂, ← OpenSpace.mul_def, map_smul, map_smul, ha.2, smul_eq_mul, smul_eq_mul, mul_assoc]
    exact ⟨Submodule.smul_mem _ _ ha.1, rfl⟩

/-- On connected diagrams of degree at least two the weight system sees only the component with
one loop, and they are in the span of the diagrams with at most as many legs as vertices. -/
theorem mem_legBounded_and_openConwayWeight_eq {d : ℕ} (hd : 2 ≤ d) {x : OpenSpace k}
    (hx : x ∈ Submodule.span k
      {y | ∃ D : TangleDiagram Unit, D.graph.Connected ∧ D.degree = d ∧ y = of k _ D}) :
    x ∈ legBounded k ∧ openConwayWeight k x = openConwayWeight k (loopComponent k 1 x) := by
  induction hx using Submodule.span_induction with
  | mem _ hD =>
    obtain ⟨D, hc, hdeg, rfl⟩ := hD
    obtain ⟨n, -, hn⟩ := D.exists_hasLoopDegree_le hc
    match n, hn with
    | 0, hn =>
      have hz : of k (fun _ : Unit => SiteKind.asterisk) D = 0 := by
        have := hn.2
        unfold degree at hdeg
        have : Nonempty D.V := Fintype.card_pos_iff.mp (by omega)
        obtain ⟨v⟩ := this
        exact of_eq_zero_of_card_lt D hc v (by omega)
      rw [hz]
      simp
    | 1, hn =>
      refine ⟨Submodule.subset_span ⟨D, ?_, rfl⟩, ?_⟩
      · have := hn.2
        omega
      · rw [loopComponent_of, if_pos hn]
    | n + 2, hn =>
      have hlt : Fintype.card D.L < Fintype.card D.V := by
        have := hn.2
        omega
      refine ⟨Submodule.subset_span ⟨D, hlt.le, rfl⟩, ?_⟩
      rw [loopComponent_of, if_neg fun h => by have := h.unique hn; omega, map_zero,
        openConwayWeight_of D hlt.le, conwayState_eq_zero_of_card_lt D hlt, Int.cast_zero]
  | zero => simp
  | add a b _ _ ha hb =>
    exact ⟨Submodule.add_mem _ ha.1 hb.1, by simp only [map_add, ha.2, hb.2]⟩
  | smul r a _ ha =>
    exact ⟨Submodule.smul_mem _ _ ha.1, by simp only [map_smul, ha.2]⟩

/-- The weight system is `-2` on the open wheel with `2 m ≥ 2` spokes. -/
theorem openConwayWeight_wheel {m : ℕ} (hm : 1 ≤ m) :
    openConwayWeight k (wheel k (2 * m)) = -2 := by
  rw [wheel, openConwayWeight_of _ le_rfl, conwayState_wheelDiagram m hm]
  norm_num

/-- **The weight system of the exponential of a series of connected diagrams.** If the terms of
`X` are combinations of connected diagrams, that of degree one is zero and the part with one loop
is `∑ a_d w_d`, then the Alexander–Conway weights of the terms of `χ (exp X)` make the series
`exp (-2 ∑ a_d h ^ d)`. -/
theorem mk_conwayWeight_completedSymmetrization_exp
    {X : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk))}
    (hX : ∀ d, GradedCompletion.component _ d X ∈ Submodule.span k
      {y | ∃ D : TangleDiagram Unit, D.graph.Connected ∧ D.degree = d ∧ y = of k _ D})
    (h1 : GradedCompletion.component _ 1 X = 0) {a : ℕ → k} (ha0 : a 0 = 0)
    (ha : ∀ d, Odd d → a d = 0)
    (hw : ∀ d, GradedCompletion.component _ d (loopPart k 1 X) = a d • wheel k d) :
    (PowerSeries.mk fun d => conwayWeight k
        (GradedCompletion.component _ d (completedSymmetrization k (GradedCompletion.exp X)))) =
      (PowerSeries.exp k).subst (PowerSeries.mk fun d => -2 * a d) := by
  set c : PowerSeries k := PowerSeries.mk fun d => -2 * a d with hcdef
  have h0 : GradedCompletion.component _ 0 X = 0 := eq_zero_of_mem_connected_degree_zero (hX 0)
  have hcomp : ∀ d, GradedCompletion.component _ d X ∈ legBounded k ∧
      openConwayWeight k (GradedCompletion.component _ d X) = PowerSeries.coeff d c := by
    intro d
    rw [hcdef, PowerSeries.coeff_mk]
    match d with
    | 0 => simp [h0, ha0]
    | 1 => simp [h1, ha 1 odd_one]
    | d + 2 =>
      obtain ⟨hmem, hval⟩ := mem_legBounded_and_openConwayWeight_eq (by omega) (hX (d + 2))
      refine ⟨hmem, ?_⟩
      rw [hval, ← component_loopPart, hw, map_smul, smul_eq_mul]
      rcases Nat.even_or_odd (d + 2) with ⟨m, hm⟩ | hodd
      · rw [show d + 2 = 2 * m by omega, openConwayWeight_wheel (by omega), mul_comm]
      · rw [ha _ hodd]
        simp
  have hpow : ∀ n d, GradedCompletion.component _ d (X ^ n) ∈ legBounded k ∧
      openConwayWeight k (GradedCompletion.component _ d (X ^ n))
        = PowerSeries.coeff d (c ^ n) := by
    intro n
    induction n with
    | zero =>
      intro d
      rw [pow_zero, pow_zero, GradedCompletion.component_one, PowerSeries.coeff_one]
      split_ifs
      · exact ⟨one_mem_legBounded, openConwayWeight_one⟩
      · exact ⟨Submodule.zero_mem _, map_zero _⟩
    | succ n ih =>
      intro d
      rw [pow_succ, pow_succ, GradedCompletion.component_mul, PowerSeries.coeff_mul, map_sum]
      exact ⟨Submodule.sum_mem _ fun p _ => (mul_mem_legBounded_and (ih p.1).1 (hcomp p.2).1).1,
        Finset.sum_congr rfl fun p _ => by
          rw [(mul_mem_legBounded_and (ih p.1).1 (hcomp p.2).1).2, (ih p.1).2, (hcomp p.2).2]⟩
  have hc0 : PowerSeries.constantCoeff c = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, hcdef, PowerSeries.coeff_mk, ha0, mul_zero]
  ext d
  rw [PowerSeries.coeff_mk,
    PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' hc0)]
  rw [finsum_eq_finsetSum_of_support_subset _ (s := Finset.range (d + 1))]
  · have hexp : GradedCompletion.component _ d (GradedCompletion.exp X) =
        ∑ n ∈ Finset.range (d + 1), algebraMap ℚ k ((n.factorial : ℚ)⁻¹) •
          GradedCompletion.component _ d (X ^ n) := by
      simp only [GradedCompletion.exp, GradedCompletion.component_apply, SubmonoidClass.coe_pow,
        PowerSeries.coeff_mk]
    rw [completedSymmetrization, GradedCompletion.component_mapL, ← LinearMap.comp_apply,
      hexp]
    change openConwayWeight k _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [map_smul, (hpow n d).2, PowerSeries.coeff_exp, one_div]
  · intro n hn
    by_contra h
    refine hn ?_
    rw [Finset.coe_range, Set.mem_Iio, not_lt] at h
    change _ • PowerSeries.coeff d (c ^ n) = 0
    rw [PowerSeries.coeff_of_lt_order d ?_, smul_zero]
    refine lt_of_lt_of_le ?_ (PowerSeries.le_order_pow_of_constantCoeff_eq_zero n hc0)
    exact_mod_cast h

end Jacobi

end
