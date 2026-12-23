import Canon.Lemmas.FurtherTheory.Webster.BoxMiddle
import Canon.Lemmas.FurtherTheory.Webster.MiddleStrands

/-!
# Strands that cross the right red end of a cap

In the diagrams that begin with all black strands between the red ends of a cap, strands cross the
right red end one after the other, above a diagram of the black strands. So the diagrams that also
end there are those of the algebra without red strands.

## Main definitions

* `KLR.Extremal.IsSlide`: the strands that cross the right red end.

## Main results

* `KLR.Extremal.exists_boxHom_eq`: the diagrams between the red ends.
-/

namespace KLR.Extremal

open FurtherTheory.Webster FoamCat.Webster KLRAlgebra

variable {I k : Type*} [Field k] {Q : I → I → MvPolynomial (Fin 2) k} {l : ℕ}
  {lamPlus : Fin (l + 2) → I → ℕ} {j : Fin (l + 1)} {g : Multiset I}

/-- The straight diagrams between the red ends are zero beside the other ones. -/
theorem boxHom_mul_idem_eq_zero (x : KLRAlgebra Q g) {s : StendhalTriple (capPair lamPlus j) g}
    (hs : (s.kappa 1 : ℕ) < Multiset.card g) :
    boxHom lamPlus j g Q x * TensorProductAlgebra.idem Q _ s = 0 := by
  rw [← mul_one x, ← sum_idem, Finset.mul_sum, map_sum]
  refine (Finset.sum_mul _ _ _).trans (Finset.sum_eq_zero fun t _ => ?_)
  have h : between lamPlus j t ≠ s := fun h => by
    rw [← h] at hs
    exact absurd hs (lt_irrefl _)
  have h1 : boxHom lamPlus j g Q (idem Q t) = TensorProductAlgebra.idem Q _ (between lamPlus j t) :=
    congrArg (TensorProductAlgebra.mk Q _) (betweenHom_idem t)
  rw [map_mul, h1, mul_assoc, ← TensorProductAlgebra.mk_idem, ← TensorProductAlgebra.mk_idem,
    ← map_mul, StendhalAlgebra.idem_mul_idem_of_ne Q _ h, map_zero, mul_zero]

variable (Q lamPlus j g) in
/-- The diagrams in which strands between the red ends cross the right one, one after the other. -/
inductive IsSlide : StendhalTriple (capPair lamPlus j) g →
    StendhalAlgebra Q (capPair lamPlus j) g → Prop
  | refl (s : Seq g) : IsSlide (between lamPlus j s)
      (StendhalAlgebra.idem Q _ (between lamPlus j s))
  | down {s u : StendhalTriple (capPair lamPlus j) g} {D : StendhalAlgebra Q (capPair lamPlus j) g}
      (h : s.Step 1 u) (hD : IsSlide u D) : IsSlide s (StendhalAlgebra.down Q _ h * D)

variable {s : StendhalTriple (capPair lamPlus j) g} {D : StendhalAlgebra Q (capPair lamPlus j) g}
  (hD : IsSlide Q lamPlus j g s D)
include hD

/-- A strand that has crossed the right red end stays on the right of the left one. -/
theorem IsSlide.kappa_zero : (s.kappa 0 : ℕ) = 0 := by
  induction hD with
  | refl s => rfl
  | down h _ ih => rw [← h.kappa_eq_of_ne (show (0 : Fin 2) ≠ 1 by decide), ih]

/-- The arrangement at the top. -/
theorem IsSlide.idem_mul : StendhalAlgebra.idem Q _ s * D = D := by
  cases hD with
  | refl s => exact StendhalAlgebra.idem_mul_idem Q _ _
  | down h _ => rw [← mul_assoc, StendhalAlgebra.idem_mul_down]

/-- A dot slides to the bottom. -/
theorem IsSlide.dot_mul (a : Fin (Multiset.card g)) :
    StendhalAlgebra.dot Q _ a s * D = D * betweenHom lamPlus j g Q (dotSum Q a) := by
  induction hD with
  | refl s => rw [StendhalAlgebra.dot_mul_idem, ← betweenHom_idem, ← map_mul,
      ← dotSum_mul_idem_comm, dotSum_mul_idem, betweenHom_dot]
  | down h _ ih => rw [← mul_assoc, ← StendhalAlgebra.down_mul_dot, mul_assoc, ih, mul_assoc]

/-- The bottom. -/
theorem IsSlide.mul_betweenHom_one : D * betweenHom lamPlus j g Q 1 = D := by
  induction hD with
  | refl s => rw [← betweenHom_idem, ← map_mul, mul_one]
  | down h _ ih => rw [mul_assoc, ih]

/-- Dots slide to the bottom. -/
theorem IsSlide.dot_pow_mul (a : Fin (Multiset.card g)) (m : ℕ) :
    StendhalAlgebra.dot Q _ a s ^ m * D = D * betweenHom lamPlus j g Q (dotSum Q a ^ m) := by
  induction m with
  | zero => rw [pow_zero, pow_zero, one_mul, hD.mul_betweenHom_one]
  | succ m ih => rw [pow_succ', mul_assoc, ih, ← mul_assoc, hD.dot_mul, mul_assoc, ← map_mul,
      ← pow_succ']

/-- A crossing slides to the bottom. -/
theorem IsSlide.cross_mul_aux (a : Fin (Multiset.card g - 1)) :
    (∀ hs : s.Adjacent a, ∃ D', IsSlide Q lamPlus j g (s.swap a) D' ∧
      StendhalAlgebra.cross Q _ a s hs * D = D' * betweenHom lamPlus j g Q (crossSum Q a)) ∧
      ∀ (r : StendhalTriple (capPair lamPlus j) g) (h : r.Step 1 s) (hr : r.Adjacent a),
        h.strand = lo a → ∃ D', IsSlide Q lamPlus j g (r.swap a) D' ∧
          StendhalAlgebra.cross Q _ a r hr * (StendhalAlgebra.down Q _ h * D) =
            D' * betweenHom lamPlus j g Q (crossSum Q a) := by
  induction hD with
  | refl s =>
    refine ⟨fun hs => ⟨_, .refl (s.swap a), ?_⟩, fun r h hr ha => ?_⟩
    · rw [StendhalAlgebra.cross_mul_idem, ← betweenHom_idem, ← map_mul, idem_mul_crossSum_comm,
        Seq.swap_swap, crossSum_mul_idem, betweenHom_cross]
    · have h2 : (r.kappa 1 : ℕ) + 1 = Multiset.card g := h.kappa_eq.symm
      have h3 := congrArg Fin.val ha
      have h4 := a.isLt
      rw [StendhalTriple.Step.strand_val] at h3
      change (r.kappa 1 : ℕ) = a at h3
      omega
  | @down s u D h hD ih =>
    have hs0 := (hD.down h).kappa_zero
    have hu0 := hD.kappa_zero
    have h2 := h.kappa_eq
    refine ⟨fun hs => ?_, fun r h' hr ha => ?_⟩
    · by_cases hu : u.Adjacent a
      · obtain ⟨D', hD', h1⟩ := ih.1 hu
        exact ⟨_, hD'.down (h.swap a), by
          rw [← mul_assoc, StendhalAlgebra.cross_mul_down Q _ a h hs hu, mul_assoc, h1, mul_assoc]⟩
      · refine ih.2 s h hs (Fin.ext ?_)
        simp only [StendhalTriple.Adjacent, not_forall, not_not] at hu
        obtain ⟨m, hm⟩ := hu
        rw [StendhalTriple.Step.strand_val]
        fin_cases m
        · change (u.kappa 0 : ℕ) = a + 1 at hm
          omega
        · change (u.kappa 1 : ℕ) = a + 1 at hm
          show (s.kappa 1 : ℕ) = a
          omega
    · have hu : u.Adjacent a := fun m => by
        have h3 := h'.kappa_eq
        have h4 := congrArg Fin.val ha
        rw [StendhalTriple.Step.strand_val] at h4
        change (r.kappa 1 : ℕ) = a at h4
        fin_cases m
        · show (u.kappa 0 : ℕ) ≠ a + 1
          omega
        · show (u.kappa 1 : ℕ) ≠ a + 1
          omega
      obtain ⟨D', hD', h1⟩ := ih.1 hu
      exact ⟨_, (hD'.down (h.swap a)).down (h'.swap a), by
        rw [← mul_assoc, ← mul_assoc, ← StendhalAlgebra.down_mul_down_mul_cross Q _ a h' h hr hu ha,
          mul_assoc, h1]
        simp only [mul_assoc]⟩

omit hD

variable (Q lamPlus j g) in
/-- The combinations of the diagrams in which strands cross the right red end at the top. -/
noncomputable def slideSpan : Submodule k (TensorProductAlgebra Q (capPair lamPlus j) g) :=
  Submodule.span k {z | ∃ s D, IsSlide Q lamPlus j g s D ∧
    ∃ y, z = TensorProductAlgebra.mk Q _ (D * betweenHom lamPlus j g Q y)}

/-- These combinations form a left ideal. -/
theorem mul_mem_slideSpan (a : TensorProductAlgebra Q (capPair lamPlus j) g)
    {z : TensorProductAlgebra Q (capPair lamPlus j) g} (hz : z ∈ slideSpan Q lamPlus j g) :
    a * z ∈ slideSpan Q lamPlus j g := by
  let S : Subalgebra k (StendhalAlgebra Q (capPair lamPlus j) g) :=
    { carrier := {a | ∀ z ∈ slideSpan Q lamPlus j g, TensorProductAlgebra.mk Q _ a * z ∈
        slideSpan Q lamPlus j g}
      mul_mem' := fun ha hb z hz => by
        rw [map_mul, mul_assoc]
        exact ha _ (hb z hz)
      add_mem' := fun ha hb z hz => by
        rw [map_add, add_mul]
        exact Submodule.add_mem _ (ha z hz) (hb z hz)
      algebraMap_mem' := fun r z hz => by
        rw [AlgHom.commutes, ← Algebra.smul_def]
        exact Submodule.smul_mem _ r hz }
  have key : ∀ (x : StendhalAlgebra Q (capPair lamPlus j) g)
      (u : StendhalTriple (capPair lamPlus j) g), x * StendhalAlgebra.idem Q _ u = x →
      (∀ D y, IsSlide Q lamPlus j g u D → TensorProductAlgebra.mk Q _
        (x * D * betweenHom lamPlus j g Q y) ∈ slideSpan Q lamPlus j g) → x ∈ S := by
    intro x u hu hx z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨s, D, hD, y, rfl⟩ := hz
      rw [← map_mul, ← mul_assoc]
      by_cases h : u = s
      · subst h
        exact hx D y hD
      · rw [← hD.idem_mul, ← hu, ← mul_assoc, mul_assoc x,
          StendhalAlgebra.idem_mul_idem_of_ne Q _ h, mul_zero, zero_mul, zero_mul, map_zero]
        exact Submodule.zero_mem _
    | zero =>
      rw [mul_zero]
      exact Submodule.zero_mem _
    | add z z' _ _ hz hz' =>
      rw [mul_add]
      exact Submodule.add_mem _ hz hz'
    | smul r z _ hz =>
      rw [mul_smul_comm]
      exact Submodule.smul_mem _ r hz
  obtain ⟨a, rfl⟩ := TensorProductAlgebra.mk_surjective Q _ a
  refine StendhalAlgebra.mem_of_generators Q _ S
    (fun u => key _ u (StendhalAlgebra.idem_mul_idem Q _ u) fun D y hD => ?_)
    (fun a u => key _ u (StendhalAlgebra.dot_mul_idem Q _ a u) fun D y hD => ?_)
    (fun a u h => key _ u (StendhalAlgebra.cross_mul_idem Q _ a u h) fun D y hD => ?_)
    (fun m u v h => key _ u (StendhalAlgebra.up_mul_idem Q _ h) fun D y hD => ?_)
    (fun m u v h => key _ v (StendhalAlgebra.down_mul_idem Q _ h) fun D y hD => ?_) a z hz
  · rw [hD.idem_mul]
    exact Submodule.subset_span ⟨u, D, hD, y, rfl⟩
  · rw [hD.dot_mul, mul_assoc, ← map_mul]
    exact Submodule.subset_span ⟨u, D, hD, _, rfl⟩
  · obtain ⟨D', hD', h1⟩ := (hD.cross_mul_aux a).1 h
    rw [h1, mul_assoc, ← map_mul]
    exact Submodule.subset_span ⟨_, D', hD', _, rfl⟩
  · obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
    · have hv : v.IsViolated := isViolated_of_kappa_zero_ne (by rw [h.kappa_eq]; omega)
      rw [← StendhalAlgebra.idem_mul_up Q _ h, map_mul, map_mul, map_mul,
        TensorProductAlgebra.mk_idem, TensorProductAlgebra.idem_eq_zero_of_isViolated Q _ hv,
        zero_mul, zero_mul, zero_mul]
      exact Submodule.zero_mem _
    · cases hD with
      | refl s =>
        have h2 : (v.kappa 1 : ℕ) = Multiset.card g + 1 := h.kappa_eq
        have h3 := (v.kappa 1).isLt
        omega
      | @down _ v' D h' hD =>
        obtain rfl := h.unique h'
        rw [← mul_assoc, StendhalAlgebra.up_mul_down Q _ h, mul_assoc _ _ D, hD.idem_mul,
          hD.dot_pow_mul, mul_assoc, ← map_mul]
        exact Submodule.subset_span ⟨v, D, hD, _, rfl⟩
  · obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
    · have h2 := h.kappa_eq
      have h3 := hD.kappa_zero
      omega
    · exact Submodule.subset_span ⟨u, _, hD.down h, y, rfl⟩

/-- **The diagrams between the red ends** at the top and at the bottom are those of the algebra
without red strands. -/
theorem exists_boxHom_eq (a : TensorProductAlgebra Q (capPair lamPlus j) g) :
    ∃ y, boxHom lamPlus j g Q 1 * a * boxHom lamPlus j g Q 1 = boxHom lamPlus j g Q y := by
  have h0 : boxHom lamPlus j g Q 1 ∈ slideSpan Q lamPlus j g := by
    rw [← sum_idem, map_sum]
    refine Submodule.sum_mem _ fun s _ => Submodule.subset_span ⟨_, _, .refl s, 1, ?_⟩
    rw [(IsSlide.refl s).mul_betweenHom_one, ← betweenHom_idem]
    rfl
  have h1 := mul_mem_slideSpan a h0
  rw [mul_assoc]
  generalize a * boxHom lamPlus j g Q 1 = z at h1 ⊢
  induction h1 using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨s, D, hD, y, rfl⟩ := hz
    cases hD with
    | refl s => exact ⟨idem Q s * y, by
        rw [← betweenHom_idem, ← map_mul]
        exact (map_mul (boxHom lamPlus j g Q) 1 (idem Q s * y)).symm.trans
          (congrArg _ (one_mul _))⟩
    | @down _ u D h hD => exact ⟨0, by
        have h2 := h.kappa_eq
        have h3 := (u.kappa 1).isLt
        rw [← StendhalAlgebra.idem_mul_down Q _ h, mul_assoc, mul_assoc, map_mul, ← mul_assoc,
          TensorProductAlgebra.mk_idem, boxHom_mul_idem_eq_zero _ (by omega), zero_mul, map_zero]⟩
  | zero => exact ⟨0, by rw [mul_zero, map_zero]⟩
  | add z z' _ _ hz hz' =>
    obtain ⟨y, hy⟩ := hz
    obtain ⟨y', hy'⟩ := hz'
    exact ⟨y + y', by rw [mul_add, hy, hy', map_add]⟩
  | smul r z _ hz =>
    obtain ⟨y, hy⟩ := hz
    exact ⟨r • y, by rw [mul_smul_comm, hy, map_smul]⟩

end KLR.Extremal
