/-
What vanishes in the box of a cap, as diagrams of its strands.
-/
import Canon.Lemmas.FurtherTheory.Webster.BoxIdempotent
import Canon.Lemmas.FurtherNotions.WebsterBox.Blocks
import Canon.Lemmas.FurtherNotions.WebsterBox.BoxMap

/-!
# What vanishes in the box of a cap

The strands that leave the maximum of a cap stand between its red ends, so their diagrams are those
of the algebra without red strands. Those that vanish in the box of the cap form a left ideal, and
the box is zero if and only if its diagram is in this ideal.

## Main definitions

* `FurtherNotions.Webster.betweenIdeal`: the diagrams between the red ends that are in an ideal.
* `FurtherNotions.Webster.betweenLetter`: the diagram between the red ends of a generating diagram.

## Main results

* `FurtherNotions.Webster.isBoxIdeal_betweenIdeal`: dots on the outer strands.
* `FurtherNotions.Webster.mem_iff_mem_betweenIdeal`: the diagrams in the ideal.
-/

namespace FurtherNotions.Webster

open FoamCat.Webster KLR FurtherTheory.Webster
open KLRAlgebra (Seq)

section Between

variable {I : Type*} {l : ℕ} {lamPlus : Fin (l + 2) → I → ℕ} {j : Fin (l + 1)} {g : Multiset I}
  {k : Type*} [Field k] {Q : I → I → MvPolynomial (Fin 2) k}

/-- Diagrams between the red ends are reflected like those without red strands. -/
theorem flip_betweenHom (x : KLRAlgebra Q g) :
    StendhalAlgebra.flip Q _ (betweenHom lamPlus j g Q x) =
      betweenHom lamPlus j g Q (KLRAlgebra.psi Q g x) := by
  let S : Subalgebra k (KLRAlgebra Q g) :=
    { carrier := {x | StendhalAlgebra.flip Q _ (betweenHom lamPlus j g Q x) =
        betweenHom lamPlus j g Q (KLRAlgebra.psi Q g x)}
      mul_mem' := fun {x y} hx hy => by
        show StendhalAlgebra.flip Q _ (betweenHom lamPlus j g Q (x * y)) = _
        rw [map_mul, StendhalAlgebra.flip_mul, hx, hy, ← map_mul, KLRAlgebra.psi_mul]
      add_mem' := fun {x y} hx hy => by
        show StendhalAlgebra.flip Q _ (betweenHom lamPlus j g Q (x + y)) = _
        rw [map_add, map_add, hx, hy, ← map_add, ← map_add]
      algebraMap_mem' := fun r => by
        show StendhalAlgebra.flip Q _ (betweenHom lamPlus j g Q (algebraMap k _ r)) = _
        rw [KLRAlgebra.psi_algebraMap, Algebra.algebraMap_eq_smul_one, map_smul, map_smul,
          ← KLRAlgebra.sum_idem, map_sum, map_sum]
        simp only [betweenHom_idem, StendhalAlgebra.flip_idem] }
  refine KLRAlgebra.mem_of_generators Q S (fun s => ?_) (fun a s => ?_) (fun a s => ?_) x
  · show StendhalAlgebra.flip Q _ (betweenHom lamPlus j g Q _) = betweenHom lamPlus j g Q _
    rw [KLRAlgebra.psi_idem, betweenHom_idem, StendhalAlgebra.flip_idem]
  · show StendhalAlgebra.flip Q _ (betweenHom lamPlus j g Q _) = betweenHom lamPlus j g Q _
    rw [KLRAlgebra.psi_dot, betweenHom_dot, StendhalAlgebra.flip_dot]
  · show StendhalAlgebra.flip Q _ (betweenHom lamPlus j g Q _) = betweenHom lamPlus j g Q _
    rw [KLRAlgebra.psi_cross, betweenHom_cross, betweenHom_cross, StendhalAlgebra.flip_cross]
    rfl

/-- The same modulo violated diagrams. -/
theorem flip_boxHom (x : KLRAlgebra Q g) :
    TensorProductAlgebra.flip Q _ (boxHom lamPlus j g Q x) =
      boxHom lamPlus j g Q (KLRAlgebra.psi Q g x) :=
  (TensorProductAlgebra.flip_mk Q _ _).trans
    (congrArg (TensorProductAlgebra.mk Q _) (flip_betweenHom x))

variable (K : Ideal (TensorProductAlgebra Q (capPair lamPlus j) g))

/-- The diagrams of `R(g)` that are in an ideal, placed between the red ends. -/
def betweenIdeal : Ideal (KLRAlgebra Q g) where
  carrier := {d | boxHom lamPlus j g Q d ∈ K}
  zero_mem' := by
    show boxHom lamPlus j g Q 0 ∈ K
    rw [map_zero]
    exact K.zero_mem
  add_mem' {a b} ha hb := by
    show boxHom lamPlus j g Q (a + b) ∈ K
    rw [map_add]
    exact K.add_mem ha hb
  smul_mem' a b hb := by
    show boxHom lamPlus j g Q (a * b) ∈ K
    rw [map_mul]
    exact K.mul_mem_left _ hb

variable {K} (hK : ∀ s : StendhalTriple (capPair lamPlus j) g, (s.kappa 1 : ℕ) < Multiset.card g →
  ∀ y, TensorProductAlgebra.idem Q _ s * y ∈ K)
include hK

/-- Diagrams with a strand outside the red ends at the top. -/
theorem idem_mul_mem {s : StendhalTriple (capPair lamPlus j) g} (hs : s ≠ between lamPlus j s.seq)
    (y : TensorProductAlgebra Q (capPair lamPlus j) g) :
    TensorProductAlgebra.idem Q _ s * y ∈ K := by
  rcases Nat.eq_zero_or_pos (s.kappa 0 : ℕ) with h0 | h0
  · refine hK s (lt_of_le_of_ne (Nat.le_of_lt_succ (s.kappa 1).isLt) fun h1 => ?_) y
    exact hs (eq_between h0 h1)
  · have h1 : (s.kappa 0 : ℕ) ≤ s.kappa 1 := s.kappa.monotone (show (0 : Fin 2) ≤ 1 by decide)
    have h2 := Nat.le_of_lt_succ (s.kappa 1).isLt
    rw [TensorProductAlgebra.idem_eq_zero_of_isViolated Q _ ⟨⟨0, by omega⟩, fun m => by
      fin_cases m
      · exact h0
      · show 0 < (s.kappa 1 : ℕ)
        omega⟩, zero_mul]
    exact K.zero_mem

/-- **Dots on the outer strands of a box**: a strand with as many dots as the weight of the red end
next to it vanishes. -/
theorem isBoxIdeal_betweenIdeal :
    IsBoxIdeal (betweenIdeal K : Set (KLRAlgebra Q g)) (lamPlus j.castSucc) (lamPlus j.succ) := by
  have key : ∀ (s : Seq g) (a : Fin (Multiset.card g)) (n : ℕ),
      boxHom lamPlus j g Q (KLRAlgebra.dotAt Q g a ^ n * KLRAlgebra.idem Q s) =
        TensorProductAlgebra.mk Q _ (StendhalAlgebra.dot Q _ a (between lamPlus j s) ^ n *
          StendhalAlgebra.idem Q _ (between lamPlus j s)) := fun s a n => by
    suffices h : betweenHom lamPlus j g Q (KLRAlgebra.dotAt Q g a ^ n * KLRAlgebra.idem Q s) =
        StendhalAlgebra.dot Q _ a (between lamPlus j s) ^ n *
          StendhalAlgebra.idem Q _ (between lamPlus j s) from
      congrArg (TensorProductAlgebra.mk Q _) h
    rw [KLRAlgebra.dotAt, dif_pos a.isLt]
    induction n with
    | zero => rw [pow_zero, one_mul, pow_zero, one_mul, betweenHom_idem]
    | succ n ih =>
      have h1 : KLRAlgebra.dotSum Q a ^ (n + 1) * KLRAlgebra.idem Q s =
          KLRAlgebra.dot Q a s * (KLRAlgebra.dotSum Q a ^ n * KLRAlgebra.idem Q s) := by
        rw [← KLRAlgebra.dotSum_mul_idem, pow_succ', mul_assoc, mul_assoc, ← mul_assoc
          (KLRAlgebra.idem Q s), ← ((show Commute (KLRAlgebra.dotSum Q a) (KLRAlgebra.idem Q s) from
            KLRAlgebra.dotSum_mul_idem_comm Q a s).pow_left n).eq, mul_assoc,
          KLRAlgebra.idem_mul_idem]
      rw [h1, map_mul, ih, betweenHom_dot, ← mul_assoc, ← pow_succ']
  refine ⟨fun s a ha d => ?_, fun s a c hc ha d => ?_⟩
  · have h0 : 0 < Multiset.card g := by
      by_contra h
      rw [label_of_le s (by omega)] at ha
      exact absurd ha (by simp)
    obtain rfl : s ⟨0, h0⟩ = a := Option.some_injective _ ((label_of_lt s h0).symm.trans ha)
    show boxHom lamPlus j g Q _ ∈ K
    rw [← mul_assoc, map_mul, key s ⟨0, h0⟩]
    rw [show TensorProductAlgebra.mk Q _ _ = 0 from mk_dot_pow_between_eq_zero s ⟨0, h0⟩ rfl,
      zero_mul]
    exact K.zero_mem
  · obtain rfl : s ⟨c, by omega⟩ = a :=
      Option.some_injective _ ((label_of_lt s (by omega)).symm.trans ha)
    let t : StendhalTriple (capPair lamPlus j) g :=
      ⟨s, ⟨![0, ⟨c, by omega⟩], fun p q h => by fin_cases p <;> fin_cases q <;> simp at h ⊢⟩⟩
    have ht : t.Step 1 (between lamPlus j s) := ⟨rfl, hc.symm, fun m hm => by
      fin_cases m
      · rfl
      · exact absurd rfl hm⟩
    show boxHom lamPlus j g Q _ ∈ K
    rw [← mul_assoc, map_mul, key s ⟨c, by omega⟩]
    refine (congrArg (fun z => TensorProductAlgebra.mk Q _ z * boxHom lamPlus j g Q d ∈ K)
      (StendhalAlgebra.up_mul_down Q _ ht)).mp ?_
    rw [← StendhalAlgebra.idem_mul_down, map_mul, map_mul, mul_assoc, mul_assoc]
    exact K.mul_mem_left _ (hK t (by
      show c < Multiset.card g
      omega) _)

omit hK in
/-- **The diagram between the red ends** of a generating diagram: zero if a strand is outside. -/
noncomputable def betweenLetter [DecidableEq (StendhalTriple (capPair lamPlus j) g)] :
    StendhalAlgebra.Gen (capPair lamPlus j) g → KLRAlgebra Q g :=
  StendhalAlgebra.genMap
    (fun s => if s = between lamPlus j s.seq then KLRAlgebra.idem Q s.seq else 0)
    (fun a s => if s = between lamPlus j s.seq then KLRAlgebra.dot Q a s.seq else 0)
    (fun a s _ => if s = between lamPlus j s.seq then KLRAlgebra.cross Q a s.seq else 0)
    (fun _ _ _ _ => 0) fun _ _ _ _ => 0

variable [DecidableEq (StendhalTriple (capPair lamPlus j) g)]

/-- **A diagram of the box is the one between the red ends**, up to the ideal. -/
theorem mk_flip_mul_boxHom_sub_mem
    (v : FreeAlgebra k (StendhalAlgebra.Gen (capPair lamPlus j) g)) (r : KLRAlgebra Q g) :
    TensorProductAlgebra.mk Q _ (StendhalAlgebra.flip Q _ (StendhalAlgebra.mk Q _ v)) *
        boxHom lamPlus j g Q r -
      boxHom lamPlus j g Q (KLRAlgebra.psi Q g (FreeAlgebra.lift k betweenLetter v) * r) ∈ K := by
  have hzero : ∀ {s t : StendhalTriple (capPair lamPlus j) g}
      {y : StendhalAlgebra Q (capPair lamPlus j) g}, y * StendhalAlgebra.idem Q _ s = y →
      StendhalAlgebra.idem Q _ t * y = y → ¬(s = between lamPlus j s.seq ∧
        t = between lamPlus j t.seq) → ∀ r,
          TensorProductAlgebra.mk Q _ (StendhalAlgebra.flip Q _ y) * boxHom lamPlus j g Q r -
            boxHom lamPlus j g Q (KLRAlgebra.psi Q g 0 * r) ∈ K :=
    fun {s t y} hs ht h r => by
      rw [map_zero, zero_mul, map_zero, sub_zero]
      by_cases h1 : s = between lamPlus j s.seq
      · rw [← ht, StendhalAlgebra.flip_mul, StendhalAlgebra.flip_idem, map_mul, mul_assoc]
        exact K.mul_mem_left _ (idem_mul_mem hK (fun h2 => h ⟨h1, h2⟩) _)
      · rw [← hs, StendhalAlgebra.flip_mul, StendhalAlgebra.flip_idem, map_mul, mul_assoc]
        exact idem_mul_mem hK h1 _
  have hone : ∀ {y : StendhalAlgebra Q (capPair lamPlus j) g} {b : KLRAlgebra Q g},
      y = betweenHom lamPlus j g Q b → ∀ r, TensorProductAlgebra.mk Q _
        (StendhalAlgebra.flip Q _ y) * boxHom lamPlus j g Q r -
          boxHom lamPlus j g Q (KLRAlgebra.psi Q g b * r) ∈ K := by
    rintro _ b rfl r
    rw [flip_betweenHom, map_mul]
    exact (sub_self (boxHom lamPlus j g Q (KLRAlgebra.psi Q g b) * boxHom lamPlus j g Q r)).symm ▸
      K.zero_mem
  have hcases : ∀ {s t : StendhalTriple (capPair lamPlus j) g}
      {y : StendhalAlgebra Q (capPair lamPlus j) g} {b : KLRAlgebra Q g},
      y * StendhalAlgebra.idem Q _ s = y → StendhalAlgebra.idem Q _ t * y = y →
      (s = between lamPlus j s.seq → y = betweenHom lamPlus j g Q b) → ∀ r,
        TensorProductAlgebra.mk Q _ (StendhalAlgebra.flip Q _ y) * boxHom lamPlus j g Q r -
          boxHom lamPlus j g Q (KLRAlgebra.psi Q g
            (if s = between lamPlus j s.seq then b else 0) * r) ∈ K :=
    fun {s t y b} hs ht h r => by
      split_ifs with h1
      · exact hone (h h1) r
      · exact hzero hs ht (fun h2 => h1 h2.1) r
  have hstep : ∀ {m : Fin 2} {s t : StendhalTriple (capPair lamPlus j) g}, s.Step m t →
      ¬(s = between lamPlus j s.seq ∧ t = between lamPlus j t.seq) := fun {m s t} h h1 => by
    have h2 := h.2.1
    rw [h1.1, h1.2] at h2
    exact absurd h2 (Nat.ne_of_lt (Nat.lt_succ_self _))
  induction v using FreeAlgebra.induction generalizing r with
  | grade0 c =>
    rw [AlgHom.commutes, AlgHom.commutes, KLRAlgebra.psi_algebraMap,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul, map_smul,
      StendhalAlgebra.flip_one, map_one, smul_mul_assoc, smul_mul_assoc, one_mul, one_mul, map_smul,
      sub_self]
    exact K.zero_mem
  | grade1 x =>
    rw [FreeAlgebra.lift_ι_apply]
    rcases x with s | ⟨a, s⟩ | ⟨⟨a, s⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩
    · exact hcases (StendhalAlgebra.idem_mul_idem Q _ s) (StendhalAlgebra.idem_mul_idem Q _ s)
        (fun hs => (congrArg _ hs).trans (betweenHom_idem s.seq).symm) r
    · exact hcases (StendhalAlgebra.dot_mul_idem Q _ a s) (StendhalAlgebra.idem_mul_dot Q _ a s)
        (fun hs => (congrArg _ hs).trans (betweenHom_dot a s.seq).symm) r
    · exact hcases (StendhalAlgebra.cross_mul_idem Q _ a s h)
        (StendhalAlgebra.idem_mul_cross Q _ a s h)
        (fun hs => (StendhalAlgebra.cross_cast Q _ hs _).trans (betweenHom_cross a s.seq).symm) r
    · exact hzero (StendhalAlgebra.up_mul_idem Q _ h) (StendhalAlgebra.idem_mul_up Q _ h)
        (hstep h) r
    · exact hzero (StendhalAlgebra.down_mul_idem Q _ h) (StendhalAlgebra.idem_mul_down Q _ h)
        (fun h1 => hstep h h1.symm) r
  | add v v' h h' =>
    simp only [map_add, add_mul]
    rw [add_sub_add_comm]
    exact K.add_mem (h r) (h' r)
  | mul v v' h h' =>
    have h1 := K.add_mem (K.mul_mem_left (TensorProductAlgebra.mk Q _ (StendhalAlgebra.flip Q _
      (StendhalAlgebra.mk Q _ v'))) (h r))
      (h' (KLRAlgebra.psi Q g (FreeAlgebra.lift k betweenLetter v) * r))
    rw [mul_sub, sub_add_sub_cancel, ← mul_assoc, ← map_mul, ← StendhalAlgebra.flip_mul, ← map_mul,
      ← mul_assoc, ← KLRAlgebra.psi_mul, ← map_mul] at h1
    exact h1

/-- **What vanishes in the box**: a diagram is in the ideal if and only if the one between the red
ends is. -/
theorem mem_iff_mem_betweenIdeal (v : FreeAlgebra k (StendhalAlgebra.Gen (capPair lamPlus j) g)) :
    TensorProductAlgebra.mk Q _ (StendhalAlgebra.flip Q _ (StendhalAlgebra.mk Q _ v)) ∈ K ↔
      KLRAlgebra.psi Q g (FreeAlgebra.lift k betweenLetter v) ∈ betweenIdeal K := by
  have h1 : 1 - boxHom lamPlus j g Q 1 ∈ K := by
    have h : 1 - boxHom lamPlus j g Q 1 =
        ∑ s, TensorProductAlgebra.idem Q _ s * (1 - boxHom lamPlus j g Q 1) :=
      (one_mul _).symm.trans ((congrArg (· * _) (TensorProductAlgebra.sum_idem Q _).symm).trans
        (Finset.sum_mul _ _ _))
    rw [h]
    refine K.sum_mem fun s _ => ?_
    by_cases hs : s = between lamPlus j s.seq
    · have h2 : TensorProductAlgebra.idem Q _ s = boxHom lamPlus j g Q (KLRAlgebra.idem Q s.seq) :=
        congrArg (TensorProductAlgebra.mk Q _) ((congrArg _ hs).trans (betweenHom_idem s.seq).symm)
      rw [mul_sub, mul_one, h2, ← map_mul, mul_one, sub_self]
      exact K.zero_mem
    · exact idem_mul_mem hK hs _
  have h2 := K.add_mem (K.mul_mem_left (TensorProductAlgebra.mk Q _ (StendhalAlgebra.flip Q _
    (StendhalAlgebra.mk Q _ v))) h1) (mk_flip_mul_boxHom_sub_mem hK v 1)
  rw [mul_sub, mul_one, mul_one, sub_add_sub_cancel] at h2
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h3 := K.sub_mem h h2
    rwa [sub_sub_cancel] at h3
  · have h3 := K.add_mem h2 h
    rwa [sub_add_cancel] at h3

end Between

section Killed

open KLR.CupCap QuantumGroup KhovanovStudies.WebsterCupWord FloerLinks.Webster KLRAlgebra

variable {I k : Type*} [Field k] (C : CartanDatum I) (Q : I → I → MvPolynomial (Fin 2) k) (D : ℕ)
  (w : List I) [Fact (IsParameterPolynomials C Q)] {l : ℕ} (lamPlus : Fin (l + 2) → I → ℕ)
  (j : Fin (l + 1))

/-- What is killed in the box of a cap. -/
noncomputable abbrev boxKernel :
    Ideal (TensorProductAlgebra Q (capPair lamPlus j) (capContent C w lamPlus j)) :=
  Submodule.span (Block C Q w (lamPlus j.castSucc) (lamPlus j.succ))
    (killed C Q D w (lamPlus j.castSucc) (lamPlus j.succ) :
      Set (Block C Q w (lamPlus j.castSucc) (lamPlus j.succ)))

variable {C Q D w lamPlus j}

/-- Diagrams with a strand on the right of the right red end at the top are killed. -/
theorem idem_mul_mem_boxKernel
    (s : StendhalTriple (capPair lamPlus j) (capContent C w lamPlus j))
    (hs : (s.kappa 1 : ℕ) < Multiset.card (capContent C w lamPlus j))
    (y : TensorProductAlgebra Q (capPair lamPlus j) (capContent C w lamPlus j)) :
    TensorProductAlgebra.idem Q _ s * y ∈ boxKernel C Q D w lamPlus j := by
  have h1 : TensorProductAlgebra.idem Q _ s * y * boxIdem C Q w (lamPlus j.castSucc)
      (lamPlus j.succ) ∈ boxKernel C Q D w lamPlus j := by
    induction y using DirectSum.Decomposition.inductionOn (TensorProductAlgebra.grading (form C D)
      (symmetrizer C D) Q (capPair lamPlus j) (capContent C w lamPlus j)) with
    | zero =>
      rw [mul_zero, zero_mul]
      exact Submodule.zero_mem _
    | homogeneous y => exact Submodule.subset_span (Or.inr ⟨s, hs, _, y, y.2, rfl⟩)
    | add y y' h h' =>
      rw [mul_add, add_mul]
      exact Submodule.add_mem _ h h'
  have h2 := Submodule.add_mem _ h1 (Ideal.mul_mem_left (boxKernel C Q D w lamPlus j)
    (TensorProductAlgebra.idem Q _ s * y) (Submodule.subset_span (Or.inl rfl)))
  rwa [mul_sub, mul_one, add_sub_cancel] at h2

/-- **The labels of the box**: the strands of the extremal sequence in this order, with the
crossings in its blocks zero. -/
theorem exists_seq_boxKernel : ∃ s : Seq (capContent C w lamPlus j),
    List.ofFn s.1 = blockLabels (extremalSequence C w fun i => (lamPlus j.castSucc i : ℤ)) ∧
      1 - idem Q s ∈ betweenIdeal (boxKernel C Q D w lamPlus j) ∧
      ∀ s₁ p s₂, extremalSequence C w (fun i => (lamPlus j.castSucc i : ℤ)) = s₁ ++ p :: s₂ →
        ∀ r, r + 1 < p.2 → tau Q _ ((blockLabels s₁).length + r) ∈
          betweenIdeal (boxKernel C Q D w lamPlus j) := by
  obtain ⟨L, hL⟩ : ∃ L, L = extremalSequence C w fun i => (lamPlus j.castSucc i : ℤ) := ⟨_, rfl⟩
  let P : (Σ' g : Multiset I, TensorProductAlgebra Q (capPair lamPlus j) g) → Prop := fun q =>
    ∃ (E : KLRAlgebra Q q.1) (s : Seq q.1),
      q.2 = TensorProductAlgebra.flip Q _ (boxHom lamPlus j q.1 Q E) ∧
      List.ofFn s.1 = blockLabels L ∧ E * idem Q s = E ∧ ∀ s₁ p s₂, L = s₁ ++ p :: s₂ →
        ∀ r, r + 1 < p.2 → ∀ a : Fin (Multiset.card q.1 - 1),
          (a : ℕ) = (blockLabels s₁).length + r → E * cross Q a s = 0
  obtain ⟨E, s, hE, hs, h1, h2⟩ : P (capBox C Q lamPlus j w) := by
    rw [capBox_eq_boxHom, ← hL]
    obtain ⟨s, hs, h1, h2⟩ := exists_seq_dividedSeqIdem Q L
    exact ⟨_, s, rfl, hs, h1, h2⟩
  have hE' : boxIdem C Q w (lamPlus j.castSucc) (lamPlus j.succ) =
      boxHom lamPlus j _ Q (psi Q _ E) := hE.trans (flip_boxHom E)
  have key : ∀ d, E * psi Q _ d = 0 → d ∈ betweenIdeal (boxKernel C Q D w lamPlus j) :=
      fun d hd => by
    have h3 := Ideal.mul_mem_left (boxKernel C Q D w lamPlus j) (boxHom lamPlus j _ Q d)
      (Submodule.subset_span (Or.inl rfl))
    rwa [hE', mul_sub, mul_one, ← map_mul, ← psi_psi Q d, ← psi_mul, hd, map_zero, map_zero,
      sub_zero, psi_psi] at h3
  rw [← hL]
  refine ⟨s, hs, key _ ?_, fun s₁ p s₂ he r hr => key _ ?_⟩
  · rw [map_sub, psi_one, psi_idem, mul_sub, mul_one, h1, sub_self]
  · have hlen : ∀ q (hq : q < p.2), label s ((blockLabels s₁).length + q) = some p.1 :=
      fun q hq => by
        rw [label, hs, he, blockLabels_append, List.getElem?_append_right (by omega),
          Nat.add_sub_cancel_left, blockLabels, List.getElem?_append_left (by simpa using hq),
          List.getElem?_replicate_of_lt hq]
    have h3 : (blockLabels s₁).length + r < Multiset.card (capBox C Q lamPlus j w).1 - 1 := by
      by_contra h4
      have h5 := hlen _ hr
      rw [label_of_le s (by omega)] at h5
      exact absurd h5 (by simp)
    have h4 : s.swap ⟨_, h3⟩ = s := ext_label fun q => by
      rw [label_swap]
      rcases eq_or_ne q ((blockLabels s₁).length + r) with rfl | h5
      · rw [Equiv.swap_apply_left, hlen _ (by omega)]
        exact hlen _ hr
      rcases eq_or_ne q ((blockLabels s₁).length + r + 1) with rfl | h6
      · rw [Equiv.swap_apply_right, hlen _ (by omega)]
        exact (hlen _ hr).symm
      · rw [Equiv.swap_apply_of_ne_of_ne h5 h6]
    rw [psi_tau, ← h1, mul_assoc, tau_of_lt Q h3, idem_mul_crossSum_comm, h4, crossSum_mul_idem]
    exact h2 s₁ p s₂ he r hr _ rfl

end Killed

end FurtherNotions.Webster
