import Canon.KLR.StrandAddition

/-!
# Lemmas on adding a black strand to a Stendhal diagram

Values of `KLR.TensorProductAlgebra.addStrand` on the classes of the generators and on the
unit, the triples `KLR.StendhalTriple.addStrand`, and the degrees.
-/

universe u v

open Finset

namespace KLR

open KLRAlgebra (Seq lo hi posLeft posRight crossLeft)

variable {I : Type u} {l : ℕ} {lam : Fin l → I → ℕ} {ν : Multiset I}

namespace StendhalTriple

/-- The last strand of `s.addStrand j` has the label `j`. -/
theorem addStrand_seq_last (j : I) (s : StendhalTriple lam ν)
    (a : Fin (Multiset.card (ν + {j}))) (ha : (a : ℕ) = Multiset.card ν) :
    (s.addStrand j).seq a = j := by
  have h : a = posRight ν {j} ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by simpa using ha)
  rw [h]
  exact Seq.append_posRight s.seq (Seq.single j) _

/-- Each red strand has the same number of black strands on its left as before. -/
@[simp]
theorem addStrand_kappa (j : I) (s : StendhalTriple lam ν) (m : Fin l) :
    ((s.addStrand j).kappa m : ℕ) = s.kappa m := rfl

/-- Neighbours with no red strand between them stay so when a black strand is added on the right. -/
theorem Adjacent.addStrand {s : StendhalTriple lam ν} {a : Fin (Multiset.card ν - 1)}
    (h : s.Adjacent a) (j : I) : (s.addStrand j).Adjacent (crossLeft ν {j} a) :=
  (StrandEmbedding.addRight j).adjacent h

/-- When a black strand is added on the right, the strand that crosses in a step is the same strand
as before. -/
theorem Step.addStrand_strand {s t : StendhalTriple lam ν} {m : Fin l} (h : s.Step m t) (j : I) :
    (h.addStrand j).strand = posLeft ν {j} h.strand :=
  (StrandEmbedding.addRight j).strand h

/-- A violated triple stays violated when a black strand is added on the right. -/
theorem IsViolated.addStrand {s : StendhalTriple lam ν} (h : s.IsViolated) (j : I) :
    (s.addStrand j).IsViolated :=
  (StrandEmbedding.addRight j).isViolated s h

/-- With at least one red strand, the new strand does not make a triple violated: it is on the
right of the red strands. -/
theorem addStrand_isViolated_iff {lam : Fin (l + 1) → I → ℕ} (j : I)
    (s : StendhalTriple lam ν) :
    (s.addStrand j).IsViolated ↔ s.IsViolated := by
  refine ⟨fun ⟨a, ha⟩ => ?_, fun h => h.addStrand j⟩
  have h0 := ha 0
  have h1 := (s.kappa 0).isLt
  rw [addStrand_kappa] at h0
  exact ⟨⟨a, by omega⟩, fun m => ha m⟩

end StendhalTriple

namespace TensorProductAlgebra

variable {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)
  (lam : Fin l → I → ℕ) (j : I)

/-- The idempotent `e(i, κ)` goes to `e(ij, κ)`. -/
@[simp]
theorem addStrand_idem (s : StendhalTriple lam ν) :
    addStrand Q lam ν j (idem Q lam s) = idem Q lam (s.addStrand j) :=
  strandMap_idem Q lam _ s

/-- A dot goes to the dot on the same strand. -/
@[simp]
theorem addStrand_mk_dot (a : Fin (Multiset.card ν)) (s : StendhalTriple lam ν) :
    addStrand Q lam ν j (mk Q lam (StendhalAlgebra.dot Q lam a s)) =
      mk Q lam (StendhalAlgebra.dot Q lam (posLeft ν {j} a) (s.addStrand j)) := by
  rw [addStrand, strandMap_mk, StendhalAlgebra.strandMap_dot]
  rfl

/-- A crossing of black strands goes to the crossing of the same strands. -/
@[simp]
theorem addStrand_mk_cross (a : Fin (Multiset.card ν - 1)) (s : StendhalTriple lam ν)
    (h : s.Adjacent a) :
    addStrand Q lam ν j (mk Q lam (StendhalAlgebra.cross Q lam a s h)) =
      mk Q lam (StendhalAlgebra.cross Q lam (crossLeft ν {j} a) (s.addStrand j)
        (h.addStrand j)) := by
  rw [addStrand, strandMap_mk, StendhalAlgebra.strandMap_cross]
  rfl

/-- A crossing of a black strand with a red strand goes to the crossing of the same strands. -/
@[simp]
theorem addStrand_mk_up {m : Fin l} {s t : StendhalTriple lam ν} (h : s.Step m t) :
    addStrand Q lam ν j (mk Q lam (StendhalAlgebra.up Q lam h)) =
      mk Q lam (StendhalAlgebra.up Q lam (h.addStrand j)) := by
  rw [addStrand, strandMap_mk, StendhalAlgebra.strandMap_up]
  rfl

/-- Adding a black strand on the right sends a crossing `down` of a black strand with a red strand
to the crossing of the same strands. -/
@[simp]
theorem addStrand_mk_down {m : Fin l} {s t : StendhalTriple lam ν} (h : s.Step m t) :
    addStrand Q lam ν j (mk Q lam (StendhalAlgebra.down Q lam h)) =
      mk Q lam (StendhalAlgebra.down Q lam (h.addStrand j)) := by
  rw [addStrand, strandMap_mk, StendhalAlgebra.strandMap_down]
  rfl

/-- The unit goes to the sum of the idempotents `e(ij, κ)`. -/
theorem addStrand_one :
    addStrand Q lam ν j 1 = ∑ s : StendhalTriple lam ν, idem Q lam (s.addStrand j) :=
  strandMap_one Q lam _

/-- **Adding a strand, by diagrams**: `ν_j` is the only linear and multiplicative map that draws a
new strand with label `j` on the right of each generating diagram. -/
theorem eq_addStrand_iff
    {f : TensorProductAlgebra Q lam ν →ₙₐ[k] TensorProductAlgebra Q lam (ν + {j})} :
    f = addStrand Q lam ν j ↔
      (∀ s, f (idem Q lam s) = idem Q lam (s.addStrand j)) ∧
      (∀ a s, f (mk Q lam (StendhalAlgebra.dot Q lam a s)) =
        mk Q lam (StendhalAlgebra.dot Q lam (posLeft ν {j} a) (s.addStrand j))) ∧
      (∀ a s (h : s.Adjacent a), f (mk Q lam (StendhalAlgebra.cross Q lam a s h)) =
        mk Q lam (StendhalAlgebra.cross Q lam (crossLeft ν {j} a) (s.addStrand j)
          (h.addStrand j))) ∧
      ∀ (m : Fin l) (s t : StendhalTriple lam ν) (h : s.Step m t),
        f (mk Q lam (StendhalAlgebra.up Q lam h)) =
          mk Q lam (StendhalAlgebra.up Q lam (h.addStrand j)) ∧
        f (mk Q lam (StendhalAlgebra.down Q lam h)) =
          mk Q lam (StendhalAlgebra.down Q lam (h.addStrand j)) := by
  refine ⟨fun h => by subst h; simp, fun ⟨h₁, h₂, h₃, h₄⟩ => NonUnitalAlgHom.ext fun x => ?_⟩
  obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective k _ x
  obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective k _ x
  change f (mk Q lam (StendhalAlgebra.mk Q lam x)) =
    addStrand Q lam ν j (mk Q lam (StendhalAlgebra.mk Q lam x))
  induction x using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul, map_smul,
      ← sum_idem, map_sum, map_sum]
    simp only [h₁, addStrand_idem]
  | grade1 x =>
    rcases x with s | ⟨a, s⟩ | ⟨⟨a, s⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩
    · exact (h₁ s).trans (addStrand_idem Q lam j s).symm
    · exact (h₂ a s).trans (addStrand_mk_dot Q lam j a s).symm
    · exact (h₃ a s h).trans (addStrand_mk_cross Q lam j a s h).symm
    · exact (h₄ m s t h).1.trans (addStrand_mk_up Q lam j h).symm
    · exact (h₄ m s t h).2.trans (addStrand_mk_down Q lam j h).symm
  | mul x y hx hy => rw [map_mul, map_mul, map_mul, map_mul, hx, hy]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

/-- Adding a strand keeps the degrees. -/
theorem addStrand_mem_grading (c : I → I → ℤ) (d : I → ℤ) {x : TensorProductAlgebra Q lam ν}
    {n : ℤ} (hx : x ∈ grading c d Q lam ν n) :
    addStrand Q lam ν j x ∈ grading c d Q lam (ν + {j}) n :=
  strandMap_mem_grading Q lam _ c d hx

section OneRed

variable (lam : Fin 1 → I → ℕ)

/-- For one red strand and no black strand, adding a strand is unital: the only triple with one
black strand that is not violated has the black strand on the right of the red strand. -/
theorem addStrand_zero_one : addStrand Q lam (0 : Multiset I) j 1 = 1 := by
  classical
  rw [addStrand_one, ← sum_idem_not_isViolated Q lam]
  refine Finset.sum_bij (fun s _ => s.addStrand j) (fun s _ => ?_) (fun s _ t _ h => ?_)
    (fun t ht => ?_) (fun s _ => rfl)
  · rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun h => ?_⟩
    exact StendhalTriple.not_isViolated_zero s ((StendhalTriple.addStrand_isViolated_iff j s).1 h)
  · exact StendhalTriple.addStrand_injective j h
  · obtain ⟨s⟩ : Nonempty (StendhalTriple lam (0 : Multiset I)) := by
      obtain ⟨i⟩ := KLRAlgebra.Seq.nonempty (0 : Multiset I)
      exact ⟨⟨i, ⟨fun _ => 0, monotone_const⟩⟩⟩
    refine ⟨s, Finset.mem_univ _, ?_⟩
    have ht' := (Finset.mem_filter.1 ht).2
    refine StendhalTriple.ext (Seq.ext fun a => ?_) (OrderHom.ext _ _ (funext fun m => ?_))
    · have h1 : (s.addStrand j).seq a = j := Multiset.mem_singleton.1
        ((Multiset.mem_add.1 (KLRAlgebra.Seq.mem _ a)).resolve_left (Multiset.notMem_zero _))
      have h2 : t.seq a = j := Multiset.mem_singleton.1
        ((Multiset.mem_add.1 (KLRAlgebra.Seq.mem _ a)).resolve_left (Multiset.notMem_zero _))
      rw [h1, h2]
    · have hm : m = 0 := Subsingleton.elim m 0
      subst hm
      have h1 : ((s.addStrand j).kappa 0 : ℕ) = 0 := by
        have := (s.kappa 0).isLt
        rw [StendhalTriple.addStrand_kappa]
        simp only [Multiset.card_zero] at this
        omega
      have h2 : (t.kappa 0 : ℕ) = 0 := by
        by_contra h
        exact ht' ⟨⟨0, by rw [Multiset.card_add]; exact Nat.succ_pos _⟩, fun m => by
          rw [Subsingleton.elim m 0]
          exact Nat.pos_of_ne_zero h⟩
      exact Fin.ext (h1.trans h2.symm)

/-- For one red strand and two different labels `i`, `j` on which the weight is not zero, and
`Q = 1` off the diagonal, adding a strand with label `j` to the block of `{i}` is not unital:
the idempotent of the sequence `ji` is not zero and is not in the image of the unit. -/
theorem addStrand_one_ne_one [Nontrivial k] {i : I} (hij : i ≠ j)
    (hQ : ∀ a b, a ≠ b → Q a b = 1) (hlami : lam 0 i ≠ 0) (hlamj : lam 0 j ≠ 0) :
    addStrand Q lam ({i} : Multiset I) j 1 ≠ 1 := by
  classical
  intro h
  have hν : (({i} : Multiset I) + {j}).Nodup := by
    rw [Multiset.singleton_add]
    exact Multiset.nodup_cons.2 ⟨by simpa using hij, Multiset.nodup_singleton j⟩
  have hρ : ∀ (a : Fin (Multiset.card (({i} : Multiset I) + {j})))
      (u : KLRAlgebra.Seq (({i} : Multiset I) + {j})), (a : ℕ) = 0 →
      KLRAlgebra.permRep Q hν hQ
        (KLRAlgebra.dot Q a u ^ lam 0 (u a) * KLRAlgebra.idem Q u) = 0 := by
    intro a u _
    have h1 : KLRAlgebra.permRep Q hν hQ (KLRAlgebra.dot Q a u) = 0 := by
      rw [KLRAlgebra.permRep, KLRAlgebra.lift_dot]
      exact zero_mul _
    have h2 : lam 0 (u a) ≠ 0 := by
      have h3 : u a ∈ (({i} : Multiset I) + {j}) := KLRAlgebra.Seq.mem u a
      rw [Multiset.mem_add, Multiset.mem_singleton, Multiset.mem_singleton] at h3
      rcases h3 with h3 | h3 <;> rw [h3] <;> assumption
    rw [map_mul, map_pow, h1, zero_pow h2, zero_mul]
  obtain ⟨s₁⟩ : Nonempty (StendhalTriple lam ({i} : Multiset I)) := by
    obtain ⟨u⟩ := KLRAlgebra.Seq.nonempty ({i} : Multiset I)
    exact ⟨⟨u, ⟨fun _ => 0, monotone_const⟩⟩⟩
  let a₀ : Fin (Multiset.card (({i} : Multiset I) + {j}) - 1) := ⟨0, Nat.zero_lt_one⟩
  let u : KLRAlgebra.Seq (({i} : Multiset I) + {j}) := (s₁.addStrand j).seq.swap a₀
  have hu : u (hi a₀) = i := by
    have h1 : (s₁.addStrand j).seq (lo a₀) = s₁.seq ⟨0, Nat.zero_lt_one⟩ :=
      StendhalTriple.addStrand_seq_posLeft j s₁ ⟨0, Nat.zero_lt_one⟩
    have h2 : s₁.seq ⟨0, Nat.zero_lt_one⟩ ∈ ({i} : Multiset I) := KLRAlgebra.Seq.mem _ _
    rw [Multiset.mem_singleton] at h2
    show (s₁.addStrand j).seq.swap a₀ (hi a₀) = i
    rw [KLRAlgebra.Seq.swap_apply_hi, h1, h2]
  have hne : ∀ s : StendhalTriple lam ({i} : Multiset I), (s.addStrand j).seq ≠ u := by
    intro s hs
    have h1 := StendhalTriple.addStrand_seq_last j s (hi a₀) rfl
    rw [hs, hu] at h1
    exact hij h1
  have h1 := congrArg (cycloRep Q lam (KLRAlgebra.permRep Q hν hQ) hρ) h
  rw [addStrand_one, map_sum, map_one] at h1
  have h2 := congrFun (congrArg
    (fun f : Module.End k (KLRAlgebra.Seq (({i} : Multiset I) + {j}) → k) =>
      f (Pi.single u 1)) h1) u
  simp only [LinearMap.sum_apply, Finset.sum_apply, Module.End.one_apply,
    Pi.single_eq_same] at h2
  rw [Finset.sum_eq_zero] at h2
  · exact zero_ne_one h2
  · intro s _
    by_cases hs : (s.addStrand j).kappa 0 = 0
    · rw [cycloRep_idem Q lam _ hρ hs, KLRAlgebra.permRep_idem, KLRAlgebra.coordProj_apply,
        if_neg (hne s).symm]
    · rw [cycloRep_idem_of_ne Q lam _ hρ hs]
      rfl

end OneRed

end TensorProductAlgebra

end KLR
