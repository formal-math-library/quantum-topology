import Canon.KLR.TensorProductAlgebra
import Canon.Lemmas.FoamCategories.Webster.MiddleRep

/-!
# A representation on two black strands separated by a red one

With one label, two black strands and three red strands of weight at least `3`, the diagrams act
on a plane: the arrangements other than that with one black strand right of each of the first two
red ones act as zero, and on this one the left dot acts as a variable `x` with `x² = 0` and the
right one as zero. So the two dots are different elements of the algebra.

## Main definitions

* `FoamCat.Webster.SeparatedRep.rep`: the representation.
-/

universe u v

namespace FoamCat.Webster.SeparatedRep

open KLR KLR.CupCap QuantumGroup
open KLRAlgebra (lo hi)
open MiddleRep (X pow_eq_zero_of_two_le)

variable {I : Type u} [Subsingleton I] {k : Type v} [CommRing k]
  (Q : I → I → MvPolynomial (Fin 2) k) {lam : Fin 3 → I → ℕ} {ν : Multiset I}
  (hν : Multiset.card ν = 2) (hlam : ∀ m i, 3 ≤ lam m i)

/-- One black strand is right of each of the first two red strands. -/
def IsSeparated (s : StendhalTriple lam ν) : Prop :=
  (s.kappa 0 : ℕ) = 0 ∧ (s.kappa 1 : ℕ) = 1 ∧ (s.kappa 2 : ℕ) = Multiset.card ν

include hν in
/-- There is one arrangement with the black strands separated. -/
theorem existsUnique_isSeparated : ∃! s : StendhalTriple lam ν, IsSeparated s := by
  obtain ⟨q⟩ := KLRAlgebra.Seq.nonempty ν
  refine ⟨⟨q, ⟨![0, ⟨1, by omega⟩, Fin.last _], Fin.monotone_iff_le_succ.2 fun a => by
    fin_cases a <;> simp [Fin.le_def]; omega⟩⟩, ⟨rfl, rfl, rfl⟩, fun t ht => ?_⟩
  refine StendhalTriple.ext (Subtype.ext (funext fun a => Subsingleton.elim _ _))
    (OrderHom.ext _ _ (funext fun m => Fin.ext ?_))
  fin_cases m
  · exact ht.1
  · exact ht.2.1
  · exact ht.2.2

open Classical in
/-- The values on the generating diagrams. -/
noncomputable def value : StendhalAlgebra.Gen lam ν → Matrix (Fin 2) (Fin 2) k :=
  Sum.elim (fun s => if IsSeparated s then 1 else 0)
    (Sum.elim (fun x => if IsSeparated x.2 then (if (x.1 : ℕ) = 0 then X k else 0) else 0)
      (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) fun _ => 0)))

include hν hlam in
/-- The values satisfy the local relations. -/
theorem value_rel {p q : FreeAlgebra k (StendhalAlgebra.Gen lam ν)}
    (h : StendhalAlgebra.Rel Q lam ν p q) :
    FreeAlgebra.lift k (value (k := k) (lam := lam) (ν := ν)) p =
      FreeAlgebra.lift k (value (k := k) (lam := lam) (ν := ν)) q := by
  classical
  obtain ⟨s₀, hs₀, huniq⟩ := existsUnique_isSeparated (lam := lam) hν
  have hswap : ∀ (s : StendhalTriple lam ν) a, s.swap a = s := fun s a =>
    StendhalTriple.swap_eq_self (Subsingleton.elim _ _)
  have hfin : ∀ a : Fin (Multiset.card ν), (a : ℕ) = 0 ∨ (a : ℕ) = 1 := fun a => by omega
  have hlo : ∀ a : Fin (Multiset.card ν - 1), (lo a : ℕ) = 0 ∧ (hi a : ℕ) = 1 := fun a => by
    refine ⟨?_, ?_⟩ <;> simp [lo, hi] <;> omega
  have hadj : ∀ (s : StendhalTriple lam ν) a, s.Adjacent a → ¬IsSeparated s := fun s a ha h =>
    ha 1 (h.2.1.trans (hlo a).2.symm)
  rcases h with h | h | h | h
  · rcases h with ⟨s, rfl, rfl⟩ | ⟨s, t, hst, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨a, s, rfl, rfl⟩ |
      ⟨a, s, ha, rfl, rfl⟩ | ⟨m, s, t, hm, rfl, rfl⟩ | ⟨m, s, t, hm, rfl, rfl⟩
    · by_cases hs : IsSeparated s <;> simp [StendhalAlgebra.idemF, value, hs, Sum3.in₀]
    · simp only [StendhalAlgebra.idemF, map_mul, map_zero, FreeAlgebra.lift_ι_apply, value,
        Sum.elim_inl, Sum3.in₀]
      split_ifs with a b <;> first
        | exact absurd ((huniq s a).trans (huniq t b).symm) hst
        | simp
    · have := Fintype.ofFinite (StendhalTriple lam ν)
      rw [finsum_eq_sum_of_fintype, map_sum, map_one,
        Finset.sum_eq_single_of_mem s₀ (Finset.mem_univ _)]
      · simp [StendhalAlgebra.idemF, value, hs₀, Sum3.in₀]
      · intro s _ hs
        have : ¬IsSeparated s := fun h => hs (huniq s h)
        simp [StendhalAlgebra.idemF, value, this, Sum3.in₀]
    all_goals simp [StendhalAlgebra.idemF, StendhalAlgebra.dotF, StendhalAlgebra.crossF,
      StendhalAlgebra.upF, StendhalAlgebra.downF, value, hswap, Sum3.in₀, Sum3.in₁, Sum3.in₂]
    all_goals (split_ifs <;> simp_all)
  · rcases h with ⟨a, b, s, rfl, rfl⟩ | ⟨a, b, s, ha, hb1, hb2, rfl, rfl⟩ |
      ⟨a, b, s, ha, hb, hab, -⟩ | ⟨b, m, s, t, hm, rfl, rfl⟩ | ⟨b, m, s, t, hm, rfl, rfl⟩ |
      ⟨a, m, s, t, hm, hm', hs, ht, rfl, rfl⟩ | ⟨a, m, s, t, hm, hm', hs, ht, rfl, rfl⟩ |
      ⟨m, m', s, t, t', u, e1, e2, e3, e4, hne, rfl, rfl⟩ |
      ⟨m, m', s, t, t', u, e1, e2, e3, e4, hne, rfl, rfl⟩ |
      ⟨m, m', s, t, t', u, e1, e2, e3, e4, hne, rfl, rfl⟩
    · simp only [StendhalAlgebra.dotF, map_mul, FreeAlgebra.lift_ι_apply, value, Sum3.in₁,
        Sum.elim_inr, Sum.elim_inl]
      split_ifs <;> simp
    · exfalso
      rcases hfin b with e | e
      · exact hb1 (Fin.ext (e.trans (hlo a).1.symm))
      · exact hb2 (Fin.ext (e.trans (hlo a).2.symm))
    · exact absurd (Fin.ext (by omega)) hab
    all_goals simp [StendhalAlgebra.dotF, StendhalAlgebra.crossF,
      StendhalAlgebra.upF, StendhalAlgebra.downF, value, Sum3.in₀, Sum3.in₁, Sum3.in₂]
  · rcases h with ⟨a, s, ha, hne, -⟩ | ⟨a, s, ha, hne, -⟩ | ⟨a, s, ha, -, rfl, rfl⟩ |
      ⟨a, s, ha, -, rfl, rfl⟩ | ⟨a, s, ha, -, rfl, rfl⟩ | ⟨a, s, ha, hne, -⟩ |
      ⟨a, b, s, ha, hb, hab, -⟩ | ⟨a, b, s, ha, hb, hab, -⟩
    · exact absurd (Subsingleton.elim _ _) hne
    · exact absurd (Subsingleton.elim _ _) hne
    · simp [StendhalAlgebra.crossF, StendhalAlgebra.dotF, StendhalAlgebra.idemF, value, hadj s a ha,
        Sum3.in₀, Sum3.in₁, Sum3.in₂]
    · simp [StendhalAlgebra.crossF, StendhalAlgebra.dotF, StendhalAlgebra.idemF, value, hadj s a ha,
        Sum3.in₀, Sum3.in₁, Sum3.in₂]
    · simp [StendhalAlgebra.crossF, value, Sum3.in₂]
    · exact absurd (Subsingleton.elim _ _) hne
    · have := congrArg Fin.val hab; simp [lo, hi] at this; omega
    · have := congrArg Fin.val hab; simp [lo, hi] at this; omega
  · rcases h with ⟨m, s, t, hm, rfl, rfl⟩ | ⟨m, s, t, hm, rfl, rfl⟩ |
      ⟨a, m, s, t, u, e1, e2, e3, e4, hs, hu, -, rfl, rfl⟩ |
      ⟨a, m, s, t, u, e1, e2, e3, e4, hs, hu, -, rfl, rfl⟩ |
      ⟨a, m, r, s, t, e1, e2, e3, e4, hr, ht, -, hne, -⟩ |
      ⟨a, m, r, s, t, e1, e2, e3, e4, hr, ht, -, -, rfl, rfl⟩
    · have h2 : 2 ≤ lam m (s.seq.1 hm.strand) := (Nat.le_succ 2).trans (hlam _ _)
      simp only [StendhalAlgebra.downF, StendhalAlgebra.upF, StendhalAlgebra.dotF,
        StendhalAlgebra.idemF, map_mul, map_pow, FreeAlgebra.lift_ι_apply, value, Sum3.in₀,
        Sum3.in₁, Sum3.in₂, Sum.elim_inr, Sum.elim_inl, zero_mul]
      split_ifs <;> simp [(pow_eq_zero_of_two_le (k := k) h2).1, zero_pow (by omega : lam m (s.seq.1 hm.strand) ≠ 0)]
    · have h2 : 2 ≤ lam m (s.seq.1 hm.strand) := (Nat.le_succ 2).trans (hlam _ _)
      simp only [StendhalAlgebra.downF, StendhalAlgebra.upF, StendhalAlgebra.dotF,
        StendhalAlgebra.idemF, map_mul, map_pow, FreeAlgebra.lift_ι_apply, value, Sum3.in₀,
        Sum3.in₁, Sum3.in₂, Sum.elim_inr, Sum.elim_inl, zero_mul]
      split_ifs <;> simp [(pow_eq_zero_of_two_le (k := k) h2).1, zero_pow (by omega : lam m (s.seq.1 hm.strand) ≠ 0)]
    · simp [StendhalAlgebra.upF, value, Sum3.in₁, Sum3.in₂]
    · simp [StendhalAlgebra.downF, value, Sum3.in₂]
    · exact absurd (Subsingleton.elim _ _) hne
    · have h3 : 3 ≤ lam m (s.seq.1 (lo a)) := hlam _ _
      simp only [map_add, map_mul, map_sum, map_pow, StendhalAlgebra.upF, StendhalAlgebra.downF,
        StendhalAlgebra.crossF, StendhalAlgebra.idemF, StendhalAlgebra.dotF,
        FreeAlgebra.lift_ι_apply, value, Sum3.in₀, Sum3.in₁, Sum3.in₂, Sum.elim_inr, Sum.elim_inl,
        zero_mul, zero_add]
      refine (Finset.sum_eq_zero fun j hj => ?_).symm
      rw [Finset.mem_range] at hj
      by_cases hs : IsSeparated s
      · rw [if_pos hs, if_pos hs, if_pos hs, if_pos (hlo a).1,
          if_neg (by rw [(hlo a).2]; exact one_ne_zero)]
        by_cases hj2 : 2 ≤ j
        · rw [(pow_eq_zero_of_two_le hj2).1, mul_zero, zero_mul]
        · rw [zero_pow (by omega : lam m (s.seq.1 (lo a)) - 1 - j ≠ 0), mul_zero]
      · rw [if_neg hs, zero_mul, zero_mul]

/-- The representation of the algebra of local relations. -/
noncomputable def stendhalRep : StendhalAlgebra Q lam ν →ₐ[k] Matrix (Fin 2) (Fin 2) k :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k value, fun _ _ h => value_rel Q hν hlam h⟩

/-- The value on a generator. -/
theorem stendhalRep_gen (g : StendhalAlgebra.Gen lam ν) :
    stendhalRep Q hν hlam (StendhalAlgebra.mk Q lam (FreeAlgebra.ι k g)) = value g :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

/-- The representation: a violated arrangement has a black strand left of the first red one. -/
noncomputable def rep : TensorProductAlgebra Q lam ν →ₐ[k] Matrix (Fin 2) (Fin 2) k :=
  RingQuot.liftAlgHom k ⟨stendhalRep Q hν hlam, fun p q h => by
    obtain ⟨s, ⟨a, ha⟩, rfl, rfl⟩ := h
    have hs : ¬IsSeparated s := fun h => by have := ha 0; have := h.1; omega
    rw [map_zero]
    exact (stendhalRep_gen Q hν hlam _).trans (if_neg hs)⟩

/-- The value on a class. -/
theorem rep_mk (x : StendhalAlgebra Q lam ν) :
    rep Q hν hlam (TensorProductAlgebra.mk Q lam x) = stendhalRep Q hν hlam x :=
  RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _

end FoamCat.Webster.SeparatedRep
