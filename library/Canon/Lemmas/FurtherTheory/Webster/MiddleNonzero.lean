import Canon.Lemmas.FurtherTheory.Webster.Coinvariants
import Canon.Lemmas.FurtherTheory.Webster.MiddleStrands

/-!
# Strands of one colour between two red strands of large weight

For red strands of weight at least the number of the black strands, which have one colour, the
coinvariants are a module on which only the triple with all black strands between the red ones does
not act by zero. So this triple is not zero.

## Main results

* `FurtherTheory.Webster.idem_middle_ne_zero`: the triple is not zero.
-/

universe u v w

namespace FurtherTheory.Webster

open KLR
open KLRAlgebra (Seq lo hi)

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)
  {lam : Fin 2 → I → ℕ} {N : Multiset I} {i : I} (hN : ∀ x ∈ N, x = i) (t : StendhalTriple lam N)
  (h0 : (t.kappa 0 : ℕ) = 0) (h1 : (t.kappa 1 : ℕ) = Multiset.card N)
  {B : Type w} [Ring B] [Algebra k B] (ρ : KLRAlgebra Q N →ₐ[k] B)

open Classical in
/-- The values on the generating diagrams: only those of `t` act. -/
noncomputable def middleValue : StendhalAlgebra.Gen lam N → B :=
  StendhalAlgebra.genMap (fun s => if s = t then 1 else 0)
    (fun a s => if s = t then ρ (KLRAlgebra.dotSum Q a) else 0)
    (fun a s _ => if s = t then ρ (KLRAlgebra.crossSum Q a) else 0) (fun _ _ _ _ => 0)
    fun _ _ _ _ => 0

include hN h0 h1

/-- The values satisfy the local relations. -/
theorem middleValue_rel (hl : ∀ m, Multiset.card N ≤ lam m i)
    (hρ : ∀ a m, Multiset.card N ≤ m → ρ (KLRAlgebra.dotSum Q a ^ m) = 0)
    ⦃p q : FreeAlgebra k (StendhalAlgebra.Gen lam N)⦄ (h : StendhalAlgebra.Rel Q lam N p q) :
    FreeAlgebra.lift k (middleValue Q t ρ) p = FreeAlgebra.lift k (middleValue Q t ρ) q := by
  classical
  have hall : ∀ x ∈ N, ∀ y ∈ N, x = y := fun x hx y hy => (hN x hx).trans (hN y hy).symm
  have hlab : ∀ (s : StendhalTriple lam N) a b, s.seq a = s.seq b := fun s a b =>
    hall _ (s.seq.mem a) _ (s.seq.mem b)
  have hsw := swap_eq_of_forall_eq (lam := lam) hN
  have Fi : ∀ s : StendhalTriple lam N, FreeAlgebra.lift k (middleValue Q t ρ)
      (StendhalAlgebra.idemF s) = if s = t then 1 else 0 := fun s =>
    FreeAlgebra.lift_ι_apply _ _
  have Fd : ∀ a (s : StendhalTriple lam N), FreeAlgebra.lift k (middleValue Q t ρ)
      (StendhalAlgebra.dotF a s) = if s = t then ρ (KLRAlgebra.dotSum Q a) else 0 := fun a s =>
    FreeAlgebra.lift_ι_apply _ _
  have Fc : ∀ a (s : StendhalTriple lam N) h, FreeAlgebra.lift k (middleValue Q t ρ)
      (StendhalAlgebra.crossF a s h) = if s = t then ρ (KLRAlgebra.crossSum Q a) else 0 :=
    fun a s h => FreeAlgebra.lift_ι_apply _ _
  have Fu : ∀ {m : Fin 2} {s u : StendhalTriple lam N} (h : s.Step m u),
      FreeAlgebra.lift k (middleValue Q t ρ) (StendhalAlgebra.upF h) = 0 := fun h =>
    FreeAlgebra.lift_ι_apply _ _
  have Fn : ∀ {m : Fin 2} {s u : StendhalTriple lam N} (h : s.Step m u),
      FreeAlgebra.lift k (middleValue Q t ρ) (StendhalAlgebra.downF h) = 0 := fun h =>
    FreeAlgebra.lift_ι_apply _ _
  have hpow : ∀ a m, Multiset.card N ≤ m → ρ (KLRAlgebra.dotSum Q a) ^ m = 0 := fun a m hm => by
    rw [← map_pow, hρ a m hm]
  rcases h with h | h | h | h
  · rcases h with ⟨s, rfl, rfl⟩ | ⟨s, u, hsu, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨a, s, rfl, rfl⟩ |
      ⟨a, s, ha, rfl, rfl⟩ | ⟨m, s, u, hm, rfl, rfl⟩ | ⟨m, s, u, hm, rfl, rfl⟩
    · simp only [map_mul, Fi]
      split_ifs <;> simp
    · simp only [map_mul, map_zero, Fi]
      split_ifs with e1 e2 <;> first | exact absurd (e1.trans e2.symm) hsu | simp
    · rw [finsum_eq_sum_of_fintype, map_sum, map_one]
      simp only [Fi, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    · simp only [map_mul, Fi, Fd]
      split_ifs <;> simp
    · simp only [map_mul, Fi, Fc, hsw]
      split_ifs <;> simp
    · simp only [map_mul, Fu, mul_zero, zero_mul]
    · simp only [map_mul, Fn, mul_zero, zero_mul]
  · rcases h with ⟨a, b, s, rfl, rfl⟩ | ⟨a, b, s, ha, hb1, hb2, rfl, rfl⟩ |
      ⟨a, b, s, ha, hb, hab, hab1, hab2, rfl, rfl⟩ | ⟨b, m, s, u, hm, rfl, rfl⟩ |
      ⟨b, m, s, u, hm, rfl, rfl⟩ | ⟨a, m, s, u, hm, hm', hs, ht, rfl, rfl⟩ |
      ⟨a, m, s, u, hm, hm', hs, ht, rfl, rfl⟩ |
      ⟨m, m', s, u, u', v, e1, e2, e3, e4, hne, rfl, rfl⟩ |
      ⟨m, m', s, u, u', v, e1, e2, e3, e4, hne, rfl, rfl⟩ |
      ⟨m, m', s, u, u', v, e1, e2, e3, e4, hne, rfl, rfl⟩
    · simp only [map_mul, Fd]
      split_ifs
      · rw [← map_mul, KLRAlgebra.dotSum_comm, map_mul]
      · rfl
    · simp only [map_mul, Fd, Fc, hsw]
      split_ifs
      · rw [← map_mul, KLRAlgebra.crossSum_mul_dotSum_far Q hb1 hb2, map_mul]
      · simp
    · simp only [map_mul, Fc, hsw]
      split_ifs
      · have h2 : (a : ℕ) ≠ b := fun h => hab (Fin.ext h)
        have h3 : (a : ℕ) + 1 ≠ b := fun h => hab1 (Fin.ext h)
        have h4 : (b : ℕ) + 1 ≠ a := fun h => hab2 (Fin.ext h)
        rw [← map_mul, ← map_mul]
        rcases lt_or_gt_of_ne h2 with h | h
        · rw [KLRAlgebra.crossSum_comm_far Q (show (a : ℕ) + 1 < b by omega)]
        · rw [KLRAlgebra.crossSum_comm_far Q (show (b : ℕ) + 1 < a by omega)]
      · rfl
    all_goals simp only [map_mul, Fu, Fn, mul_zero, zero_mul]
  · rcases h with ⟨a, s, ha, hne, -⟩ | ⟨a, s, ha, hne, -⟩ | ⟨a, s, ha, -, rfl, rfl⟩ |
      ⟨a, s, ha, -, rfl, rfl⟩ | ⟨a, s, ha, -, rfl, rfl⟩ | ⟨a, s, ha, hne, -⟩ |
      ⟨a, b, s, ha, hb, hab, -, rfl, rfl⟩ | ⟨a, b, s, ha, hb, hab, -, hne, -⟩
    · exact absurd (hlab s _ _) hne
    · exact absurd (hlab s _ _) hne
    · simp only [map_mul, map_add, Fd, Fc, Fi]
      split_ifs
      · rw [← map_mul, KLRAlgebra.crossSum_mul_dotSum_lo_of_forall_eq Q hall, map_add, map_mul,
          map_one]
      · simp
    · simp only [map_mul, map_add, Fd, Fc, Fi]
      split_ifs
      · rw [← map_mul, ← map_mul, KLRAlgebra.dotSum_mul_crossSum_lo_of_forall_eq Q hall, map_add,
          map_one]
      · simp
    · simp only [map_mul, map_zero, Fc, hsw]
      split_ifs
      · rw [← map_mul, KLRAlgebra.crossSum_sq_of_forall_eq Q hall, map_zero]
      · simp
    · exact absurd (hlab s _ _) hne
    · simp only [map_mul, Fc, hsw]
      split_ifs
      · have hab' : b.1 = a.1 + 1 := (congrArg Fin.val hab).symm
        rw [← map_mul, ← map_mul, KLRAlgebra.crossSum_braid_of_forall_eq Q hall hab', map_mul,
          map_mul]
      · rfl
    · exact absurd (hlab s _ _) hne
  · rcases h with ⟨m, s, u, hm, rfl, rfl⟩ | ⟨m, s, u, hm, rfl, rfl⟩ |
      ⟨a, m, s, u, v, e1, e2, e3, e4, hs, hu, -, rfl, rfl⟩ |
      ⟨a, m, s, u, v, e1, e2, e3, e4, hs, hu, -, rfl, rfl⟩ |
      ⟨a, m, r, s, u, e1, e2, e3, e4, hr, ht, -, hne, -⟩ |
      ⟨a, m, r, s, u, e1, e2, e3, e4, hr, ht, -, -, rfl, rfl⟩
    · simp only [map_mul, map_pow, Fn, Fd, Fi, zero_mul]
      split_ifs
      · rw [hN _ (s.seq.mem _), hpow _ _ (hl m), zero_mul]
      · rw [mul_zero]
    · simp only [map_mul, map_pow, Fu, Fd, Fi, zero_mul]
      split_ifs
      · rw [hN _ (s.seq.mem _), hpow _ _ (hl m), zero_mul]
      · rw [mul_zero]
    · simp only [map_mul, Fu, mul_zero, zero_mul]
    · simp only [map_mul, Fn, mul_zero, zero_mul]
    · exact absurd (hlab s _ _) hne
    · have hs : s ≠ t := by
        rintro rfl
        have h2 := e1.kappa_eq
        have h3 := e2.kappa_eq
        have h4 := (u.kappa m).isLt
        obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
        · omega
        · omega
      simp only [map_mul, map_add, map_sum, map_pow, Fu, Fn, Fi, if_neg hs, zero_mul, mul_zero,
        Finset.sum_const_zero, add_zero]

/-- **The triple with all strands between the red ones is not zero** if the red strands have weight
at least the number of strands. -/
theorem idem_middle_ne_zero [Nontrivial k] (hl : ∀ m, Multiset.card N ≤ lam m i) :
    TensorProductAlgebra.idem Q lam t ≠ 0 := by
  classical
  obtain ⟨V, _, _, ρ, _, hρ⟩ := exists_nilHecke_representation Q (ν := N)
    fun x hx y hy => (hN x hx).trans (hN y hy).symm
  let f := StendhalAlgebra.lift Q lam (middleValue Q t ρ) (middleValue_rel Q hN t h0 h1 ρ hl hρ)
  have hf : ∀ s, f (StendhalAlgebra.idem Q lam s) = if s = t then 1 else 0 := fun s =>
    StendhalAlgebra.lift_idem Q lam _ _ s
  let F := TensorProductAlgebra.lift Q lam f fun s hs => (hf s).trans (if_neg fun e => by
    obtain ⟨a, ha⟩ := hs
    have := ha 0
    rw [e] at this
    omega)
  intro h
  have h2 : F (TensorProductAlgebra.idem Q lam t) = 1 :=
    (TensorProductAlgebra.lift_mk Q lam f _ _).trans ((hf t).trans (if_pos rfl))
  rw [h, map_zero] at h2
  exact zero_ne_one h2

end FurtherTheory.Webster
