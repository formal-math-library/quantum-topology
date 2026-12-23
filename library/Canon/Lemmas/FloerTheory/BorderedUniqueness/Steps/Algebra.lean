/-
Chain maps of matrix complexes whose cone has a matching are homotopy equivalences.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.SplitQuotient
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Fintype.Order
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Order.RelClasses

/-!
# Equivalences from matchings

Over the field with two elements let the basis of the cone of a chain map be divided into pairs
such that the entry at each pair is one and the other entries from sources to targets have no
cycle.  Then the part of the cone from sources to targets is invertible and its inverse contracts
the cone, so the chain map is a homotopy equivalence; if it respects idempotents, within them.
The map of a small move is matched like this by the nearest generators and the pairs born.

## Main results

* `FloerTheory.BorderedUniqueness.isUnit_of_acyclic`: triangular matrices with units are units.
* `FloerTheory.BorderedUniqueness.isMatrixEquivalence_of_matching`: the criterion.
* `FloerTheory.BorderedUniqueness.isMatrixEquivalence_of_bijection`: generators matched one to one.
* `FloerTheory.BorderedUniqueness.isMatrixEquivalence_of_birth`,
  `FloerTheory.BorderedUniqueness.isMatrixEquivalence_of_death`: with pairs born or dying.
-/

namespace FloerTheory.BorderedUniqueness

open Matrix

variable {A B P E : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype P]
  [DecidableEq P] [Fintype E] [DecidableEq E]

/-- **Triangular matrices with ones on the diagonal are units.** -/
theorem isUnit_of_acyclic {T : Matrix P P (ZMod 2)} (one : ∀ p, T p p ≠ 0)
    (acyclic : ∀ p, ¬ Relation.TransGen (fun p q => p ≠ q ∧ T p q ≠ 0) p p) : IsUnit T := by
  set r : P → P → Prop := fun p q => p ≠ q ∧ T p q ≠ 0
  have : IsTrans P (Relation.TransGen r) := ⟨fun _ _ _ => Relation.TransGen.trans⟩
  have : Std.Irrefl (Relation.TransGen r) := ⟨acyclic⟩
  have hwf : WellFounded (Relation.TransGen r) := Finite.wellFounded_of_trans_of_irrefl _
  have hker : ∀ c : P → ZMod 2, c ᵥ* T = 0 → c = 0 := fun c hc => funext fun q => by
    induction q using hwf.induction with
    | h q ih =>
      have h := congrFun hc q
      rw [Matrix.vecMul, dotProduct, Finset.sum_eq_single q (fun p _ hpq => ?_)
        fun h => absurd (Finset.mem_univ q) h] at h
      · rw [(by decide : ∀ z : ZMod 2, z ≠ 0 → z = 1) _ (one q), mul_one] at h
        exact h
      · by_cases hT : T p q = 0
        · rw [hT, mul_zero]
        · rw [ih p (Relation.TransGen.single ⟨hpq, hT⟩), Pi.zero_apply, zero_mul]
  have hinj : Function.Injective fun c : P → ZMod 2 => c ᵥ* T := fun c c' h =>
    sub_eq_zero.1 (hker _ (by rw [Matrix.sub_vecMul]; exact sub_eq_zero.2 h))
  obtain ⟨S, hS⟩ := Matrix.vecMul_surjective_iff_exists_left_inverse.1
    (Finite.injective_iff_surjective.1 hinj)
  exact ⟨⟨T, S, mul_eq_one_comm.1 hS, hS⟩, rfl⟩

/-- A complex matched from sources to targets is contracted by the inverse of that part. -/
theorem exists_contraction_of_matching {C : Matrix A A (ZMod 2)} (hC : C * C = 0)
    (e : P ⊕ P ≃ A) (one : ∀ p, C (e (.inl p)) (e (.inr p)) ≠ 0)
    (acyclic : ∀ p, ¬ Relation.TransGen
      (fun p q => p ≠ q ∧ C (e (.inl p)) (e (.inr q)) ≠ 0) p p) :
    ∃ H : Matrix A A (ZMod 2), C * H + H * C = 1 := by
  obtain ⟨a, b, c, g, hD⟩ : ∃ a b c g, C.submatrix e e = fromBlocks a b c g :=
    ⟨_, _, _, _, (fromBlocks_toBlocks _).symm⟩
  have hb : IsUnit b := by
    have hb : ∀ p q, b p q = C (e (.inl p)) (e (.inr q)) := fun p q => by
      rw [← submatrix_apply (A := C), hD, fromBlocks_apply₁₂]
    exact isUnit_of_acyclic (fun p => by rw [hb]; exact one p) fun p => by
      simpa only [hb] using acyclic p
  obtain ⟨u, rfl⟩ := hb
  have hab : a * u + u * g = 0 := by
    have h := congrArg (fun M => M.submatrix e e) hC
    rw [← submatrix_mul_equiv C C e e e, hD, fromBlocks_multiply, submatrix_zero] at h
    exact congrArg toBlocks₁₂ h
  have hga : g * (↑u⁻¹ : Matrix P P (ZMod 2)) + (↑u⁻¹ : Matrix P P (ZMod 2)) * a = 0 := by
    have h := congrArg (fun M : Matrix P P (ZMod 2) =>
      (↑u⁻¹ : Matrix P P (ZMod 2)) * M * (↑u⁻¹ : Matrix P P (ZMod 2))) hab
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_assoc,
      u.mul_inv, u.inv_mul_cancel_left, Matrix.mul_one] at h
    rw [add_comm]
    exact h
  refine ⟨(fromBlocks (0 : Matrix P P (ZMod 2)) 0 (↑u⁻¹) 0).submatrix e.symm e.symm,
    (reindex e.symm e.symm).injective ?_⟩
  simp only [reindex_apply, Equiv.symm_symm, submatrix_add, Pi.add_apply, submatrix_one_equiv,
    ← submatrix_mul_equiv _ _ e e e, submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id, hD,
    fromBlocks_multiply, fromBlocks_add, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    u.mul_inv, u.inv_mul, hga, fromBlocks_one]

variable {s : A → ZMod 2} {t : B → ZMod 2} {dA : Matrix A A (ZMod 2)} {dB : Matrix B B (ZMod 2)}
  {M : Matrix A B (ZMod 2)}

/-- **The criterion.**  A chain map within the idempotents whose cone is matched by ones without
cycles is a homotopy equivalence within them. -/
theorem isMatrixEquivalence_of_matching (hs : IsIdemCompatible s s dA)
    (ht : IsIdemCompatible t t dB) (hM : IsIdemCompatible s t M) (hA : dA * dA = 0)
    (hB : dB * dB = 0) (hcomm : dA * M = M * dB) (e : P ⊕ P ≃ A ⊕ B)
    (one : ∀ p, fromBlocks dA M 0 dB (e (.inl p)) (e (.inr p)) ≠ 0)
    (acyclic : ∀ p, ¬ Relation.TransGen
      (fun p q => p ≠ q ∧ fromBlocks dA M 0 dB (e (.inl p)) (e (.inr q)) ≠ 0) p p) :
    IsMatrixEquivalence s dA t dB M := by
  obtain ⟨C, hC⟩ : ∃ C, C = fromBlocks dA M 0 dB := ⟨_, rfl⟩
  have hCC : C * C = 0 := by
    have h2 : M * dB + M * dB = 0 := by
      ext x y
      exact CharTwo.add_self_eq_zero _
    simp [hC, fromBlocks_multiply, hA, hB, hcomm, h2]
  obtain ⟨H, hH⟩ := exists_contraction_of_matching hCC e (by rwa [hC]) (by rwa [hC])
  set u := Sum.elim s t with hu
  have hCu : IsIdemCompatible u u C := by
    rw [hC]
    rintro (x | x) (y | y) hxy
    · exact hs x y hxy
    · exact hM x y hxy
    · rfl
    · exact ht x y hxy
  obtain ⟨H', hH'u, hH'⟩ : ∃ H' : Matrix (A ⊕ B) (A ⊕ B) (ZMod 2), IsIdemCompatible u u H' ∧
      C * H' + H' * C = 1 := by
    refine ⟨fun x y => if u x = u y then H x y else 0, fun x y hxy => if_neg hxy, ?_⟩
    ext x y
    by_cases hxy : u x = u y
    · rw [← hH]
      simp only [Matrix.add_apply, Matrix.mul_apply]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun z _ => ?_)
        (Finset.sum_congr rfl fun z _ => ?_)
      · beta_reduce
        by_cases hz : u x = u z
        · rw [if_pos (hz.symm.trans hxy)]
        · rw [hCu x z hz, zero_mul, zero_mul]
      · beta_reduce
        by_cases hz : u z = u y
        · rw [if_pos (hxy.trans hz.symm)]
        · rw [hCu z y hz, mul_zero, mul_zero]
    · rw [one_apply_ne (fun h => hxy (congrArg u h))]
      simp only [Matrix.add_apply]
      refine add_eq_zero_iff_eq_neg.2 ((Finset.sum_eq_zero fun z _ => ?_).trans
        (neg_eq_zero.2 (Finset.sum_eq_zero fun z _ => ?_)).symm)
      · beta_reduce
        by_cases hz : u x = u z
        · rw [if_neg (fun h => hxy (hz.trans h)), mul_zero]
        · rw [hCu x z hz, zero_mul]
      · beta_reduce
        by_cases hz : u z = u y
        · rw [if_neg (fun h => hxy (h.trans hz)), zero_mul]
        · rw [hCu z y hz, mul_zero]
  obtain ⟨h, v, K, k, rfl⟩ : ∃ h v K k, H' = fromBlocks h v K k :=
    ⟨_, _, _, _, (fromBlocks_toBlocks _).symm⟩
  rw [hC, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_add, ← fromBlocks_one,
    fromBlocks_inj] at hH'
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add] at hH'
  obtain ⟨h₁, -, h₃, h₄⟩ := hH'
  refine ⟨hM, hcomm, K, h, k, fun x y => hH'u (.inr x) (.inl y), fun x y => hH'u (.inl x) (.inl y),
    fun x y => hH'u (.inr x) (.inr y), ?_, ?_, ?_⟩
  · ext x y
    exact CharTwo.add_eq_zero.1 (congrFun (congrFun h₃ x) y)
  · rw [← h₁]
    ext x y
    simp only [Matrix.add_apply]
    ring_nf
    simp [show (2 : ZMod 2) = 0 from rfl]
  · rw [← h₄]
    ext x y
    simp only [Matrix.add_apply]
    ring_nf
    simp [show (2 : ZMod 2) = 0 from rfl]

/-- Generators matched one to one. -/
theorem isMatrixEquivalence_of_bijection (hs : IsIdemCompatible s s dA)
    (ht : IsIdemCompatible t t dB) (hM : IsIdemCompatible s t M) (hA : dA * dA = 0)
    (hB : dB * dB = 0) (hcomm : dA * M = M * dB) (σ : A ≃ B) (one : ∀ a, M a (σ a) ≠ 0)
    (acyclic : ∀ a, ¬ Relation.TransGen (fun a b => a ≠ b ∧ M a (σ b) ≠ 0) a a) :
    IsMatrixEquivalence s dA t dB M :=
  isMatrixEquivalence_of_matching hs ht hM hA hB hcomm
    (Equiv.sumCongr (Equiv.refl A) σ) (fun a => by simpa using one a)
    (fun a => by simpa using acyclic a)

/-- Generators matched one to one and pairs born. -/
theorem isMatrixEquivalence_of_birth (hs : IsIdemCompatible s s dA)
    (ht : IsIdemCompatible t t dB) (hM : IsIdemCompatible s t M) (hA : dA * dA = 0)
    (hB : dB * dB = 0) (hcomm : dA * M = M * dB) (σ : A ⊕ (E ⊕ E) ≃ B)
    (one : ∀ a, M a (σ (.inl a)) ≠ 0)
    (born : ∀ i, dB (σ (.inr (.inl i))) (σ (.inr (.inr i))) ≠ 0)
    (acyclic : ∀ p : A ⊕ E, ¬ Relation.TransGen (fun p q => p ≠ q ∧
      Sum.elim M (fun i => dB (σ (.inr (.inl i)))) p (σ (Sum.map id Sum.inr q)) ≠ 0) p p) :
    IsMatrixEquivalence s dA t dB M := by
  let g : (A ⊕ E) ⊕ (A ⊕ E) → A ⊕ B := Sum.elim
    (Sum.elim Sum.inl fun i => .inr (σ (.inr (.inl i)))) fun q => .inr (σ (Sum.map id Sum.inr q))
  have hg : Function.Bijective g := by
    refine ⟨?_, ?_⟩
    · rintro ((x | i) | (x | i)) ((y | j) | (y | j)) h <;> simp_all [g]
    · rintro (x | y)
      · exact ⟨.inl (.inl x), rfl⟩
      · obtain ⟨x | i | i, rfl⟩ := σ.surjective y
        · exact ⟨.inr (.inl x), rfl⟩
        · exact ⟨.inl (.inr i), rfl⟩
        · exact ⟨.inr (.inr i), rfl⟩
  have key : ∀ p q, fromBlocks dA M 0 dB (g (.inl p)) (g (.inr q)) =
      Sum.elim M (fun i => dB (σ (.inr (.inl i)))) p (σ (Sum.map id Sum.inr q)) := fun p q => by
    rcases p with x | i <;> rfl
  refine isMatrixEquivalence_of_matching hs ht hM hA hB hcomm (Equiv.ofBijective g hg)
    (fun p => ?_) fun p => ?_
  · rw [Equiv.ofBijective_apply, Equiv.ofBijective_apply, key]
    rcases p with x | i
    exacts [one x, born i]
  · simpa only [Equiv.ofBijective_apply, key] using acyclic p

/-- Generators matched one to one and pairs dying. -/
theorem isMatrixEquivalence_of_death (hs : IsIdemCompatible s s dA)
    (ht : IsIdemCompatible t t dB) (hM : IsIdemCompatible s t M) (hA : dA * dA = 0)
    (hB : dB * dB = 0) (hcomm : dA * M = M * dB) (σ : A ≃ B ⊕ (E ⊕ E))
    (one : ∀ b, M (σ.symm (.inl b)) b ≠ 0)
    (dead : ∀ i, dA (σ.symm (.inr (.inl i))) (σ.symm (.inr (.inr i))) ≠ 0)
    (acyclic : ∀ p : B ⊕ E, ¬ Relation.TransGen (fun p q => p ≠ q ∧
      Sum.elim (fun b => M (σ.symm (Sum.map id Sum.inl p)) b)
        (fun i => dA (σ.symm (Sum.map id Sum.inl p)) (σ.symm (.inr (.inr i)))) q ≠ 0) p p) :
    IsMatrixEquivalence s dA t dB M := by
  let g : (B ⊕ E) ⊕ (B ⊕ E) → A ⊕ B := Sum.elim
    (fun p => .inl (σ.symm (Sum.map id Sum.inl p)))
    (Sum.elim Sum.inr fun i => .inl (σ.symm (.inr (.inr i))))
  have hg : Function.Bijective g := by
    refine ⟨?_, ?_⟩
    · rintro ((x | i) | (x | i)) ((y | j) | (y | j)) h <;> simp_all [g]
    · rintro (x | y)
      · obtain ⟨z | i | i, rfl⟩ := σ.symm.surjective x
        · exact ⟨.inl (.inl z), rfl⟩
        · exact ⟨.inl (.inr i), rfl⟩
        · exact ⟨.inr (.inr i), rfl⟩
      · exact ⟨.inr (.inl y), rfl⟩
  have key : ∀ p q, fromBlocks dA M 0 dB (g (.inl p)) (g (.inr q)) =
      Sum.elim (fun b => M (σ.symm (Sum.map id Sum.inl p)) b)
        (fun i => dA (σ.symm (Sum.map id Sum.inl p)) (σ.symm (.inr (.inr i)))) q := fun p q => by
    rcases q with x | i <;> rfl
  refine isMatrixEquivalence_of_matching hs ht hM hA hB hcomm (Equiv.ofBijective g hg)
    (fun p => ?_) fun p => ?_
  · rw [Equiv.ofBijective_apply, Equiv.ofBijective_apply, key]
    rcases p with x | i
    exacts [one x, dead i]
  · simpa only [Equiv.ofBijective_apply, key] using acyclic p

end FloerTheory.BorderedUniqueness
