import Canon.Lemmas.LieSuper.Classical
import Canon.Lemmas.LieSuper.SpecialLinear
import Mathlib.Algebra.Lie.Classical

/-!
# The queer Lie superalgebra `psq(3)`

The Lie superalgebra `psq(3)`, written `Q(2)` in Kac's classification, on the pairs `(A, B)` of
`3 × 3` matrices of trace zero over a field `F` of characteristic zero, the matrix `A` being even
and `B` odd, with the bracket

`[(A, B), (A', B')] = ([A, A'] + B B' + B' B - (2/3) tr(B B') 1, [A, B'] + [B, A'])`.

* `LieSuperalgebraB.psq`: the Lie superalgebra, an instance of `LieSuperalgebraB.ofPairing`.
* `LieSuperalgebraB.psq_isSimple`: it is simple.
* `LieSuperalgebraB.finrank_psq`: its dimension is `16`.
* `LieSuperalgebraB.psq_part_one_ne_bot`: its odd part is not zero.
-/

namespace LieSuperalgebraB

open Matrix LieAlgebra.SpecialLinear

attribute [local instance 100] LieRing.ofAssociativeRing

variable (F : Type*) [Field F]

/-- The adjoint action of the Lie algebra of the `3 × 3` matrices of trace zero on itself, as a
bilinear map. -/
def psqAct : sl (Fin 3) F →ₗ[F] sl (Fin 3) F →ₗ[F] sl (Fin 3) F :=
  LinearMap.mk₂ F (fun a m => ⁅a, m⁆) (fun a b m => add_lie a b m) (fun c a m => smul_lie c a m)
    (fun a m n => lie_add a m n) (fun c a m => lie_smul c a m)

/-- The formula for `psqAct`. -/
theorem psqAct_apply (a m : sl (Fin 3) F) : psqAct F a m = ⁅a, m⁆ :=
  rfl

variable [CharZero F]

/-- The anticommutator of two `3 × 3` matrices minus two thirds of the trace of their product has
trace zero. -/
theorem trace_anticomm_sub (B B' : Matrix (Fin 3) (Fin 3) F) :
    Matrix.trace (B * B' + B' * B -
      ((2 / 3 : F) * Matrix.trace (B * B')) • (1 : Matrix (Fin 3) (Fin 3) F)) = 0 := by
  rw [trace_sub, trace_add, trace_smul, trace_one, Fintype.card_fin, trace_mul_comm B' B,
    smul_eq_mul]
  push_cast
  ring

/-- The pairing of `psq(3)`: the anticommutator of two matrices of trace zero, made of trace zero
by subtracting a scalar matrix. -/
def psqPairing : sl (Fin 3) F →ₗ[F] sl (Fin 3) F →ₗ[F] sl (Fin 3) F :=
  LinearMap.mk₂ F
    (fun B B' => ⟨B.1 * B'.1 + B'.1 * B.1 -
      ((2 / 3 : F) * Matrix.trace (B.1 * B'.1)) • (1 : Matrix (Fin 3) (Fin 3) F),
      trace_anticomm_sub F B.1 B'.1⟩)
    (fun B₁ B₂ B' => by
      refine Subtype.ext ?_
      simp only [AddMemClass.coe_add, Matrix.add_mul, trace_add, mul_add,
        add_smul]
      abel)
    (fun c B B' => by
      refine Subtype.ext ?_
      simp only [SetLike.val_smul, Matrix.smul_mul, Matrix.mul_smul, trace_smul,
        smul_eq_mul, smul_add, smul_sub, smul_smul]
      congr 2
      ring)
    (fun B B₁ B₂ => by
      refine Subtype.ext ?_
      simp only [AddMemClass.coe_add, Matrix.add_mul, trace_add, mul_add,
        add_smul]
      abel)
    (fun c B B' => by
      refine Subtype.ext ?_
      simp only [SetLike.val_smul, Matrix.smul_mul, Matrix.mul_smul, trace_smul,
        smul_eq_mul, smul_add, smul_sub, smul_smul]
      congr 2
      ring)

/-- The formula for `psqPairing`. -/
theorem psqPairing_coe (B B' : sl (Fin 3) F) :
    (psqPairing F B B' : Matrix (Fin 3) (Fin 3) F) = B.1 * B'.1 + B'.1 * B.1 -
      ((2 / 3 : F) * Matrix.trace (B.1 * B'.1)) • (1 : Matrix (Fin 3) (Fin 3) F) :=
  rfl

/-- The Lie superalgebra `psq(3)` on the pairs `(A, B)` of `3 × 3` matrices of trace zero, with
`A` even and `B` odd and the bracket
`[(A, B), (A', B')] = ([A, A'] + B B' + B' B - (2/3) tr(B B') 1, [A, B'] + [B, A'])`. -/
def psq : LieSuperalgebraB F (sl (Fin 3) F × sl (Fin 3) F) :=
  ofPairing (psqAct F) (psqPairing F)
    (fun a b m => by
      simp only [psqAct_apply]
      exact lie_lie a b m ▸ by abel)
    (fun m n => by
      refine Subtype.ext ?_
      rw [psqPairing_coe, psqPairing_coe, trace_mul_comm n.1 m.1, add_comm])
    (fun a m n => by
      refine Subtype.ext ?_
      simp only [psqAct_apply, sl_bracket, AddMemClass.coe_add, psqPairing_coe]
      have ht : Matrix.trace ((a.1 * m.1 - m.1 * a.1) * n.1) +
          Matrix.trace (m.1 * (a.1 * n.1 - n.1 * a.1)) = 0 := by
        rw [Matrix.sub_mul, Matrix.mul_sub, trace_sub, trace_sub, Matrix.mul_assoc a.1 m.1 n.1,
          Matrix.mul_assoc m.1 a.1 n.1, trace_mul_comm a.1 (m.1 * n.1),
          Matrix.mul_assoc m.1 n.1 a.1]
        ring
      have hc : (2 / 3 : F) * Matrix.trace (m.1 * (a.1 * n.1 - n.1 * a.1)) =
          -((2 / 3 : F) * Matrix.trace ((a.1 * m.1 - m.1 * a.1) * n.1)) := by
        linear_combination (2 / 3 : F) * ht
      rw [hc, neg_smul]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
      abel)
    (fun l m n => by
      refine Subtype.ext ?_
      simp only [psqAct_apply, sl_bracket, AddMemClass.coe_add, psqPairing_coe,
        ZeroMemClass.coe_zero, Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
      abel)

/-- The bracket of `psq(3)`. -/
theorem psq_bracket (x y : sl (Fin 3) F × sl (Fin 3) F) :
    (psq F).bracket x y = (⁅x.1, y.1⁆ + psqPairing F x.2 y.2, ⁅x.1, y.2⁆ - ⁅y.1, x.2⁆) :=
  rfl

/-- The even elements of `psq(3)` are the pairs `(A, 0)`. -/
theorem mem_psq_part_zero {x : sl (Fin 3) F × sl (Fin 3) F} : x ∈ (psq F).part 0 ↔ x.2 = 0 :=
  mem_pairingPart_zero

/-- The odd elements of `psq(3)` are the pairs `(0, B)`. -/
theorem mem_psq_part_one {x : sl (Fin 3) F × sl (Fin 3) F} : x ∈ (psq F).part 1 ↔ x.1 = 0 :=
  mem_pairingPart_one

/-- A subspace of the `3 × 3` matrices of trace zero that is stable under the brackets with all
of them is zero or everything. -/
theorem eq_bot_or_eq_top_of_lie_mem (N : Submodule F (sl (Fin 3) F))
    (hN : ∀ a n : sl (Fin 3) F, n ∈ N → ⁅a, n⁆ ∈ N) : N = ⊥ ∨ N = ⊤ := by
  by_cases hbot : N = ⊥
  · exact Or.inl hbot
  right
  have hJ : ∀ (i j : ZMod 2) (X Y : Matrix (Fin 3) (Fin 3) F),
      X ∈ LinearMap.ker (Matrix.traceLinearMap (Fin 3) F F) →
      X ∈ parityPart (R := F) (fun _ : Fin 3 => (0 : ZMod 2)) i →
      Y ∈ N.map ((sl (Fin 3) F).incl : sl (Fin 3) F →ₗ[F] Matrix (Fin 3) (Fin 3) F) →
      Y ∈ parityPart (R := F) (fun _ : Fin 3 => (0 : ZMod 2)) j →
      X * Y - (-1 : F) ^ (i.val * j.val) • (Y * X) -
        (Matrix.trace (X * Y - (-1 : F) ^ (i.val * j.val) • (Y * X)) * (0 : F)) •
          (1 : Matrix (Fin 3) (Fin 3) F) ∈
        N.map ((sl (Fin 3) F).incl : sl (Fin 3) F →ₗ[F] Matrix (Fin 3) (Fin 3) F) := by
    intro i j X Y hX hXi hY hYj
    rw [mul_zero, zero_smul, sub_zero]
    obtain ⟨n, hn, rfl⟩ := hY
    rcases ZMod.two_eq_zero_or_one i with rfl | rfl
    · simp only [ZMod.val_zero, zero_mul, pow_zero, one_smul]
      exact ⟨⁅(⟨X, hX⟩ : sl (Fin 3) F), n⁆, hN _ _ hn, rfl⟩
    · have hX0 : X = 0 := by
        ext a b
        exact hXi a b (show (0 : ZMod 2) + 0 ≠ 1 by decide)
      simp [hX0]
  have hV : ∀ a b : Fin 3, a ≠ b →
      single a b (1 : F) ∈ LinearMap.ker (Matrix.traceLinearMap (Fin 3) F F) :=
    fun a b hab => single_mem_ker_trace hab
  have hs : ∀ t : F, t • (1 : Matrix (Fin 3) (Fin 3) F) ∈
      N.map ((sl (Fin 3) F).incl : sl (Fin 3) F →ₗ[F] Matrix (Fin 3) (Fin 3) F) → t = 0 := by
    rintro t ⟨n, -, hn⟩
    have htr : Matrix.trace (t • (1 : Matrix (Fin 3) (Fin 3) F)) = 0 := by
      rw [← hn]
      exact n.2
    rw [trace_smul, trace_one, Fintype.card_fin, smul_eq_mul] at htr
    exact (mul_eq_zero.1 htr).resolve_right (by norm_num)
  obtain ⟨n₀, hn₀, hne⟩ := (Submodule.ne_bot_iff N).1 hbot
  obtain ⟨a, b, hab, hsingle⟩ := exists_single_mem_of_stable hJ hV hs (T := n₀.1)
    ⟨n₀, hn₀, rfl⟩ (fun _ _ h => absurd (add_zero (0 : ZMod 2)) h)
    (fun h => hne (Subtype.ext h))
  have hall := single_mem_of_stable hJ hV (fun _ _ _ => Or.inr rfl) hab hsingle
  have hdiag : ∀ i j : Fin 3, (-1 : F) ^ ((fun _ : Fin 3 => (0 : ZMod 2)) i).val •
      single i i (1 : F) - (-1 : F) ^ ((fun _ : Fin 3 => (0 : ZMod 2)) j).val •
        single j j (1 : F) ∈
      N.map ((sl (Fin 3) F).incl : sl (Fin 3) F →ₗ[F] Matrix (Fin 3) (Fin 3) F) := by
    intro i j
    simp only [ZMod.val_zero, pow_zero, one_smul]
    by_cases hij : i = j
    · rw [hij, sub_self]
      exact Submodule.zero_mem _
    · exact single_sub_single_mem_of_stable hJ hV hall hij rfl
  refine eq_top_iff.2 fun x _ => ?_
  have hx : x.1 ∈ LinearMap.ker
      (supertrace (R := F) (fun _ : Fin 3 => (0 : ZMod 2))) := by
    rw [LinearMap.mem_ker, supertrace_apply]
    have h0 : Matrix.trace x.1 = 0 := x.2
    simpa [Matrix.trace] using h0
  obtain ⟨n, hn, hnx⟩ := mem_of_single_mem_of_supertrace _ hall hdiag hx
  have : n = x := Subtype.ext hnx
  rwa [← this]

/-- The Lie superalgebra `psq(3)` is simple. -/
theorem psq_isSimple : (psq F).IsSimple := by
  have hE : ∀ a b : Fin 3, a ≠ b → Matrix.trace (single a b (1 : F)) = 0 :=
    fun a b hab => trace_single_eq_of_ne _ _ _ hab
  have hef : ⁅(⟨single 0 1 1, hE 0 1 (by decide)⟩ : sl (Fin 3) F),
      (⟨single 1 0 1, hE 1 0 (by decide)⟩ : sl (Fin 3) F)⁆ ≠ 0 := by
    intro h
    have h00 := congrFun (congrFun ((sl_bracket _ _ _ _).symm.trans (congrArg Subtype.val h)) 0) 0
    simp at h00
  have hP : psqPairing F (⟨single 0 1 1, hE 0 1 (by decide)⟩ : sl (Fin 3) F)
      (⟨single 1 0 1, hE 1 0 (by decide)⟩ : sl (Fin 3) F) ≠ 0 := by
    intro h
    have h22 := congrFun (congrFun (congrArg Subtype.val h) 2) 2
    simp [psqPairing_coe] at h22
  refine ofPairing_isSimple _ _ _ _ ⟨(⟨single 0 1 1, hE 0 1 (by decide)⟩, 0),
    (⟨single 1 0 1, hE 1 0 (by decide)⟩, 0), fun h => hef ?_⟩ ?_
  · rw [pairingBracket_apply] at h
    simpa using congrArg Prod.fst h
  · intro J N hJ hN hPN hJM
    rcases eq_bot_or_eq_top_of_lie_mem F J hJ with rfl | rfl <;>
      rcases eq_bot_or_eq_top_of_lie_mem F N hN with rfl | rfl
    · exact Or.inl ⟨rfl, rfl⟩
    · exact absurd ((Submodule.mem_bot F).1 (hPN _ _ Submodule.mem_top)) hP
    · exact absurd ((Submodule.mem_bot F).1 (hJM _ _ Submodule.mem_top)) hef
    · exact Or.inr ⟨rfl, rfl⟩

omit [CharZero F] in
/-- The `3 × 3` matrices of trace zero form a space of dimension `8`. -/
theorem finrank_sl_three : Module.finrank F (sl (Fin 3) F) = 8 := by
  have h := LinearMap.finrank_range_add_finrank_ker (Matrix.traceLinearMap (Fin 3) F F)
  have hr : LinearMap.range (Matrix.traceLinearMap (Fin 3) F F) = ⊤ := by
    refine LinearMap.range_eq_top.2 fun t => ⟨single 0 0 t, ?_⟩
    simp
  rw [hr, finrank_top, Module.finrank_self, Module.finrank_matrix] at h
  simp only [Fintype.card_fin, Module.finrank_self] at h
  have h' : Module.finrank F (LinearMap.ker (Matrix.traceLinearMap (Fin 3) F F)) = 8 := by omega
  exact h'

omit [CharZero F] in
/-- The dimension of `psq(3)` is `16`. -/
theorem finrank_psq : Module.finrank F (sl (Fin 3) F × sl (Fin 3) F) = 16 := by
  rw [Module.finrank_prod, finrank_sl_three]

/-- The odd part of `psq(3)` is not zero. -/
theorem psq_part_one_ne_bot : (psq F).part 1 ≠ ⊥ := by
  intro h
  have hmem : ((0 : sl (Fin 3) F), (⟨single 0 1 1,
      trace_single_eq_of_ne (0 : Fin 3) 1 (1 : F) (by decide)⟩ : sl (Fin 3) F)) ∈ (psq F).part 1 :=
    (mem_psq_part_one F).2 rfl
  rw [h, Submodule.mem_bot] at hmem
  have h01 := congrFun (congrFun (congrArg (fun x => (x.2 : Matrix (Fin 3) (Fin 3) F)) hmem) 0) 1
  simp at h01

end LieSuperalgebraB
