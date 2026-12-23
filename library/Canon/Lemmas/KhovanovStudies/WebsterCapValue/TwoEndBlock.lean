/-
The block of two fundamental ends and one black strand has resolutions in C↑.
-/
import Canon.Lemmas.FloerLinks.Webster.FiniteResolution
import Canon.Lemmas.FoamCategories.Webster.FundamentalCup
import Canon.Lemmas.KhovanovStudies.WebsterCapValue.Heredity
import Canon.Lemmas.KLR.OneBlackStrand

/-!
# The block of two ends of weight one and one black strand

The block of `T^λ` for two red strands of weight `1` at `i` and one black strand `i` is spanned by
the two idempotents, the two crossings and the dot on the right: it is a principal block of the
category `O` of `𝔰𝔩₂`, of global dimension two, so it has resolutions in `C↑`.

## Main results

* `KhovanovStudies.WebsterCapValue.hasUpperResolutions_fundamentalEnds`
-/

universe u

noncomputable section

namespace KhovanovStudies.WebsterCapValue

open KLR KLR.CupCap QuantumGroup FoamCat.Webster FloerLinks.Webster
open StendhalTriple (onePos)
open TensorProductAlgebra (idem lamSum oneBasis)
open StendhalAlgebra (idemAt dotAt upAt downAt word)

variable {I k : Type u} {C : CartanDatum I} {D : ℕ} [Field k] (Q : I → I → MvPolynomial (Fin 2) k)
  (i : I)

/-- The sums of the weights of the two ends at `i`. -/
theorem lamSum_fundamentalEnds :
    lamSum (fundamentalEnds (I := I)) i 0 = 0 ∧ lamSum (fundamentalEnds (I := I)) i 1 = 1 ∧
      lamSum (fundamentalEnds (I := I)) i 2 = 2 := by
  refine ⟨TensorProductAlgebra.lamSum_zero _ _, ?_, ?_⟩
  · rw [TensorProductAlgebra.lamSum_succ _ _ (show 0 < 2 by norm_num),
      TensorProductAlgebra.lamSum_zero]
    rfl
  · rw [TensorProductAlgebra.lamSum_succ _ _ (show 1 < 2 by norm_num),
      TensorProductAlgebra.lamSum_succ _ _ (show 0 < 2 by norm_num),
      TensorProductAlgebra.lamSum_zero]
    rfl

/-- The image in the block of `y^a π_{qp}`. -/
abbrev blockWord (a p q : ℕ) :
    TensorProductAlgebra Q (fundamentalEnds (I := I)) ({i} : Multiset I) :=
  TensorProductAlgebra.mk Q _ (word Q fundamentalEnds i a p q)

/-- The idempotent of the position `p`. -/
abbrev blockIdem (p : ℕ) : TensorProductAlgebra Q (fundamentalEnds (I := I)) ({i} : Multiset I) :=
  idem Q fundamentalEnds (onePos fundamentalEnds i p)

/-- A diagram with no dot from a position to itself is its idempotent. -/
theorem blockWord_self (p : ℕ) : blockWord Q i 0 p p = blockIdem Q i p :=
  congrArg (TensorProductAlgebra.mk Q _) (StendhalAlgebra.word_zero_self Q fundamentalEnds i p)

/-- The idempotents of the two positions that are not violated add up to `1`. -/
theorem blockIdem_add : blockIdem Q i 1 + blockIdem Q i 2 = 1 := by
  have h := TensorProductAlgebra.sum_idem_onePos Q (fundamentalEnds (I := I)) i
  rw [Fin.sum_univ_three] at h
  have h0 : blockIdem Q i 0 = 0 := TensorProductAlgebra.idem_eq_zero_of_isViolated Q _
    ((StendhalTriple.onePos_isViolated_iff (Nat.zero_le _)).2 rfl)
  rw [show idem Q fundamentalEnds (onePos fundamentalEnds i ((0 : Fin 3) : ℕ)) = 0 from h0,
    zero_add] at h
  exact h

/-- The dots of a diagram add and the idempotents at the junction agree. -/
theorem blockWord_mul_idem (a p q : ℕ) :
    blockWord Q i a p q * blockIdem Q i p = blockWord Q i a p q :=
  (map_mul (TensorProductAlgebra.mk Q _) _ _).symm.trans
    (congrArg (TensorProductAlgebra.mk Q _)
      (StendhalAlgebra.word_mul_idemAt Q fundamentalEnds i a p q))

/-- The idempotent at the top of a diagram keeps it. -/
theorem idem_mul_blockWord (a p q : ℕ) :
    blockIdem Q i q * blockWord Q i a p q = blockWord Q i a p q :=
  (map_mul (TensorProductAlgebra.mk Q _) _ _).symm.trans
    (congrArg (TensorProductAlgebra.mk Q _)
      (StendhalAlgebra.idemAt_mul_word Q fundamentalEnds i a p q))

/-- The crossing to the right after the crossing to the left is the dot on the right. -/
theorem right_mul_left : blockWord Q i 0 1 2 * blockWord Q i 0 2 1 = blockWord Q i 1 2 2 := by
  let lam : Fin 2 → I → ℕ := fundamentalEnds
  show TensorProductAlgebra.mk Q lam (word Q lam i 0 1 2) *
    TensorProductAlgebra.mk Q lam (word Q lam i 0 2 1) =
      TensorProductAlgebra.mk Q lam (word Q lam i 1 2 2)
  rw [← map_mul]
  refine congrArg _ ?_
  rw [word, word, word, pow_zero, one_mul, pow_zero, one_mul, pow_one,
    StendhalAlgebra.path_eq_pathRight Q lam i (show 1 ≤ 2 by norm_num),
    StendhalAlgebra.path_eq_pathLeft Q lam i (show 1 ≤ 2 by norm_num),
    StendhalAlgebra.path_self]
  show downAt Q lam i 1 * idemAt Q lam i 1 * (upAt Q lam i 1 * idemAt Q lam i 2) = _
  rw [StendhalAlgebra.downAt_mul_idemAt, StendhalAlgebra.upAt_mul_idemAt,
    StendhalAlgebra.downAt_mul_upAt Q lam i (show 1 < 2 by norm_num)]
  show dotAt Q lam i 2 ^ 1 * idemAt Q lam i 2 = _
  rw [pow_one]

/-- The crossing to the left after the crossing to the right is zero. -/
theorem left_mul_right : blockWord Q i 0 2 1 * blockWord Q i 0 1 2 = 0 := by
  let lam : Fin 2 → I → ℕ := fundamentalEnds
  show TensorProductAlgebra.mk Q lam (word Q lam i 0 2 1) *
    TensorProductAlgebra.mk Q lam (word Q lam i 0 1 2) = 0
  rw [← map_mul, ← (TensorProductAlgebra.mk_word_eq_zero_of_le_bot Q lam i (a := 1) (q := 1)
    (show 1 ≤ 2 by norm_num) (le_of_eq (lamSum_fundamentalEnds i).2.1))]
  refine congrArg _ ?_
  rw [word, word, word, pow_zero, one_mul, pow_zero, one_mul, pow_one,
    StendhalAlgebra.path_eq_pathRight Q lam i (show 1 ≤ 2 by norm_num),
    StendhalAlgebra.path_eq_pathLeft Q lam i (show 1 ≤ 2 by norm_num),
    StendhalAlgebra.path_self]
  show upAt Q lam i 1 * idemAt Q lam i 2 * (downAt Q lam i 1 * idemAt Q lam i 1) = _
  rw [StendhalAlgebra.downAt_mul_idemAt, StendhalAlgebra.upAt_mul_idemAt,
    StendhalAlgebra.upAt_mul_downAt Q lam i (show 1 < 2 by norm_num)]
  show dotAt Q lam i 1 ^ 1 * idemAt Q lam i 1 = _
  rw [pow_one]

/-- The block as an algebra with two idempotents, two arrows and one loop. -/
def twoStep : TwoStep k (TensorProductAlgebra Q (fundamentalEnds (I := I)) ({i} : Multiset I)) where
  e := blockIdem Q i 1
  f := blockIdem Q i 2
  a := blockWord Q i 0 1 2
  b := blockWord Q i 0 2 1
  add_eq_one := blockIdem_add Q i
  e_e := TensorProductAlgebra.idem_mul_idem Q _ _
  e_f := TensorProductAlgebra.idem_mul_idem_of_ne Q _ fun h =>
    absurd (StendhalTriple.onePos_injective (by norm_num) le_rfl h) (by norm_num)
  f_e := TensorProductAlgebra.idem_mul_idem_of_ne Q _ fun h =>
    absurd (StendhalTriple.onePos_injective le_rfl (by norm_num) h) (by norm_num)
  a_e := blockWord_mul_idem Q i 0 1 2
  f_a := idem_mul_blockWord Q i 0 1 2
  b_f := blockWord_mul_idem Q i 0 2 1
  e_b := idem_mul_blockWord Q i 0 2 1
  b_a := left_mul_right Q i
  spans x := by
    obtain ⟨h0, h1, h2⟩ := lamSum_fundamentalEnds i
    have hcorner : ∀ {p q : ℕ}, p ≤ 2 → q ≤ 2 →
        blockIdem Q i q * x * blockIdem Q i p ∈
          Submodule.span k (Set.range (oneBasis Q (fundamentalEnds (I := I)) i p q)) :=
      fun {p q} hp hq => (TensorProductAlgebra.idem_mul_mul_idem_eq_iff Q _ i hp hq _).1 (by
        rw [← mul_assoc, ← mul_assoc, TensorProductAlgebra.idem_mul_idem,
          mul_assoc _ _ (blockIdem Q i p), TensorProductAlgebra.idem_mul_idem])
    have hone : ∀ {p q : ℕ}, p ≤ 2 → q ≤ 2 →
        min (lamSum (fundamentalEnds (I := I)) i p) (lamSum (fundamentalEnds (I := I)) i q) = 1 →
        ∃ r : k, blockIdem Q i q * x * blockIdem Q i p = r • blockWord Q i 0 p q := by
      intro p q hp hq hm
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 (hcorner hp hq)
      refine ⟨∑ a, c a, hc.symm.trans ?_⟩
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun a _ => congrArg (c a • ·) ?_
      show blockWord Q i (a : ℕ) p q = _
      have : (a : ℕ) = 0 := by have := a.isLt; omega
      rw [this]
    obtain ⟨α, hα⟩ := hone (p := 1) (q := 1) (by norm_num) (by norm_num) (by rw [h1]; rfl)
    obtain ⟨β, hβ⟩ := hone (p := 1) (q := 2) (by norm_num) le_rfl (by rw [h1, h2]; rfl)
    obtain ⟨γ, hγ⟩ := hone (p := 2) (q := 1) le_rfl (by norm_num) (by rw [h1, h2]; rfl)
    obtain ⟨δ, ε, hδ⟩ : ∃ δ ε : k, blockIdem Q i 2 * x * blockIdem Q i 2 =
        δ • blockWord Q i 0 2 2 + ε • blockWord Q i 1 2 2 := by
      have hsub : Set.range (oneBasis Q (fundamentalEnds (I := I)) i 2 2) ⊆
          {blockWord Q i 0 2 2, blockWord Q i 1 2 2} := by
        rintro _ ⟨a, rfl⟩
        have ha : (a : ℕ) < 2 := lt_of_lt_of_eq a.isLt (by rw [h2]; rfl)
        obtain h | h : (a : ℕ) = 0 ∨ (a : ℕ) = 1 := by omega
        · exact Or.inl (show blockWord Q i (a : ℕ) 2 2 = _ by rw [h])
        · exact Or.inr (show blockWord Q i (a : ℕ) 2 2 = _ by rw [h])
      obtain ⟨δ, ε, h⟩ := Submodule.mem_span_pair.1
        (Submodule.span_mono hsub (hcorner le_rfl le_rfl))
      exact ⟨δ, ε, h.symm⟩
    refine ⟨α, β, γ, δ, ε, ?_⟩
    calc x = (blockIdem Q i 1 + blockIdem Q i 2) * x * (blockIdem Q i 1 + blockIdem Q i 2) := by
          rw [blockIdem_add, one_mul, mul_one]
      _ = blockIdem Q i 1 * x * blockIdem Q i 1 + blockIdem Q i 2 * x * blockIdem Q i 1 +
          blockIdem Q i 1 * x * blockIdem Q i 2 + blockIdem Q i 2 * x * blockIdem Q i 2 := by
          simp only [add_mul, mul_add]
          abel
      _ = _ := by
          rw [hα, hβ, hγ, hδ, blockWord_self, blockWord_self, right_mul_left]
          abel
  indep α β h := by
    obtain ⟨h0, h1, h2⟩ := lamSum_fundamentalEnds i
    let lam : Fin 2 → I → ℕ := fundamentalEnds
    have hab : α • blockWord Q i 0 2 1 + β • blockWord Q i 1 2 2 = 0 := by
      rwa [right_mul_left] at h
    have hf := congrArg (blockIdem Q i 2 * ·) hab
    have hfb : blockIdem Q i 2 * blockWord Q i 0 2 1 = 0 := by
      rw [← idem_mul_blockWord Q i 0 2 1, ← mul_assoc, TensorProductAlgebra.idem_mul_idem_of_ne Q _
        (fun e => absurd (StendhalTriple.onePos_injective le_rfl (by norm_num) e) (by norm_num)),
        zero_mul]
    simp only [mul_add, mul_smul_comm, hfb, idem_mul_blockWord, smul_zero, zero_add,
      mul_zero] at hf
    have hloop : blockWord Q i 1 2 2 ≠ 0 :=
      (TensorProductAlgebra.linearIndependent_oneBasis Q lam i le_rfl le_rfl).ne_zero
        (⟨1, by rw [h2]; norm_num⟩ : Fin (min (lamSum lam i 2) (lamSum lam i 2)))
    have hleft : blockWord Q i 0 2 1 ≠ 0 :=
      (TensorProductAlgebra.linearIndependent_oneBasis Q lam i le_rfl
        (show 1 ≤ 2 by norm_num)).ne_zero
        (⟨0, by rw [h1, h2]; norm_num⟩ : Fin (min (lamSum lam i 2) (lamSum lam i 1)))
    have hβ : β = 0 := (smul_eq_zero.1 hf).resolve_right hloop
    rw [hβ, zero_smul, add_zero] at hab
    exact ⟨(smul_eq_zero.1 hab).resolve_right hleft, hβ⟩

/-- **The block has resolutions in `C↑`.** -/
theorem hasUpperResolutions_fundamentalEnds [Fact (IsParameterPolynomials C Q)] :
    HasUpperResolutions C Q D (fundamentalEnds (I := I)) ({i} : Multiset I) := by
  obtain ⟨d, hd⟩ := (twoStep Q i).hasFiniteGlobalDimension
  refine hasUpperResolutions_of_hasProjectiveDimensionLT C Q D _ _ d fun M => ?_
  let T := TensorProductAlgebra Q (fundamentalEnds (I := I)) ({i} : Multiset I)
  have := finite_block C Q (fundamentalEnds (I := I)) ({i} : Multiset I)
  have : IsNoetherianRing T := IsNoetherianRing.of_finite k _
  have : Module.Finite T M.obj := (finiteModules_iff_finite C Q D _ _ _).1 M.2
  have : IsNoetherian T M.obj := isNoetherian_of_isNoetherianRing_of_finite _ _
  exact hd M.obj

end KhovanovStudies.WebsterCapValue
