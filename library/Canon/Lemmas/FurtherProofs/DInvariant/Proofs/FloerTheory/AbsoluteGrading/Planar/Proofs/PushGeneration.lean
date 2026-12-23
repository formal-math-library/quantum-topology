import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Casson.Morita.Proofs.JohnsonKernel.Generation
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Casson.Morita.Proofs.JohnsonKernel.InnerKernel
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FiniteTypeFoundations.JohnsonKernel.InnerWords
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FiniteTypeFoundations.MoritaCore.BlockTwist

/-!
# Generation with one push

Five letters `β⁻¹ γ⁻¹ y γ⁻¹ β⁻¹`, with `y` the same element of the handles behind the first, carry
`a 0` to the word `b 0 (a 0)⁻¹ (b 0)⁻¹ C` of the curve parallel to it on the other side of the
marked point, `C` being the product of the commutators behind.  With the push along `a 0` and the
twists of blocks the twists of handles and joins generate the stabiliser of the surface word.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.exists_apply_genA_eq_sideCurveWord`: the
  side curve.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.eq_top_of_twists_and_push`: the generation.
  -/

open FurtherProofs.DInvariant.FiniteTypeFoundations.JohnsonKernel

open FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore (Aut blockTwist blockWord_self
  blockImages blockTwistAut_of relatorConj handle)

open FurtherProofs.DInvariant.Surface.Johnson (wordStabilizer genA genB)

open scoped commutatorElement

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

variable {n : ℕ}

variable (n) in
/-- The word of the curve parallel to `a 0` on the other side of the marked point. -/
def sideCurveWord : FreeGroup (Fin (n + 1) ⊕ Fin (n + 1)) :=
  genB 0 * (genA 0)⁻¹ * (genB 0)⁻¹ * FreeGroup.map (behind n) (Surface.surfaceRelator n)

/-- An automorphism fixing the generators behind the first fixes their words. -/
theorem apply_map_behind {φ : Aut (n + 1)}
    (h : ∀ a, φ (FreeGroup.of (behind n a)) = FreeGroup.of (behind n a))
    (u : FreeGroup (Fin n ⊕ Fin n)) : φ (FreeGroup.map (behind n) u) = FreeGroup.map (behind n) u :=
  DFunLike.congr_fun (FreeGroup.ext_hom (φ.toMonoidHom.comp (FreeGroup.map (behind n)))
    (FreeGroup.map (behind n)) fun a => by simpa using h a) u

/-- The twists of the first handle fix the words behind it. -/
theorem beta_inv_map_behind (u : FreeGroup (Fin n ⊕ Fin n)) :
    (beta (0 : Fin (n + 1)) : Aut (n + 1)).symm (FreeGroup.map (behind n) u) =
      FreeGroup.map (behind n) u :=
  apply_map_behind (φ := (beta (0 : Fin (n + 1)) : Aut (n + 1)).symm) (fun a => by
    rcases a with i | i
    · exact ((alpha_beta_inv_gen 0 i.succ).2.2.1).trans (if_neg (Fin.succ_ne_zero i))
    · exact (alpha_beta_inv_gen 0 i.succ).2.2.2) u

/-- **The side curve.**  A group holding the twists of handles and joins holds an element that
carries `a 0` to the curve on the other side of the marked point. -/
theorem exists_apply_genA_eq_sideCurveWord : ∀ (n : ℕ) (K : Subgroup (wordStabilizer (n + 1))),
    (∀ i, alpha i ∈ K ∧ beta i ∈ K) → (∀ k : Fin n, gamma k ∈ K) →
      ∃ y ∈ K, (y : Aut (n + 1)) (genA 0) = sideCurveWord n
  | 0, K, hA, _ => by
    obtain ⟨ha, hb⟩ := hA 0
    have hR := mul_mem (mul_mem ha (inv_mem hb)) ha
    refine ⟨_, mul_mem hR hR, ?_⟩
    simp [sideCurveWord, Surface.surfaceRelator, MulAut.mul_apply, alpha_beta_gen, alpha_beta_inv_gen,
      map_mul, map_inv, mul_assoc]
  | n + 1, K, hA, hG => by
    obtain ⟨y, hy, hya⟩ := exists_apply_genA_eq_sideCurveWord n (K.comap (tail (n + 1)))
      (fun i => by
        rw [Subgroup.mem_comap, Subgroup.mem_comap, (tail_alpha_beta i).1, (tail_alpha_beta i).2]
        exact hA _)
      (fun k => by rw [Subgroup.mem_comap, tail_gamma]; exact hG _)
    have hB := inv_mem (hA 0).2
    have hJ := inv_mem (hG 0)
    refine ⟨(beta 0)⁻¹ * ((gamma 0)⁻¹ * (tail (n + 1) y * ((gamma 0)⁻¹ * (beta 0)⁻¹))),
      mul_mem hB (mul_mem hJ (mul_mem hy (mul_mem hJ hB))), ?_⟩
    simp only [Subgroup.coe_mul, InvMemClass.coe_inv, MulAut.mul_apply, MulAut.inv_apply]
    set J : FreeGroup (Fin (n + 2) ⊕ Fin (n + 2)) := joinWord (0 : Fin (n + 1)) with hJ'
    set R := FreeGroup.map (behind n) (Surface.surfaceRelator n)
    have hside : sideCurveWord (n + 1) = genB 0 * (genA 0)⁻¹ * (genB 0)⁻¹ * genA 1 *
        FreeGroup.map (behind (n + 1)) (sideCurveWord n) := by
      simp [sideCurveWord, surfaceRelator_succ, behind, genA, genB, commutatorElement_def,
        Fin.succ_zero_eq_one, mul_assoc]
    have g₀ : (gamma (0 : Fin (n + 1)) : Aut (n + 2)).symm (genA 0) = genA 0 ∧
        (gamma (0 : Fin (n + 1)) : Aut (n + 2)).symm (genB 0) = J⁻¹ * genB 0 ∧
        (gamma (0 : Fin (n + 1)) : Aut (n + 2)).symm (genA 1) = J⁻¹ * genA 1 * J ∧
        (gamma (0 : Fin (n + 1)) : Aut (n + 2)).symm (genB 1) = genB 1 * J := by
      simp [genA, genB, gamma_inv_gen, joinImages, J]
    -- the join misses the side curve of the handles behind
    have hfix : (gamma (0 : Fin (n + 1)) : Aut (n + 2)).symm
        (FreeGroup.map (behind (n + 1)) (sideCurveWord n)) =
          FreeGroup.map (behind (n + 1)) (sideCurveWord n) := by
      have h₂ : (gamma (0 : Fin (n + 1)) : Aut (n + 2)).symm (FreeGroup.map (behind (n + 1)) R) =
          FreeGroup.map (behind (n + 1)) R :=
        DFunLike.congr_fun (FreeGroup.ext_hom
          ((gamma (0 : Fin (n + 1)) : Aut (n + 2)).symm.toMonoidHom.comp
            ((FreeGroup.map (behind (n + 1))).comp (FreeGroup.map (behind n))))
          ((FreeGroup.map (behind (n + 1))).comp (FreeGroup.map (behind n))) fun a => by
            have h₁ : (a.elim id id).succ.succ ≠ (1 : Fin (n + 2)) := fun h => by
              simp [Fin.ext_iff] at h
            rcases a with i | i <;>
              simp [behind, gamma_inv_gen, joinImages, genA, genB, Fin.succ_ne_zero] at h₁ ⊢ <;>
              simp [h₁]) _
      have e : FreeGroup.map (behind (n + 1)) (sideCurveWord n) =
          genB 1 * (genA 1)⁻¹ * (genB 1)⁻¹ * FreeGroup.map (behind (n + 1)) R := by
        simp [sideCurveWord, R, behind, genA, genB, Fin.succ_zero_eq_one]
      rw [e, map_mul, map_mul, map_mul, map_inv, map_inv, h₂, g₀.2.2.1, g₀.2.2.2]
      group
    have ha₁ : (tail (n + 1) y : Aut (n + 2)) (genA 1) =
        FreeGroup.map (behind (n + 1)) (sideCurveWord n) := by
      rw [← Fin.succ_zero_eq_one, (tail_gen_succ y 0).1, hya]
    obtain ⟨-, -, bA, bB⟩ := alpha_beta_inv_gen (0 : Fin (n + 2)) (0 : Fin (n + 2))
    obtain ⟨-, -, bA₁, -⟩ := alpha_beta_inv_gen (0 : Fin (n + 2)) (1 : Fin (n + 2))
    rw [if_pos rfl] at bA
    rw [if_neg (by simp)] at bA₁
    have hJw : J = genB 0 * (genA 0)⁻¹ * (genB 0)⁻¹ * genA 1 := by simp [J, joinWord]
    simp only [bA, map_mul, map_inv, g₀, hJw, (tail_gen_zero y).1, (tail_gen_zero y).2, ha₁,
      hfix, bB, bA₁, beta_inv_map_behind, hside]
    group

/-- **Generation.**  In genus at least two a group of automorphisms fixing the surface word that
holds the twists of handles and joins, the twists of blocks and the push is everything. -/
theorem eq_top_of_twists_and_push (K : Subgroup (wordStabilizer (n + 2)))
    (hA : ∀ i, alpha i ∈ K ∧ beta i ∈ K) (hG : ∀ k : Fin (n + 1), gamma k ∈ K)
    (hB : ∀ p h hp, blockTwist p h hp ∈ K) (hP : handlePush (n + 1) ∈ K) : K = ⊤ := by
  set S := realisedWords K
  have hmove : ∀ β ∈ K, ∀ {w}, w ∈ S → (β : Aut (n + 2)) w ∈ S := fun β hβ w hw =>
    apply_mem_realisedWords_of_conj (fun _ hα => mul_mem (mul_mem hβ hα) (inv_mem hβ)) hw
  -- the words realised hold every generator
  have hstep : ∀ i, genA i ∈ S → genB i ∈ S := fun i hi => by
    have h := mul_mem (inv_mem hi) (hmove _ (hA i).2 hi)
    simpa [alpha_beta_gen] using h
  have hgen : ∀ i, genA i ∈ S := Fin.induction
    (by
      have h : (genA (0 : Fin (n + 2)))⁻¹ ∈ S :=
        ⟨_, mul_mem hP (hA 0).1, realises_handlePush (n + 1)⟩
      simpa using inv_mem h)
    fun k ih => by
      have hb := hstep _ ih
      have hj : joinWord k ∈ S := by
        have h := hmove _ (hG k) hb
        rw [genB, gamma_gen] at h
        simp only [joinImages, Sum.elim_inr, if_true] at h
        simpa [genB] using mul_mem h (inv_mem hb)
      have h := mul_mem (mul_mem (mul_mem hb ih) (inv_mem hb)) hj
      simpa [joinWord, mul_assoc] using h
  have hS : S = ⊤ := by
    refine eq_top_iff.2 (FreeGroup.closure_range_of _ ▸ (Subgroup.closure_le S).2 ?_)
    rintro _ ⟨i | i, rfl⟩
    exacts [hgen i, hstep i (hgen i)]
  have hR : relatorConj (n + 2) ∈ K := by
    have e : blockTwist 0 (n + 2) (zero_add (n + 2)).le = relatorConj (n + 2) := by
      refine ext_gen (fun i => ?_) fun i => ?_ <;>
        simp [blockTwist, blockTwistAut_of, blockImages, blockWord_self, handle,
          relatorConj, genA, genB]
    exact e ▸ hB _ _ _
  refine eq_top_of_isChainAction (by omega) K (fun α ⟨w, hw⟩ => ?_) (exists_chainLifts n)
    fun i _ => ?_
  · obtain ⟨β, hβ, hβw⟩ : w ∈ realisedWords K := by show w ∈ S; simp [hS]
    -- two elements realising one word differ by a power of the conjugation by the surface word
    have key : ∀ u, ((β⁻¹ * α : wordStabilizer (n + 2)) : Aut (n + 2)) u * u⁻¹ ∈
        wordClosure (n + 2) := fun u => by
      have h := mk_apply_congr β⁻¹ ((realises_iff.1 hw u).trans (realises_iff.1 hβw u).symm)
      rw [InvMemClass.coe_inv, MulAut.inv_apply_self] at h
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, mul_inv_eq_one]
      exact h
    have h := mul_mem hβ (Subgroup.zpowers_le.2 hR
      (mem_zpowers_relatorConj_of_trivial (by omega) _ key))
    rwa [mul_inv_cancel_left] at h
  · unfold chainLift
    have hw : alpha 1 * (beta 1)⁻¹ * (gamma 0)⁻¹ * (beta 0)⁻¹ ∈ K :=
      mul_mem (mul_mem (mul_mem (hA 1).1 (inv_mem (hA 1).2)) (inv_mem (hG 0))) (inv_mem (hA 0).2)
    split_ifs
    exacts [mul_mem (mul_mem hw (inv_mem (hA 0).1)) (inv_mem hw), (hA _).2, hG _,
      inv_mem (hA _).1]

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading
