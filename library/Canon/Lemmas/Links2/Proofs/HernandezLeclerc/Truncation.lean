import Canon.Lemmas.QuantumAffine.HernandezLeclerc.Truncated.Spaces
import Canon.Lemmas.QuantumAffine.HernandezLeclerc.TruncatedIso
import Canon.Published2.HernandezLeclerc.Truncation

/-!
# Truncated q-characters

The truncation that the proofs about the category `C_1` work with is the official one, for the
height function of a bipartition, followed by the inverse of the official isomorphism of the cluster
algebra onto the ring of truncated q-characters. The points that they work with are those of the
official variables `A_{k,ξ_k+1}`.
-/

namespace Published2.Links.HernandezLeclerc

open QuantumGroup Cluster SkewSymmetrizableSeed Published2.HernandezLeclerc

/-- The official variable `A_{k,ξ_k+1}` is the monomial `A_{k,a}` at the point `a` of the node `k`
that the proofs work with, and at no other point. -/
theorem aExponent_eq_aVariable_iff {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I}
    {q : ℂˣ} (hq : ¬ IsOfFinOrder q) (hd : C.IsSymmetric)
    (hlaced : ∀ i j, i ≠ j → -1 ≤ C.cartan i j) (I₀ : Finset I) (k : I) (a : ℂˣ) :
    QuantumGroup.QuantumAffine.aExponent C q k a =
        aVariable q (QuantumGroup.QuantumAffine.bipartiteHeight I₀) C k ↔
      a = QuantumGroup.QuantumAffine.truncationPoint q I₀ k := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  set c := QuantumGroup.QuantumAffine.truncationPoint q I₀ k
  have key (b x : ℂˣ) : QuantumGroup.QuantumAffine.aExponent C q k b (k, x) =
      (if x = b * q⁻¹ then 1 else 0) + if x = b * q then 1 else 0 := by
    rw [QuantumGroup.QuantumAffine.aExponent_eq_of_isSymmetric hd hlaced, Finsupp.sub_apply,
      Finsupp.finsetSum_apply, Finset.sum_eq_zero fun j hj => ?_, sub_zero]
    · simp [Finsupp.single_apply, eq_comm]
    · split_ifs
      · simp [(Finset.ne_of_mem_erase hj)]
      · rfl
  have h1 (x : ℂˣ) := (key a x).symm.trans ((DFunLike.congr_fun h (k, x)).trans (key c x))
  by_contra hac
  have h2 : a * q = c * q⁻¹ := by
    by_contra h2
    have := h1 (a * q)
    rw [if_neg h2, if_neg fun h => hac (mul_right_cancel h), if_pos rfl] at this
    split_ifs at this <;> omega
  have h3 : a * q⁻¹ = c * q := by
    by_contra h3
    have := h1 (a * q⁻¹)
    rw [if_neg h3, if_neg fun h => hac (mul_right_cancel h), if_pos rfl] at this
    split_ifs at this <;> omega
  refine hq (isOfFinOrder_iff_pow_eq_one.2 ⟨4, by norm_num, ?_⟩)
  have h4 : c = a * q * q := by rw [h2, inv_mul_cancel_right]
  rw [h4, ← eq_inv_mul_iff_mul_eq, ← mul_assoc, ← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul,
    inv_eq_iff_mul_eq_one] at h3
  rw [pow_succ', pow_three', h3]

/-- The truncation that the proofs work with has its values in the fractions of the cluster algebra.
It is the official one, with the official isomorphism `ι` extended to fractions: its value at a
Laurent polynomial `P` is `a / b` exactly when the official truncation of `P` is `ι(a) / ι(b)`. -/
theorem truncation_eq_div_iff {n : ℕ} {C : CartanDatum (Fin n)} {q : ℂˣ} {I₀ : Finset (Fin n)}
    (hfin : C.IsFiniteType) (hsimple : C.IsIndecomposable) (hd : C.IsSymmetric)
    (hI₀ : ∀ i j, C.cartan i j < 0 → (i ∈ I₀ ↔ j ∉ I₀)) (hq : ¬ IsOfFinOrder q)
    {φ : clusterSubring (FurtherTheorems.HernandezLeclerc.initialSeed C.cartan I₀) ≃+*
      truncatedRing C q (QuantumGroup.QuantumAffine.bipartiteHeight I₀)}
    (h : IsTruncatedIso C q I₀ φ)
    (P : QuantumGroup.QuantumAffine.QCharacterRing (Fin n))
    (a b : clusterSubring (FurtherTheorems.HernandezLeclerc.initialSeed C.cartan I₀)) (hb : b ≠ 0) :
    QuantumGroup.QuantumAffine.truncation C q I₀ P = (a : DoubledField n) / b ↔
      truncate q (QuantumGroup.QuantumAffine.bipartiteHeight I₀) P * φ b = φ a := by
  rw [h.eq_apply_iff hfin hsimple hd hI₀ hq
      (fun _ => QuantumGroup.QuantumAffine.support_subset_of_coeff_mul
        (support_subset_of_coeff_truncate P) (support_subset_of_mem_truncatedRing (φ b).2)),
    map_mul, valueHom_truncate, h.valueHom_apply hfin hsimple hd hI₀ hq,
    eq_div_iff fun h0 => hb (Subtype.ext h0)]

end Published2.Links.HernandezLeclerc
