/-
The trivial representation of the quantum affine algebra: the version of the proofs and the
official ones.
-/
import Canon.Lemmas.QuantumGroup.QuantumAffine.ExpCoeff
import Canon.Lemmas.QuantumGroup.QuantumAffine.Trivial
import Canon.QuantumGroup.QuantumAffineRepGroup
import Canon.RingTheory.HopfAlgebra.TrivialRep
import Mathlib.RingTheory.Coalgebra.GroupLike

/-!
# The trivial representation of the quantum affine algebra

The proofs use the character `QuantumGroup.QuantumAffine.trivialHom` of the quantum affine algebra,
which kills the `x^±_{i,r}` and `h_{i,r}` and is one on the `k_i` and `c^{1/2}`.  Officially the
trivial module is a one-dimensional module of type 1 which the `k_i` fix and the `x^±_{i,r}` kill,
`QuantumGroup.QuantumAffine.IsTrivialModule`, and the trivial representation of a Hopf algebra is
its counit, `Bialgebra.trivialRep`.  As soon as no `q_i` is `1` or `-1`, in particular for `q` not a
root of unity, all three are the same representation.

## Main results

* `Published2.Links.QuantumAffine.eq_trivialHom`: `trivialHom` is the only character that is one on
  the `k_i` and `c^{1/2}`.
* `Published2.Links.QuantumAffine.isTrivialModule_iff`: the official trivial modules are those on
  which the algebra acts through `trivialHom`.
* `Published2.Links.QuantumAffine.trivialRep_comp`: the counit of a bialgebra pulls back to
  `trivialHom` along each algebra map under which the `k_i` and `c^{1/2}` become group-like.
-/

open QuantumGroup QuantumGroup.QuantumAffine

namespace Published2.Links.QuantumAffine

variable {I : Type*} {C : CartanDatum I} {q : ℂˣ}

/-- A sequence of complex numbers whose exponential coefficients of positive index vanish has no
entry of positive index. -/
theorem eq_zero_of_expCoeff_eq_zero {a : ℕ → ℂ} (h : ∀ n ≠ 0, expCoeff a n = 0) :
    ∀ n ≠ 0, a n = 0 := by
  intro n hn
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have key := expCoeff_succ a n
  rw [h _ n.succ_ne_zero, mul_zero, Finset.sum_range_succ, Finset.sum_eq_zero fun i hi => ?_,
    Nat.sub_self, expCoeff_zero, mul_one, zero_add] at key
  · exact (mul_eq_zero.1 key.symm).resolve_left (Nat.cast_add_one_ne_zero n)
  · rw [h _ (Nat.sub_ne_zero_of_lt (Finset.mem_range.1 hi)), mul_zero]

/-- A character of the quantum affine algebra that is one on the `k_i` is one on their inverses. -/
theorem map_k_eq_one {χ : QuantumAffine C q →ₐ[ℂ] ℂ} (hk : ∀ i, χ (k C q 1 i) = 1) (s : ℤˣ)
    (i : I) : χ (k C q s i) = 1 := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · exact hk i
  · simpa [hk] using congrArg χ (k_mul_k_neg (C := C) (q := q) 1 i)

/-- A character that is one on `c^{1/2}` is one on all its powers. -/
theorem map_cHalfPow {χ : QuantumAffine C q →ₐ[ℂ] ℂ} (hc : χ (cHalf C q 1) = 1) (n : ℤ) :
    χ (mk C q (freeCPow n)) = 1 := by
  have hc' : χ (cHalf C q (-1)) = 1 := by
    have := mk_eq_of_rel (C := C) (q := q) (u := freeC 1 * freeC (-1)) (v := 1) (.inl ⟨1, rfl, rfl⟩)
    have h := congrArg χ this
    rwa [map_mul, map_mul, map_one, map_one, show χ (mk C q (freeC 1)) = 1 from hc, one_mul] at h
  unfold freeCPow
  split
  · rw [map_pow, map_pow]
    exact (congrArg (· ^ _) hc).trans (one_pow _)
  · rw [map_pow, map_pow]
    exact (congrArg (· ^ _) hc').trans (one_pow _)

/-- A character that is one on the `k_i` vanishes on the currents `x^±_{i,r}`, when `q_i ≠ ±1`. -/
theorem map_x_eq_zero (hq : ∀ i, qPow C q i ^ 2 ≠ 1) {χ : QuantumAffine C q →ₐ[ℂ] ℂ}
    (hk : ∀ i, χ (k C q 1 i) = 1) (s : ℤˣ) (i : I) (r : ℤ) : χ (x C q s i r) = 0 := by
  have h := congrArg χ (k_mul_x (C := C) (q := q) s i i r)
  rw [map_mul, map_smul, map_mul, hk, one_mul, mul_one, C.cartan_diag, smul_eq_mul] at h
  by_contra hx
  have h1 : ((qPow C q i ^ ((s : ℤ) * 2) : ℂˣ) : ℂ) = 1 :=
    mul_right_cancel₀ hx (by rw [← h, one_mul])
  have h2 : qPow C q i ^ ((s : ℤ) * 2) = 1 := Units.ext h1
  rcases Int.units_eq_one_or s with rfl | rfl
  · exact hq i (by simpa using h2)
  · exact hq i (by simpa using h2)

/-- The difference `q_i - q_i⁻¹` does not vanish for `q_i ≠ ±1`. -/
theorem qPow_sub_ne_zero {i : I} (hq : qPow C q i ^ 2 ≠ 1) :
    (qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ) ≠ 0 := fun h => hq <| by
  have : qPow C q i = (qPow C q i)⁻¹ := Units.ext (sub_eq_zero.1 h)
  rw [pow_two]
  nth_rewrite 2 [this]
  exact mul_inv_cancel _

/-- A character that is one on the `k_i` and on `c^{1/2}` takes the same value on `φ^+_{i,n}` and
`φ^-_{i,n}`, when `q_i ≠ ±1`. -/
theorem map_phi_eq (hq : ∀ i, qPow C q i ^ 2 ≠ 1) {χ : QuantumAffine C q →ₐ[ℂ] ℂ}
    (hk : ∀ i, χ (k C q 1 i) = 1) (hc : χ (cHalf C q 1) = 1) (i : I) (n : ℤ) :
    χ (phi C q 1 i n) = χ (phi C q (-1) i n) := by
  have h := congrArg χ (mk_eq_of_rel (C := C) (q := q)
    (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl
      ⟨i, n, 0, rfl, rfl⟩))
  rw [map_sub, map_mul, map_mul, map_sub, map_mul, map_mul,
    show χ (mk C q (freeX 1 i n)) = 0 from map_x_eq_zero hq hk 1 i n, zero_mul, mul_zero, sub_zero,
    map_smul, map_smul, map_sub, map_sub, map_mul, map_mul, map_mul, map_mul, map_cHalfPow hc,
    map_cHalfPow hc, one_mul, one_mul, add_zero] at h
  exact sub_eq_zero.1 ((smul_eq_zero.1 h.symm).resolve_left (inv_ne_zero (qPow_sub_ne_zero (hq i))))

/-- A character that is one on the `k_i` and on `c^{1/2}` vanishes on `φ^s_{i,s n}` for `n`
positive, when `q_i ≠ ±1`. -/
theorem map_phi_eq_zero (hq : ∀ i, qPow C q i ^ 2 ≠ 1) {χ : QuantumAffine C q →ₐ[ℂ] ℂ}
    (hk : ∀ i, χ (k C q 1 i) = 1) (hc : χ (cHalf C q 1) = 1) (s : ℤˣ) (i : I) {n : ℤ}
    (hn : 0 < (s : ℤ) * n) : χ (phi C q s i n) = 0 := by
  have h : χ (phi C q s i n) = χ (phi C q (-s) i n) := by
    rcases Int.units_eq_one_or s with rfl | rfl
    · exact map_phi_eq hq hk hc i n
    · rw [neg_neg]
      exact (map_phi_eq hq hk hc i n).symm
  rw [h, phi, freePhi, if_neg, map_zero, map_zero]
  push_cast
  linarith

/-- A character that is one on the `k_i` and on `c^{1/2}` vanishes on the `h_{i,r}`, when
`q_i ≠ ±1`. -/
theorem map_h_eq_zero (hq : ∀ i, qPow C q i ^ 2 ≠ 1) {χ : QuantumAffine C q →ₐ[ℂ] ℂ}
    (hk : ∀ i, χ (k C q 1 i) = 1) (hc : χ (cHalf C q 1) = 1) (i : I) (r : {r : ℤ // r ≠ 0}) :
    χ (h C q i r) = 0 := by
  obtain ⟨s, m, hm, hr⟩ : ∃ (s : ℤˣ) (m : ℕ), m ≠ 0 ∧ (r : ℤ) = (s : ℤ) * m := by
    rcases lt_or_gt_of_ne r.2 with h | h
    · exact ⟨-1, (r : ℤ).natAbs, Int.natAbs_ne_zero.2 r.2, by
        rw [Int.natCast_natAbs, abs_of_neg h]
        simp⟩
    · exact ⟨1, (r : ℤ).natAbs, Int.natAbs_ne_zero.2 r.2, by
        rw [Int.natCast_natAbs, abs_of_pos h]
        simp⟩
  set a : ℕ → ℂ := fun m => χ (mk C q (if hm : m = 0 then 0
        else (((s : ℤ) : ℂ) * ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))) •
          freeH i ⟨(s : ℤ) * m, mul_ne_zero s.ne_zero (Nat.cast_ne_zero.2 hm)⟩)) with ha
  have hss : (s : ℤ) * s = 1 := by
    rcases Int.units_eq_one_or s with rfl | rfl <;> rfl
  have key : ∀ n ≠ 0, expCoeff a n = 0 := fun n hn => by
    have h0 : 0 < (s : ℤ) * ((s : ℤ) * n) := by
      rw [← mul_assoc, hss, one_mul]
      exact_mod_cast Nat.pos_of_ne_zero hn
    have := map_phi_eq_zero hq hk hc s i h0
    rw [phi, freePhi, if_pos h0.le, map_mul, map_mul, map_expCoeff, map_expCoeff,
      show χ (mk C q (freeK s i)) = 1 from map_k_eq_one hk s i, one_mul, ← mul_assoc, hss, one_mul,
      Int.toNat_natCast] at this
    exact this
  have := eq_zero_of_expCoeff_eq_zero key m hm
  rw [ha] at this
  simp only [dif_neg hm, map_smul] at this
  refine (congrArg χ (congrArg (fun t => mk C q (freeH i t)) (Subtype.ext hr))).trans
    ((smul_eq_zero.1 this).resolve_left (mul_ne_zero (Int.cast_ne_zero.2 s.ne_zero)
      (qPow_sub_ne_zero (hq i))))

/-- **Characterisation of the trivial representation.** For `q_i ≠ ±1` the only character of the
quantum affine algebra that is one on every `k_i` and on `c^{1/2}` is the trivial representation of
the proofs. -/
theorem eq_trivialHom (hq : ∀ i, qPow C q i ^ 2 ≠ 1) {χ : QuantumAffine C q →ₐ[ℂ] ℂ}
    (hk : ∀ i, χ (k C q 1 i) = 1) (hc : χ (cHalf C q 1) = 1) : χ = trivialHom C q := by
  refine algHom_ext fun a => ?_
  rw [trivialHom, lift_mk, FreeAlgebra.lift_ι_apply]
  rcases a with ⟨s, i, r⟩ | ⟨i, r⟩ | ⟨s, i⟩ | s
  · exact map_x_eq_zero hq hk s i r
  · exact map_h_eq_zero hq hk hc i r
  · exact map_k_eq_one hk s i
  · rcases Int.units_eq_one_or s with rfl | rfl
    · exact hc
    · have h := map_cHalfPow hc (-1)
      rwa [freeCPow, if_neg (by decide), neg_neg, Int.toNat_one, pow_one] at h

/-- For `q_i ≠ ±1`, every algebra map from the quantum affine algebra to a bialgebra that takes the
`k_i` and `c^{1/2}` to group-like elements, as the Drinfeld–Jimbo coproduct does, pulls the official
trivial representation of the bialgebra, its counit, back to the trivial representation of the
proofs. -/
theorem trivialRep_comp (hq : ∀ i, qPow C q i ^ 2 ≠ 1) {G : Type*} [Ring G] [Bialgebra ℂ G]
    (f : QuantumAffine C q →ₐ[ℂ] G) (hk : ∀ i, IsGroupLikeElem ℂ (f (k C q 1 i)))
    (hc : IsGroupLikeElem ℂ (f (cHalf C q 1))) :
    (Bialgebra.trivialRep ℂ G).comp f = trivialHom C q :=
  eq_trivialHom hq (fun i => (hk i).counit_eq_one) hc.counit_eq_one

section Module

variable {I : Type} {C : CartanDatum I}

/-- For `q_i ≠ ±1`, a finite-dimensional module of type 1 is the official trivial module if and only
if it is one-dimensional and the quantum affine algebra acts on it through the trivial
representation of the proofs. -/
theorem isTrivialModule_iff (hq : ∀ i, qPow C q i ^ 2 ≠ 1) (V : TypeOneModule C q) :
    IsTrivialModule C q V ↔
      Module.finrank ℂ V = 1 ∧ ∀ (u : QuantumAffine C q) (v : V), u • v = trivialHom C q u • v := by
  refine and_congr_right fun hV => ⟨fun h => ?_, fun h v i => ⟨?_, fun s r => ?_⟩⟩
  · let e : V ≃ₗ[ℂ] ℂ := LinearEquiv.ofFinrankEq V ℂ (by rw [hV, Module.finrank_self])
    have he (v : V) : v = e v • e.symm 1 := e.injective (by simp)
    have hu (u : QuantumAffine C q) (v : V) : u • v = e (u • e.symm 1) • v := by
      conv_lhs => rw [he v, smul_comm, he (u • e.symm 1)]
      conv_rhs => rw [he v]
      exact smul_comm _ _ _
    let χ : QuantumAffine C q →ₐ[ℂ] ℂ :=
      AlgHom.ofLinearMap
        { toFun := fun u => e (u • e.symm 1)
          map_add' := fun u w => by rw [add_smul, map_add]
          map_smul' := fun c u => by rw [smul_assoc, map_smul]; rfl }
        (by simp) (fun u w => by
          change e ((u * w) • e.symm 1) = e (u • e.symm 1) * e (w • e.symm 1)
          rw [mul_smul, hu u, map_smul, smul_eq_mul])
    have hχ : χ = trivialHom C q := eq_trivialHom hq
      (fun i => by
        change e (k C q 1 i • e.symm 1) = 1
        rw [(h _ i).1, e.apply_symm_apply])
      (by
        change e (cHalf C q 1 • e.symm 1) = 1
        rw [V.typeOne.1, e.apply_symm_apply])
    intro u v
    rw [← hχ]
    exact hu u v
  · rw [h, trivialHom, k, lift_mk]
    simp [freeK, trivialGen]
  · rw [h, trivialHom, x, lift_mk]
    simp [freeX, trivialGen]

end Module

end Published2.Links.QuantumAffine
