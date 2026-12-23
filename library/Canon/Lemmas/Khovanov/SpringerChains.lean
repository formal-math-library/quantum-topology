/-
The flags of the two-block Springer fibre are the chains of Cautis and Kamnitzer.
-/
import Canon.AlgebraicGeometry.CautisKamnitzer.Variety
import Canon.Khovanov.ArcAlgebra.SpringerFibre

/-!
# The two-block Springer fibre and the chains of Cautis and Kamnitzer

* `Khovanov.ofLp_twoBlockNilpotent`: the nilpotent operator `Khovanov.twoBlockNilpotent n` is the
  endomorphism `CautisKamnitzer.shift ℂ n`.
* `Khovanov.exists_springerFlag_equiv_chain`: the points of the `(n, n)` Springer fibre are the
  complex chains `CautisKamnitzer.Chain` of length `2n`.
-/

open Module CautisKamnitzer

namespace Khovanov

/-- The nilpotent operator with two Jordan blocks of size `n` is the endomorphism `z` of the chains
of Cautis and Kamnitzer. -/
theorem ofLp_twoBlockNilpotent (n : ℕ) (v : EuclideanSpace ℂ (Fin 2 × Fin n)) :
    (twoBlockNilpotent n v).ofLp = shift ℂ n v.ofLp :=
  rfl

/-- The complete flags of the `(n, n)` Springer fibre are the complex chains of length `2n` for the
nilpotent endomorphism with two blocks of size `n`: the flag gives the chain of its members. -/
theorem exists_springerFlag_equiv_chain (n : ℕ) :
    ∃ e : SpringerFlag (twoBlockNilpotent n) ≃ Chain ℂ n (2 * n), ∀ V i,
      (e V).space i = (V.space i).map (WithLp.linearEquiv 2 ℂ (Fin 2 × Fin n → ℂ)).toLinearMap := by
  let c := WithLp.linearEquiv 2 ℂ (Fin 2 × Fin n → ℂ)
  have hN : finrank ℂ (EuclideanSpace ℂ (Fin 2 × Fin n)) = 2 * n := by simp
  have hN' : finrank ℂ (Fin 2 × Fin n → ℂ) = 2 * n := by simp
  have hshift (W : Submodule ℂ (EuclideanSpace ℂ (Fin 2 × Fin n))) :
      (W.map c.toLinearMap).map (shift ℂ n) = (W.map (twoBlockNilpotent n)).map c.toLinearMap := by
    rw [← Submodule.map_comp, ← Submodule.map_comp]
    rfl
  let f (V : SpringerFlag (twoBlockNilpotent n)) : Chain ℂ n (2 * n) :=
    { space := fun i => (V.space i).map c.toLinearMap
      space_zero := by
        rw [Submodule.map_eq_bot_iff, ← Submodule.finrank_eq_zero (R := ℂ), V.finrank_space]
        simp
      le_succ := fun i => Submodule.map_mono (V.monotone_space (Nat.le_succ _))
      map_shift_le := fun i => by
        rw [hshift]
        exact Submodule.map_mono (V.map_space_succ_le i)
      finite_quotient := fun _ => inferInstance
      projective_quotient := fun _ => inferInstance
      rankAtStalk_quotient := fun i q => by
        have h : finrank ℂ ((V.space i).map c.toLinearMap) = i := by
          rw [LinearEquiv.finrank_map_eq, V.finrank_space, hN, min_eq_left (Nat.lt_succ_iff.1 i.2)]
        have h2 := ((V.space i).map c.toLinearMap).finrank_quotient_add_finrank
        rw [Module.rankAtStalk_eq_finrank_of_free, Pi.natCast_apply, Nat.cast_id]
        omega }
  have hf : Function.Bijective f := by
    refine ⟨fun V W h => SpringerFlag.ext (funext fun i => ?_), fun L => ?_⟩
    · rcases lt_or_ge i (2 * n + 1) with hi | hi
      · exact Submodule.map_injective_of_injective c.injective
          (congrFun (congrArg Chain.space h) ⟨i, hi⟩)
      · have h3 (U : SpringerFlag (twoBlockNilpotent n)) : U.space i = ⊤ :=
          Submodule.eq_top_of_finrank_eq (by rw [U.finrank_space]; omega)
        rw [h3, h3]
    · have hd (i : Fin (2 * n + 1)) : finrank ℂ (L.space i) = i := by
        have h := L.rankAtStalk_quotient i ⟨⊥, Ideal.isPrime_bot⟩
        rw [Module.rankAtStalk_eq_finrank_of_free, Pi.natCast_apply, Nat.cast_id] at h
        have h2 := (L.space i).finrank_quotient_add_finrank
        omega
      let s (i : ℕ) : Submodule ℂ (Fin 2 × Fin n → ℂ) :=
        if h : i < 2 * n + 1 then L.space ⟨i, h⟩ else ⊤
      have hs (i : Fin (2 * n + 1)) : s i = L.space i := dif_pos i.2
      have htop {i : ℕ} (h : 2 * n ≤ i) : s i = ⊤ := by
        rcases h.eq_or_lt with rfl | h
        · exact (hs (Fin.last (2 * n))).trans (Submodule.eq_top_of_finrank_eq ((hd _).trans hN'.symm))
        · exact dif_neg (by omega)
      have hstep (i : ℕ) : s i ≤ s (i + 1) ∧ (s (i + 1)).map (shift ℂ n) ≤ s i := by
        rcases lt_or_ge i (2 * n) with h | h
        · have h1 := hs (⟨i, h⟩ : Fin (2 * n)).castSucc
          have h2 := hs (⟨i, h⟩ : Fin (2 * n)).succ
          simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2
          rw [h1, h2]
          exact ⟨L.le_succ _, L.map_shift_le _⟩
        · rw [htop h, htop (h.trans (Nat.le_succ i))]
          exact ⟨le_rfl, le_top⟩
      refine ⟨⟨fun i => (s i).map c.symm.toLinearMap, fun i => ?_,
        monotone_nat_of_le_succ fun i => Submodule.map_mono (hstep i).1, fun i => ?_⟩, ?_⟩
      · rw [LinearEquiv.finrank_map_eq, hN]
        rcases lt_or_ge i (2 * n + 1) with h | h
        · rw [hs ⟨i, h⟩, hd, min_eq_left (Nat.lt_succ_iff.1 h)]
        · rw [htop (by omega), finrank_top, hN']
          omega
      · refine le_trans (le_of_eq ?_) (Submodule.map_mono (hstep i).2)
        rw [← Submodule.map_comp, ← Submodule.map_comp]
        rfl
      · refine Chain.ext (funext fun i => ?_)
        show ((s i).map c.symm.toLinearMap).map c.toLinearMap = L.space i
        rw [← Submodule.map_comp, hs, show c.toLinearMap ∘ₗ c.symm.toLinearMap = LinearMap.id from
          LinearMap.ext c.apply_symm_apply, Submodule.map_id]
  exact ⟨Equiv.ofBijective f hf, fun V i => rfl⟩

end Khovanov
