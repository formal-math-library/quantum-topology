/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.StatementNotions.OblomkovRozansky.MatrixChanges

/-!
# The corrections of two copies commute where no correction mixes them

The total operator of an equivariant factorization squares to the potential.  If no correction
involves a root of one copy together with a root of another one, then the covariant derivatives
along these two roots commute.

## Main results

* `MatrixFactorization.EquivariantFactorization.lie_correction_sub`: the covariant derivatives.
-/

noncomputable section

namespace MatrixFactorization.EquivariantFactorization

variable {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {n ℓ : ℕ} {S : BorelSpace G R₀ n ℓ}
  {F : S.Point → ℂ} (X : MixedFactorization S F)

/-- Where the unipotent radicals fix the carrier and no correction involves both roots, the
derivatives of the corrections along roots of two copies differ by their commutator. -/
theorem lie_correction_sub (hfix : ∀ q t v, X.rep (rootSubgroup q t) v = v) {r s : Root n ℓ}
    (hrs : r.copy < s.copy) (h0 : X.diff {r, s} = 0) (z : S.Point) (v : X.carrier) :
    S.lie X.rep r (fun y => X.diff {s} y v) z - S.lie X.rep s (fun y => X.diff {r} y v) z +
      (X.diff {r} z (X.diff {s} z v) - X.diff {s} z (X.diff {r} z v)) = 0 := by
  have hlt : r < s := Prod.Lex.toLex_lt_toLex.2 (Or.inl hrs)
  have hne : r ≠ s := hlt.ne
  have hu : (Forms.single ∅ fun _ : S.Point => v) ∈ S.cochains X.carrier :=
    BorelSpace.single_mem_cochains ∅ (const_mem_regularMaps _)
  have hce : S.ce X.rep (Forms.single ∅ fun _ : S.Point => v) = 0 := by
    rw [BorelSpace.ce, BorelSpace.ceOn_single_empty]
    refine Finset.sum_eq_zero fun q _ => ?_
    have h0 : S.lie X.rep q (fun _ : S.Point => v) = 0 := by
      rw [BorelSpace.lie, show (fun t => S.mapRep X.rep (rootSubgroup q t) fun _ => v) =
        fun _ => fun _ => v from funext fun t => funext fun y => by simp [hfix]]
      exact curveDeriv_const _
    rw [h0]
    funext T y
    simp [Forms.ext_apply, Forms.single]
  have htot := congrFun (congrFun (X.total_total _ hu) {r, s}) z
  rw [show S.totalOp X.rep X.sign X.diff (Forms.single ∅ fun _ : S.Point => v) =
      fun T y => X.diff T y v from funext fun T => funext fun y => by
        rw [BorelSpace.totalOp, hce, zero_add, BorelSpace.act_single_const]] at htot
  have heven : ∀ q w, X.sign (X.diff {q} z (X.sign w)) = X.diff {q} z w := fun q w => by
    rw [X.homogeneous.parity, X.sign_sign]
    norm_num
  have h12 : Forms.shuffle ({r} : Finset (Root n ℓ)) {s} = 1 := by
    simp [Forms.shuffle, Finset.filter_singleton, hlt.not_gt]
  have h21 : Forms.shuffle ({s} : Finset (Root n ℓ)) {r} = -1 := by
    simp [Forms.shuffle, Finset.filter_singleton, hlt]
  have hr : ({r, s} : Finset (Root n ℓ)).erase r = {s} := by
    rw [Finset.erase_insert (by simpa using hne)]
  have hs : ({r, s} : Finset (Root n ℓ)).erase s = {r} := by
    rw [Finset.pair_comm, Finset.erase_insert (by simpa using hne.symm)]
  have hact : S.act X.sign X.sign X.diff (fun T y => X.diff T y v) {r, s} z =
      X.diff {r} z (X.diff {s} z v) - X.diff {s} z (X.diff {r} z v) := by
    have he : (∅ : Finset (Root n ℓ)) ≠ {s} := (Finset.singleton_ne_empty s).symm
    have hp : ({s} : Finset (Root n ℓ)).powerset = {∅, {s}} := by
      ext T
      simp [Finset.subset_singleton_iff]
    rw [BorelSpace.act, Forms.mul, Finset.sum_powerset_insert (by simpa using hne),
      hp, Finset.sum_pair he, Finset.sum_pair he]
    simp [h0, hr, hs, h12, h21, heven, Finset.sdiff_singleton_eq_erase, sub_eq_add_neg, add_comm]
  have hce' : S.ce X.rep (fun T y => X.diff T y v) {r, s} z =
      S.lie X.rep r (fun y => X.diff {s} y v) z - S.lie X.rep s (fun y => X.diff {r} y v) z := by
    simp only [BorelSpace.ce, BorelSpace.ceOn, Finset.sum_apply, Pi.sub_apply]
    have hb : ∀ q : Root n ℓ, S.bracketForm q (fun T y => X.diff T y v) {r, s} z = 0 :=
      fun q => by
        simp only [BorelSpace.bracketForm, Finset.sum_apply]
        refine Finset.sum_eq_zero fun j _ => ?_
        simp only [Forms.ext_apply]
        split_ifs with h1 h2
        · exfalso
          have h2' := Finset.mem_of_mem_erase h2
          have h3 := Finset.ne_of_mem_erase h2
          simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2'
          rcases h1 with h1 | h1 <;> rcases h2' with h2' | h2'
          · exact h3 (h2'.trans h1.symm)
          · exact hrs.ne (by rw [← h1, ← h2'])
          · exact hrs.ne (by rw [← h1, ← h2'])
          · exact h3 (h2'.trans h1.symm)
        · simp
        · rfl
    simp only [hb, sub_zero, Finset.mem_univ, Finset.filter_true, Forms.ext_apply]
    rw [Finset.sum_eq_add r s hne (fun q _ hq => by simp [hq]) (by simp) (by simp)]
    simp [hr, hs, h12, h21, BorelSpace.lieForm, sub_eq_add_neg]
  rw [BorelSpace.totalOp, Pi.add_apply, Pi.add_apply, hce', hact] at htot
  refine htot.trans ?_
  rw [BorelSpace.potentialMul, Forms.single_apply_ne (Finset.insert_ne_empty _ _)]
  exact smul_zero _

end MatrixFactorization.EquivariantFactorization
