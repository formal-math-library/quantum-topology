/-
The classification of indecomposable Cartan matrices of finite type, and of the Cartan matrices
of irreducible reduced crystallographic root systems.
-/
import Canon.Lemmas.LieAlgebra.Classification.CartanMatrixExceptional
import Canon.Lemmas.LieAlgebra.Classification.CartanMatrixTypeA
import Canon.Lemmas.LieAlgebra.Classification.CartanMatrixTypeBC
import Canon.Lemmas.LieAlgebra.Classification.CartanMatrixTypeD
import Mathlib.LinearAlgebra.RootSystem.CartanMatrix

/-!
# Classification of Cartan matrices of finite type

An indecomposable Cartan matrix of finite type is, after relabelling its indices, one of `A n`
(`1 ≤ n`), `B n` (`2 ≤ n`), `C n` (`3 ≤ n`), `D n` (`4 ≤ n`), `E₆`, `E₇`, `E₈`, `F₄`, `G₂`.

The proof is by induction on the number of indices. A matrix of finite type has a row with
positive sum; its index `v` is joined to exactly one other index `w`, with `M v w = -1` and
`-3 ≤ M w v`, unless `v` is the only index. Removing `v` leaves an indecomposable matrix of finite
type, standard by induction, and the given matrix is its extension at `w`; the extensions of the
matrices of the list that are of finite type are again in the list.

## Main results

* `CartanMatrix.IsFiniteType.isStandard`: the classification for matrices satisfying
  `CartanMatrix.IsFiniteType` and `CartanMatrix.IsIndecomposable`.
* `CartanMatrix.exists_reindex_eq_of_posDef`: the classification for integer matrices with
  diagonal `2`, nonpositive off-diagonal entries, symmetric zero pattern, a positive definite
  symmetrisation, and connected diagram.
* `RootPairing.Base.exists_cartanMatrix_reindex_eq`: the Cartan matrix of a base of an
  irreducible reduced crystallographic root system is in the list.
-/

universe u

namespace CartanMatrix

open Matrix

/-- An extension of a Cartan matrix of the classification by a vertex joined to one vertex, with
bond `-3 ≤ b ≤ -1`, that is of finite type, is standard. -/
theorem IsDynkin.isStandard_extend {n : ℕ} {X : Matrix (Fin n) (Fin n) ℤ} (hX : IsDynkin X)
    (p : Fin n) {b : ℤ} (hb : -3 ≤ b) (hb' : b ≤ -1) (h : IsFiniteType (extend X p b)) :
    IsStandard (extend X p b) := by
  cases hX with
  | A n hn => exact isStandard_extend_A p hb hb' h
  | B n hn => exact isStandard_extend_B hn p hb' h
  | C n hn => exact isStandard_extend_C hn p hb' h
  | D n hn => exact isStandard_extend_D hn p hb' h
  | E₆ => exact isStandard_extend_E₆ p hb' h
  | E₇ => exact isStandard_extend_E₇ p hb' h
  | E₈ => exact absurd h (not_isFiniteType_extend_E₈ p hb')
  | F₄ => exact absurd h (not_isFiniteType_extend_F₄ p hb')
  | G₂ => exact absurd h (not_isFiniteType_extend_G₂ p hb')

/-- An indecomposable Cartan matrix of finite type on `N + 1` indices is standard. -/
theorem IsFiniteType.isStandard_of_card (N : ℕ) :
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℤ},
      IsFiniteType M → IsIndecomposable M → Fintype.card ι = N + 1 → IsStandard M := by
  induction N with
  | zero =>
    intro ι _ _ M hM _ hcard
    obtain ⟨v, hv⟩ := Fintype.card_eq_one_iff.mp hcard
    refine (IsDynkin.A 1 le_rfl).isStandard (f := fun _ => v)
      ⟨fun a c _ => Subsingleton.elim a c, fun y => ⟨0, (hv y).symm⟩⟩ ?_
    ext i j
    simp [hM.diag, A, Subsingleton.elim i j]
  | succ N ih =>
    intro ι _ _ M hM hind hcard
    have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v, hv⟩ := hM.exists_forall_sum_pos
    obtain ⟨w, hwv, hw⟩ : ∃ w, w ≠ v ∧ M w v ≠ 0 := by
      by_contra hcon
      push Not at hcon
      have hall : ∀ j, j = v := fun j => hind (· = v) v j rfl fun i j hi hji => by
        subst hi
        by_contra hne
        exact hji (hcon j hne)
      have : Fintype.card ι ≤ 1 :=
        Fintype.card_le_one_iff.mpr fun a c => (hall a).trans (hall c).symm
      omega
    have hvw : M v w = -1 := by
      have h0 : M v w ≠ 0 := fun h0 => hw (hM.zero_symm _ _ h0)
      have h1 := hv {w} (by simpa using hwv.symm)
      have h2 := hM.nonpos v w hwv.symm
      rw [Finset.sum_singleton] at h1
      omega
    have hvk : ∀ k, k ≠ v → k ≠ w → M v k = 0 := fun k hkv hkw => by
      have h1 := hv {w, k} (by simp [hwv.symm, hkv.symm])
      have h2 := hM.nonpos v k hkv.symm
      rw [Finset.sum_pair hkw.symm, hvw] at h1
      omega
    have hb' : M w v ≤ -1 := by
      have := hM.nonpos w v hwv
      omega
    have hb : -3 ≤ M w v := by
      have := hM.mul_lt_four hwv.symm
      rw [hvw] at this
      omega
    have hM' : IsFiniteType (M.submatrix (Subtype.val : {k // k ≠ v} → ι) Subtype.val) :=
      hM.submatrix Subtype.val_injective
    have hind' : IsIndecomposable (M.submatrix (Subtype.val : {k // k ≠ v} → ι) Subtype.val) := by
      intro q i j hqi hq
      have key := hind (fun k => if h : k ≠ v then q ⟨k, h⟩ else q ⟨w, hwv⟩) i.1 j.1
        (by simpa [i.2] using hqi) fun a c ha hca => ?_
      · simpa [j.2] using key
      · by_cases hav : a = v
        · have haq : q ⟨w, hwv⟩ := by simpa [hav] using ha
          by_cases hcv : c = v
          · simpa [hcv] using haq
          · have hcw : c = w := by
              by_contra hcw
              exact hca (hM.zero_symm _ _ (hav ▸ hvk c hcv hcw))
            simpa [hcw, hwv] using haq
        · have haq : q ⟨a, hav⟩ := by simpa [hav] using ha
          by_cases hcv : c = v
          · have haw : a = w := by
              by_contra haw
              exact hca (hcv ▸ hvk a hav haw)
            simpa [hcv, haw] using haq
          · simpa [hcv] using hq ⟨a, hav⟩ ⟨c, hcv⟩ haq hca
    have hcard' : Fintype.card {k // k ≠ v} = N + 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard]
      rfl
    obtain ⟨n, X, hX, f, hf, hfX⟩ := ih hM' hind' hcard'
    obtain ⟨p, hp⟩ := hf.surjective ⟨w, hwv⟩
    have hpw : (f p).1 = w := congrArg Subtype.val hp
    have hg : Function.Bijective (Fin.lastCases v fun k => (f k).1 : Fin (n + 1) → ι) := by
      refine ⟨fun i j hij => ?_, fun y => ?_⟩
      · induction i using Fin.lastCases with
        | last =>
          induction j using Fin.lastCases with
          | last => rfl
          | cast j => exact absurd (by simpa using hij.symm) (f j).2
        | cast i =>
          induction j using Fin.lastCases with
          | last => exact absurd (by simpa using hij) (f i).2
          | cast j => simpa [Subtype.val_inj, hf.injective.eq_iff] using hij
      · by_cases hy : y = v
        · exact ⟨Fin.last n, by simp [hy]⟩
        · obtain ⟨k, hk⟩ := hf.surjective ⟨y, hy⟩
          exact ⟨k.castSucc, by simp [hk]⟩
    have hext := submatrix_lastCases_eq_extend M (v := v) (fun k => (f k).1) p (hM.diag v)
      (by rw [hpw, hvw]) fun k hk => by
        have hkw : (f k).1 ≠ w := fun h => hk (hf.injective (Subtype.ext (h.trans hpw.symm)))
        have h0 := hvk _ (f k).2 hkw
        exact ⟨h0, hM.zero_symm _ _ h0⟩
    have hfX' : M.submatrix (fun k => (f k).1) (fun k => (f k).1) = X := hfX
    rw [hfX', hpw] at hext
    refine IsStandard.of_submatrix hg ?_
    rw [hext]
    refine hX.isStandard_extend p hb hb' ?_
    rw [← hext]
    exact hM.submatrix hg.injective

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {M : Matrix ι ι ℤ}

/-- **Classification of Cartan matrices of finite type**: an indecomposable Cartan matrix of
finite type is, after relabelling, one of `A n`, `B n`, `C n`, `D n`, `E₆`, `E₇`, `E₈`, `F₄`,
`G₂`. -/
theorem IsFiniteType.isStandard (hM : IsFiniteType M) (hind : IsIndecomposable M) :
    IsStandard M :=
  hM.isStandard_of_card (Fintype.card ι - 1) hind (by have := Fintype.card_pos (α := ι); omega)

/-- **Classification of Cartan matrices of finite type**, for matrices: an integer matrix with
diagonal entries `2`, nonpositive off-diagonal entries and symmetric zero pattern, that a
positive diagonal matrix makes positive definite, and whose diagram is connected, is one of
`A n`, `B n`, `C n`, `D n`, `E₆`, `E₇`, `E₈`, `F₄`, `G₂` after relabelling its indices. -/
theorem exists_reindex_eq_of_posDef (M : Matrix ι ι ℤ) (hdiag : ∀ i, M i i = 2)
    (hoff : ∀ i j, i ≠ j → M i j ≤ 0) (hzero : ∀ i j, M i j = 0 → M j i = 0)
    (hpos : ∃ d : ι → ℤ, (∀ i, 0 < d i) ∧ (diagonal d * M).PosDef)
    (hconn : ∀ (p : ι → Prop) (i j : ι), p i → (∀ i j, p i → M j i ≠ 0 → p j) → p j) :
    (∃ n, 1 ≤ n ∧ ∃ e : ι ≃ Fin n, M.reindex e e = A n) ∨
    (∃ n, 2 ≤ n ∧ ∃ e : ι ≃ Fin n, M.reindex e e = B n) ∨
    (∃ n, 3 ≤ n ∧ ∃ e : ι ≃ Fin n, M.reindex e e = C n) ∨
    (∃ n, 4 ≤ n ∧ ∃ e : ι ≃ Fin n, M.reindex e e = D n) ∨
    (∃ e : ι ≃ Fin 6, M.reindex e e = E₆) ∨ (∃ e : ι ≃ Fin 7, M.reindex e e = E₇) ∨
    (∃ e : ι ≃ Fin 8, M.reindex e e = E₈) ∨ (∃ e : ι ≃ Fin 4, M.reindex e e = F₄) ∨
    ∃ e : ι ≃ Fin 2, M.reindex e e = G₂ := by
  obtain ⟨d, hd, hdM⟩ := hpos
  obtain ⟨n, X, hX, f, hf, hfX⟩ :=
    (isFiniteType_of_posDef hdiag hoff hzero hd hdM).isStandard hconn
  have he : M.reindex (Equiv.ofBijective f hf).symm (Equiv.ofBijective f hf).symm = X := hfX
  cases hX with
  | A n hn => exact .inl ⟨n, hn, _, he⟩
  | B n hn => exact .inr (.inl ⟨n, hn, _, he⟩)
  | C n hn => exact .inr (.inr (.inl ⟨n, hn, _, he⟩))
  | D n hn => exact .inr (.inr (.inr (.inl ⟨n, hn, _, he⟩)))
  | E₆ => exact .inr (.inr (.inr (.inr (.inl ⟨_, he⟩))))
  | E₇ => exact .inr (.inr (.inr (.inr (.inr (.inl ⟨_, he⟩)))))
  | E₈ => exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, he⟩))))))
  | F₄ => exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, he⟩)))))))
  | G₂ => exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨_, he⟩)))))))

end CartanMatrix

/-- **Classification of irreducible root systems**: the Cartan matrix of a base of an irreducible
reduced crystallographic root system is one of `A n`, `B n`, `C n`, `D n`, `E₆`, `E₇`, `E₈`,
`F₄`, `G₂` after relabelling the simple roots. -/
theorem RootPairing.Base.exists_cartanMatrix_reindex_eq {ι R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {P : RootPairing ι R M N}
    [P.IsCrystallographic] [CharZero R] [IsDomain R] [Finite ι] [DecidableEq ι] [P.IsRootSystem]
    [P.IsReduced] [P.IsIrreducible] (b : P.Base) :
    (∃ n, 1 ≤ n ∧ ∃ e : b.support ≃ Fin n, b.cartanMatrix.reindex e e = CartanMatrix.A n) ∨
    (∃ n, 2 ≤ n ∧ ∃ e : b.support ≃ Fin n, b.cartanMatrix.reindex e e = CartanMatrix.B n) ∨
    (∃ n, 3 ≤ n ∧ ∃ e : b.support ≃ Fin n, b.cartanMatrix.reindex e e = CartanMatrix.C n) ∨
    (∃ n, 4 ≤ n ∧ ∃ e : b.support ≃ Fin n, b.cartanMatrix.reindex e e = CartanMatrix.D n) ∨
    (∃ e : b.support ≃ Fin 6, b.cartanMatrix.reindex e e = CartanMatrix.E₆) ∨
    (∃ e : b.support ≃ Fin 7, b.cartanMatrix.reindex e e = CartanMatrix.E₇) ∨
    (∃ e : b.support ≃ Fin 8, b.cartanMatrix.reindex e e = CartanMatrix.E₈) ∨
    (∃ e : b.support ≃ Fin 4, b.cartanMatrix.reindex e e = CartanMatrix.F₄) ∨
    ∃ e : b.support ≃ Fin 2, b.cartanMatrix.reindex e e = CartanMatrix.G₂ := by
  have : Nonempty ι := by
    by_contra hι
    rw [not_nonempty_iff] at hι
    have := RootPairing.IsIrreducible.nontrivial P
    have h := RootPairing.IsRootSystem.span_root_eq_top (P := P)
    rw [Set.range_eq_empty, Submodule.span_empty] at h
    exact bot_ne_top h
  have : Nonempty b.support := b.support_nonempty.to_subtype
  exact CartanMatrix.exists_reindex_eq_of_posDef b.cartanMatrix b.cartanMatrix_apply_same
    b.cartanMatrix_le_zero_of_ne (fun _ _ h => b.cartanMatrix_apply_eq_zero_iff_symm.mp h)
    b.exists_cartanMatrix_diagaonal_mul_posDef fun p _ _ hi hp =>
      b.induction_on_cartanMatrix p hi hp
