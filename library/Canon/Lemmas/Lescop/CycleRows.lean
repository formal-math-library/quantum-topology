/-
The order of the Alexander module of a closed braid with loop words of some cycles killed.
-/
import Canon.Lemmas.Alexander.MultiFoxCyclic
import Canon.Lemmas.Burau.MultiFoxColoured
import Canon.Lemmas.Dichromatic.FixedStates
import Canon.Lemmas.RingTheory.AdjugateOrder
import Canon.Lemmas.RingTheory.ModuleOrder

/-!
# Killing the parallels of some components of a closed braid

Let a group be presented by the Artin relators of a braid word `w` and the loop words of one
strand in each of some cycles, not all, and let `φ` be a homomorphism onto `ℤ`, with `τ = φ x` on
the strands of a cycle.  A loop word `B` of a strand `k` commutes with `x_k` modulo the relators,
so `(1 - τ) dB` is a combination of the rows of the relators of its cycle, with a unit at `k`.
Replacing these rows and one redundant row by the `dB` and by the row of a word with value `1`
gives a square presentation of the Alexander module, and its determinant is that of the relators
divided by the numbers `1 - τ`.

## Main results

* `Lescop.associated_order_mul_eq_adjugate`.
-/

open AddMonoidAlgebra Alexander Burau
open scoped BigOperators

noncomputable section

namespace Lescop

section Matrix

variable {R : Type*} [CommRing R] {α S : Type*} [Fintype α] [DecidableEq α]
  [Fintype S]

/-- Some rows of a matrix replaced by others. -/
def replaceRows (J : Matrix α α R) (f : S → α) (v : S → α → R) : Matrix α α R :=
  fun r => Function.extend f v J r

variable {J : Matrix α α R} {f : S → α} {v : S → α → R} {z : S → R} {u : S → α → R} {K : α}

/-- Replacing the rows and the redundant row keeps the span. -/
theorem span_replaceRows (hf : Function.Injective f) (hK : ∀ i, f i ≠ K)
    (hv : ∀ i, z i • v i = ∑ j, u i j • J j) (hu : ∀ i, IsUnit (u i (f i)))
    (huf : ∀ i i', i ≠ i' → u i (f i') = 0) (huK : ∀ i, u i K = 0) {ν : α → R}
    (hν : Matrix.vecMul ν J = 0) (hνK : IsUnit (ν K)) (g : α → R) :
    Submodule.span R (Set.range ((replaceRows J f v).updateRow K g)) =
      Submodule.span R {g} ⊔ Submodule.span R (Set.range J ∪ Set.range v) := by
  set Q := (replaceRows J f v).updateRow K g
  have hQK : Q K = g := Matrix.updateRow_self
  have hQf : ∀ i, Q (f i) = v i := fun i =>
    (Matrix.updateRow_ne (hK i)).trans (hf.extend_apply v J i)
  have hQne : ∀ r, r ≠ K → (∀ i, f i ≠ r) → Q r = J r := fun r h h' =>
    (Matrix.updateRow_ne h).trans (Function.extend_apply' v J r fun ⟨i, hi⟩ => h' i hi)
  refine le_antisymm (Submodule.span_le.2 ?_) (sup_le ?_ (Submodule.span_le.2 ?_))
  · rintro _ ⟨r, rfl⟩
    rcases eq_or_ne r K with rfl | hr
    · rw [hQK]
      exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
    refine Submodule.mem_sup_right (Submodule.subset_span ?_)
    by_cases h : ∃ i, f i = r
    · obtain ⟨i, rfl⟩ := h
      exact Or.inr ⟨i, (hQf i).symm⟩
    · exact Or.inl ⟨r, (hQne r hr fun i hi => h ⟨i, hi⟩).symm⟩
  · exact (Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.subset_span ⟨K, hQK⟩)
  · have hmem : ∀ r, Q r ∈ Submodule.span R (Set.range Q) := fun r =>
      Submodule.subset_span ⟨r, rfl⟩
    have hoff : ∀ r, r ≠ K → J r ∈ Submodule.span R (Set.range Q) := by
      intro r hr
      by_cases h : ∃ i, f i = r
      · obtain ⟨i, rfl⟩ := h
        obtain ⟨c, hc⟩ := hu i
        have h1 := hv i
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (f i)), ← hc, ← sub_eq_iff_eq_add] at h1
        rw [show J (f i) = (↑c⁻¹ : R) • ((c : R) • J (f i)) by
          rw [smul_smul, Units.inv_mul, one_smul], ← h1]
        refine Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.smul_mem _ _ ?_)
          (Submodule.sum_mem _ fun j hj => ?_))
        · rw [← hQf i]; exact hmem _
        · by_cases h' : ∃ i', f i' = j
          · obtain ⟨i', rfl⟩ := h'
            rw [huf i i' fun e => (Finset.mem_erase.1 hj).1 (e ▸ rfl), zero_smul]
            exact Submodule.zero_mem _
          · rcases eq_or_ne j K with rfl | hjK
            · rw [huK i, zero_smul]
              exact Submodule.zero_mem _
            · rw [← hQne j hjK fun i' hi => h' ⟨i', hi⟩]
              exact Submodule.smul_mem _ _ (hmem _)
      · rw [← hQne r hr fun i hi => h ⟨i, hi⟩]
        exact hmem _
    rintro _ (⟨r, rfl⟩ | ⟨i, rfl⟩)
    · rcases eq_or_ne r K with rfl | hr
      · obtain ⟨c, hc⟩ := hνK
        have h1 : ∑ j, ν j • J j = 0 := by
          rw [← hν]
          funext t
          simp [Matrix.vecMul, dotProduct, Finset.sum_apply]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r), ← hc, add_eq_zero_iff_eq_neg] at h1
        rw [SetLike.mem_coe, show J r = (↑c⁻¹ : R) • ((c : R) • J r) by
          rw [smul_smul, Units.inv_mul, one_smul], h1]
        exact Submodule.smul_mem _ _ (Submodule.neg_mem _ (Submodule.sum_mem _ fun j hj =>
          Submodule.smul_mem _ _ (hoff j (Finset.mem_erase.1 hj).1)))
      · exact hoff r hr
    · rw [← hQf i]; exact hmem _

/-- The determinant with the rows replaced, times the multipliers, is that of the matrix with one
row replaced, times the coefficients at the replaced rows. -/
theorem det_replaceRows (hf : Function.Injective f) (hK : ∀ i, f i ≠ K)
    (hv : ∀ i, z i • v i = ∑ j, u i j • J j)
    (huf : ∀ i i', i ≠ i' → u i (f i') = 0) (huK : ∀ i, u i K = 0) (g : α → R) :
    (∏ i, z i) * ((replaceRows J f v).updateRow K g).det =
      (∏ i, u i (f i)) * (J.updateRow K g).det := by
  classical
  set Q := (replaceRows J f v).updateRow K g
  set U : Matrix α α R := fun r => Function.extend f u (1 : Matrix α α R) r
  set d : α → R := fun r => Function.extend f z (1 : α → R) r
  have hUf : ∀ i, U (f i) = u i := fun i => hf.extend_apply u _ i
  have hUne : ∀ r, (∀ i, f i ≠ r) → U r = (1 : Matrix α α R) r := fun r h =>
    Function.extend_apply' u _ r fun ⟨i, hi⟩ => h i hi
  have hprod : Matrix.diagonal d * Q = U * J.updateRow K g := by
    refine Matrix.ext fun r c => ?_
    rw [Matrix.diagonal_mul]
    by_cases h : ∃ i, f i = r
    · obtain ⟨i, rfl⟩ := h
      rw [Matrix.mul_apply, show d (f i) = z i from hf.extend_apply z (1 : α → R) i, hUf,
        show Q (f i) = v i from (Matrix.updateRow_ne (hK i)).trans (hf.extend_apply v J i)]
      have h1 := congrFun (hv i) c
      simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply] at h1
      rw [h1]
      refine Finset.sum_congr rfl fun j _ => ?_
      rcases eq_or_ne j K with rfl | hj
      · rw [huK, zero_mul, zero_mul]
      · rw [Matrix.updateRow_ne hj]
    · have h' : ∀ i, f i ≠ r := fun i hi => h ⟨i, hi⟩
      rw [show d r = 1 from Function.extend_apply' z (1 : α → R) r h, one_mul, Matrix.mul_apply,
        hUne r h',
        Finset.sum_eq_single r (fun j _ hj => by rw [Matrix.one_apply_ne hj.symm, zero_mul])
          (fun h => absurd (Finset.mem_univ r) h), Matrix.one_apply_eq, one_mul]
      rcases eq_or_ne r K with rfl | hr
      · rw [show Q r = g from Matrix.updateRow_self, Matrix.updateRow_self]
      · rw [Matrix.updateRow_ne hr, show Q r = J r from (Matrix.updateRow_ne hr).trans
          (Function.extend_apply' v J r h)]
  have hd : ∏ r, d r = ∏ i, z i := by
    rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.map ⟨f, hf⟩)), Finset.prod_map]
    · exact Finset.prod_congr rfl fun i _ => hf.extend_apply z (1 : α → R) i
    · exact fun r _ hr => Function.extend_apply' z (1 : α → R) r fun ⟨i, hi⟩ =>
        hr (Finset.mem_map.2 ⟨i, Finset.mem_univ _, hi⟩)
  have hU : U.det = ∏ i, u i (f i) := by
    rw [Matrix.twoBlockTriangular_det U (· ∈ Set.range f) fun r hr c hc => ?_]
    · let : Fintype {r // r ∈ Set.range f} := Subtype.fintype _
      have e : U.toSquareBlockProp (· ∈ Set.range f) =
          Matrix.diagonal fun r => U r.1 r.1 := by
        refine Matrix.ext fun ⟨r, i, hi⟩ ⟨c, i', hi'⟩ => ?_
        subst hi hi'
        rcases eq_or_ne i i' with rfl | hne
        · simp [Matrix.toSquareBlockProp, Matrix.diagonal]
        · rw [Matrix.diagonal_apply_ne _ fun e => hne (hf (congrArg Subtype.val e))]
          show U (f i) (f i') = 0
          rw [hUf, huf i i' hne]
      have e' : U.toSquareBlockProp (fun r => r ∉ Set.range f) = 1 := by
        refine Matrix.ext fun ⟨r, hr⟩ ⟨c, hc⟩ => ?_
        show U r c = _
        rw [hUne r fun i hi => hr ⟨i, hi⟩, Matrix.one_apply, Matrix.one_apply]
        simp [Subtype.ext_iff]
      rw [e, e', Matrix.det_diagonal, Matrix.det_one, mul_one,
        ← Equiv.prod_comp (Equiv.ofInjective f hf) fun r => U r.1 r.1]
      exact Finset.prod_congr rfl fun i _ => by rw [Equiv.ofInjective_apply, hUf]
    · rw [hUne r fun i hi => hr ⟨i, hi⟩, Matrix.one_apply_ne]
      rintro rfl
      exact hr hc
  have h := congrArg Matrix.det hprod
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, hd, hU] at h
  exact h

/-- The determinant with the rows replaced is that of the matrix with one row replaced, divided by
the multipliers. -/
theorem associated_det_replaceRows (hf : Function.Injective f) (hK : ∀ i, f i ≠ K)
    (hv : ∀ i, z i • v i = ∑ j, u i j • J j) (hu : ∀ i, IsUnit (u i (f i)))
    (huf : ∀ i i', i ≠ i' → u i (f i') = 0) (huK : ∀ i, u i K = 0) (g : α → R) :
    Associated ((∏ i, z i) * ((replaceRows J f v).updateRow K g).det)
      (J.updateRow K g).det := by
  rw [det_replaceRows hf hK hv huf huK g]
  exact associated_unit_mul_left _ _ (IsUnit.prod_iff.2 fun i _ => hu i)

/-- For a matrix with a vector in its kernel the determinant with one row replaced is a multiple
of a cofactor. -/
theorem det_updateRow_mul (J : Matrix α α R) {s : α → R} (hs : J.mulVec s = 0) (g : α → R)
    (K l : α) : (J.updateRow K g).det * s l = (g ⬝ᵥ s) * J.adjugate l K := by
  have h := Matrix.mulVec_mulVec s (J.updateRow K g).adjugate (J.updateRow K g)
  have h1 : (J.updateRow K g).mulVec s = Pi.single K (g ⬝ᵥ s) := by
    funext r
    rcases eq_or_ne r K with rfl | hr
    · simp [Matrix.mulVec]
    · rw [Pi.single_eq_of_ne hr]
      show (J.updateRow K g) r ⬝ᵥ s = 0
      rw [Matrix.updateRow_ne hr]
      exact congrFun hs r
  rw [h1, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at h
  have h2 := congrFun h l
  rw [Matrix.mulVec_single, Pi.smul_apply, Pi.smul_apply, Matrix.col_apply,
    MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, smul_eq_mul] at h2
  rw [← h2, Matrix.adjugate_apply J, Matrix.adjugate_apply, Matrix.updateRow_idem, mul_comm]

end Matrix

section Word

variable {n : ℕ} {A : Type*} [AddCommGroup A] (w : List (Fin (n - 1) × Bool))
  (χ : FreeGroup (Fin n) →* Multiplicative A)

/-- The product of the first `i` conjugators along the strand at `k`. -/
def partialLoop (k : Fin n) (i : ℕ) : FreeGroup (Fin n) :=
  ((List.range i).map fun j => Braid.strandConjugator w ((Braid.strandPerm w)^[j] k)).prod

theorem partialLoop_succ (k : Fin n) (i : ℕ) : partialLoop w k (i + 1) =
    partialLoop w k i * Braid.strandConjugator w ((Braid.strandPerm w)^[i] k) := by
  rw [partialLoop, partialLoop, List.range_succ, List.map_append, List.prod_append]
  simp

variable {w χ}

/-- A homomorphism trivial on the relators is constant along the strands. -/
theorem apply_strandPerm (hχ : ∀ k, χ (Braid.artinRelator w k) = 1) (k : Fin n) :
    χ (FreeGroup.of (Braid.strandPerm w k)) = χ (FreeGroup.of k) := by
  rw [← Braid.map_artinWordEquiv_of χ w k]
  exact DFunLike.congr_fun (comp_artinWordEquiv_eq_self w χ hχ) (FreeGroup.of k)

theorem apply_iterate_strandPerm (hχ : ∀ k, χ (Braid.artinRelator w k) = 1) (k : Fin n) (i : ℕ) :
    χ (FreeGroup.of ((Braid.strandPerm w)^[i] k)) = χ (FreeGroup.of k) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', apply_strandPerm hχ, ih]

/-- The differential of a generator carried along a strand. -/
theorem multiRow_partialLoop_conj (hχ : ∀ k, χ (Braid.artinRelator w k) = 1) (k : Fin n)
    (i : ℕ) :
    multiRow χ (partialLoop w k i * FreeGroup.of ((Braid.strandPerm w)^[i] k) *
        (partialLoop w k i)⁻¹) =
      multiRow χ (FreeGroup.of k) + ∑ j ∈ Finset.range i,
        single ((χ (FreeGroup.of k)).toAdd + (χ (partialLoop w k j)).toAdd) (1 : ℤ) •
          multiRow χ (Braid.artinRelator w ((Braid.strandPerm w)^[j] k)) := by
  induction i with
  | zero => simp [partialLoop]
  | succ i ih =>
    set q := (Braid.strandPerm w)^[i] k with hq
    set P := partialLoop w k i with hP
    have e : partialLoop w k (i + 1) * FreeGroup.of ((Braid.strandPerm w)^[i + 1] k) *
        (partialLoop w k (i + 1))⁻¹ =
          P * FreeGroup.of q * P⁻¹ * (P * Braid.artinRelator w q * P⁻¹) := by
      rw [partialLoop_succ, Function.iterate_succ_apply', ← hq, ← hP, Braid.artinRelator,
        Braid.artinWordEquiv_of_eq_strandConjugator]
      group
    have hc : χ (P * FreeGroup.of q * P⁻¹) = χ (FreeGroup.of k) := by
      rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm, hq, apply_iterate_strandPerm hχ]
    rw [e, multiRow_mul, ih, multiRow_conj χ P _ (hχ q), hc, smul_smul, single_mul_single,
      mul_one, Finset.sum_range_succ, add_assoc]

/-- The coefficients of the rows of the relators in the differential of a loop word. -/
def loopCoeff (w : List (Fin (n - 1) × Bool)) (χ : FreeGroup (Fin n) →* Multiplicative A)
    (k j : Fin n) : AddMonoidAlgebra ℤ A :=
  ∑ i ∈ Finset.range (Function.minimalPeriod (Braid.strandPerm w) k),
    if (Braid.strandPerm w)^[i] k = j then
      single ((χ (FreeGroup.of k)).toAdd + (χ (partialLoop w k i)).toAdd) 1 else 0

/-- The differential of a loop word times `1 - τ` is a combination of the relators. -/
theorem smul_multiRow_loopWord (hχ : ∀ k, χ (Braid.artinRelator w k) = 1) (k : Fin n)
    (hB : χ (Dichromatic.loopWord w k) = 1) :
    (1 - single (χ (FreeGroup.of k)).toAdd (1 : ℤ)) • multiRow χ (Dichromatic.loopWord w k) =
      ∑ j, loopCoeff w χ k j • multiRow χ (Braid.artinRelator w j) := by
  have h := multiRow_partialLoop_conj hχ k (Function.minimalPeriod (Braid.strandPerm w) k)
  rw [Function.iterate_minimalPeriod, show partialLoop w k
    (Function.minimalPeriod (Braid.strandPerm w) k) = Dichromatic.loopWord w k from rfl,
    multiRow_mul, multiRow_mul, map_mul, hB, one_mul, toAdd_one, ← one_def, one_smul,
    multiRow_inv, map_inv, hB, inv_one, toAdd_one, ← one_def, one_smul] at h
  have h1 : ∀ j, loopCoeff w χ k j • multiRow χ (Braid.artinRelator w j) =
      ∑ i ∈ Finset.range (Function.minimalPeriod (Braid.strandPerm w) k),
        if (Braid.strandPerm w)^[i] k = j then
          (single ((χ (FreeGroup.of k)).toAdd + (χ (partialLoop w k i)).toAdd) (1 : ℤ) :
            AddMonoidAlgebra ℤ A) • multiRow χ (Braid.artinRelator w j) else 0 := fun j => by
    simp [loopCoeff, Finset.sum_smul, ite_smul]
  simp only [h1]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [add_right_comm, ← sub_eq_iff_eq_add'] at h
  rw [← h, sub_smul, one_smul, smul_neg]
  abel

/-- The coefficient at the strand itself is a monomial. -/
theorem loopCoeff_self (k : Fin n) :
    loopCoeff w χ k k = single (χ (FreeGroup.of k)).toAdd 1 := by
  have hk : k ∈ Function.periodicPts (Braid.strandPerm w) :=
    (Equiv.injective _).mem_periodicPts k
  rw [loopCoeff, Finset.sum_eq_single 0]
  · simp [partialLoop]
  · intro i hi h0
    rw [if_neg]
    exact fun h => h0 (Nat.eq_zero_of_dvd_of_lt
      (Function.IsPeriodicPt.minimalPeriod_dvd h) (Finset.mem_range.1 hi))
  · exact fun h => absurd
      (Finset.mem_range.2 (Function.minimalPeriod_pos_of_mem_periodicPts hk)) h

/-- The coefficients vanish off the cycle. -/
theorem loopCoeff_eq_zero {k j : Fin n} (h : ¬ (Braid.strandPerm w).SameCycle k j) :
    loopCoeff w χ k j = 0 := by
  refine Finset.sum_eq_zero fun i _ => if_neg fun hi => h ⟨i, ?_⟩
  rw [zpow_natCast, Equiv.Perm.coe_pow, hi]

/-- The differential of a product of the first generators. -/
theorem multiRow_initialProd (m : ℕ) (k : Fin n) (hk : k.val < m) :
    multiRow χ (Braid.initialProd n m) k =
      single (χ (Braid.initialProd n k)).toAdd (1 : ℤ) := by
  suffices h : ∀ (m : ℕ) (k : Fin n), multiRow χ (Braid.initialProd n m) k =
      if k.val < m then single (χ (Braid.initialProd n k)).toAdd (1 : ℤ) else 0 by
    rw [h, if_pos hk]
  intro m
  induction m with
  | zero => intro k; simp [Braid.initialProd, multiRow_one]
  | succ m ih =>
    intro k
    by_cases hm : m < n
    · rw [Braid.initialProd, dif_pos hm, multiRow_mul, Pi.add_apply, ih, multiRow_of,
        Pi.smul_apply, Pi.single_apply]
      rcases lt_trichotomy k.val m with hlt | heq | hgt
      · rw [if_pos hlt, if_neg (fun e => by simp [e] at hlt), smul_zero, add_zero,
          if_pos (by omega)]
      · rw [if_neg (by omega), if_pos (Fin.ext heq), if_pos (by omega), zero_add, smul_eq_mul,
          mul_one, heq]
      · rw [if_neg (by omega), if_neg (fun e => by simp [e] at hgt), smul_zero, add_zero,
          if_neg (by omega)]
    · rw [Braid.initialProd, dif_neg hm, mul_one, ih, if_pos (by omega), if_pos (by omega)]

/-- The vector of units that annihilates the rows of the relators. -/
def artinLeftNull (χ : FreeGroup (Fin n) →* Multiplicative A) (k : Fin n) :
    AddMonoidAlgebra ℤ A :=
  multiRow χ (Braid.initialProd n n) k * -single (χ (FreeGroup.of k)).toAdd (1 : ℤ)

theorem artinLeftNull_apply (χ : FreeGroup (Fin n) →* Multiplicative A) (k : Fin n) :
    artinLeftNull χ k =
      -single ((χ (Braid.initialProd n k)).toAdd + (χ (FreeGroup.of k)).toAdd) (1 : ℤ) := by
  rw [artinLeftNull, multiRow_initialProd _ k k.isLt, mul_neg, single_mul_single, mul_one]

theorem artinLeftNull_vecMul (hχ : ∀ k, χ (Braid.artinRelator w k) = 1) :
    Matrix.vecMul (artinLeftNull χ) (multiMatrix (Braid.artinRelator w) χ) = 0 := by
  rw [multiMatrix_artinRelator, ← Matrix.vecMul_vecMul,
    show Matrix.vecMul (artinLeftNull χ)
        (Matrix.diagonal fun k => -single (-(χ (FreeGroup.of k)).toAdd) (1 : ℤ)) =
      multiRow χ (Braid.initialProd n n) from funext fun k => by
        rw [Matrix.vecMul_diagonal, artinLeftNull, mul_assoc, neg_mul_neg, single_mul_single,
          add_neg_cancel, mul_one, ← one_def, mul_one]]
  exact multiRow_initialProd_vecMul_one_sub_foxMatrix w χ hχ

end Word

section Order

variable {N m : ℕ} {w : List (Fin (N + 1 - 1) × Bool)} {f : Fin m → Fin (N + 1)}
  {K : Fin (N + 1)} {G : Type*} [Group G] {π : FreeGroup (Fin (N + 1)) →* G}
  {φ : G →* Multiplicative ℤ}

/-- **The order of the Alexander module with some parallels killed.**  The group is presented by
the Artin relators and the loop words at the slots `f i`, which lie in different cycles and not
in that of `K`.  Then the order times the numbers `1 - τᵢ` and `φ x - 1` at the last slot is the
principal cofactor of the relators times `t - 1`, up to a unit. -/
theorem associated_order_mul_eq_adjugate
    (hf : ∀ i i', (Braid.strandPerm w).SameCycle (f i) (f i') → i = i')
    (hK : ∀ i, ¬ (Braid.strandPerm w).SameCycle (f i) K) (hπ : Function.Surjective π)
    (hker : π.ker = Subgroup.normalClosure
      (Set.range (Sum.elim (Braid.artinRelator w) fun i => Dichromatic.loopWord w (f i))))
    (hφ : Function.Surjective φ) {Δ : AddMonoidAlgebra ℤ ℤ}
    (hΔ : Module.IsOrderB (AddMonoidAlgebra ℤ ℤ) (MultiModule φ hφ) Δ) :
    Associated
      ((∏ i, (1 - single (φ (π (FreeGroup.of (f i)))).toAdd (1 : ℤ))) * Δ *
        (single (φ (π (FreeGroup.of (Fin.last N)))).toAdd 1 - 1))
      ((single 1 1 - 1) *
        (multiMatrix (Braid.artinRelator w) (φ.comp π)).adjugate (Fin.last N) (Fin.last N)) := by
  classical
  set χ : FreeGroup (Fin (N + 1)) →* Multiplicative ℤ := φ.comp π
  set J := multiMatrix (Braid.artinRelator w) χ with hJ
  set r := Sum.elim (Braid.artinRelator w) fun i => Dichromatic.loopWord w (f i)
  have hr := comp_relator_eq_one r π φ hker
  have hχ : ∀ k, χ (Braid.artinRelator w k) = 1 := fun k => hr (Sum.inl k)
  have hB : ∀ i, χ (Dichromatic.loopWord w (f i)) = 1 := fun i => hr (Sum.inr i)
  have hinj : Function.Injective f := fun i i' h => hf i i' (h ▸ Equiv.Perm.SameCycle.refl _ _)
  have hfK : ∀ i, f i ≠ K := fun i h => hK i (h ▸ Equiv.Perm.SameCycle.refl _ _)
  have hv : ∀ i, (1 - single (χ (FreeGroup.of (f i))).toAdd (1 : ℤ) : AddMonoidAlgebra ℤ ℤ) •
      multiRow χ (Dichromatic.loopWord w (f i)) = ∑ j, loopCoeff w χ (f i) j • J j := fun i =>
    smul_multiRow_loopWord hχ (f i) (hB i)
  have hu : ∀ i, IsUnit (loopCoeff w χ (f i) (f i)) := fun i => by
    rw [loopCoeff_self]
    exact (Burau.monomialUnit _).isUnit
  have huf : ∀ i i', i ≠ i' → loopCoeff w χ (f i) (f i') = 0 := fun i i' h =>
    loopCoeff_eq_zero fun h' => h (hf i i' h')
  have huK : ∀ i, loopCoeff w χ (f i) K = 0 := fun i => loopCoeff_eq_zero (hK i)
  set ν := artinLeftNull χ
  have hν : Matrix.vecMul ν J = 0 := artinLeftNull_vecMul hχ
  have hνu : ∀ k, IsUnit (ν k) := fun k => by
    rw [show ν k = _ from artinLeftNull_apply χ k]
    exact (Burau.monomialUnit _).isUnit.neg
  obtain ⟨g₀, hg₀⟩ := hφ (Multiplicative.ofAdd 1)
  obtain ⟨g, rfl⟩ := hπ g₀
  have hgen : ∀ a : ℤ, ∃ k : ℤ, a = k • (φ (π g)).toAdd := fun a => ⟨a, by simp [hg₀]⟩
  have hne : (single (φ (π g)).toAdd (1 : ℤ) - 1 : AddMonoidAlgebra ℤ ℤ) ≠ 0 := by
    rw [hg₀, sub_ne_zero, one_def]
    exact fun h => one_ne_zero (AddMonoidAlgebra.single_left_inj one_ne_zero |>.1 h)
  obtain ⟨p, hp, hpker⟩ := exists_presentation_of_generator r π φ hπ hker hφ g hgen hne
  set Q := (replaceRows J f fun i => multiRow χ (Dichromatic.loopWord w (f i))).updateRow K
    (multiRow χ g) with hQ
  have hQspan : LinearMap.ker p = Submodule.span (AddMonoidAlgebra ℤ ℤ) (Set.range Q) := by
    rw [hpker, span_replaceRows hinj hfK hv hu huf huK hν (hνu K), multiRelWith,
      ← Submodule.span_union]
    congr 1
    ext x
    constructor
    · rintro ⟨(_ | (k | i)), rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨k, rfl⟩)
      · exact Or.inr (Or.inr ⟨i, rfl⟩)
    · rintro (rfl | ⟨k, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨none, rfl⟩
      · exact ⟨some (Sum.inl k), rfl⟩
      · exact ⟨some (Sum.inr i), rfl⟩
  have hQord : Module.IsOrderB (AddMonoidAlgebra ℤ ℤ) (MultiModule φ hφ) Q.det := by
    rw [Module.isOrder_iff_elementaryIdeal_zero_of_surjective Q p hp hQspan,
      Matrix.elementaryIdeal_zero_square]
    exact ⟨le_rfl, fun e he => Ideal.span_singleton_le_span_singleton.1 he⟩
  have hs : J.mulVec (augVec χ) = 0 := multiMatrix_mulVec_augVec χ _ hχ
  -- the determinant with the row of `g`
  have h1 := det_updateRow_mul J hs (multiRow χ g) K (Fin.last N)
  rw [multiRow_dotProduct_augVec, show χ g = φ (π g) from rfl, hg₀, toAdd_ofAdd] at h1
  -- the cofactors in a row are proportional to the left null vector
  have h2 : Associated (J.adjugate (Fin.last N) K) (J.adjugate (Fin.last N) (Fin.last N)) := by
    have h := det_updateRow_mul J.transpose (s := ν)
      (by rw [Matrix.mulVec_transpose]; exact hν) (Pi.single K 1) (Fin.last N) (Fin.last N)
    rw [← Matrix.adjugate_apply, single_dotProduct, one_mul, ← Matrix.adjugate_transpose,
      Matrix.transpose_apply, Matrix.transpose_apply] at h
    exact (associated_mul_unit_right _ _ (hνu _)).trans
      (h ▸ associated_unit_mul_left _ _ (hνu K))
  refine Associated.trans ?_ (h2.mul_left (single 1 1 - 1))
  rw [← h1, mul_comm (∏ i, _) Δ, mul_assoc Δ]
  refine Associated.trans ?_
    ((associated_det_replaceRows hinj hfK hv hu huf huK (multiRow χ g)).mul_right _)
  rw [mul_comm (∏ i, _) Q.det, mul_assoc Q.det]
  exact (hΔ.associated hQord).mul_right _

end Order

end Lescop
