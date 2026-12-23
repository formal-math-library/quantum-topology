/-
Integer matrices of unit determinant are products of elementary row operations.
-/
import Mathlib.Algebra.Exact.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Data.Int.Order.Units

/-!
# Elementary generation of the unimodular matrices over `ℤ`

A monoid of integer matrices that contains the transvections and the changes of one sign contains
every matrix of unit determinant: by the algorithm of Euclid the columns are cleared one after the
other.

## Main results

* `FloerTheory.TorsionNonvanishing.mem_of_isUnit_det`: the generation.
* `FloerTheory.TorsionNonvanishing.exists_adapted`: a unimodular change of coordinates after
  which the kernel of a given matrix is spanned by the first unit vectors.
* `FloerTheory.TorsionNonvanishing.exists_adapted_functional`: a given functional vanishes on all of
  these but one.
* `FloerTheory.TorsionNonvanishing.exists_adapted_even`: the kernel is spanned by vectors with even
  sums.
-/

open Matrix Finset

namespace FloerTheory.TorsionNonvanishing

variable {g : ℕ}

/-- The change of the sign of one coordinate. -/
def signChange (i : Fin g) : Matrix (Fin g) (Fin g) ℤ :=
  diagonal (Function.update 1 i (-1))

theorem signChange_mul_self (i : Fin g) : signChange i * signChange i = 1 := by
  rw [signChange, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext k
  rcases eq_or_ne k i with rfl | h <;> simp [*]

theorem signChange_mul_apply (i : Fin g) (U : Matrix (Fin g) (Fin g) ℤ) (a b : Fin g) :
    (signChange i * U) a b = if a = i then -U a b else U a b := by
  rw [signChange, diagonal_mul]
  rcases eq_or_ne a i with rfl | h <;> simp [*]

variable {G : Submonoid (Matrix (Fin g) (Fin g) ℤ)}
  (ht : ∀ i j : Fin g, i ≠ j → ∀ c : ℤ, transvection i j c ∈ G)
  (hs : ∀ i : Fin g, signChange i ∈ G)

include ht in
theorem mem_of_transvection_mul {U : Matrix (Fin g) (Fin g) ℤ} {i j : Fin g} (h : i ≠ j) (c : ℤ)
    (hU : transvection i j c * U ∈ G) : U ∈ G := by
  have := G.mul_mem (ht i j h (-c)) hU
  rwa [← Matrix.mul_assoc, transvection_mul_transvection_same _ _ h, neg_add_cancel,
    transvection_zero, Matrix.one_mul] at this

include hs in
theorem mem_of_signChange_mul {U : Matrix (Fin g) (Fin g) ℤ} {i : Fin g}
    (hU : signChange i * U ∈ G) : U ∈ G := by
  have := G.mul_mem (hs i) hU
  rwa [← Matrix.mul_assoc, signChange_mul_self, Matrix.one_mul] at this

theorem det_transvection_mul {i j : Fin g} (h : i ≠ j) (c : ℤ) (U : Matrix (Fin g) (Fin g) ℤ) :
    IsUnit (transvection i j c * U).det ↔ IsUnit U.det := by
  rw [det_mul, det_transvection_of_ne i j h, one_mul]

/-- The columns before the `k`th are those of the identity. -/
def IsClearedBefore (k : ℕ) (U : Matrix (Fin g) (Fin g) ℤ) : Prop :=
  ∀ a b : Fin g, (b : ℕ) < k → U a b = if a = b then 1 else 0

theorem IsClearedBefore.transvection_mul {k : ℕ} {U : Matrix (Fin g) (Fin g) ℤ}
    (h : IsClearedBefore k U) {i j : Fin g} (hj : k ≤ (j : ℕ)) (c : ℤ) :
    IsClearedBefore k (transvection i j c * U) := by
  intro a b hb
  rcases eq_or_ne a i with rfl | ha
  · rw [transvection_mul_apply_same, h j b hb, if_neg (fun e => by rw [e] at hj; omega),
      mul_zero, add_zero, h a b hb]
  · rw [transvection_mul_apply_of_ne _ _ _ _ ha, h a b hb]

/-- Of a cleared matrix the entry that alone is non-zero below the cleared columns divides the
determinant. -/
theorem dvd_det {U : Matrix (Fin g) (Fin g) ℤ} {κ r : Fin g} (hc : IsClearedBefore (κ : ℕ) U)
    (hr : (κ : ℕ) ≤ (r : ℕ)) (hother : ∀ a : Fin g, (κ : ℕ) ≤ (a : ℕ) → a ≠ r → U a κ = 0) :
    U r κ ∣ U.det := by
  set v : Fin g → ℤ := fun b => if b = κ then 1 else if (b : ℕ) < (κ : ℕ) then -U b κ else 0 with hv
  have hUv : U *ᵥ v = Pi.single r (U r κ) := by
    funext a
    rw [mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ κ)]
    simp only [hv, if_pos, mul_one]
    rw [Pi.single_apply]
    by_cases ha : (a : ℕ) < (κ : ℕ)
    · rw [Finset.sum_eq_single a]
      · rw [if_neg (fun e : a = κ => by rw [e] at ha; omega), if_pos ha, hc a a ha, if_pos rfl,
          one_mul, add_neg_cancel, if_neg (fun e : a = r => by rw [e] at ha; omega)]
      · intro b hb hba
        rw [if_neg (Finset.ne_of_mem_erase hb)]
        by_cases hbk : (b : ℕ) < (κ : ℕ)
        · rw [hc a b hbk, if_neg (Ne.symm hba), zero_mul]
        · rw [if_neg hbk, mul_zero]
      · intro h
        exact absurd (Finset.mem_erase.2 ⟨fun e => by rw [e] at ha; omega, Finset.mem_univ _⟩) h
    · rw [Finset.sum_eq_zero, add_zero]
      · split_ifs with h
        · rw [h]
        · exact hother a (by omega) h
      · intro b hb
        rw [if_neg (Finset.ne_of_mem_erase hb)]
        by_cases hbk : (b : ℕ) < (κ : ℕ)
        · rw [hc a b hbk, if_neg (fun e : a = b => ha (by rw [e]; exact hbk)), zero_mul]
        · rw [if_neg hbk, mul_zero]
  have h := congrArg (fun w => (U.adjugate *ᵥ w) κ) hUv
  simp only [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, Pi.smul_apply, hv, if_pos,
    smul_eq_mul, mul_one, mulVec_single] at h
  exact ⟨U.adjugate κ r, h.trans (by simp [Matrix.col_apply, mul_comm])⟩

include ht hs in
/-- A column with one unit below the cleared ones is cleared. -/
theorem mem_of_clearing {d k : ℕ} {κ : Fin g}
    (ih : ∀ k : ℕ, k + d = g → ∀ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det →
      IsClearedBefore k U → U ∈ G)
    (hκ : (κ : ℕ) = k) (hk : k + 1 + d = g) {U : Matrix (Fin g) (Fin g) ℤ} (hU : IsUnit U.det)
    (hc : IsClearedBefore k U) {r : Fin g} (hr : k ≤ (r : ℕ))
    (hother : ∀ a : Fin g, k ≤ (a : ℕ) → a ≠ r → U a κ = 0) (hunit : U r κ = 1 ∨ U r κ = -1) :
    U ∈ G := by
  have hone : ∀ (s : Finset (Fin g)) (V : Matrix (Fin g) (Fin g) ℤ), IsUnit V.det →
      IsClearedBefore k V → V κ κ = 1 → (∀ a ∉ s, a ≠ κ → V a κ = 0) → V ∈ G := by
    intro s
    induction s using Finset.induction with
    | empty =>
      intro V hV hcV hone' hz
      refine ih (k + 1) hk V hV fun a b hb => ?_
      rcases Nat.lt_succ_iff_lt_or_eq.1 hb with hb | hb
      · exact hcV a b hb
      · obtain rfl : b = κ := Fin.ext (by omega)
        split_ifs with h
        · rw [h, hone']
        · exact hz a (Finset.notMem_empty a) h
    | @insert i s _ ihs =>
      intro V hV hcV hone' hz
      rcases eq_or_ne i κ with rfl | hi
      · exact ihs V hV hcV hone' fun a ha hak => hz a (by simp [hak, ha]) hak
      refine mem_of_transvection_mul ht hi (-V i κ) (ihs _ ((det_transvection_mul hi _ V).2 hV)
        (hcV.transvection_mul hκ.ge _) ?_ fun a ha hak => ?_)
      · rw [transvection_mul_apply_of_ne _ _ _ _ hi.symm, hone']
      · rcases eq_or_ne a i with rfl | hai
        · rw [transvection_mul_apply_same, hone', mul_one, add_neg_cancel]
        · rw [transvection_mul_apply_of_ne _ _ _ _ hai]
          exact hz a (by simp [hai, ha]) hak
  have hdiag : ∀ V : Matrix (Fin g) (Fin g) ℤ, IsUnit V.det → IsClearedBefore k V →
      (V κ κ = 1 ∨ V κ κ = -1) → V ∈ G := by
    intro V hV hcV h
    rcases h with h | h
    · exact hone Finset.univ V hV hcV h (by simp)
    · refine mem_of_signChange_mul hs (i := κ) (hone Finset.univ _ ?_ (fun a b hb => ?_) ?_
        (by simp))
      · rw [det_mul]
        exact (isUnit_iff_exists_inv.2 ⟨(signChange κ).det,
          by rw [← det_mul, signChange_mul_self, det_one]⟩).mul hV
      · rw [signChange_mul_apply, hcV a b hb]
        have : b ≠ κ := fun e => by rw [e] at hb; omega
        rcases eq_or_ne a κ with rfl | ha <;> simp [*, this.symm]
      · rw [signChange_mul_apply, if_pos rfl, h, neg_neg]
  rcases eq_or_ne r κ with rfl | hrκ
  · exact hdiag U hU hc hunit
  · refine mem_of_transvection_mul ht hrκ.symm 1 (hdiag _
      ((det_transvection_mul hrκ.symm _ U).2 hU) (hc.transvection_mul hr _) ?_)
    rw [transvection_mul_apply_same, hother κ hκ.ge hrκ.symm, zero_add, one_mul]
    exact hunit

include ht hs in
/-- **Elementary generation.** -/
theorem mem_of_isUnit_det {U : Matrix (Fin g) (Fin g) ℤ} (hU : IsUnit U.det) : U ∈ G := by
  suffices H : ∀ d k : ℕ, k + d = g → ∀ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det →
      IsClearedBefore k U → U ∈ G from
    H g 0 (zero_add g) U hU fun _ _ hb => absurd hb (Nat.not_lt_zero _)
  intro d
  induction d with
  | zero =>
    intro k hk U _ hc
    obtain rfl : k = g := by omega
    rw [show U = 1 from Matrix.ext fun a b => by rw [hc a b b.2, one_apply]]
    exact G.one_mem
  | succ d ih =>
    intro k hk
    let κ : Fin g := ⟨k, by omega⟩
    suffices H : ∀ μ : ℕ, ∀ U : Matrix (Fin g) (Fin g) ℤ, IsUnit U.det → IsClearedBefore k U →
        (∑ a ∈ univ.filter (fun a : Fin g => k ≤ (a : ℕ)), (U a κ).natAbs) = μ → U ∈ G from
      fun U hU hc => H _ U hU hc rfl
    intro μ
    induction μ using Nat.strong_induction_on with
    | _ μ ihμ =>
      intro U hU hc hμ
      by_cases htwo : ∃ i j : Fin g, i ≠ j ∧ k ≤ (i : ℕ) ∧ k ≤ (j : ℕ) ∧ U i κ ≠ 0 ∧ U j κ ≠ 0
      · -- the algorithm of Euclid
        obtain ⟨i, j, hij, hi, hj, hi0, hj0, hle⟩ : ∃ i j : Fin g, i ≠ j ∧ k ≤ (i : ℕ) ∧
            k ≤ (j : ℕ) ∧ U i κ ≠ 0 ∧ U j κ ≠ 0 ∧ (U j κ).natAbs ≤ (U i κ).natAbs := by
          obtain ⟨i, j, hij, hi, hj, hi0, hj0⟩ := htwo
          rcases le_total (U j κ).natAbs (U i κ).natAbs with h | h
          · exact ⟨i, j, hij, hi, hj, hi0, hj0, h⟩
          · exact ⟨j, i, hij.symm, hj, hi, hj0, hi0, h⟩
        obtain ⟨c, hc'⟩ : ∃ c : ℤ, (U i κ + c * U j κ).natAbs < (U i κ).natAbs := by
          rcases lt_or_gt_of_ne hi0 with h1 | h1 <;> rcases lt_or_gt_of_ne hj0 with h2 | h2
          · exact ⟨-1, by omega⟩
          · exact ⟨1, by omega⟩
          · exact ⟨1, by omega⟩
          · exact ⟨-1, by omega⟩
        refine mem_of_transvection_mul ht hij c (ihμ _ ?_ _ ((det_transvection_mul hij c U).2 hU)
          (hc.transvection_mul hj c) rfl)
        rw [← hμ]
        refine Finset.sum_lt_sum (fun a _ => ?_) ⟨i, by simpa using hi, ?_⟩
        · rcases eq_or_ne a i with rfl | ha
          · rw [transvection_mul_apply_same]; exact hc'.le
          · rw [transvection_mul_apply_of_ne _ _ _ _ ha]
        · rw [transvection_mul_apply_same]; exact hc'
      push Not at htwo
      -- at most one entry below is non-zero, and it is a unit
      obtain ⟨r, hr, hother⟩ : ∃ r : Fin g, k ≤ (r : ℕ) ∧
          ∀ a : Fin g, k ≤ (a : ℕ) → a ≠ r → U a κ = 0 := by
        by_cases h : ∃ r : Fin g, k ≤ (r : ℕ) ∧ U r κ ≠ 0
        · obtain ⟨r, hr, hr0⟩ := h
          exact ⟨r, hr, fun a ha har => htwo r a har.symm hr ha hr0⟩
        · push Not at h
          exact ⟨κ, le_rfl, fun a ha _ => h a ha⟩
      have hunit : U r κ = 1 ∨ U r κ = -1 :=
        Int.isUnit_iff.1 (isUnit_of_dvd_unit (dvd_det hc hr hother) hU)
      refine mem_of_clearing ht hs ih (k := k) (κ := κ) rfl (by omega) hU hc hr hother hunit

/-- A functional on a lattice vanishes on all vectors of some basis but one. -/
theorem exists_basis_functional {K : Type*} [AddCommGroup K] [Module.Free ℤ K] [Module.Finite ℤ K]
    (f : K →ₗ[ℤ] ℤ) :
    ∃ (k : ℕ) (b : Module.Basis (Fin k) ℤ K), ∀ i j, f (b i) ≠ 0 → f (b j) ≠ 0 → i = j := by
  obtain ⟨l, hl⟩ := Module.projective_lifting_property f.rangeRestrict LinearMap.id
    f.surjective_rangeRestrict
  have hex : Function.Exact (LinearMap.ker f).subtype f.rangeRestrict := fun x => by
    rw [← LinearMap.mem_ker, LinearMap.ker_rangeRestrict]
    simp
  obtain ⟨e, he, -⟩ := hex.splitSurjectiveEquiv Subtype.val_injective ⟨l, hl⟩
  have h1 : Module.finrank ℤ (LinearMap.range f) ≤ 1 :=
    (Submodule.finrank_le _).trans_eq (Module.finrank_self ℤ)
  let b := (((Module.finBasis ℤ (LinearMap.ker f)).prod
    (Module.finBasis ℤ (LinearMap.range f))).map e.symm).reindex finSumFinEquiv
  have h0 : ∀ i, f (b i) ≠ 0 → ∃ j, i = Fin.natAdd _ j := fun i => by
    refine Fin.addCases (fun j hj => (hj ?_).elim) (fun j _ => ⟨j, rfl⟩) i
    have h2 : b (Fin.castAdd _ j) = Module.finBasis ℤ (LinearMap.ker f) j := by
      have := LinearMap.congr_fun he (Module.finBasis ℤ (LinearMap.ker f) j)
      simpa [b] using this.symm
    rw [h2]
    exact (Module.finBasis ℤ (LinearMap.ker f) j).2
  refine ⟨_, b, fun i j hi hj => ?_⟩
  obtain ⟨i, rfl⟩ := h0 i hi
  obtain ⟨j, rfl⟩ := h0 j hj
  exact congrArg _ (Fin.ext (by omega))

/-- A unimodular change of coordinates carries the kernel of a matrix to the span of the first
unit vectors, and all of these but one to the kernel of a functional. -/
theorem exists_adapted_functional (M : Matrix (Fin g) (Fin g) ℤ) (w : Fin g → ℤ) :
    ∃ (U : Matrix (Fin g) (Fin g) ℤ) (k : ℕ), IsUnit U.det ∧ k ≤ g ∧
      (∀ i j : Fin g, (j : ℕ) < k → (M * Uᵀ) i j = 0) ∧
      (∀ v : Fin g → ℤ, (M * Uᵀ) *ᵥ v = 0 → ∀ j : Fin g, k ≤ (j : ℕ) → v j = 0) ∧
      ∀ i j : Fin g, (i : ℕ) < k → (j : ℕ) < k → (U *ᵥ w) i ≠ 0 → (U *ᵥ w) j ≠ 0 → i = j := by
  obtain ⟨k, bK, hK⟩ := exists_basis_functional
    ((∑ i, w i • LinearMap.proj i) ∘ₗ (LinearMap.ker M.mulVecLin).subtype)
  obtain ⟨r, bR⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin g)) (LinearMap.range M.mulVecLin)
  have : Module.Free ℤ (LinearMap.range M.mulVecLin) := Module.Free.of_basis bR
  obtain ⟨s, hs⟩ := Module.projective_lifting_property M.mulVecLin.rangeRestrict LinearMap.id
    M.mulVecLin.surjective_rangeRestrict
  have hs' : ∀ y, M.mulVecLin (s y) = y := fun y =>
    congrArg Subtype.val (LinearMap.congr_fun hs y)
  let e : ((LinearMap.ker M.mulVecLin) × (LinearMap.range M.mulVecLin)) ≃ₗ[ℤ] (Fin g → ℤ) :=
    LinearEquiv.ofLinearMap ((LinearMap.ker M.mulVecLin).subtype.coprod s)
      ((LinearMap.codRestrict _ (LinearMap.id - s ∘ₗ M.mulVecLin.rangeRestrict) fun x => by
        rw [LinearMap.mem_ker, LinearMap.sub_apply, map_sub, LinearMap.comp_apply, hs']
        exact sub_self _).prod M.mulVecLin.rangeRestrict)
      (LinearMap.ext fun x => by simp)
      (by
        refine LinearMap.ext fun p => ?_
        have hp : M.mulVecLin.rangeRestrict ((p.1 : Fin g → ℤ) + s p.2) = p.2 := by
          refine Subtype.ext ?_
          change M.mulVecLin (_ + _) = _
          rw [map_add, LinearMap.mem_ker.1 p.1.2, hs', zero_add]
        refine Prod.ext (Subtype.ext ?_) hp
        change (p.1 : Fin g → ℤ) + s p.2 -
          s (M.mulVecLin.rangeRestrict ((p.1 : Fin g → ℤ) + s p.2)) = (p.1 : Fin g → ℤ)
        rw [hp, add_sub_cancel_right])
  have hkr : k + r = g := by
    simpa using Fintype.card_congr (((bK.prod bR).map e).indexEquiv (Pi.basisFun ℤ (Fin g)))
  let B := ((bK.prod bR).map e).reindex (finSumFinEquiv.trans (finCongr hkr))
  have hB : ∀ (j : Fin g) (hj : (j : ℕ) < k), B j = bK ⟨j, hj⟩ := fun j hj => by
    have : (finSumFinEquiv.trans (finCongr hkr)).symm j = Sum.inl ⟨j, hj⟩ := by
      rw [Equiv.symm_apply_eq]; exact Fin.ext rfl
    rw [Module.Basis.reindex_apply, this]
    simp [e]
  refine ⟨(Matrix.of fun a j => B j a)ᵀ, k, ?_, by omega, fun i j hj => ?_, fun v hv j hj => ?_,
    fun i j hi hj hi0 hj0 => ?_⟩
  · rw [det_transpose, show (Matrix.of fun a j => B j a) = (Pi.basisFun ℤ (Fin g)).toMatrix B from
      Matrix.ext fun a j => by simp [Module.Basis.toMatrix_apply]]
    let := (Pi.basisFun ℤ (Fin g)).invertibleToMatrix B
    exact (Matrix.isUnit_iff_isUnit_det _).1 (isUnit_of_invertible _)
  · rw [transpose_transpose]
    have := congrFun (LinearMap.mem_ker.1 (bK ⟨j, hj⟩).2) i
    rw [← hB] at this
    exact this
  · rw [transpose_transpose, ← mulVec_mulVec] at hv
    have hx : (Matrix.of fun a j => B j a) *ᵥ v = B.equivFun.symm v := by
      funext a
      simp [mulVec, dotProduct, Module.Basis.equivFun_symm_apply, mul_comm]
    rw [hx] at hv
    have h2 : B.equivFun (B.equivFun.symm v) j = 0 := by
      have hmem : B.equivFun.symm v ∈ LinearMap.ker M.mulVecLin := hv
      have hz : M.mulVecLin.rangeRestrict (B.equivFun.symm v) = 0 := Subtype.ext hmem
      obtain ⟨q, hq⟩ : ∃ q, (finSumFinEquiv.trans (finCongr hkr)).symm j = Sum.inr q :=
        ⟨⟨j - k, by omega⟩, by
          rw [Equiv.symm_apply_eq]; exact Fin.ext (by simp; omega)⟩
      rw [Module.Basis.equivFun_apply]
      generalize B.equivFun.symm v = w at hz ⊢
      rw [Module.Basis.repr_reindex_apply, hq]
      simp [e, hz]
    rwa [LinearEquiv.apply_symm_apply] at h2
  · have hw : ∀ (i : Fin g) (hi : (i : ℕ) < k), ((Matrix.of fun a j => B j a)ᵀ *ᵥ w) i =
        ((∑ i, w i • LinearMap.proj i) ∘ₗ (LinearMap.ker M.mulVecLin).subtype) (bK ⟨i, hi⟩) :=
      fun i hi => by simp [mulVec, dotProduct, hB i hi, mul_comm]
    rw [hw i hi] at hi0
    rw [hw j hj] at hj0
    exact Fin.ext (Fin.mk.inj (hK _ _ hi0 hj0))

/-- A unimodular change of coordinates carries the kernel of a matrix to the span of the first
unit vectors. -/
theorem exists_adapted (M : Matrix (Fin g) (Fin g) ℤ) :
    ∃ (U : Matrix (Fin g) (Fin g) ℤ) (k : ℕ), IsUnit U.det ∧ k ≤ g ∧
      (∀ i j : Fin g, (j : ℕ) < k → (M * Uᵀ) i j = 0) ∧
      ∀ v : Fin g → ℤ, (M * Uᵀ) *ᵥ v = 0 → ∀ j : Fin g, k ≤ (j : ℕ) → v j = 0 := by
  obtain ⟨U, k, hU, hk, hcol, hker, -⟩ := exists_adapted_functional M 0
  exact ⟨U, k, hU, hk, hcol, hker⟩

/-- If a matrix is not zero, then after a unimodular change of coordinates its kernel has a basis of
vectors with even sums, each with one of some coordinates equal to one and the others of these equal
to zero, and a functional vanishes on all of them but one. -/
theorem exists_adapted_even {M : Matrix (Fin g) (Fin g) ℤ} (hM : M ≠ 0) (w : Fin g → ℤ) :
    ∃ (U : Matrix (Fin g) (Fin g) ℤ) (k : ℕ) (e : Fin k ↪ Fin g) (v : Fin k → Fin g → ℤ),
      IsUnit U.det ∧ (∀ q, (M * Uᵀ) *ᵥ v q = 0) ∧ (∀ p q, v q (e p) = if p = q then 1 else 0) ∧
      (∀ q, Even (∑ j, v q j)) ∧
      (∀ u : Fin g → ℤ, (M * Uᵀ) *ᵥ u = 0 → (∀ q, u (e q) = 0) → u = 0) ∧
      ∀ p q, v p ⬝ᵥ U *ᵥ w ≠ 0 → v q ⬝ᵥ U *ᵥ w ≠ 0 → p = q := by
  obtain ⟨U, k, hU, hk, hcol, hker, hone⟩ := exists_adapted_functional M w
  have hkg : k < g := by
    refine hk.lt_of_ne fun h => hM ?_
    have h0 : M * Uᵀ = 0 := Matrix.ext fun i j => hcol i j (h ▸ j.isLt)
    have hU' : IsUnit Uᵀ := (isUnit_iff_isUnit_det _).2 (by rwa [det_transpose])
    exact (hU'.mul_left_eq_zero).1 h0
  let c : Fin g := ⟨k, hkg⟩
  let e : Fin k ↪ Fin g := Fin.castLEEmb hk
  have hec (q : Fin k) : e q ≠ c := fun h => q.isLt.ne (congrArg Fin.val h)
  -- add the coordinate `c` to each of the first ones
  let N : Matrix (Fin g) (Fin g) ℤ := ∑ q, single (e q) c 1
  have hNN : N * N = 0 := by
    refine (Finset.sum_mul_sum _ _ _ _).trans (Finset.sum_eq_zero fun p _ =>
      Finset.sum_eq_zero fun q _ => ?_)
    exact single_mul_single_of_ne _ _ _ _ (hec q).symm _
  have hV : IsUnit (1 + N).det := by
    refine (isUnit_iff_isUnit_det _).1 (.of_mul_eq_one (1 - N) ?_)
    rw [mul_sub, mul_one, add_mul, one_mul, hNN, add_zero, add_sub_cancel_right]
  have hVt (u : Fin g → ℤ) : (1 + N)ᵀ *ᵥ u = u + Pi.single c (∑ q, u (e q)) := by
    rw [transpose_add, transpose_one, add_mulVec, one_mulVec, transpose_sum]
    refine congrArg (u + ·) ?_
    rw [sum_mulVec]
    refine (Finset.sum_congr rfl fun q _ => ?_).trans
      (map_sum (AddMonoidHom.single (fun _ => ℤ) c) (fun q => u (e q)) univ).symm
    rw [transpose_single, single_mulVec, one_mul]
    rfl
  have hMV (u : Fin g → ℤ) : (M * ((1 + N) * U)ᵀ) *ᵥ u = (M * Uᵀ) *ᵥ ((1 + N)ᵀ *ᵥ u) := by
    rw [transpose_mul, ← mul_assoc, mulVec_mulVec]
  let v (q : Fin k) : Fin g → ℤ := Pi.single (e q) 1 - Pi.single c 1
  have hve (p q) : v q (e p) = if p = q then 1 else 0 := by
    simp only [v, Pi.sub_apply, Pi.single_apply, e.injective.eq_iff, if_neg (hec p), sub_zero]
  have hvt (q) : (1 + N)ᵀ *ᵥ v q = Pi.single (e q) 1 := by
    rw [hVt, Finset.sum_congr rfl fun p _ => hve p q, Finset.sum_ite_eq', if_pos (mem_univ q)]
    exact sub_add_cancel _ _
  refine ⟨(1 + N) * U, k, e, v, by rw [det_mul]; exact hV.mul hU, fun q => ?_, hve, fun q => ?_,
    fun u hu h0 => ?_, fun p q hp hq => ?_⟩
  · rw [hMV, hvt, mulVec_single_one]
    exact funext fun i => hcol i _ q.isLt
  · simp [v, Finset.sum_sub_distrib]
  · rw [hMV, hVt] at hu
    have h1 := hker _ hu
    simp only [h0, Finset.sum_const_zero, Pi.single_zero, add_zero] at h1
    funext j
    by_cases hj : (j : ℕ) < k
    · exact h0 ⟨j, hj⟩
    · exact h1 j (not_lt.1 hj)
  · have h2 (q) : v q ⬝ᵥ ((1 + N) * U) *ᵥ w = (U *ᵥ w) (e q) := by
      rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hvt, single_dotProduct, one_mul]
    rw [h2] at hp hq
    exact e.injective (hone _ _ p.isLt q.isLt hp hq)

end FloerTheory.TorsionNonvanishing
