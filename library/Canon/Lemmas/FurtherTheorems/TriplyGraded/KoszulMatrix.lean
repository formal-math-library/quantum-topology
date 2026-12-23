import Canon.Lemmas.Soergel.Rasmussen.ChainShear
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Transvection

/-!
# A change of basis in the space of Koszul chains

The Koszul complex of a family `θ` of commuting endomorphisms of a vector space only depends, up
to isomorphism, on the span of the family: an invertible matrix `A` gives an automorphism of the
space of chains that carries the Koszul differential of `θ` to that of the family of the
combinations `∑ j, A i j • θ j`. The automorphism does not depend on `θ`.

## Main results

* `FurtherTheorems.TriplyGraded.transportsKoszul_of_det_ne_zero`
* `FurtherTheorems.TriplyGraded.exists_koszulDiff_differences`: the passage to the differences of a
  family.
-/

open Soergel Soergel.BimoduleComplex

noncomputable section

namespace FurtherTheorems.TriplyGraded

variable {k : Type} [Field k] {n : ℕ} (V : Type) [AddCommGroup V] [Module k V]

/-- A matrix `A` transports Koszul complexes on the vector space `V` when an automorphism of the
space of chains carries the Koszul differential of every commuting family `θ` to that of the
family of the combinations of `θ` with the rows of `A` as coefficients, commutes with the maps
applied to every member of a chain, and preserves the conditions on the members that only depend
on the number of elements of the set. -/
def TransportsKoszul (A : Matrix (Fin n) (Fin n) k) : Prop :=
  ∃ e : (Finset (Fin n) → V) ≃ₗ[k] (Finset (Fin n) → V),
    (∀ θ : Fin n → V →ₗ[k] V, (∀ i j, θ i ∘ₗ θ j = θ j ∘ₗ θ i) → ∀ f,
      e (koszulDiff θ f) = koszulDiff (fun i => ∑ j, A i j • θ j) (e f)) ∧
    (∀ (g : V →ₗ[k] V) f, e (g.compLeft _ f) = g.compLeft _ (e f)) ∧
    ∀ (P : ℕ → Submodule k V) f, (∀ I, f I ∈ P I.card) ↔ ∀ I, e f I ∈ P I.card

variable {V}

/-- Combinations of commuting endomorphisms commute. -/
theorem sum_smul_comm {θ : Fin n → V →ₗ[k] V} (hθ : ∀ i j, θ i ∘ₗ θ j = θ j ∘ₗ θ i)
    (a b : Fin n → k) :
    (∑ i, a i • θ i) ∘ₗ (∑ j, b j • θ j) = (∑ j, b j • θ j) ∘ₗ (∑ i, a i • θ i) := by
  refine LinearMap.ext fun v => ?_
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
    Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [smul_comm]
  congr 2
  exact LinearMap.congr_fun (hθ j i) v

variable (V)

/-- The product of two matrices that transport Koszul complexes transports them. -/
theorem TransportsKoszul.mul {A B : Matrix (Fin n) (Fin n) k} (hA : TransportsKoszul V A)
    (hB : TransportsKoszul V B) : TransportsKoszul V (A * B) := by
  obtain ⟨e, he, heg, heP⟩ := hA
  obtain ⟨e', he', heg', heP'⟩ := hB
  refine ⟨e'.trans e, fun θ hθ f => ?_, fun g f => ?_, fun P f => (heP' P f).trans (heP P _)⟩
  · have h := he (fun i => ∑ j, B i j • θ j) (fun i j => sum_smul_comm hθ _ _) (e' f)
    rw [LinearEquiv.trans_apply, he' θ hθ, h]
    have hAB : (fun i => ∑ j, A i j • ∑ l, B j l • θ l) = fun i => ∑ j, (A * B) i j • θ j := by
      funext i
      simp only [Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
      exact Finset.sum_comm
    rw [hAB, LinearEquiv.trans_apply]
  · rw [LinearEquiv.trans_apply, heg', heg, LinearEquiv.trans_apply]

/-- An invertible diagonal matrix transports Koszul complexes. -/
theorem transportsKoszul_diagonal {D : Fin n → k} (hD : ∀ i, D i ≠ 0) :
    TransportsKoszul V (Matrix.diagonal D) := by
  have hP : ∀ I : Finset (Fin n), ∏ i ∈ I, D i ≠ 0 := fun I =>
    Finset.prod_ne_zero_iff.2 fun i _ => hD i
  refine ⟨LinearEquiv.piCongrRight fun I => LinearEquiv.smulOfNeZero k V (∏ i ∈ I, D i)⁻¹
    (inv_ne_zero (hP I)), fun θ _ f => ?_, fun g f => ?_, fun P f => forall_congr' fun I => ?_⟩
  · funext J
    have h1 : ∀ f : Finset (Fin n) → V, ∀ I, (LinearEquiv.piCongrRight fun I =>
        LinearEquiv.smulOfNeZero k V (∏ i ∈ I, D i)⁻¹ (inv_ne_zero (hP I))) f I =
        (∏ i ∈ I, D i)⁻¹ • f I := fun f I => rfl
    rw [h1, koszulDiff_apply', koszulDiff_apply', Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [h1, Finset.prod_insert (Finset.mem_compl.1 hi)]
    have h2 : ∑ j, Matrix.diagonal D i j • θ j = D i • θ i := by
      rw [Finset.sum_eq_single i]
      · rw [Matrix.diagonal_apply_eq]
      · intro j _ hj
        rw [Matrix.diagonal_apply_ne _ (Ne.symm hj), zero_smul]
      · simp
    rw [h2, smul_comm, LinearMap.smul_apply, map_smul, smul_smul, mul_inv,
      mul_inv_cancel_left₀ (hD i)]
  · funext I
    exact (map_smul g _ _).symm
  · exact (Submodule.smul_mem_iff _ (inv_ne_zero (hP I))).symm

/-- A transvection transports Koszul complexes. -/
theorem transportsKoszul_transvection {i j : Fin n} (hij : i ≠ j) (c : k) :
    TransportsKoszul V (Matrix.transvection i j c) := by
  -- the operator that replaces the generator of `i` by that of `j`
  set T : (Finset (Fin n) → V) →ₗ[k] (Finset (Fin n) → V) :=
    koszulWedge (unitFamily V j) ∘ₗ koszulDiff (unitFamily V i) with hT
  have hTT : ∀ f, T (T f) = 0 := koszulWedge_koszulDiff_unitFamily_sq hij
  have hT0 : ∀ f, koszulDiff (unitFamily V i) (T f) = 0 := fun f => by
    rw [hT, LinearMap.comp_apply, koszulDiff_koszulWedge_unitFamily hij,
      koszulDiff_koszulDiff _ (fun p q => comp_unitFamily_comm (unitFamily (k := k) V i p) i q),
      map_zero, neg_zero]
  refine ⟨LinearEquiv.ofLinearMap (LinearMap.id - c • T) (LinearMap.id + c • T) ?_ ?_, ?_, ?_, ?_⟩
  · refine LinearMap.ext fun f => ?_
    change f + c • T f - c • T (f + c • T f) = f
    rw [map_add, map_smul, hTT, smul_zero, add_zero, add_sub_cancel_right]
  · refine LinearMap.ext fun f => ?_
    change f - c • T f + c • T (f - c • T f) = f
    rw [map_sub, map_smul, hTT, smul_zero, sub_zero, sub_add_cancel]
  · intro θ hθ f
    have h1 : (fun p => ∑ q, Matrix.transvection i j c p q • θ q) =
        fun p => θ p + c • (θ j ∘ₗ unitFamily (k := k) V i p) := by
      funext p
      simp only [Matrix.transvection, Matrix.add_apply, add_smul, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_eq_single p]
        · rw [Matrix.one_apply_eq, one_smul]
        · intro q _ hq
          rw [Matrix.one_apply_ne (Ne.symm hq), zero_smul]
        · simp
      · by_cases hp : p = i
        · subst hp
          rw [unitFamily_self, LinearMap.comp_id, Finset.sum_eq_single j]
          · rw [Matrix.single_apply_same]
          · intro q _ hq
            rw [Matrix.single_apply_of_ne _ _ _ _ _ (fun h => hq h.2.symm), zero_smul]
          · simp
        · rw [unitFamily_of_ne hp, LinearMap.comp_zero, smul_zero]
          refine Finset.sum_eq_zero fun q _ => ?_
          rw [Matrix.single_apply_of_ne _ _ _ _ _ (fun h => hp h.1.symm), zero_smul]
    have h2 : ∀ f, koszulDiff (fun p => c • (θ j ∘ₗ unitFamily (k := k) V i p)) f =
        c • (θ j).compLeft (Finset (Fin n)) (koszulDiff (unitFamily (k := k) V i) f) := by
      intro f
      funext J
      rw [Pi.smul_apply, LinearMap.compLeft_apply, Function.comp_apply, koszulDiff_apply',
        koszulDiff_apply', map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [map_zsmul, LinearMap.smul_apply, smul_comm]
      rfl
    have h3 := koszulDiff_koszulWedge_unitFamily_add θ j (koszulDiff (unitFamily (k := k) V i) f)
    have h4 := eq_neg_of_add_eq_zero_left (koszulDiff_koszulDiff_add θ (unitFamily V i) hθ
      (fun p q => comp_unitFamily_comm (unitFamily (k := k) V i p) i q)
      (fun p q => comp_unitFamily_comm (θ p) i q) f)
    rw [h4, map_neg] at h3
    change koszulDiff θ f - c • T (koszulDiff θ f) =
      koszulDiff (fun p => ∑ q, Matrix.transvection i j c p q • θ q) (f - c • T f)
    rw [h1, koszulDiff_add_family, h2, map_sub, map_sub, map_smul, map_smul, hT0, smul_zero,
      sub_zero, ← h3, smul_add, smul_neg]
    change _ = koszulDiff θ f - c • koszulDiff θ (T f) + (c • koszulDiff θ (T f) +
      -(c • T (koszulDiff θ f)))
    abel
  · intro g f
    change g.compLeft _ f - c • T (g.compLeft _ f) = g.compLeft _ (f - c • T f)
    rw [map_sub, map_smul]
    congr 2
    exact koszulWedge_koszulDiff_unitFamily_compLeft g i j f
  · have hP : ∀ (P : ℕ → Submodule k V) f, (∀ I, f I ∈ P I.card) → ∀ I, T f I ∈ P I.card := by
      intro P f hf I
      rw [hT, LinearMap.comp_apply, koszulWedge_unitFamily_apply, koszulDiff_unitFamily_apply]
      by_cases hj : j ∈ I
      · rw [if_pos hj]
        by_cases hi : i ∈ I.erase j
        · rw [if_pos hi, smul_zero]
          exact zero_mem _
        · rw [if_neg hi]
          have hcard : (insert i (I.erase j)).card = I.card := by
            rw [Finset.card_insert_of_notMem hi, Finset.card_erase_add_one hj]
          refine zsmul_mem (zsmul_mem ?_ _) _
          rw [← hcard]
          exact hf _
      · rw [if_neg hj]
        exact zero_mem _
    intro P f
    refine ⟨fun hf I => sub_mem (hf I) (Submodule.smul_mem _ c (hP P f hf I)), fun hf I => ?_⟩
    have h5 : f = (f - c • T f) + c • T (f - c • T f) := by
      rw [map_sub, map_smul, hTT, smul_zero, sub_zero, sub_add_cancel]
    rw [h5]
    exact add_mem (hf I) (Submodule.smul_mem _ c (hP P _ hf I))

/-- An invertible matrix transports Koszul complexes. -/
theorem transportsKoszul_of_det_ne_zero {A : Matrix (Fin n) (Fin n) k} (hA : A.det ≠ 0) :
    TransportsKoszul V A := by
  refine Matrix.diagonal_transvection_induction_of_det_ne_zero _ A hA (fun D hD => ?_)
    (fun t => transportsKoszul_transvection V t.hij t.c) fun A B _ _ => TransportsKoszul.mul V
  rw [Matrix.det_diagonal] at hD
  exact transportsKoszul_diagonal V fun i => Finset.prod_ne_zero_iff.1 hD i (Finset.mem_univ i)

/-- The matrix with the rows `e_q - e_{q+1}`, for `q < n`, and `e_0 + ⋯ + e_n`. -/
def differenceMatrix (k : Type) [Field k] (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) k :=
  Fin.lastCases (motive := fun _ => Fin (n + 1) → k) (fun _ => 1)
    fun q => Pi.single q.castSucc 1 - Pi.single q.succ 1

/-- The combination of a family with the coefficients of a row of the matrix of differences. -/
theorem sum_differenceMatrix_castSucc {W : Type*} [AddCommGroup W] [Module k W]
    (x : Fin (n + 1) → W) (q : Fin n) :
    ∑ j, differenceMatrix k n q.castSucc j • x j = x q.castSucc - x q.succ := by
  simp only [differenceMatrix, Fin.lastCases_castSucc, Pi.sub_apply, sub_smul,
    Finset.sum_sub_distrib]
  simp [Pi.single_apply]

/-- The combination of a family with the coefficients of the last row of the matrix of
differences. -/
theorem sum_differenceMatrix_last {W : Type*} [AddCommGroup W] [Module k W]
    (x : Fin (n + 1) → W) :
    ∑ j, differenceMatrix k n (Fin.last n) j • x j = ∑ j, x j := by
  simp only [differenceMatrix, Fin.lastCases_last, one_smul]

/-- In characteristic zero the matrix of differences is invertible. -/
theorem det_differenceMatrix_ne_zero [CharZero k] : (differenceMatrix k n).det ≠ 0 := by
  intro h
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  have h1 : ∀ i, ∑ j, differenceMatrix k n i j • v j = 0 := fun i => congrFun hv i
  have h2 : ∀ q : Fin n, v q.castSucc = v q.succ := fun q => by
    have := h1 q.castSucc
    rwa [sum_differenceMatrix_castSucc, sub_eq_zero] at this
  have h3 : ∀ i, v i = v 0 := fun i => by
    induction i using Fin.induction with
    | zero => rfl
    | succ q ih => rw [← h2, ih]
  have h4 := h1 (Fin.last n)
  rw [sum_differenceMatrix_last, Finset.sum_congr rfl fun i _ => h3 i, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h4
  have h5 : v 0 = 0 := (mul_eq_zero.1 h4).resolve_left (Nat.cast_ne_zero.2 (Nat.succ_ne_zero n))
  exact hv0 (funext fun i => (h3 i).trans h5)

/-- In characteristic zero there is a surjection from the Koszul chains in `n + 1` variables onto
the Koszul chains in `n` variables that carries the Koszul differential of every commuting family
`θ` to that of its differences, lowers the exterior degree by one, and whose kernel is the kernel
of the contraction with the sum of the dual generators. -/
theorem exists_koszulDiff_differences [CharZero k] :
    ∃ Ψ : (Finset (Fin (n + 1)) → V) →ₗ[k] (Finset (Fin n) → V),
      (∀ θ : Fin (n + 1) → V →ₗ[k] V, (∀ i j, θ i ∘ₗ θ j = θ j ∘ₗ θ i) → ∀ f,
        Ψ (koszulDiff θ f) = koszulDiff (fun q => θ q.castSucc - θ q.succ) (Ψ f)) ∧
      (∀ (g : V →ₗ[k] V) f, Ψ (g.compLeft _ f) = g.compLeft _ (Ψ f)) ∧
      (∀ (P : ℕ → Submodule k V) f, (∀ I, f I ∈ P I.card) → ∀ J, Ψ f J ∈ P (J.card + 1)) ∧
      (∀ (P : ℕ → Submodule k V) g, (∀ J, g J ∈ P (J.card + 1)) →
        ∃ f, (∀ I, f I ∈ P I.card) ∧ Ψ f = g) ∧
      ∀ f, Ψ f = 0 ↔ koszulDiff (fun _ => (LinearMap.id : V →ₗ[k] V)) f = 0 := by
  obtain ⟨e, he, heg, heP⟩ := transportsKoszul_of_det_ne_zero V
    (det_differenceMatrix_ne_zero (k := k) (n := n))
  refine ⟨LinearMap.funLeft k V upLast ∘ₗ e.toLinearMap, fun θ hθ f => ?_, fun g f => ?_,
    fun P f hf J => ?_, fun P g hg => ?_, fun f => ?_⟩
  · funext J
    change e (koszulDiff θ f) (upLast J) = _
    rw [he θ hθ, koszulDiff_upLast]
    simp only [sum_differenceMatrix_castSucc]
    rfl
  · funext J
    change e (g.compLeft _ f) (upLast J) = _
    rw [heg]
    rfl
  · have := (heP P f).1 hf (upLast J)
    rwa [card_upLast] at this
  · refine ⟨e.symm (join 0 g), (heP P _).2 fun I => ?_, ?_⟩
    · rw [LinearEquiv.apply_symm_apply]
      by_cases hI : Fin.last n ∈ I
      · have := hg (down I)
        rw [← card_upLast, upLast_down hI] at this
        rw [join, if_pos hI]
        exact this
      · rw [join, if_neg hI]
        exact zero_mem _
    · funext J
      change e (e.symm (join 0 g)) (upLast J) = g J
      rw [LinearEquiv.apply_symm_apply, join_upLast]
  · have h1 : (fun i => ∑ j, differenceMatrix k n i j • (LinearMap.id : V →ₗ[k] V)) =
        fun i => ((n : k) + 1) • unitFamily (k := k) V (Fin.last n) i := by
      funext i
      refine Fin.lastCases ?_ (fun q => ?_) i
      · rw [sum_differenceMatrix_last (fun _ => (LinearMap.id : V →ₗ[k] V)), unitFamily_self,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul k]
        push_cast
        rfl
      · rw [sum_differenceMatrix_castSucc (fun _ => (LinearMap.id : V →ₗ[k] V)), sub_self,
          unitFamily_of_ne (Fin.castSucc_ne_last q), smul_zero]
    have h2 := he (fun _ => LinearMap.id) (fun _ _ => rfl) f
    have hn : (n : k) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    rw [h1] at h2
    have h3 : koszulDiff (fun i => ((n : k) + 1) • unitFamily (k := k) V (Fin.last n) i) (e f) =
        ((n : k) + 1) • koszulDiff (unitFamily (k := k) V (Fin.last n)) (e f) := by
      funext J
      rw [Pi.smul_apply, koszulDiff_apply', koszulDiff_apply', Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
    rw [← e.map_eq_zero_iff, h2, h3, smul_eq_zero_iff_right hn]
    constructor
    · intro h
      funext J
      rw [koszulDiff_unitFamily_apply, Pi.zero_apply]
      by_cases hJ : Fin.last n ∈ J
      · rw [if_pos hJ]
      · have h4 : e f (upLast (down J)) = 0 := congrFun h (down J)
        rw [upLast, up_down hJ] at h4
        rw [if_neg hJ, h4, smul_zero]
    · intro h
      funext J
      have h4 := congrFun h (up J)
      rw [koszulDiff_unitFamily_apply, if_neg (last_notMem_up J), Pi.zero_apply] at h4
      have h5 : (koszulSign (up J) (Fin.last n) * koszulSign (up J) (Fin.last n)) •
          e f (upLast J) = 0 := by
        rw [mul_smul]
        exact (congrArg _ h4).trans (smul_zero _)
      rwa [BimoduleComplex.koszulSign_mul_self, one_smul] at h5

end FurtherTheorems.TriplyGraded
