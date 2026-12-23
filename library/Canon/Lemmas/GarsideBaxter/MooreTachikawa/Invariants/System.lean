/-
Invariants of the special linear group on vectors, covectors and matrices.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Invariants.Loops
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Invariants.MixedTensors
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Invariants of vectors, covectors and matrices under the special linear group

For an algebra generated over a subalgebra `S` of invariants by the coordinates of vectors, of
covectors and of matrices, with the special linear group averaging, every invariant lies in `S`
as soon as `S` contains the pairings, the determinants and the traces, and the vectors and the
covectors are stable under the matrices.

## Main results

* `GarsideBaxter.MooreTachikawa.mem_of_fixed`: the theorem.
-/

namespace GarsideBaxter.MooreTachikawa

open Matrix Function InvariantTheory

variable {N : ℕ} {A : Type*} [CommRing A] [Algebra ℂ A]

/-- The sum over all rows of the products with the determinant tensor is the determinant. -/
theorem sum_prod_mul_algebraMap_levi (u : Fin N → Fin N → A) :
    ∑ t : Fin N → Fin N, (∏ r, u r (t r)) * algebraMap ℂ A (levi ℂ t) = (of u).det := by
  have h := (detRowAlternating : (Fin N → A) [⋀^Fin N]→ₗ[A] A).toMultilinearMap.map_sum
    (g := fun r j => u r j • (1 : Matrix (Fin N) (Fin N) A) j)
  have h1 : ∀ r, (∑ j, u r j • (1 : Matrix (Fin N) (Fin N) A) j) = u r := fun r => by
    funext k
    simp [one_apply]
  simp only [h1] at h
  refine Eq.trans (Finset.sum_congr rfl fun t _ => ?_) h.symm
  rw [MultilinearMap.map_smul_univ, smul_eq_mul, levi, RingHom.map_det]
  congr 2
  ext a b
  by_cases hab : t a = b <;> simp [one_apply, hab]

/-- The products of coordinates along slots, times `s`. -/
def slotProducts {P Q O : Type} [Fintype P] [Fintype Q] [Fintype O] (s : A)
    (v : P → Fin N → A) (φ : Q → Fin N → A) (M : O → Matrix (Fin N) (Fin N) A) :
    Matrix (P ⊕ O → Fin N) (Q ⊕ O → Fin N) A :=
  of fun i j => s * (slotRows v M i (j ∘ Sum.inr) * ∏ q, φ q (j (.inl q)))

variable [NeZero N]

/-- The vectors, covectors and matrices allowed, with the rules that make `S` contain all
invariants. -/
structure IsInvariantSystem (S : Subalgebra ℂ A) (c : Matrix (Fin N) (Fin N) ℂ → A →ₐ[ℂ] A)
    (V W : Set (Fin N → A)) (𝓜 : Set (Matrix (Fin N) (Fin N) A)) : Prop where
  /-- The subalgebra is fixed. -/
  fixed : ∀ g, g.det = 1 → ∀ s ∈ S, c g s = s
  /-- Vectors transform by the matrix. -/
  map_vec : ∀ g, g.det = 1 → ∀ v ∈ V, (c g) ∘ v = g.map (algebraMap ℂ A) *ᵥ v
  /-- Covectors transform by the inverse. -/
  map_covec : ∀ g, g.det = 1 → ∀ φ ∈ W, (c g) ∘ φ = φ ᵥ* g⁻¹.map (algebraMap ℂ A)
  /-- Matrices are conjugated. -/
  map_mat : ∀ g, g.det = 1 → ∀ M ∈ 𝓜,
    M.map (c g) = g.map (algebraMap ℂ A) * M * g⁻¹.map (algebraMap ℂ A)
  /-- The matrices are closed under products. -/
  mul_mem : ∀ M ∈ 𝓜, ∀ M' ∈ 𝓜, M * M' ∈ 𝓜
  /-- The traces lie in the subalgebra. -/
  trace_mem : ∀ M ∈ 𝓜, M.trace ∈ S
  /-- The vectors are stable. -/
  mulVec_mem : ∀ M ∈ 𝓜, ∀ v ∈ V, M *ᵥ v ∈ V
  /-- The covectors are stable. -/
  vecMul_mem : ∀ M ∈ 𝓜, ∀ φ ∈ W, φ ᵥ* M ∈ W
  /-- The pairings lie in the subalgebra. -/
  dot_mem : ∀ φ ∈ W, ∀ v ∈ V, φ ⬝ᵥ v ∈ S
  /-- The determinants of vectors lie in the subalgebra. -/
  det_vec_mem : ∀ u : Fin N → Fin N → A, (∀ r, u r ∈ V) → (of u).det ∈ S
  /-- The determinants of covectors lie in the subalgebra. -/
  det_covec_mem : ∀ u : Fin N → Fin N → A, (∀ r, u r ∈ W) → (of u).det ∈ S

variable {S : Subalgebra ℂ A} {c : Matrix (Fin N) (Fin N) ℂ → A →ₐ[ℂ] A}
  {V W : Set (Fin N → A)} {𝓜 : Set (Matrix (Fin N) (Fin N) A)}

omit [NeZero N] in
/-- The dual system: vectors and covectors exchanged, matrices transposed. -/
theorem IsInvariantSystem.dual (h : IsInvariantSystem S c V W 𝓜) :
    IsInvariantSystem S (fun g => c g⁻¹ᵀ) W V (Matrix.transpose '' 𝓜) := by
  have hd : ∀ g : Matrix (Fin N) (Fin N) ℂ, g.det = 1 → g⁻¹ᵀ.det = 1 := fun g hg => by
    rw [det_transpose, det_nonsing_inv, hg, Ring.inverse_one]
  have hi : ∀ g : Matrix (Fin N) (Fin N) ℂ, g.det = 1 → g⁻¹ᵀ⁻¹ = gᵀ := fun g hg => by
    rw [← transpose_nonsing_inv, nonsing_inv_nonsing_inv g (by simp [hg])]
  refine ⟨fun g hg => h.fixed _ (hd g hg), fun g hg φ hφ => ?_, fun g hg v hv => ?_,
    ?_, ?_, ?_, ?_, ?_, fun v hv φ hφ => ?_, h.det_covec_mem, h.det_vec_mem⟩
  · rw [h.map_covec _ (hd g hg) φ hφ, hi g hg, transpose_map, vecMul_transpose]
  · rw [h.map_vec _ (hd g hg) v hv, transpose_map, mulVec_transpose]
  · rintro g hg _ ⟨M, hM, rfl⟩
    rw [transpose_map, h.map_mat _ (hd g hg) M hM, hi g hg, transpose_mul, transpose_mul,
      transpose_map, transpose_map, transpose_transpose, transpose_transpose, Matrix.mul_assoc]
  · rintro _ ⟨M, hM, rfl⟩ _ ⟨M', hM', rfl⟩
    exact ⟨M' * M, h.mul_mem _ hM' _ hM, transpose_mul _ _⟩
  · rintro _ ⟨M, hM, rfl⟩
    rw [trace_transpose]
    exact h.trace_mem _ hM
  · rintro _ ⟨M, hM, rfl⟩ φ hφ
    rw [mulVec_transpose]
    exact h.vecMul_mem _ hM φ hφ
  · rintro _ ⟨M, hM, rfl⟩ v hv
    rw [vecMul_transpose]
    exact h.mulVec_mem _ hM v hv
  · rw [dotProduct_comm]
    exact h.dot_mem _ hφ _ hv

variable {P Q O : Type} [Fintype P] [Fintype Q] [Fintype O] [DecidableEq P] [DecidableEq Q]
  [DecidableEq O] {v : P → Fin N → A} {φ : Q → Fin N → A} {M : O → Matrix (Fin N) (Fin N) A}
  {s : A}

omit [NeZero N] in
/-- The products along slots transform as mixed tensors. -/
theorem IsInvariantSystem.map_slotProducts (h : IsInvariantSystem S c V W 𝓜) (hv : ∀ p, v p ∈ V)
    (hφ : ∀ q, φ q ∈ W) (hM : ∀ r, M r ∈ 𝓜) (hs : s ∈ S) {g : Matrix (Fin N) (Fin N) ℂ}
    (hg : g.det = 1) :
    (slotProducts s v φ M).map (c g) =
      (piPower (P ⊕ O) g).map (algebraMap ℂ A) * slotProducts s v φ M *
        (piPower (Q ⊕ O) g⁻¹).map (algebraMap ℂ A) := by
  ext i j
  have h1 : ∀ p a, c g (v p a) = ∑ b, algebraMap ℂ A (g a b) * v p b := fun p a =>
    congrFun (h.map_vec g hg _ (hv p)) a
  have h2 : ∀ q a, c g (φ q a) = ∑ b, φ q b * algebraMap ℂ A (g⁻¹ b a) := fun q a =>
    congrFun (h.map_covec g hg _ (hφ q)) a
  have h3 : ∀ r a b, c g (M r a b) =
      ∑ y : Fin N × Fin N, algebraMap ℂ A (g a y.1) * M r y.1 y.2 * algebraMap ℂ A (g⁻¹ y.2 b) :=
    fun r a b => by
      refine (congrFun (congrFun (h.map_mat g hg _ (hM r)) a) b).trans ?_
      simp only [mul_apply, Finset.sum_mul, Matrix.map_apply, Fintype.sum_prod_type]
      exact Finset.sum_comm
  simp only [slotProducts, slotRows, map_apply, of_apply, map_mul, map_prod, h.fixed g hg s hs,
    h1, h2, h3, Fintype.prod_sum, Function.comp_apply]
  rw [mul_apply]
  simp only [mul_apply, Finset.sum_mul, Finset.mul_sum, map_apply, piPower, piProd, of_apply,
    Fintype.prod_sum_type]
  let E : ((Q → Fin N) × (O → Fin N × Fin N)) × (P → Fin N) ≃
      (Q ⊕ O → Fin N) × (P ⊕ O → Fin N) :=
    { toFun := fun x => (Sum.elim x.1.1 fun r => (x.1.2 r).2, Sum.elim x.2 fun r => (x.1.2 r).1)
      invFun := fun y => ((fun q => y.1 (.inl q), fun r => (y.2 (.inr r), y.1 (.inr r))),
        fun p => y.2 (.inl p))
      left_inv := fun x => rfl
      right_inv := fun y => by ext (z | z) <;> rfl }
  refine (Fintype.sum_prod_type' _).symm.trans ((Fintype.sum_prod_type' _).symm.trans
    ((Fintype.sum_equiv E _ _ fun x => ?_).trans (Fintype.sum_prod_type' _)))
  rw [show E x = (Sum.elim x.1.1 fun r => (x.1.2 r).2, Sum.elim x.2 fun r => (x.1.2 r).1) from rfl]
  simp only [Sum.elim_inl, Sum.elim_inr, Finset.prod_mul_distrib, map_mul, map_prod]
  ring

/-- An invariant combination of the products along slots with at least as many vectors as
covectors lies in the subalgebra. -/
theorem IsInvariantSystem.mem_of_pairing (h : IsInvariantSystem S c V W 𝓜)
    (hv : ∀ p, v p ∈ V) (hφ : ∀ q, φ q ∈ W) (hM : ∀ r, M r ∈ 𝓜) (hs : s ∈ S) {k : ℕ}
    (hk : Fintype.card P = Fintype.card Q + k * N) {x : A}
    (hx : x ∈ LinearMap.range (tensorPairing (slotProducts s v φ M)))
    (hfix : ∀ g, g.det = 1 → c g x = x) : x ∈ S := by
  let e : (Q ⊕ O) ⊕ Fin k × Fin N ≃ P ⊕ O := Fintype.equivOfCardEq (by simp [hk]; ring)
  refine (Submodule.span_le (p := Subalgebra.toSubmodule S)).2 ?_
    (mem_span_contraction c _ (fun g hg => h.map_slotProducts hv hφ hM hs hg) e hx hfix)
  rintro _ ⟨σ, rfl⟩
  -- the contraction is a sum over the rows
  let Ψ : (Q ⊕ Fin k × Fin N → Fin N) → A := fun j => (∏ q, φ q (j (.inl q))) *
    algebraMap ℂ A (volumePower (Equiv.refl (Fin k × Fin N)) (j ∘ Sum.inr))
  let τ : (Q ⊕ Fin k × Fin N) ⊕ O ≃ P ⊕ O :=
    (Equiv.sumAssoc _ _ _).trans <| ((Equiv.refl Q).sumCongr (Equiv.sumComm _ _)).trans <|
      (Equiv.sumAssoc _ _ _).symm.trans σ
  have hC : tensorPairing (slotProducts s v φ M) (mixedVolume σ) = s * loopSum v M τ Ψ := by
    rw [tensorPairing_apply, loopSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single (i ∘ σ ∘ Sum.inl)
      (fun j _ hj => by simp [mixedVolume, Ne.symm hj]) (by simp)]
    simp only [mixedVolume, slotProducts, of_apply, if_true, one_mul, Algebra.smul_def, Ψ]
    change _ * (s * (slotRows v M i (fun r => i (τ (.inr r))) * ∏ q, φ q (i (τ (.inl (.inl q)))))) =
      s * (slotRows v M i (fun r => i (τ (.inr r))) * ((∏ q, φ q (i (τ (.inl (.inl q))))) *
        algebraMap ℂ A (volumePower _ fun z => i (τ (.inl (.inr z))))))
    rw [show (i ∘ σ ∘ Sum.inr) = fun z => i (τ (.inl (.inr z))) from rfl]
    ring
  show tensorPairing (slotProducts s v φ M) (mixedVolume σ) ∈ S
  rw [hC]
  refine Subalgebra.mul_mem S hs (loopSum_mem S V 𝓜 h.mul_mem h.trace_mem h.mulVec_mem Ψ
    (fun u ρ hu => ?_) v hv M hM τ)
  have hsum : ∑ i : P → Fin N, (∏ p, u p (i p)) * Ψ (i ∘ ρ) =
      (∏ q, φ q ⬝ᵥ u (ρ (.inl q))) *
        ∏ r : Fin k, (of fun t => u (ρ (.inr (r, t)))).det := by
    simp only [← sum_prod_mul_algebraMap_levi, dotProduct, Fintype.prod_sum]
    rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
    refine Fintype.sum_equiv ((Equiv.arrowCongr ρ.symm (Equiv.refl _)).trans
      ((Equiv.sumArrowEquivProdArrow _ _ _).trans
        ((Equiv.refl _).prodCongr (Equiv.curry _ _ _)))) _ _ fun i => ?_
    simp only [Ψ, volumePower, map_prod, Finset.prod_mul_distrib]
    rw [← ρ.prod_comp (fun p => u p (i p)), Fintype.prod_sum_type, Fintype.prod_prod_type]
    simp [Equiv.arrowCongr, Equiv.curry, Equiv.sumArrowEquivProdArrow, Function.curry,
      Function.comp_def]
    ring_nf
    rfl
  rw [hsum]
  exact Subalgebra.mul_mem S (prod_mem fun q _ => h.dot_mem _ (hφ q) _ (hu _))
    (prod_mem fun r _ => h.det_vec_mem _ fun t => hu _)

/-- An invariant combination of the products along slots lies in the subalgebra. -/
theorem IsInvariantSystem.mem_of_fixed_pairing (h : IsInvariantSystem S c V W 𝓜)
    (hv : ∀ p, v p ∈ V) (hφ : ∀ q, φ q ∈ W) (hM : ∀ r, M r ∈ 𝓜) (hs : s ∈ S) {x : A}
    (hx : x ∈ LinearMap.range (tensorPairing (slotProducts s v φ M)))
    (hfix : ∀ g, g.det = 1 → c g x = x) : x ∈ S := by
  obtain ⟨z, hz⟩ : ∃ z : ℂ, IsPrimitiveRoot z N :=
    ⟨_, Complex.isPrimitiveRoot_exp N (NeZero.ne N)⟩
  by_cases hmod : Fintype.card P ≡ Fintype.card Q [MOD N]
  · rcases le_total (Fintype.card Q) (Fintype.card P) with hle | hle
    · obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hle).1 hmod.symm
      exact h.mem_of_pairing hv hφ hM hs (k := k) (by rw [mul_comm]; omega) hx hfix
    obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hle).1 hmod
    refine h.dual.mem_of_pairing (v := φ) (φ := v) (M := fun r => (M r)ᵀ) hφ hv
      (fun r => ⟨_, hM r, rfl⟩) hs (k := k) (by rw [mul_comm]; omega) ?_ fun g hg => hfix _ (by
        rw [det_transpose, det_nonsing_inv, hg, Ring.inverse_one])
    obtain ⟨w, rfl⟩ := hx
    refine ⟨wᵀ, ?_⟩
    rw [tensorPairing_apply, tensorPairing_apply, Finset.sum_comm]
    simp only [slotProducts, slotRows, transpose_apply, of_apply, Function.comp_apply]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => congrArg _ (by ring)
  · -- the scalars multiply by a root of unity other than one
    have hz0 : z ≠ 0 := hz.ne_zero (NeZero.ne N)
    let g : Matrix (Fin N) (Fin N) ℂ := z • 1
    have hg : g.det = 1 := by simp [g, hz.pow_eq_one]
    have hgi : g⁻¹ = z⁻¹ • 1 := inv_eq_left_inv (by simp [g, smul_smul, hz0])
    obtain ⟨w, rfl⟩ := hx
    have key : c g (tensorPairing (slotProducts s v φ M) w) =
        (z ^ Fintype.card P * z⁻¹ ^ Fintype.card Q) • tensorPairing (slotProducts s v φ M) w := by
      have hm : ∀ i j, c g (slotProducts s v φ M i j) =
          (z ^ Fintype.card P * z⁻¹ ^ Fintype.card Q) • slotProducts s v φ M i j := fun i j => by
        refine (congrFun (congrFun (h.map_slotProducts hv hφ hM hs hg) i) j).trans ?_
        have hp : ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (a : ℂ),
            (piPower ν (a • (1 : Matrix (Fin N) (Fin N) ℂ))).map (algebraMap ℂ A) =
              algebraMap ℂ A (a ^ Fintype.card ν) • 1 := by
          intro ν _ _ a
          rw [piPower_smul, show piPower ν (1 : Matrix (Fin N) (Fin N) ℂ) = 1 from
            tensorPower_one, Matrix.map_smul' _ _ _ (map_mul _), Matrix.map_one _ (map_zero _)
            (map_one _)]
        rw [hp, hgi, hp, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one,
          smul_smul, ← map_mul, Matrix.smul_apply, smul_eq_mul, ← Algebra.smul_def]
        congr 1
        simp only [Fintype.card_sum, pow_add, inv_pow]
        field_simp
      simp only [tensorPairing_apply, map_sum, map_smul, hm, Finset.smul_sum, smul_comm (w _ _)]
    have hne : z ^ Fintype.card P * z⁻¹ ^ Fintype.card Q ≠ 1 := fun he => hmod <| by
      rw [inv_pow, mul_inv_eq_one₀ (pow_ne_zero _ hz0)] at he
      have hm := (isOfFinOrder_iff_pow_eq_one.2
        ⟨N, NeZero.pos N, hz.pow_eq_one⟩).pow_eq_pow_iff_modEq.1 he
      rwa [← hz.eq_orderOf] at hm
    rw [hfix g hg] at key
    have h0 : (z ^ Fintype.card P * z⁻¹ ^ Fintype.card Q - 1) •
        tensorPairing (slotProducts s v φ M) w = 0 := by rw [sub_smul, one_smul, ← key, sub_self]
    rcases smul_eq_zero.1 h0 with h1 | h1
    · exact absurd (sub_eq_zero.1 h1) hne
    · rw [h1]; exact zero_mem S

/-- An element generated over the subalgebra by the coordinates of the allowed vectors,
covectors and matrices is in the subalgebra when it is invariant, given an averaging map. -/
theorem IsInvariantSystem.mem_of_fixed (h : IsInvariantSystem S c V W 𝓜) (R : A →ₗ[ℂ] A)
    (hR : ∀ x, (∀ g, g.det = 1 → c g x = x) → R x = x)
    (hRfix : ∀ x g, g.det = 1 → c g (R x) = R x)
    (hRstable : ∀ W : Submodule ℂ A, (∀ g, g.det = 1 → ∀ y ∈ W, c g y ∈ W) → ∀ y ∈ W, R y ∈ W)
    {x : A}
    (hx : x ∈ Algebra.adjoin ℂ ((S : Set A) ∪ ((⋃ v ∈ V, Set.range v) ∪ (⋃ φ ∈ W, Set.range φ) ∪
      ⋃ M ∈ 𝓜, Set.range (uncurry M))))
    (hfix : ∀ g, g.det = 1 → c g x = x) : x ∈ S := by
  classical
  let slots : Set A := {y | ∃ (p q o : ℕ) (v : Fin p → Fin N → A) (φ : Fin q → Fin N → A)
    (M : Fin o → Matrix (Fin N) (Fin N) A) (s : A) (i : Fin p ⊕ Fin o → Fin N)
    (j : Fin q ⊕ Fin o → Fin N), (∀ k, v k ∈ V) ∧ (∀ k, φ k ∈ W) ∧ (∀ k, M k ∈ 𝓜) ∧ s ∈ S ∧
      y = slotProducts s v φ M i j}
  have hone : ∀ s ∈ S, s ∈ slots := fun s hs => ⟨0, 0, 0, Fin.elim0, Fin.elim0, Fin.elim0, s,
    Sum.elim Fin.elim0 Fin.elim0, Sum.elim Fin.elim0 Fin.elim0, Fin.rec0, Fin.rec0, Fin.rec0, hs,
    by simp [slotProducts, slotRows]⟩
  have hmul : ∀ y ∈ slots, ∀ y' ∈ slots, y * y' ∈ slots := by
    rintro _ ⟨p, q, o, v, φ, M, s, i, j, hv, hφ, hM, hs, rfl⟩
      _ ⟨p', q', o', v', φ', M', s', i', j', hv', hφ', hM', hs', rfl⟩
    refine ⟨p + p', q + q', o + o', Fin.append v v', Fin.append φ φ', Fin.append M M', s * s',
      Sum.elim (Fin.append (i ∘ Sum.inl) (i' ∘ Sum.inl)) (Fin.append (i ∘ Sum.inr) (i' ∘ Sum.inr)),
      Sum.elim (Fin.append (j ∘ Sum.inl) (j' ∘ Sum.inl)) (Fin.append (j ∘ Sum.inr) (j' ∘ Sum.inr)),
      fun k => ?_, fun k => ?_, fun k => ?_, Subalgebra.mul_mem S hs hs', ?_⟩
    · exact Fin.addCases (fun a => by simpa using hv a) (fun a => by simpa using hv' a) k
    · exact Fin.addCases (fun a => by simpa using hφ a) (fun a => by simpa using hφ' a) k
    · exact Fin.addCases (fun a => by simpa using hM a) (fun a => by simpa using hM' a) k
    · simp only [slotProducts, slotRows, of_apply, Fin.prod_univ_add, Sum.elim_inl, Sum.elim_inr,
        Fin.append_left, Fin.append_right, Function.comp_apply]
      ring
  -- the slot products span the algebra generated
  have hspan : x ∈ Submodule.span ℂ slots := by
    have hle : Algebra.adjoin ℂ ((S : Set A) ∪ ((⋃ v ∈ V, Set.range v) ∪ (⋃ φ ∈ W, Set.range φ) ∪
        ⋃ M ∈ 𝓜, Set.range (uncurry M))) ≤ Algebra.adjoin ℂ slots := by
      refine Algebra.adjoin_le ?_
      rintro y (hy | (hy | hy) | hy)
      · exact Algebra.subset_adjoin (hone y hy)
      all_goals simp only [Set.mem_iUnion, Set.mem_range] at hy
      · obtain ⟨v, hv, a, rfl⟩ := hy
        exact Algebra.subset_adjoin ⟨1, 0, 0, fun _ => v, Fin.elim0, Fin.elim0, 1,
          Sum.elim (fun _ => a) Fin.elim0, Sum.elim Fin.elim0 Fin.elim0, fun _ => hv, Fin.rec0,
          Fin.rec0, one_mem S, by simp [slotProducts, slotRows]⟩
      · obtain ⟨φ, hφ, a, rfl⟩ := hy
        exact Algebra.subset_adjoin ⟨0, 1, 0, Fin.elim0, fun _ => φ, Fin.elim0, 1,
          Sum.elim Fin.elim0 Fin.elim0, Sum.elim (fun _ => a) Fin.elim0, Fin.rec0, fun _ => hφ,
          Fin.rec0, one_mem S, by simp [slotProducts, slotRows]⟩
      · obtain ⟨M, hM, ⟨a, b⟩, rfl⟩ := hy
        exact Algebra.subset_adjoin ⟨0, 0, 1, Fin.elim0, Fin.elim0, fun _ => M, 1,
          Sum.elim Fin.elim0 fun _ => a, Sum.elim Fin.elim0 fun _ => b, Fin.rec0, Fin.rec0,
          fun _ => hM, one_mem S, by simp [slotProducts, slotRows, uncurry]⟩
    have hle' := Subalgebra.toSubmodule.monotone hle hx
    rw [Algebra.adjoin_eq_span_of_subset] at hle'
    · exact hle'
    · intro y hy
      refine Submodule.subset_span ?_
      induction hy using Submonoid.closure_induction with
      | mem y hy => exact hy
      | one => exact hone 1 (one_mem S)
      | mul a b _ _ ha hb => exact hmul a ha b hb
  -- average
  rw [← hR x hfix]
  refine Submodule.span_induction (p := fun y _ => R y ∈ S) ?_ (by simp) ?_ ?_ hspan
  · rintro _ ⟨p, q, o, v, φ, M, s, i, j, hv, hφ, hM, hs, rfl⟩
    refine h.mem_of_fixed_pairing hv hφ hM hs ?_ (hRfix _)
    have hentry : ∀ a b, slotProducts s v φ M a b ∈
        LinearMap.range (tensorPairing (slotProducts s v φ M)) := fun a b =>
      ⟨single a b 1, by
        rw [tensorPairing_apply,
          Finset.sum_eq_single a (fun a' _ ha => Finset.sum_eq_zero fun b' _ => by
            simp [single, Ne.symm ha]) (by simp),
          Finset.sum_eq_single b (fun b' _ hb => by simp [single, Ne.symm hb]) (by simp)]
        simp⟩
    refine hRstable _ (fun g hg y hy => ?_) _ (hentry i j)
    obtain ⟨w, rfl⟩ := hy
    rw [tensorPairing_apply, map_sum]
    simp only [map_sum, map_smul]
    refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
    rw [← Matrix.map_apply (f := c g) (M := slotProducts s v φ M),
      h.map_slotProducts hv hφ hM hs hg, mul_apply]
    refine Submodule.sum_mem _ fun b _ => ?_
    rw [mul_apply, Finset.sum_mul]
    refine Submodule.sum_mem _ fun a _ => ?_
    rw [map_apply, map_apply, ← Algebra.smul_def, smul_mul_assoc, mul_comm, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (hentry a b))
  · intro a b _ _ ha hb
    rw [map_add]
    exact Subalgebra.add_mem S ha hb
  · intro r a _ ha
    rw [map_smul]
    exact Subalgebra.smul_mem S ha r

end GarsideBaxter.MooreTachikawa
