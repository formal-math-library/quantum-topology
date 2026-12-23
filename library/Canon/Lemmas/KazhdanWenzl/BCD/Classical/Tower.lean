/-
The classical towers of the orthogonal and symplectic groups.
-/
import Canon.Lemmas.InvariantTheory.OrthogonalInvariants
import Canon.Lemmas.InvariantTheory.PairForms
import Canon.Lemmas.InvariantTheory.SymplecticInvariants
import Canon.Lemmas.KazhdanWenzl.BCD.Classical.Commutant
import Canon.Lemmas.KazhdanWenzl.BCD.Families

/-!
# The classical towers

* `TubaWenzl.PreservesForm.tower`: the tower on the endomorphisms of the tensor powers of the
  vector representation of a group preserving a form; it is generated when the invariant tensors
  of the group are combinations of pairing tensors, and nondegenerate when the polynomial
  representations are semisimple.
* `TubaWenzl.exists_orthogonal_tower`, `TubaWenzl.exists_symplectic_tower`: the towers of the
  orthogonal and symplectic groups over the parameters of the two families at `q = 1`.
-/

open CategoryTheory MonoidalCategory KazhdanWenzl InvariantTheory
open scoped Matrix TensorProduct

namespace TubaWenzl

variable {G : Type} [Group G] {d : Type} [Fintype d] [DecidableEq d] {ι : G →* Matrix d d ℂ}

/-- The matrix of a permutation of the strands. -/
def strandMat {n : ℕ} (σ : Equiv.Perm (Fin n)) : Matrix (Fin n → d) (Fin n → d) ℂ :=
  Matrix.of fun i j => if j = i ∘ σ then 1 else 0

/-- A permutation of the strands on the left moves the upper ends. -/
theorem strandMat_mul_apply {n : ℕ} (σ : Equiv.Perm (Fin n))
    (M : Matrix (Fin n → d) (Fin n → d) ℂ) (i j : Fin n → d) :
    (strandMat σ * M : Matrix (Fin n → d) (Fin n → d) ℂ) i j = M (i ∘ σ) j := by
  simp [strandMat, Matrix.mul_apply]

/-- A permutation of the strands on the right moves the lower ends. -/
theorem mul_strandMat_apply {n : ℕ} (σ : Equiv.Perm (Fin n))
    (M : Matrix (Fin n → d) (Fin n → d) ℂ) (i j : Fin n → d) :
    (M * strandMat σ : Matrix (Fin n → d) (Fin n → d) ℂ) i j = M i (j ∘ σ.symm) := by
  simp only [strandMat, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (j ∘ σ.symm)]
  · rw [if_pos (by simp [Function.comp_assoc]), mul_one]
  · intro k _ hk
    rw [if_neg fun h => hk (by simp [h, Function.comp_assoc]), mul_zero]
  · simp

/-- Permutations of the strands multiply. -/
theorem strandMat_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    (strandMat σ : Matrix (Fin n → d) (Fin n → d) ℂ) * strandMat τ = strandMat (σ * τ) := by
  ext i j
  rw [strandMat_mul_apply]
  rfl

omit [Fintype d] in
/-- The identity permutation of the strands. -/
theorem strandMat_one {n : ℕ} :
    (strandMat (1 : Equiv.Perm (Fin n)) : Matrix (Fin n → d) (Fin n → d) ℂ) = 1 := by
  ext i j
  simp [strandMat, Matrix.one_apply, eq_comm]

/-- An exchange of two strands is an involution. -/
theorem strandMat_swap_mul_self {n : ℕ} (a b : Fin n) :
    (strandMat (Equiv.swap a b) : Matrix (Fin n → d) (Fin n → d) ℂ) *
      strandMat (Equiv.swap a b) = 1 := by
  rw [strandMat_mul, Equiv.swap_mul_self, strandMat_one]

/-- Permutations of the strands are endomorphisms. -/
theorem exists_endMat_eq_strandMat {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ∃ f : End (lpow (polyVector ι) n), endMat n f = strandMat σ := by
  refine exists_endMat_eq fun g => Matrix.ext fun i j => ?_
  rw [strandMat_mul_apply, mul_strandMat_apply]
  simp only [piPower, piProd, Matrix.of_apply, Function.comp_apply]
  exact Fintype.prod_equiv σ _ _ fun x => by simp

omit [Fintype d] [DecidableEq d] in
/-- An index function is its initial part and its last value. -/
theorem snoc_init_eq_update {n : ℕ} (i : Fin (n + 1) → d) (a : d) :
    Fin.snoc (Fin.init i) a = Function.update i (Fin.last n) a := by
  conv_rhs => rw [← Fin.snoc_init_self i, Fin.update_snoc_last]

namespace PreservesForm

variable {ω : Matrix d d ℂ} {ε : ℂ} (hF : PreservesForm ι ω ε)
  (hdim : (Fintype.card d : ℂ) ≠ 0)
include hF hdim

/-- The loop value is not zero. -/
theorem loop_ne_zero : ε * (Fintype.card d : ℂ) ≠ 0 :=
  mul_ne_zero (fun h => by simpa [h] using hF.eps_sq) hdim

/-- The parameters of the classical tower. -/
noncomputable def param : Param ℂ :=
  letI := hF.exactPairing
  hF.crossingData.param (hF.loop_ne_zero hdim) (γ := 1) (by norm_num)

/-- The tower on the endomorphisms of the tensor powers of the vector representation. -/
noncomputable def tower : Tower (hF.param hdim) fun n => End (lpow (polyVector ι) n) :=
  letI := hF.exactPairing
  hF.crossingData.tower (hF.loop_ne_zero hdim) (γ := 1) (by norm_num)

/-- The tower is a power tower. -/
theorem isPowerTower : (hF.tower hdim).IsPowerTower hF.exactPairing 1 := by
  let := hF.exactPairing
  have h := hF.crossingData.isPowerTower_tower (hF.loop_ne_zero hdim) (γ := 1) (by norm_num)
  exact h

/-- The matrix of the inclusion. -/
theorem endMat_incl {n : ℕ} (f : End (lpow (polyVector ι) n)) (i j : Fin (n + 1) → d) :
    endMat (n + 1) ((hF.tower hdim).incl n f) i j =
      endMat n f (Fin.init i) (Fin.init j) *
        (1 : Matrix d d ℂ) (i (Fin.last n)) (j (Fin.last n)) := by
  rw [(hF.isPowerTower hdim).incl_eq]
  exact endMat_whiskerRight f i j

/-- The matrix of a permutation of the lower strands. -/
theorem endMat_incl_strand {n : ℕ} {s : End (lpow (polyVector ι) (n + 1))} {a b : Fin (n + 1)}
    (hs : endMat (n + 1) s = strandMat (Equiv.swap a b)) :
    endMat (n + 2) ((hF.tower hdim).incl (n + 1) s) =
      strandMat (Equiv.swap a.castSucc b.castSucc) := by
  ext i j
  rw [hF.endMat_incl hdim, hs]
  have hc : ∀ x : Fin (n + 1),
      Equiv.swap a.castSucc b.castSucc x.castSucc = (Equiv.swap a b x).castSucc := fun x => by
    simp only [Equiv.swap_apply_def, Fin.castSucc_inj, apply_ite Fin.castSucc]
  have hL : Equiv.swap a.castSucc b.castSucc (Fin.last (n + 1)) = Fin.last (n + 1) :=
    Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last a).symm (Fin.castSucc_ne_last b).symm
  simp only [strandMat, Matrix.of_apply, Matrix.one_apply]
  rw [ite_mul, one_mul, zero_mul, ← ite_and]
  refine if_congr ⟨fun h => funext fun x => ?_, fun h => ⟨funext fun x => ?_, ?_⟩⟩ rfl rfl
  · rcases Fin.eq_castSucc_or_eq_last x with ⟨y, rfl⟩ | rfl
    · simpa [Fin.init, hc] using congrFun h.1 y
    · simp [hL, h.2]
  · simpa [Fin.init, hc] using congrFun h x.castSucc
  · simpa [hL] using (congrFun h (Fin.last (n + 1))).symm

/-- The crossing exchanges the last two strands. -/
theorem endMat_g (n : ℕ) :
    endMat (n + 2) ((hF.tower hdim).g n : End (lpow (polyVector ι) (n + 2))) =
      strandMat (Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1))) := by
  rw [(hF.isPowerTower hdim).g_eq, map_smul, inv_one, one_smul]
  ext i j
  rw [endMat_lastTwo]
  have hβ : ∀ p q : d × d, pairMat (β_ (polyVector ι) (polyVector ι)).hom p q =
      (1 : Matrix d d ℂ) p.1 q.2 * (1 : Matrix d d ℂ) p.2 q.1 := fun p q => by
    refine (LinearMap.toMatrix_apply _ _ _ _ _).trans ?_
    rw [Module.Basis.tensorProduct_apply]
    change ((Pi.basisFun ℂ d).tensorProduct (Pi.basisFun ℂ d)).repr
      (Pi.basisFun ℂ d q.2 ⊗ₜ[ℂ] Pi.basisFun ℂ d q.1) p = _
    rw [Module.Basis.tensorProduct_repr_tmul_apply]
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]
    split_ifs <;> rfl
  rw [hβ]
  simp only [strandMat, Matrix.of_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    ← ite_and]
  refine if_congr ⟨fun h => funext fun x => ?_, fun h => ⟨⟨?_, ?_⟩, funext fun x => ?_⟩⟩ rfl rfl
  · rcases Fin.eq_castSucc_or_eq_last x with ⟨y, rfl⟩ | rfl
    · rcases Fin.eq_castSucc_or_eq_last y with ⟨z, rfl⟩ | rfl
      · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne
          (fun e => Fin.castSucc_ne_last z (Fin.castSucc_injective _ e))
          (Fin.castSucc_ne_last _)]
        exact (congrFun h.2 z).symm
      · simpa using h.1.1.symm
    · simpa using h.1.2.symm
  · simpa using (congrFun h (Fin.last n).castSucc).symm
  · simpa using (congrFun h (Fin.last (n + 1))).symm
  · have := congrFun h x.castSucc.castSucc
    rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne
      (fun e => Fin.castSucc_ne_last x (Fin.castSucc_injective _ e))
      (Fin.castSucc_ne_last _)] at this
    exact this.symm

/-- The cup over a cap on the last two strands. -/
theorem endMat_e (n : ℕ) (i j : Fin (n + 2) → d) :
    endMat (n + 2) ((hF.tower hdim).e n) i j =
      (1 : Matrix (Fin n → d) (Fin n → d) ℂ) (Fin.init (Fin.init i)) (Fin.init (Fin.init j)) *
        (ω (i (Fin.last n).castSucc) (i (Fin.last (n + 1))) *
          (ε * ω (j (Fin.last n).castSucc) (j (Fin.last (n + 1))))) := by
  rw [(hF.isPowerTower hdim).e_eq, map_smul, one_pow, one_smul, endMat_lastTwo]
  congr 1
  refine (LinearMap.toMatrix_apply _ _ _ _ _).trans ?_
  rw [Module.Basis.tensorProduct_apply]
  change ((Pi.basisFun ℂ d).tensorProduct (Pi.basisFun ℂ d)).repr
    (cupLin ω (capLin (ε • ω) (Pi.basisFun ℂ d (j (Fin.last n).castSucc) ⊗ₜ[ℂ]
      Pi.basisFun ℂ d (j (Fin.last (n + 1)))))) (lastPair i) = _
  simp [cupLin, capLin_tmul, Pi.single_apply, mul_comm]

/-- The matrix of the expectation. -/
theorem endMat_cond {n : ℕ} (f : End (lpow (polyVector ι) (n + 1))) (i j : Fin n → d) :
    endMat n ((hF.tower hdim).cond n f) i j =
      ε * ∑ a, endMat (n + 1) f (Fin.snoc i a) (Fin.snoc j a) := by
  rw [← hF.endMat_partialTrace f i j]
  refine congrArg (fun x => endMat n x i j) ?_
  change ((1 : ℂˣ) : ℂ) ^ 2 • partialTrace ℂ _ _ _ f = _
  rw [Units.val_one, one_pow, one_smul]
  rfl

/-- An endomorphism with a strand from the last upper to the last lower end comes from the level
below. -/
theorem eq_incl_of_strand {n : ℕ} {f : End (lpow (polyVector ι) (n + 1))}
    {H : (Fin (n + 1) → d) → (Fin (n + 1) → d) → ℂ}
    (hi : ∀ i j a, H (Function.update i (Fin.last n) a) j = H i j)
    (hj : ∀ i j a, H i (Function.update j (Fin.last n) a) = H i j)
    (hf : ∀ i j, endMat (n + 1) f i j =
      (1 : Matrix d d ℂ) (i (Fin.last n)) (j (Fin.last n)) * H i j) :
    f = (hF.tower hdim).incl n ((ε * (Fintype.card d : ℂ))⁻¹ • (hF.tower hdim).cond n f) := by
  refine endMat_injective _ (Matrix.ext fun i j => ?_)
  rw [hF.endMat_incl hdim, map_smul, Matrix.smul_apply, hF.endMat_cond hdim, hf]
  have h1 : ∀ a, endMat (n + 1) f (Fin.snoc (Fin.init i) a) (Fin.snoc (Fin.init j) a) = H i j :=
    fun a => by
      rw [hf, snoc_init_eq_update, snoc_init_eq_update, Function.update_self,
        Function.update_self, Matrix.one_apply_eq, one_mul, hi, hj]
  simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, smul_eq_mul]
  field_simp [hF.loop_ne_zero hdim]
  rw [mul_div_cancel_right₀ _ (left_ne_zero_of_mul (hF.loop_ne_zero hdim))]

/-- An endomorphism with a cup on the last two upper ends is the cup over a cap times one from
the level below. -/
theorem eq_e_mul_of_cup {n : ℕ} {f : End (lpow (polyVector ι) (n + 2))}
    {H : (Fin (n + 2) → d) → (Fin (n + 2) → d) → ℂ}
    (hi : ∀ i j a, H (Function.update i (Fin.last (n + 1)) a) j = H i j)
    (hi' : ∀ i j a, H (Function.update i (Fin.last n).castSucc a) j = H i j)
    (hf : ∀ i j, endMat (n + 2) f i j =
      ω (i (Fin.last n).castSucc) (i (Fin.last (n + 1))) * H i j) :
    f = (hF.tower hdim).e n * (hF.tower hdim).incl (n + 1) ((hF.tower hdim).cond (n + 1) f) := by
  refine endMat_injective _ (Matrix.ext fun i j => ?_)
  rw [map_mul, Matrix.mul_apply, hf,
    ← (Fin.snocEquiv fun _ : Fin (n + 2) => d).sum_comp, Fintype.sum_prod_type]
  simp only [hF.endMat_e hdim, hF.endMat_incl hdim]
  have hterm : ∀ (y : d) (k : Fin (n + 1) → d) (a : d),
      Fin.init k = Fin.init (Fin.init i) →
      endMat (n + 2) f (Fin.snoc k a) (Fin.snoc (Fin.init j) a) =
        ω (k (Fin.last n)) a * H i (Function.update j (Fin.last (n + 1)) a) := fun y k a hk => by
    rw [hf, Fin.snoc_castSucc, Fin.snoc_last, snoc_init_eq_update]
    congr 1
    have : (Fin.snoc k a : Fin (n + 2) → d) = Function.update (Function.update i
        (Fin.last n).castSucc (k (Fin.last n))) (Fin.last (n + 1)) a := funext fun x => by
      rcases Fin.eq_castSucc_or_eq_last x with ⟨z, rfl⟩ | rfl
      · rw [Fin.snoc_castSucc, Function.update_of_ne (Fin.castSucc_ne_last _)]
        rcases Fin.eq_castSucc_or_eq_last z with ⟨w, rfl⟩ | rfl
        · rw [Function.update_of_ne fun e =>
            Fin.castSucc_ne_last w (Fin.castSucc_injective _ e)]
          exact congrFun hk w
        · rw [Function.update_self]
      · simp
    rw [this, hi, hi']
  have hsum : ∀ b a : d, ∑ x, ω x b * ω x a = (1 : Matrix d d ℂ) b a := fun b a => by
    rw [show (1 : Matrix d d ℂ) = ωᵀ * ω by
      rw [hF.transpose, Matrix.smul_mul, hF.sq, smul_smul, hF.eps_sq, one_smul]]
    simp [Matrix.mul_apply]
  symm
  rw [Finset.sum_eq_single (j (Fin.last (n + 1))) ?_ (by simp)]
  swap
  · intro y _ hy
    exact Finset.sum_eq_zero fun k _ => by simp [Fin.snocEquiv, hy]
  rw [← (Fin.snocEquiv fun _ : Fin (n + 1) => d).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.snocEquiv, Equiv.coe_fn_mk, Fin.init_snoc, Fin.snoc_last, Fin.snoc_castSucc,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    mul_one, hF.endMat_cond hdim]
  have hε := hF.eps_sq
  calc _ = ω (i (Fin.last n).castSucc) (i (Fin.last (n + 1))) *
        ∑ a, (∑ x, ω x (j (Fin.last (n + 1))) * ω x a) *
          H i (Function.update j (Fin.last (n + 1)) a) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => ?_
        have ht := hterm (j (Fin.last (n + 1))) (Fin.snoc (Fin.init (Fin.init i)) a) x
          (Fin.init_snoc _ _)
        rw [Fin.snoc_last] at ht
        erw [ht]
        linear_combination (ω (i (Fin.last n).castSucc) (i (Fin.last (n + 1))) *
          ω a (j (Fin.last (n + 1))) * ω a x *
            H i (Function.update j (Fin.last (n + 1)) x)) * hε
    _ = _ := by simp [hsum, Matrix.one_apply]

/-- The matrix of an iterated expectation is a multiple of the trace of the matrix. -/
theorem endMat_trace : ∀ {n : ℕ} (f : End (lpow (polyVector ι) n)) (i j : Fin 0 → d),
    endMat 0 ((hF.tower hdim).trace n f) i j = ε ^ n * Matrix.trace (endMat n f)
  | 0, f, i, j => by
    simp only [Tower.trace, LinearMap.id_apply, pow_zero, one_mul, Matrix.trace, Matrix.diag,
      Fintype.sum_unique]
    rw [Subsingleton.elim i default, Subsingleton.elim j default]
  | n + 1, f, i, j => by
    change endMat 0 ((hF.tower hdim).trace n ((hF.tower hdim).cond n f)) i j = _
    rw [endMat_trace, Matrix.trace, Matrix.trace]
    simp only [Matrix.diag, hF.endMat_cond hdim]
    rw [← (Fin.snocEquiv fun _ : Fin (n + 1) => d).sum_comp, Fintype.sum_prod_type,
      Finset.sum_comm, ← Finset.mul_sum, pow_succ, mul_assoc]
    rfl

/-- The trace is tracial and nondegenerate. -/
theorem isNondegenerate [TensorCat.IsTensor ℂ (FDRep.IsPolynomial ι).FullSubcategory]
    [TensorCat.IsSemisimple (FDRep.IsPolynomial ι).FullSubcategory] :
    (hF.tower hdim).IsNondegenerate := by
  let := hF.exactPairing
  obtain ⟨h0, hnd⟩ := hF.crossingData.trace_tower_nondegenerate (hF.loop_ne_zero hdim) (γ := 1)
    (by norm_num)
  refine ⟨h0, fun n a b => endMat_injective 0 (Matrix.ext fun i j => ?_), hnd⟩
  rw [hF.endMat_trace hdim, hF.endMat_trace hdim, map_mul, map_mul, Matrix.trace_mul_comm]

/-- The tower is generated when the invariant tensors are combinations of pairing tensors. -/
theorem isGenerated
    (hFFT : ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (T : (κ → d) → ℂ),
      (∀ g, piPower κ (ι g) *ᵥ T = T) → T ∈ pairSpan ω κ) :
    (hF.tower hdim).IsGenerated := by
  have hspan : ∀ (n : ℕ) (f : End (lpow (polyVector ι) (n + 1))),
      endMat (n + 1) f ∈ Submodule.span ℂ
        {M : Matrix (Fin (n + 1) → d) (Fin (n + 1) → d) ℂ |
          (∀ g ∈ Set.range ι, M * piPower _ g = piPower _ g * M) ∧
            PairForm ω (Fin.last n) M} := fun n f =>
    mem_span_pairForm (G := Set.range ι)
      (Set.forall_mem_range.2 hF.mul_mul_transpose) (Set.forall_mem_range.2 hF.transpose_mul_mul)
      hF.sq hF.transpose hF.eps_sq (fun T hT => hFFT _ T fun g => hT _ ⟨g, rfl⟩)
      (Set.forall_mem_range.2 fun g => homMat_mul_piPower f g)
  have hreach : ∀ (n : ℕ) (S : Submodule ℂ (End (lpow (polyVector ι) (n + 1)))),
      (∀ (f : End (lpow (polyVector ι) (n + 1))),
        PairForm ω (Fin.last n) (endMat (n + 1) f) → f ∈ S) → S = ⊤ := fun n S hS => by
    refine eq_top_iff.2 fun f _ => ?_
    have hle : endMat (n + 1) f ∈ Submodule.map (endMat (n + 1)).toLinearMap S := by
      refine Submodule.span_le.2 ?_ (hspan n f)
      rintro M ⟨hM, hform⟩
      obtain ⟨f', rfl⟩ := exists_endMat_eq fun g => hM _ ⟨g, rfl⟩
      exact ⟨f', hS f' hform, rfl⟩
    obtain ⟨f', hf', he⟩ := hle
    rwa [← endMat_injective _ he]
  refine ⟨fun f => ?_, fun n => ?_⟩
  · have h := hreach 0 (LinearMap.range ((hF.tower hdim).incl 0).toLinearMap) fun f hf => by
      rcases hf with ⟨r, H, hi, hj, hM⟩ | ⟨p, H, hp, -⟩
      · obtain rfl : r = Fin.last 0 := Fin.ext (by omega)
        exact ⟨_, (hF.eq_incl_of_strand hdim hi hj hM).symm⟩
      · exact absurd (Fin.ext (by omega)) hp
    exact LinearMap.range_eq_top.1 h f
  refine hreach (n + 1) _ fun f hf => ?_
  have hswap : ∀ p : Fin (n + 1), ∃ s : End (lpow (polyVector ι) (n + 1)),
      endMat (n + 2) ((hF.tower hdim).incl (n + 1) s) =
        strandMat (Equiv.swap p.castSucc (Fin.last n).castSucc) := fun p => by
    obtain ⟨s, hs⟩ := exists_endMat_eq_strandMat (ι := ι) (Equiv.swap p (Fin.last n))
    exact ⟨s, hF.endMat_incl_strand hdim hs⟩
  rcases hf with ⟨r, H, hi, hj, hM⟩ | ⟨p, H, hp, hi, hi', hM⟩
  · rcases Fin.eq_castSucc_or_eq_last r with ⟨r, rfl⟩ | rfl
    swap
    · exact Submodule.subset_span
        ⟨(ε * (Fintype.card d : ℂ))⁻¹ • (hF.tower hdim).cond (n + 1) f, 1, Or.inl
                ((hF.eq_incl_of_strand hdim hi hj hM).trans (by rw [map_one, mul_one]))⟩
    obtain ⟨s, hs⟩ := hswap r
    set T := hF.tower hdim
    let S' : End (lpow (polyVector ι) (n + 2)) :=
      T.incl (n + 1) s * T.g n * T.incl (n + 1) s
    have hS' : endMat (n + 2) S' =
        strandMat (Equiv.swap r.castSucc (Fin.last (n + 1))) := by
      simp only [S', map_mul, hs, hF.endMat_g hdim, T, strandMat_mul]
      congr 1
      have h := (Equiv.swap_apply_apply (Equiv.swap r.castSucc (Fin.last n).castSucc)
        (Fin.last n).castSucc (Fin.last (n + 1))).symm
      rwa [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last _).symm
        (Fin.castSucc_ne_last _).symm, Equiv.swap_inv] at h
    have hF' : f * S' = T.incl (n + 1) ((ε * (Fintype.card d : ℂ))⁻¹ • T.cond (n + 1) (f * S')) :=
      by
      refine hF.eq_incl_of_strand hdim
        (H := fun i j => H i (j ∘ Equiv.swap r.castSucc (Fin.last (n + 1))))
        (fun i j a => hi i _ a) (fun i j a => ?_) fun i j => ?_
      · rw [Function.update_comp_equiv, Equiv.symm_swap, Equiv.swap_apply_right]
        exact hj i _ a
      · rw [map_mul, hS', mul_strandMat_apply, Equiv.symm_swap, hM, Function.comp_apply,
          Equiv.swap_apply_left]
    have hinv : S' * S' = 1 := endMat_injective _
      (by rw [map_mul, hS', strandMat_swap_mul_self, map_one])
    refine Submodule.subset_span
      ⟨(ε * (Fintype.card d : ℂ))⁻¹ • T.cond (n + 1) (f * S') * s, s, Or.inr (Or.inl ?_)⟩
    calc f = f * S' * S' := by rw [mul_assoc, hinv, mul_one]
      _ = T.incl (n + 1) ((ε * (Fintype.card d : ℂ))⁻¹ • T.cond (n + 1) (f * S')) * S' :=
        congrArg (· * S') hF'
      _ = _ := by simp only [S', map_mul, mul_assoc]
  · rcases Fin.eq_castSucc_or_eq_last p with ⟨p, rfl⟩ | rfl
    swap
    · exact absurd rfl hp
    obtain ⟨s, hs⟩ := hswap p
    set T := hF.tower hdim
    have hF' : T.incl (n + 1) s * f =
        T.e n * T.incl (n + 1) (T.cond (n + 1) (T.incl (n + 1) s * f)) := by
      refine hF.eq_e_mul_of_cup hdim
        (H := fun i j => ε * H (i ∘ Equiv.swap p.castSucc (Fin.last n).castSucc) j)
        (fun i j a => ?_) (fun i j a => ?_) fun i j => ?_
      · rw [Function.update_comp_equiv, Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne
          (Fin.castSucc_ne_last _).symm (Fin.castSucc_ne_last _).symm, hi]
      · rw [Function.update_comp_equiv, Equiv.symm_swap, Equiv.swap_apply_right, hi']
      · rw [map_mul, hs, strandMat_mul_apply, hM]
        simp only [Function.comp_apply, Equiv.swap_apply_left]
        rw [Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last _).symm
          (Fin.castSucc_ne_last _).symm,
          show ω (i (Fin.last (n + 1))) (i (Fin.last n).castSucc) =
            ε * ω (i (Fin.last n).castSucc) (i (Fin.last (n + 1))) by
            simpa using congrFun (congrFun hF.transpose (i (Fin.last n).castSucc))
              (i (Fin.last (n + 1)))]
        ring
    have hinv : T.incl (n + 1) s * T.incl (n + 1) s = 1 := endMat_injective _
      (by rw [map_mul, hs, strandMat_swap_mul_self, map_one])
    refine Submodule.subset_span ⟨s, T.cond (n + 1) (T.incl (n + 1) s * f), Or.inr (Or.inr ?_)⟩
    calc f = T.incl (n + 1) s * (T.incl (n + 1) s * f) := by rw [← mul_assoc, hinv, one_mul]
      _ = _ := (congrArg (T.incl (n + 1) s * ·) hF').trans (mul_assoc _ _ _).symm

end PreservesForm

/-- The orthogonal group preserves the identity matrix. -/
theorem preservesForm_orthogonal (N : ℕ) :
    PreservesForm (Matrix.orthogonalGroup (Fin N) ℂ).subtype 1 1 where
  mul_mul_transpose g := by
    rw [mul_one]
    exact (Matrix.mem_orthogonalGroup_iff (Fin N) ℂ).1 g.2
  transpose_mul_mul g := by
    rw [mul_one]
    exact (Matrix.mem_orthogonalGroup_iff' (Fin N) ℂ).1 g.2
  sq := by rw [mul_one, one_smul]
  transpose := by rw [Matrix.transpose_one, one_smul]
  eps_sq := one_mul 1

/-- The symplectic group preserves the matrix `J`. -/
theorem preservesForm_symplectic (N : ℕ) :
    PreservesForm (Matrix.symplecticGroup (Fin N) ℂ).subtype (Matrix.J (Fin N) ℂ) (-1) where
  mul_mul_transpose g := SymplecticGroup.mem_iff.1 g.2
  transpose_mul_mul g := SymplecticGroup.mem_iff'.1 g.2
  sq := by rw [Matrix.J_squared, neg_smul, one_smul]
  transpose := by rw [Matrix.J_transpose, neg_smul, one_smul]
  eps_sq := by norm_num

/-- The classical tower of the orthogonal group. -/
theorem exists_orthogonal_tower {N : ℕ} (hN : 3 ≤ N) :
    ∃ (p : ExactPairing (polyVector (Matrix.orthogonalGroup (Fin N) ℂ).subtype)
        (polyVector (Matrix.orthogonalGroup (Fin N) ℂ).subtype))
      (T : Tower (Param.orth N (1 : ℂˣ) (one_add_qInt_ne_zero hN (Or.inl rfl))) fun n =>
        End (lpow (polyVector (Matrix.orthogonalGroup (Fin N) ℂ).subtype) n)),
      T.IsPowerTower p 1 ∧ T.IsGenerated ∧ T.IsNondegenerate := by
  have hF := preservesForm_orthogonal N
  have hdim : (Fintype.card (Fin N) : ℂ) ≠ 0 := by
    rw [Fintype.card_fin, Nat.cast_ne_zero]; omega
  have hP : hF.param hdim = Param.orth N (1 : ℂˣ) (one_add_qInt_ne_zero hN (Or.inl rfl)) := by
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
    simp only [PreservesForm.param, SelfDual.CrossingData.param, Param.orth, Param.mk.injEq]
    refine ⟨Units.ext (by simp), Units.ext (by simp [SelfDual.CrossingData.rParam]), ?_⟩
    simp [qInt_one_unit]
    ring
  have := isSemisimple_polynomial (isSemisimpleRepresentation_orthogonal N)
  have := isTensor_polynomial (isSemisimpleRepresentation_orthogonal N)
    (exists_inv_polynomial_orthogonal N)
  rw [← hP]
  exact ⟨hF.exactPairing, hF.tower hdim, hF.isPowerTower hdim,
    hF.isGenerated hdim (fun κ _ _ T hT => mem_pairSpan_orthogonal fun g hg => hT ⟨g, hg⟩),
    hF.isNondegenerate hdim⟩

/-- The classical tower of the symplectic group. -/
theorem exists_symplectic_tower {N : ℕ} (hN : 1 ≤ N) :
    ∃ (p : ExactPairing (polyVector (Matrix.symplecticGroup (Fin N) ℂ).subtype)
        (polyVector (Matrix.symplecticGroup (Fin N) ℂ).subtype))
      (T : Tower (Param.symp N (1 : ℂˣ) (one_sub_qInt_ne_zero hN (Or.inl rfl))) fun n =>
        End (lpow (polyVector (Matrix.symplecticGroup (Fin N) ℂ).subtype) n)),
      T.IsPowerTower p 1 ∧ T.IsGenerated ∧ T.IsNondegenerate := by
  have hF := preservesForm_symplectic N
  have hdim : (Fintype.card (Fin N ⊕ Fin N) : ℂ) ≠ 0 := by
    rw [Fintype.card_sum, Fintype.card_fin, Nat.cast_ne_zero]; omega
  have hP : hF.param hdim = Param.symp N (1 : ℂˣ) (one_sub_qInt_ne_zero hN (Or.inl rfl)) := by
    simp only [PreservesForm.param, SelfDual.CrossingData.param, Param.symp, Param.mk.injEq]
    refine ⟨Units.ext (by simp), Units.ext (by simp [SelfDual.CrossingData.rParam]), ?_⟩
    simp [qInt_one_unit]
    ring
  have := isSemisimple_polynomial (isSemisimpleRepresentation_symplectic N)
  have := isTensor_polynomial (isSemisimpleRepresentation_symplectic N)
    (exists_inv_polynomial_symplectic N)
  rw [← hP]
  exact ⟨hF.exactPairing, hF.tower hdim, hF.isPowerTower hdim,
    hF.isGenerated hdim (fun κ _ _ T hT => mem_pairSpan_symplectic fun g hg => hT ⟨g, hg⟩),
    hF.isNondegenerate hdim⟩

end TubaWenzl
