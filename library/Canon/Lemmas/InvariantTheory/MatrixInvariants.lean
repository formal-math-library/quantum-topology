import Canon.Lemmas.InvariantTheory.PermTrace
import Canon.Lemmas.InvariantTheory.SchurWeyl
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Conjugation invariants of several matrices are combinations of trace monomials

Let `K` be a field of characteristic zero and `A` a commutative `K`-algebra on which `GL_n(K)`
acts by algebra maps that conjugate a family of matrices over `A`.  An invariant linear
combination of products of entries of these matrices, one entry for each point of a finite type
`ι`, is a linear combination of the trace monomials of the permutations of `ι`
(`InvariantTheory.mem_span_permTrace_of_invariant`).

The space of coefficients `(Kⁿ ⊗ (Kⁿ)^*)^{⊗ ι}` is embedded equivariantly, up to a power of the
determinant, in the tensor power indexed by `ι × Fin n`, by `(Kⁿ)^* ≅ Λ^{n-1} Kⁿ ⊗ det⁻¹`;
complete reducibility and the bicommutant theorem of Schur–Weyl duality then apply.
-/

namespace InvariantTheory

open Matrix Function

universe u v w

section PiPower

variable {R : Type v} [CommRing R] {ι : Type u} [Fintype ι] {α β γ : Type*}

/-- The tensor product, indexed by `ι`, of rectangular matrices. -/
def piProd (M : ι → Matrix α β R) : Matrix (ι → α) (ι → β) R :=
  of fun i j => ∏ x, M x (i x) (j x)

/-- The tensor power indexed by `ι` of a rectangular matrix. -/
abbrev piPower (ι : Type u) [Fintype ι] (M : Matrix α β R) : Matrix (ι → α) (ι → β) R :=
  piProd fun _ : ι => M

/-- Tensor products of rectangular matrices are multiplicative. -/
theorem piProd_mul [DecidableEq ι] [Fintype β] (M : ι → Matrix α β R) (N : ι → Matrix β γ R) :
    piProd (fun x => M x * N x) = piProd M * piProd N := by
  ext i j
  simp only [piProd, of_apply, mul_apply, Fintype.prod_sum, Finset.prod_mul_distrib]

/-- Tensor powers of rectangular matrices are multiplicative. -/
theorem piPower_mul [DecidableEq ι] [Fintype β] (M : Matrix α β R) (N : Matrix β γ R) :
    piPower ι (M * N) = piPower ι M * piPower ι N :=
  piProd_mul _ _

/-- The trace of a matrix against a tensor product, as a sum over pairs of index functions. -/
theorem trace_mul_piProd [DecidableEq ι] [Fintype α] [Fintype β] (W : Matrix (ι → β) (ι → α) R)
    (M : ι → Matrix α β R) :
    (W * piProd M).trace = ∑ b, ∑ a, W b a * ∏ x, M x (a x) (b x) := rfl

/-- The tensor power of a multiple is the power of the scalar times the tensor power. -/
theorem piPower_smul (c : R) (M : Matrix α β R) :
    piPower ι (c • M) = c ^ Fintype.card ι • piPower ι M := by
  ext i j
  simp only [piPower, piProd, of_apply, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ]

end PiPower

section Slot

variable {K : Type v} [Field K] {n : ℕ}

/-- The determinant of the matrix whose rows are the unit vectors indexed by `u`. -/
def levi (K : Type v) [Field K] (u : Fin n → Fin n) : K :=
  ((1 : Matrix (Fin n) (Fin n) K).submatrix u id).det

/-- The determinant is the alternating sum over all choices of a column in every row. -/
theorem sum_prod_mul_levi (c : Matrix (Fin n) (Fin n) K) :
    ∑ t : Fin n → Fin n, (∏ r, c r (t r)) * levi K t = c.det := by
  have h := (detRowAlternating : (Fin n → K) [⋀^Fin n]→ₗ[K] K).toMultilinearMap.map_sum
    (g := fun (r : Fin n) (j : Fin n) => c r j • (1 : Matrix (Fin n) (Fin n) K) j)
  have h1 : ∀ r, (∑ j, c r j • (1 : Matrix (Fin n) (Fin n) K) j) = c r := by
    intro r
    funext k
    simp [one_apply]
  simp only [h1] at h
  refine Eq.trans (Finset.sum_congr rfl fun t _ => ?_) h.symm
  rw [MultilinearMap.map_smul_univ, smul_eq_mul]
  rfl

variable [NeZero n]

/-- The embedding of `Kⁿ ⊗ (Kⁿ)^*` in the `n`-th tensor power of `Kⁿ`: the covector `b` becomes
the alternating tensor in the places other than `0`. -/
def slotEmbedding (K : Type v) [Field K] (n : ℕ) [NeZero n] :
    Matrix (Fin n → Fin n) (Fin n × Fin n) K :=
  of fun u p => if u 0 = p.1 then levi K (update u 0 p.2) else 0

/-- Conjugation by an invertible matrix on `Kⁿ ⊗ (Kⁿ)^*`. -/
noncomputable def conjMatrix (g : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) K :=
  of fun p q => g p.1 q.1 * g⁻¹ q.2 p.2

/-- The embedding is equivariant up to the determinant. -/
theorem piPower_mul_slotEmbedding {g : Matrix (Fin n) (Fin n) K} (hg : g.det ≠ 0) :
    piPower (Fin n) g * slotEmbedding K n = g.det • (slotEmbedding K n * conjMatrix g) := by
  ext u ⟨a, b⟩
  let c : Matrix (Fin n) (Fin n) K := (g.submatrix u id).updateRow 0 ((1 : Matrix _ _ K) b)
  have hL : (piPower (Fin n) g * slotEmbedding K n) u (a, b) = g (u 0) a * c.det := by
    rw [← sum_prod_mul_levi, Finset.mul_sum, mul_apply]
    let E : (Fin n → Fin n) ≃ (Fin n → Fin n) :=
      Equiv.piCongrRight fun r => if r = 0 then Equiv.swap a b else 1
    refine Fintype.sum_equiv E _ _ fun t => ?_
    have hE : ∀ r, r ≠ 0 → E t r = t r := fun r hr => by simp [E, hr]
    have hE0 : E t 0 = Equiv.swap a b (t 0) := by simp [E]
    simp only [slotEmbedding, piPower, piProd, of_apply]
    by_cases h : t 0 = a
    · rw [if_pos h, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ 0), h,
        ← Finset.mul_prod_erase Finset.univ (fun r => c r (E t r)) (Finset.mem_univ 0)]
      have hb : E t 0 = b := by rw [hE0, h, Equiv.swap_apply_left]
      have hupd : update t 0 b = E t := by
        funext r
        by_cases hr : r = 0
        · subst hr; rw [update_self, hb]
        · rw [update_of_ne hr, hE r hr]
      rw [hupd, show c 0 (E t 0) = 1 by simp [c, hb], one_mul, mul_assoc]
      congr 2
      refine Finset.prod_congr rfl fun r hr => ?_
      rw [Finset.mem_erase] at hr
      simp [c, updateRow_ne hr.1, hE r hr.1]
    · rw [if_neg h, mul_zero]
      have hb : E t 0 ≠ b := by
        rw [hE0]
        exact fun h' => h ((Equiv.swap a b).injective (h'.trans (Equiv.swap_apply_left a b).symm))
      rw [Finset.prod_eq_zero (Finset.mem_univ 0) (by simp [c, one_apply, hb.symm]), zero_mul,
        mul_zero]
  have hP : c = ((1 : Matrix (Fin n) (Fin n) K).submatrix u id).updateRow 0 (g⁻¹ b) * g := by
    ext r j
    by_cases hr : r = 0
    · subst hr
      have := congrFun (congrFun (nonsing_inv_mul g hg.isUnit) b) j
      simpa [c, mul_apply] using this.symm
    · simp [c, mul_apply, updateRow_ne hr, one_apply]
  have hdet : (((1 : Matrix (Fin n) (Fin n) K).submatrix u id).updateRow 0 (g⁻¹ b)).det =
      ∑ b', g⁻¹ b b' * levi K (update u 0 b') := by
    have hb : g⁻¹ b = ∑ b', g⁻¹ b b' • (1 : Matrix (Fin n) (Fin n) K) b' := by
      funext k
      simp [one_apply]
    conv_lhs => rw [hb]
    let L := (detRowAlternating : (Fin n → K) [⋀^Fin n]→ₗ[K] K).toMultilinearMap.toLinearMap
      (((1 : Matrix (Fin n) (Fin n) K).submatrix u id : Matrix _ _ K) : Fin n → Fin n → K) 0
    change L (∑ b', g⁻¹ b b' • (1 : Matrix (Fin n) (Fin n) K) b') = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [map_smul, smul_eq_mul, levi]
    congr 1
    change det _ = det _
    congr 1
    refine funext fun r => ?_
    by_cases hr : r = 0
    · subst hr
      refine (update_self (β := fun _ => Fin n → K) _ _ _).trans (funext fun k => ?_)
      exact (congrArg (fun z => (1 : Matrix (Fin n) (Fin n) K) z k) (update_self 0 b' u)).symm
    · refine (update_of_ne (β := fun _ => Fin n → K) hr _ _).trans (funext fun k => ?_)
      exact (congrArg (fun z => (1 : Matrix (Fin n) (Fin n) K) z k) (update_of_ne hr b' u)).symm
  rw [hL, hP, det_mul, hdet, Matrix.smul_apply, mul_apply, Fintype.sum_prod_type]
  conv_rhs => rw [Finset.sum_eq_single (u 0) (fun a' _ ha' =>
    Finset.sum_eq_zero fun b' _ => by simp [slotEmbedding, Ne.symm ha']) (by simp)]
  simp only [slotEmbedding, conjMatrix, of_apply, if_true, smul_eq_mul, Finset.mul_sum,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun b' _ => by ring

/-- The matrix of `b` and the alternating tensor complementary to another index are orthogonal. -/
theorem levi_update_swap (b b' : Fin n) (h : b' ≠ b) :
    levi K (update (Equiv.swap 0 b) 0 b') = 0 := by
  refine det_zero_of_row_eq (i := 0) (j := Equiv.swap 0 b b') ?_ ?_
  · intro h'
    apply h
    have := congrArg (Equiv.swap 0 b) h'
    rwa [Equiv.swap_apply_left, Equiv.swap_apply_self, eq_comm] at this
  · have hne : Equiv.swap 0 b b' ≠ 0 := by
      intro h'
      apply h
      have := congrArg (Equiv.swap 0 b) h'
      rwa [Equiv.swap_apply_left, Equiv.swap_apply_self] at this
    funext k
    have h0 : update (⇑(Equiv.swap 0 b)) 0 b' 0 = b' := update_self _ _ _
    have h1 : update (⇑(Equiv.swap 0 b)) 0 b' (Equiv.swap 0 b b') = b' := by
      rw [update_of_ne hne, Equiv.swap_apply_self]
    rw [submatrix_apply, submatrix_apply, h0, h1]

/-- The matrix of `b` and its complementary alternating tensor pair to a sign. -/
theorem levi_update_swap_self (b : Fin n) : levi K (update (Equiv.swap 0 b) 0 b) ≠ 0 := by
  have h : update (⇑(Equiv.swap 0 b)) 0 b = Equiv.swap 0 b :=
    update_eq_iff.2 ⟨by simp, fun _ _ => rfl⟩
  rw [h, levi, det_permute, det_one, mul_one]
  exact (((Equiv.Perm.sign (Equiv.swap 0 b)).isUnit.map (Int.castRingHom K))).ne_zero

end Slot

section Embedding

variable {K : Type v} [Field K] {n : ℕ} [NeZero n] {ι : Type u} [Fintype ι] [DecidableEq ι]

/-- The equivariant embedding of the matrices on the tensor power indexed by `ι` in the tensor
power indexed by `ι × Fin n`. -/
noncomputable def coeffEmbedding (K : Type v) [Field K] (n : ℕ) [NeZero n] (ι : Type u) [Fintype ι]
    [DecidableEq ι] :
    Matrix (ι → Fin n) (ι → Fin n) K →ₗ[K] ((ι × Fin n → Fin n) → K) where
  toFun w i := (piPower ι (slotEmbedding K n) *ᵥ fun p => w (Prod.fst ∘ p) (Prod.snd ∘ p)) (curry i)
  map_add' w w' := funext fun i =>
    congrFun (mulVec_add _ (fun p => w (Prod.fst ∘ p) (Prod.snd ∘ p))
      (fun p => w' (Prod.fst ∘ p) (Prod.snd ∘ p))) (curry i)
  map_smul' c w := funext fun i =>
    congrFun (mulVec_smul _ c (fun p => w (Prod.fst ∘ p) (Prod.snd ∘ p))) (curry i)

omit [NeZero n] in
/-- Conjugation of a matrix on the tensor power, on its coefficients. -/
theorem piPower_conjMatrix_mulVec (g : Matrix (Fin n) (Fin n) K)
    (w : Matrix (ι → Fin n) (ι → Fin n) K) (p : ι → Fin n × Fin n) :
    (piPower ι (conjMatrix g) *ᵥ fun q => w (Prod.fst ∘ q) (Prod.snd ∘ q)) p =
      (tensorPower ι g * w * tensorPower ι g⁻¹) (Prod.fst ∘ p) (Prod.snd ∘ p) := by
  simp only [mulVec, dotProduct, mul_apply, Finset.sum_mul, piPower, piProd, conjMatrix, of_apply,
    Finset.prod_mul_distrib, tensorPower, comp_def]
  rw [Finset.sum_comm, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow ι (fun _ => Fin n) (fun _ => Fin n)) _ _
    fun q => ?_
  simp only [Equiv.arrowProdEquivProdArrow_apply]
  ring

/-- The embedding turns conjugation into the tensor power times a power of the determinant. -/
theorem tensorPower_mulVec_coeffEmbedding {g : Matrix (Fin n) (Fin n) K} (hg : g.det ≠ 0)
    (w : Matrix (ι → Fin n) (ι → Fin n) K) :
    tensorPower (ι × Fin n) g *ᵥ coeffEmbedding K n ι w =
      g.det ^ Fintype.card ι •
        coeffEmbedding K n ι (tensorPower ι g * w * tensorPower ι g⁻¹) := by
  funext i
  have h1 : (tensorPower (ι × Fin n) g *ᵥ coeffEmbedding K n ι w) i =
      (piPower ι (piPower (Fin n) g) *ᵥ (piPower ι (slotEmbedding K n) *ᵥ
        fun q => w (Prod.fst ∘ q) (Prod.snd ∘ q))) (curry i) := by
    refine Fintype.sum_equiv (Equiv.curry ι (Fin n) (Fin n)) _ _ fun j => ?_
    simp only [tensorPower, piPower, piProd, of_apply, Fintype.prod_prod_type]
    rfl
  have h2 : (fun p => (piPower ι (conjMatrix g) *ᵥ
      fun q => w (Prod.fst ∘ q) (Prod.snd ∘ q)) p) =
      fun p => (tensorPower ι g * w * tensorPower ι g⁻¹) (Prod.fst ∘ p) (Prod.snd ∘ p) :=
    funext fun p => piPower_conjMatrix_mulVec g w p
  rw [h1, mulVec_mulVec, ← piPower_mul, piPower_mul_slotEmbedding hg, piPower_smul, piPower_mul,
    smul_mulVec, ← mulVec_mulVec]
  simp only [Pi.smul_apply]
  congr 1
  exact congrFun (congrArg (piPower ι (slotEmbedding K n) *ᵥ ·) h2) (curry i)

/-- The embedding is injective. -/
theorem coeffEmbedding_injective : Injective (coeffEmbedding K n ι) := by
  refine (injective_iff_map_eq_zero _).2 fun w hw => Matrix.ext fun a b => ?_
  have h := congrFun hw fun y : ι × Fin n => update (⇑(Equiv.swap 0 (b y.1))) 0 (a y.1) y.2
  change (piPower ι (slotEmbedding K n) *ᵥ fun p => w (Prod.fst ∘ p) (Prod.snd ∘ p)) _ = 0 at h
  rw [mulVec, dotProduct, Finset.sum_eq_single (fun x => (a x, b x))] at h
  · refine (mul_eq_zero.1 h).resolve_left (Finset.prod_ne_zero_iff.2 fun x _ => ?_)
    simp only [slotEmbedding, of_apply, curry, update_self, if_true]
    convert levi_update_swap_self (K := K) (b x) using 2
    exact funext fun r => by by_cases hr : r = 0 <;> simp [hr]
  · intro p _ hp
    obtain ⟨x, hx⟩ := Function.ne_iff.1 hp
    refine mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ x) ?_) _
    simp only [slotEmbedding, of_apply, curry, update_self]
    split_ifs with h1
    · convert levi_update_swap (K := K) (b x) (p x).2 fun h2 => hx (Prod.ext h1.symm h2) using 2
      exact funext fun r => by by_cases hr : r = 0 <;> simp [curry, hr]
    · rfl
  · simp

end Embedding

section Invariants

variable {K : Type v} [Field K] [CharZero K] {n : ℕ} [NeZero n]
variable {A : Type w} [CommRing A] [Algebra K A] {ι : Type u} [Fintype ι] [DecidableEq ι]

/-- Modulo a stable subspace, invariant families of coefficient matrices are families of
combinations of permutations. -/
theorem exists_perm_lift {S : Type*} (Kr : Submodule K (S → Matrix (ι → Fin n) (ι → Fin n) K))
    (hKr : ∀ g : Matrix (Fin n) (Fin n) K, g.det ≠ 0 → ∀ w ∈ Kr,
      (fun s => tensorPower ι g * w s * tensorPower ι g⁻¹) ∈ Kr)
    {v : S → Matrix (ι → Fin n) (ι → Fin n) K}
    (hv : ∀ g : Matrix (Fin n) (Fin n) K, g.det ≠ 0 →
      (fun s => tensorPower ι g * v s * tensorPower ι g⁻¹) - v ∈ Kr) :
    ∃ w : S → Matrix (ι → Fin n) (ι → Fin n) K, w - v ∈ Kr ∧
      ∀ s, w s ∈ Submodule.span K (Set.range (permMatrix (n := n) (ι := ι) K)) := by
  let J : (S → Matrix (ι → Fin n) (ι → Fin n) K) →ₗ[K] (S → (ι × Fin n → Fin n) → K) :=
    LinearMap.pi fun s => coeffEmbedding K n ι ∘ₗ LinearMap.proj s
  have hJ : ∀ {g : Matrix (Fin n) (Fin n) K}, g.det ≠ 0 → ∀ w,
      (fun s => tensorPower (ι × Fin n) g *ᵥ J w s) =
        g.det ^ Fintype.card ι • J fun s => tensorPower ι g * w s * tensorPower ι g⁻¹ :=
    fun hg w => funext fun s => tensorPower_mulVec_coeffEmbedding hg (w s)
  obtain ⟨z, ⟨w, rfl⟩, hzv, hz⟩ := exists_tensorPower_eigen_lift
    (LinearMap.range J) (Kr.map J) LinearMap.map_le_range
    (fun g hg z hz => by
      obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.1 hz
      rw [hJ hg]
      exact Submodule.smul_mem _ _ (Submodule.mem_map_of_mem (hKr g hg u hu)))
    (fun g => g.det ^ Fintype.card ι) (v := J v) (LinearMap.mem_range_self _ _)
    (fun g hg => by
      rw [hJ hg, ← smul_sub, ← map_sub]
      exact Submodule.smul_mem _ _ (Submodule.mem_map_of_mem (hv g hg)))
  have hinj : Injective J := fun a b h =>
    funext fun s => coeffEmbedding_injective (congrFun h s)
  refine ⟨w, ?_, fun s => mem_span_permMatrix fun g hg => ?_⟩
  · rw [← map_sub] at hzv
    obtain ⟨u, hu, he⟩ := Submodule.mem_map.1 hzv
    rwa [← hinj he]
  · have h := hz g hg s
    rw [congrFun (hJ hg w) s] at h
    simp only [Pi.smul_apply] at h
    have h' := coeffEmbedding_injective (smul_right_injective _ (pow_ne_zero _ hg) h)
    change tensorPower ι g * w s * tensorPower ι g⁻¹ = w s at h'
    conv_lhs => rw [← h']
    rw [mul_assoc, ← tensorPower_mul, nonsing_inv_mul g hg.isUnit, tensorPower_one, mul_one]

omit [NeZero n] [CharZero K] in
/-- The sum over index functions of the products of entries around the cycles of a permutation is
the trace monomial of the permutation. -/
theorem sum_prod_entries_eq_permTrace {κ : Type*} [Fintype κ] [DecidableEq κ] (σ : Equiv.Perm κ)
    (Y : κ → Matrix (Fin n) (Fin n) A) :
    ∑ i : κ → Fin n, ∏ x, Y x (i x) (i (σ x)) = permTrace Matrix.trace trace_mul_comm σ Y := by
  induction hd : Fintype.card κ using Nat.strong_induction_on generalizing κ with
  | _ d ih =>
    rcases isEmpty_or_nonempty κ with h | ⟨⟨x₀⟩⟩
    · simp [permTrace_of_isEmpty]
    · let E : Option {y // y ≠ x₀} ≃ κ := Equiv.optionSubtypeNe x₀
      obtain ⟨σ₁, rfl⟩ := E.permCongr.surjective σ
      have hcard : Fintype.card {y // y ≠ x₀} < d := by
        rw [← hd]
        exact Fintype.card_subtype_lt (x := x₀) (by simp)
      rw [permTrace_relabel]
      set Z := Y ∘ E with hZ
      have hLHS : ∑ i : κ → Fin n, ∏ x, Y x (i x) (i (E.permCongr σ₁ x)) =
          ∑ a : Fin n, ∑ i : {y // y ≠ x₀} → Fin n,
            Z none a (Option.elim (σ₁ none) a i) *
              ∏ c, Z (some c) (i c) (Option.elim (σ₁ (some c)) a i) := by
        rw [← Fintype.sum_prod_type']
        refine Fintype.sum_equiv ((Equiv.arrowCongr E.symm (Equiv.refl _)).trans
          (Equiv.piOptionEquivProd)) _ _ fun i => ?_
        rw [← E.prod_comp (fun x => Y x (i x) (i (E.permCongr σ₁ x))), Fintype.prod_option]
        have hi : ∀ o : Option {y // y ≠ x₀},
            i (E o) = o.elim (i (E none)) fun c => i (E (some c)) :=
          fun o => by cases o <;> rfl
        congr 1
        · rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, hi (σ₁ none)]; rfl
        · refine Finset.prod_congr rfl fun c _ => ?_
          rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, hi (σ₁ (some c))]; rfl
      rw [hLHS]
      by_cases hn : σ₁ none = none
      · rw [permTrace_option_fixed _ _ _ _ hn, ← ih _ hcard σ₁.removeNone (Z ∘ some) rfl,
          Matrix.trace, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hn, Option.elim_none, Matrix.diag_apply]
        congr 1
        refine Finset.prod_congr rfl fun c _ => ?_
        rw [← removeNone_apply_of_ne σ₁ fun h => by cases σ₁.injective (h.trans hn.symm)]
        rfl
      · obtain ⟨a₀, ha⟩ : ∃ a₀, σ₁ (some a₀) = none := by
          obtain ⟨o, ho⟩ := σ₁.surjective none
          cases o with
          | none => exact absurd ho hn
          | some a₀ => exact ⟨a₀, ho⟩
        rw [permTrace_option_merge _ _ _ _ ha, ← ih _ hcard σ₁.removeNone _ rfl, Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a₀), update_self, mul_apply,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.mul_prod_erase Finset.univ
          (fun c => Z (some c) (i c) (Option.elim (σ₁ (some c)) a i)) (Finset.mem_univ a₀)]
        rw [ha, Option.elim_none, ← Equiv.removeNone_none σ₁ ha, Option.elim_some, ← mul_assoc,
          mul_comm (Z none a _)]
        congr 1
        refine Finset.prod_congr rfl fun c hc => ?_
        rw [Finset.mem_erase] at hc
        rw [update_of_ne hc.1, Function.comp_apply,
          ← removeNone_apply_of_ne σ₁ fun h => hc.1
            (Option.some_injective _ (σ₁.injective (h.trans ha.symm)))]
        rfl

/-- First fundamental theorem, multilinear form with coefficients: if algebra maps conjugate a
family of matrices over a commutative algebra, an invariant combination of products of their
entries is a combination of trace monomials of the family. -/
theorem mem_span_permTrace_of_invariant {S : Type*} (Y : S → ι → Matrix (Fin n) (Fin n) A)
    (c : GL (Fin n) K → A →ₐ[K] A)
    (hc : ∀ g s x, (Y s x).map (c g) =
      g.1.map (algebraMap K A) * Y s x * (g⁻¹).1.map (algebraMap K A))
    {f : A}
    (hf : f ∈ Submodule.span K (Set.range fun p : S × (ι → Fin n) × (ι → Fin n) =>
      ∏ x, Y p.1 x (p.2.1 x) (p.2.2 x)))
    (hinv : ∀ g, c g f = f) :
    f ∈ Submodule.span K (Set.range fun p : S × Equiv.Perm ι =>
      permTrace Matrix.trace trace_mul_comm p.2 (Y p.1)) := by
  classical
  obtain ⟨T, hT, hfT⟩ : ∃ T : Finset S, True ∧ f ∈ Submodule.span K
      (Set.range fun p : T × (ι → Fin n) × (ι → Fin n) => ∏ x, Y p.1.1 x (p.2.1 x) (p.2.2 x)) := by
    obtain ⟨l, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hf
    refine ⟨l.support.image Prod.fst, trivial, Submodule.sum_mem _ fun p hp => ?_⟩
    exact Submodule.smul_mem _ _
      (Submodule.subset_span ⟨(⟨p.1, Finset.mem_image_of_mem _ hp⟩, p.2), rfl⟩)
  clear hT hf
  let Φ : (T → Matrix (ι → Fin n) (ι → Fin n) K) →ₗ[K] A :=
    { toFun := fun w => ∑ s, ((w s).map (algebraMap K A) * piProd (Y s.1)).trace
      map_add' := fun w w' => by
        simp only [Pi.add_apply, Matrix.map_add _ (map_add _), Matrix.add_mul, trace_add,
          Finset.sum_add_distrib]
      map_smul' := fun r w => by
        simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Matrix.map_smul' _ r _ (map_mul _), Matrix.smul_mul, trace_smul, smul_eq_mul,
          Algebra.smul_def] }
  have hsingle : ∀ (s : T) (a b : ι → Fin n),
      Φ (Pi.single s (single b a 1)) = ∏ x, Y s.1 x (a x) (b x) := by
    intro s a b
    change ∑ t : T, _ = _
    rw [Finset.sum_eq_single s (fun t _ ht => by simp [Pi.single_eq_of_ne ht]) (by simp),
      Pi.single_eq_same, trace_mul_piProd, Finset.sum_eq_single b
        (fun k _ hk => Finset.sum_eq_zero fun l _ => by simp [single, Ne.symm hk]) (by simp),
      Finset.sum_eq_single a (fun l _ hl => by simp [single, Ne.symm hl]) (by simp)]
    simp [single]
  obtain ⟨v, rfl⟩ : ∃ v, Φ v = f := by
    change f ∈ LinearMap.range Φ
    refine Submodule.span_le.2 ?_ hfT
    rintro _ ⟨⟨s, a, b⟩, rfl⟩
    exact ⟨Pi.single s (single b a 1), hsingle s a b⟩
  -- conjugation of the coefficients is the action on the products of entries
  have hT : ∀ M : Matrix (Fin n) (Fin n) K,
      piPower ι (M.map (algebraMap K A)) = (tensorPower ι M).map (algebraMap K A) := by
    intro M
    ext i j
    simp [piPower, piProd, tensorPower]
  have key : ∀ (g : GL (Fin n) K) (w : T → Matrix (ι → Fin n) (ι → Fin n) K),
      c g⁻¹ (Φ w) = Φ fun s => tensorPower ι g.1 * w s * tensorPower ι g.1⁻¹ := by
    intro g w
    change (c g⁻¹) (∑ s : T, _) = ∑ s : T, _
    rw [map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hY : piProd (fun x => (Y s.1 x).map (c g⁻¹)) =
        (tensorPower ι g.1⁻¹).map (algebraMap K A) * piProd (Y s.1) *
          (tensorPower ι g.1).map (algebraMap K A) := by
      rw [← hT, ← hT]
      unfold piPower
      rw [← piProd_mul, ← piProd_mul]
      congr 1
      funext x
      rw [hc, inv_inv, Matrix.coe_units_inv]
    calc (c g⁻¹) ((w s).map (algebraMap K A) * piProd (Y s.1)).trace
        = ((w s).map (algebraMap K A) * piProd (fun x => (Y s.1 x).map (c g⁻¹))).trace := by
          simp only [trace_mul_piProd, map_sum, map_mul, map_prod, Matrix.map_apply,
            AlgHom.commutes]
      _ = _ := by
          rw [hY, ← mul_assoc, ← mul_assoc, trace_mul_comm, Matrix.map_mul, Matrix.map_mul,
            ← mul_assoc, ← mul_assoc]
  have hdet : ∀ g : Matrix (Fin n) (Fin n) K, g.det ≠ 0 → ∃ G : GL (Fin n) K, G.1 = g :=
    fun g hg => ⟨GeneralLinearGroup.mkOfDetNeZero g hg, rfl⟩
  obtain ⟨w, hw, hperm⟩ := exists_perm_lift (LinearMap.ker Φ)
    (fun g hg z hz => by
      obtain ⟨G, rfl⟩ := hdet g hg
      rw [LinearMap.mem_ker] at hz ⊢
      rw [← key, hz, map_zero])
    (v := v) (fun g hg => by
      obtain ⟨G, rfl⟩ := hdet g hg
      rw [LinearMap.sub_mem_ker_iff, ← key, hinv])
  rw [← LinearMap.sub_mem_ker_iff.1 hw]
  change ∑ s, _ ∈ _
  refine Submodule.sum_mem _ fun s _ => ?_
  have hs := hperm s
  revert hs
  generalize w s = M₀
  intro hs
  induction hs using Submodule.span_induction with
  | mem M hM =>
    obtain ⟨σ, rfl⟩ := hM
    refine Submodule.subset_span ⟨(s.1, σ⁻¹), ?_⟩
    refine (sum_prod_entries_eq_permTrace _ _).symm.trans ?_
    rw [trace_mul_piProd]
    have hrow : ∀ b : ι → Fin n, ∑ a, (permMatrix K σ).map (algebraMap K A) b a *
        ∏ x, Y s.1 x (a x) (b x) = ∏ x, Y s.1 x (b (σ x)) (b x) := by
      intro b
      rw [Finset.sum_eq_single (b ∘ σ) (fun a _ ha => by simp [permMatrix, ha]) (by simp)]
      simp [permMatrix]
    rw [Finset.sum_congr rfl fun b _ => hrow b]
    refine Fintype.sum_equiv (Equiv.arrowCongr σ (Equiv.refl (Fin n))) _ _ fun i => ?_
    refine Finset.prod_congr rfl fun x _ => ?_
    simp [Equiv.arrowCongr, Equiv.Perm.inv_def]
  | zero => simp
  | add a b _ _ ha hb =>
    rw [Matrix.map_add _ (map_add _), Matrix.add_mul, trace_add]
    exact add_mem ha hb
  | smul r a _ ha =>
    rw [Matrix.map_smul' _ r _ (map_mul _), Matrix.smul_mul, trace_smul, smul_eq_mul,
      ← Algebra.smul_def]
    exact Submodule.smul_mem _ r ha

end Invariants

end InvariantTheory
