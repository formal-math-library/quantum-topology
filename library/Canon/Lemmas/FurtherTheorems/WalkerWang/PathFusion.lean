/-
Two strings along one path fuse.
-/
import Canon.Lemmas.FurtherTheorems.WalkerWang.PathTensor
import Canon.Lemmas.FurtherTheorems.WalkerWang.VisitFusion

/-!
# Two strings along one path fuse

At each visit of a path two strings are a sum over their channels of one string. The changes of
bases of the junctions cancel between the visits, so only those at the two ends remain.

## Main results

* `FurtherNotions.BoundaryStrings.StringPath.sum_transferMatrix_mul_eq_fuse`
-/

-- the sums over states and junctions need a larger search for instances
set_option synthInstance.maxSize 1024

open CombinatorialMapB FusionTheory LatticeConjectures LatticeConjectures.PlaquetteCurves
  FurtherTheorems.WalkerWang Matrix

universe u

namespace FurtherTheorems.WalkerWang

/-- An entry of a product of matrices, the first factor on the right, as a sum over the indices
between the factors. -/
theorem prod_reverse_ofFn_apply {R A : Type*} [Fintype R] [DecidableEq R] [CommSemiring A] :
    ∀ {m : ℕ} (N : Fin m → Matrix R R A) (r' r : R), (List.ofFn N).reverse.prod r' r =
      ∑ g : Fin (m + 1) → R, if g 0 = r ∧ g (Fin.last m) = r' then
        ∏ i, N i (g i.succ) (g i.castSucc) else 0 := by
  intro m
  induction m with
  | zero =>
    intro N r' r
    rw [← (Equiv.funUnique (Fin 1) R).symm.sum_comp]
    simp [Matrix.one_apply, ite_and, eq_comm (a := r')]
  | succ m ih =>
    intro N r' r
    rw [List.ofFn_succ, List.reverse_cons, List.prod_append, List.prod_singleton, Matrix.mul_apply,
      ← (Fin.consEquiv fun _ : Fin (m + 1 + 1) => R).sum_comp, Fintype.sum_prod_type]
    simp only [ih, Fin.consEquiv_apply, Fin.cons_zero, ite_and, ← Fin.succ_last, Fin.cons_succ,
      Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset R))]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [Fin.prod_univ_succ, mul_comm]
    simp only [Fin.cons_succ, Fin.castSucc_zero, Fin.cons_zero, ← Fin.succ_castSucc]

/-- If each of some matrices is conjugated by isometries that cancel between them, then so is their
product. -/
theorem prod_reverse_ofFn_conj {R Q : Type*} [Fintype R] [DecidableEq R] [Fintype Q]
    [DecidableEq Q] : ∀ {m : ℕ}, 0 < m → ∀ (N : Fin m → Matrix R R ℂ) (K : Fin m → Matrix Q Q ℂ)
      (U : Fin (m + 1) → Matrix R Q ℂ), (∀ i, N i = U i.succ * K i * (U i.castSucc)ᴴ) →
      (∀ i, (U i.succ)ᴴ * (U i.succ * K i) = K i) → (List.ofFn N).reverse.prod =
        U (Fin.last m) * (List.ofFn K).reverse.prod * (U 0)ᴴ := by
  intro m
  induction m with
  | zero => exact fun h => absurd h (lt_irrefl 0)
  | succ m ih =>
    intro _ N K U hN hU
    rw [List.ofFn_succ, List.ofFn_succ, List.reverse_cons, List.reverse_cons, List.prod_append,
      List.prod_append, List.prod_singleton, List.prod_singleton]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simpa using hN 0
    · rw [ih hm (fun i => N i.succ) (fun i => K i.succ) (fun i => U i.succ) (fun i => hN i.succ)
        fun i => hU i.succ, hN 0]
      simp only [Fin.castSucc_zero, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (U (Fin.succ 0)), ← Matrix.mul_assoc (U (Fin.succ 0))ᴴ, hU 0]
      rfl

/-- An entry of a conjugated matrix of blocks. -/
theorem mul_blockDiagonal_mul_conjTranspose_apply {R J C : Type*} [Fintype J] [DecidableEq J]
    [Fintype C] [DecidableEq C] (U' U : Matrix R (J × C) ℂ) (P : C → Matrix J J ℂ) (r' r : R) :
    (U' * blockDiagonal P * Uᴴ) r' r =
      ∑ c, ∑ l', ∑ l, U' r' (l', c) * star (U r (l, c)) * P c l' l := by
  simp only [Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type, blockDiagonal_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l' _ => Finset.sum_congr rfl fun l _ => by ring

end FurtherTheorems.WalkerWang

namespace FurtherNotions.BoundaryStrings.StringPath

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [DecidableEq V]
  {Γ : CombinatorialMapB D V E F} {Q : Type*} {K : PlaquetteCurves Γ Q} (C : StringPath K)
  (T : FusionTheory M) (B : T.Braiding) (b : {dir : E → D // Γ.IsBranching dir})

/-- An entry of the transfer matrix as an entry of a product of matrices on the junctions. -/
theorem transferMatrix_apply (s : M) (X' X : C.vertices → Σ a b c, T.V a b c)
    (j' j : Σ a b c, T.V a b c) : C.transferMatrix T B b s (X', j') (X, j) =
      (List.ofFn fun i : Fin C.visitCount => Matrix.of fun k' k => K.visitMatrix T B b s
        (C.entryPoint i) (X' ⟨_, vert_entryPoint_mem i⟩, k')
          (X ⟨_, vert_entryPoint_mem i⟩, k)).reverse.prod j' j := by
  have hw := bijective_vert_entryPoint (C := C)
  rw [transferMatrix_eq_prod, prod_liftAt_apply _ hw.1, prod_reverse_ofFn_apply, if_pos]
  · rfl
  · exact fun u hu => absurd (hw.2 u) fun ⟨i, hi⟩ => hu i hi

/-- Two strings along one path, summed over the states between them. -/
theorem sum_transferMatrix_mul (s t : M) (X'' X : C.vertices → Σ a b c, T.V a b c)
    (r' r : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)) :
    ∑ X', C.transferMatrix T B b s (X'', r'.1) (X', r.1) *
        C.transferMatrix T B b t (X', r'.2) (X, r.2) =
      (List.ofFn fun i : Fin C.visitCount => Matrix.of fun k' k => ∑ y,
        K.visitMatrix T B b s (C.entryPoint i) (X'' ⟨_, vert_entryPoint_mem i⟩, k'.1) (y, k.1) *
          K.visitMatrix T B b t (C.entryPoint i) (y, k'.2)
            (X ⟨_, vert_entryPoint_mem i⟩, k.2)).reverse.prod r' r := by
  have hw := bijective_vert_entryPoint (C := C)
  simp only [transferMatrix_apply, prod_reverse_ofFn_apply, Matrix.of_apply]
  rw [← (Equiv.arrowProdEquivProdArrow (Fin (C.visitCount + 1)) (fun _ => Σ a b c, T.V a b c)
    (fun _ => Σ a b c, T.V a b c)).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Fintype.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g' _ => ?_
  by_cases h : (g 0 = r.1 ∧ g (Fin.last _) = r'.1) ∧ g' 0 = r.2 ∧ g' (Fin.last _) = r'.2
  · rw [if_pos ⟨Prod.ext h.1.1 h.2.1, Prod.ext h.1.2 h.2.2⟩, Fintype.prod_sum]
    simp only [if_pos h.1, if_pos h.2, ← Finset.prod_mul_distrib]
    exact Fintype.sum_equiv (Equiv.arrowCongr (Equiv.ofBijective _ hw) (Equiv.refl _)).symm _ _
      fun X' => rfl
  · rw [if_neg fun h' => h ⟨⟨congrArg Prod.fst h'.1, congrArg Prod.fst h'.2⟩,
      congrArg Prod.snd h'.1, congrArg Prod.snd h'.2⟩]
    refine Finset.sum_eq_zero fun x _ => ?_
    rcases not_and_or.1 h with h | h <;> simp only [if_neg h, zero_mul, mul_zero]

/-- **Two strings along one path**, the second `s` and the first `t`, are a sum over their channels
of one string. -/
theorem sum_transferMatrix_mul_eq_fuse (s t : M) (X'' X : C.vertices → Σ a b c, T.V a b c)
    (r' r : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)) :
    ∑ X', C.transferMatrix T B b s (X'', r'.1) (X', r.1) *
        C.transferMatrix T B b t (X', r'.2) (X, r.2) =
      ∑ i : Σ u, T.V t s u, ∑ l', ∑ l,
        star (bondGauge B s t (runsAlong Γ b true C.stop.1) C.stop.2.2.1 r' (i, l')) *
          bondGauge B s t (runsAlong Γ b true C.start.1) C.start.2.2.1 r (i, l) *
            C.transferMatrix T B b i.1 (X'', l') (X, l) := by
  let N (i : Fin C.visitCount) (c : Σ u, T.V t s u) : Matrix (Σ a b c, T.V a b c) _ ℂ :=
    Matrix.of fun k' k => K.visitMatrix T B b c.1 (C.entryPoint i)
      (X'' ⟨_, vert_entryPoint_mem i⟩, k') (X ⟨_, vert_entryPoint_mem i⟩, k)
  let g (x : Γ.SidePoint K.mid K.corner) := bondGauge B s t (runsAlong Γ b true x.1) x.2.2.1
  let U (i : Fin (C.visitCount + 1)) : Matrix ((Σ a b c, T.V a b c) × (Σ a b c, T.V a b c))
      ((Σ a b c, T.V a b c) × Σ u, T.V t s u) ℂ :=
    Matrix.of fun r q => star (g (C.entryPoint i) r (q.2, q.1))
  rw [sum_transferMatrix_mul, prod_reverse_ofFn_conj C.visitCount_pos _
    (fun i => blockDiagonal (N i)) U]
  · have hprod : (List.ofFn fun i => blockDiagonal (N i)).reverse.prod =
        blockDiagonal fun c => (List.ofFn fun i => N i c).reverse.prod := by
      have h : (List.ofFn fun i => blockDiagonal (N i)).reverse =
          (List.ofFn N).reverse.map (blockDiagonalRingHom _ _ ℂ) := by
        rw [List.map_reverse, List.map_ofFn]
        rfl
      rw [h, ← map_list_prod]
      refine congrArg blockDiagonal (funext fun c => ?_)
      rw [Pi.list_prod_apply, List.map_reverse, List.map_ofFn]
      rfl
    rw [hprod, mul_blockDiagonal_mul_conjTranspose_apply]
    simp only [U, of_apply, star_star, transferMatrix_apply, Fin.val_zero, Fin.val_last,
      entryPoint_zero, entryPoint_visitCount]
    simp only [g, N]
  · intro i
    ext r' r
    have hg : g (C.entryPoint (i.1 + 1)) = bondGauge B s t
        (runsAlong Γ b false (K.exitPoint (C.entryPoint i)).1)
          (K.exitPoint (C.entryPoint i)).2.2.1 := by
      obtain ⟨d, top, j, k, h₁, h₂⟩ := C.exists_joinPoint_exitPoint_eq i.isLt
      obtain ⟨h₃, -, h₄⟩ := joinPoint_mid (K.exitPoint_side (C.entryPoint_side i))
      rw [h₁] at h₃ h₄
      rw [h₂, ← runsAlong_flip, ← h₃, ← h₄]
      rfl
    rw [mul_blockDiagonal_mul_conjTranspose_apply, of_apply, sum_visitMatrix_mul_eq_fuse B s t
      (C.entryPoint_side i) (C.exitPoint_dart_ne i.isLt i.isLt), ← hg]
    simp only [U, of_apply, star_star, N, Fin.val_succ, Fin.val_castSucc, g]
  · intro i
    ext q' q
    have hlab : ∀ q'', blockDiagonal (N i) q'' q ≠ 0 → q''.1.1 = q''.2.1 := fun q'' h => by
      rw [blockDiagonal_apply] at h
      have hz := C.exitPoint_dart_ne i.isLt i.isLt
      exact (labels_of_visitMatrix_ne_zero (C.entryPoint_side i) hz (ite_ne_right_iff.1 h).2
        (d := (K.exitPoint (C.entryPoint i)).1) (by rw [passBond, if_neg hz, if_pos rfl])).1
    have horth : ∀ q'', q'.1.1 = q'.2.1 → q''.1.1 = q''.2.1 →
        ((U i.succ)ᴴ * U i.succ) q' q'' = if q' = q'' then 1 else 0 := fun q'' h h' => by
      simp only [U, Matrix.mul_apply, conjTranspose_apply, of_apply, star_star]
      refine ((isBondGauge_bondGauge B).orthonormal s t _ _ (q'.2, q'.1) (q''.2, q''.1) h h').trans
        (if_congr ?_ rfl rfl)
      simp [Prod.ext_iff, and_comm]
    rw [← Matrix.mul_assoc, Matrix.mul_apply]
    by_cases h : q'.1.1 = q'.2.1
    · rw [Finset.sum_eq_single q', horth q' h h, if_pos rfl, one_mul]
      · intro q'' _ hne
        by_cases h₀ : blockDiagonal (N i) q'' q = 0
        · rw [h₀, mul_zero]
        · rw [horth q'' h (hlab q'' h₀), if_neg hne.symm, zero_mul]
      · simp
    · rw [not_not.1 (mt (hlab q') h)]
      refine Finset.sum_eq_zero fun q'' _ => mul_eq_zero_of_left ?_ _
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun r _ => mul_eq_zero_of_left ?_ _
      by_contra h₀
      simp only [U, conjTranspose_apply, of_apply, star_star] at h₀
      exact h ((isBondGauge_bondGauge B).labels h₀).2.2.1

end FurtherNotions.BoundaryStrings.StringPath
