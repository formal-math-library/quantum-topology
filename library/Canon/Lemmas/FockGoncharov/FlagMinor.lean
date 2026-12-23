/-
Minors of frames of flags: change of frame and change of coordinates.
-/
import Canon.FockGoncharov.HigherTeichmuller.Flag

/-!
# Minors of frames

A change of frames by upper triangular matrices multiplies a minor `Δ_a` by a product of diagonal
entries, and a change of coordinates by its determinant.  So the vertex and edge functions depend
only on the configuration of flags, and genericity is a property of it.

## Main statements

* `HigherTeichmuller.wedgeMinor_mul_borel`, `HigherTeichmuller.wedgeMinor_mul_left`.
* `FockGoncharov.vertexCoordinate_mk`, `FockGoncharov.edgeCoordinate_mk`: the functions of flags
  on any frames.
* `FockGoncharov.edgeCoordinate_two`: for `m = 2` the edge function is a cross-ratio.
-/

open Matrix
open scoped MatrixGroups

namespace HigherTeichmuller

variable {K : Type*} [Field K] {m k : ℕ}

/-- Frames given as the columns of invertible matrices. -/
abbrev colFrames (g : Fin k → GL (Fin m) K) : Fin k → Fin m → Fin m → K :=
  fun i => (g i : Matrix (Fin m) (Fin m) K)ᵀ

/-- A change of coordinates multiplies every minor by its determinant. -/
theorem wedgeMinor_mul_left (A : GL (Fin m) K) (g : Fin k → GL (Fin m) K) (a : Fin k → ℕ) :
    wedgeMinor (colFrames fun i => A * g i) a =
      (A : Matrix (Fin m) (Fin m) K).det * wedgeMinor (colFrames g) a := by
  unfold wedgeMinor
  split_ifs with h
  · rw [← Matrix.det_transpose (A : Matrix (Fin m) (Fin m) K), mul_comm, ← Matrix.det_mul]
    congr 1
    ext j c
    simp [colFrames, Matrix.mul_apply, mul_comm]
  · rw [mul_zero]

/-- The product of the first `n` diagonal entries. -/
def diagProd (b : Matrix (Fin m) (Fin m) K) (n : ℕ) : K :=
  ∏ r : Fin m, if (r : ℕ) < n then b r r else 1

theorem diagProd_ne_zero {b : GL (Fin m) K} (hb : b ∈ borelUpper m K) (n : ℕ) :
    diagProd (b : Matrix (Fin m) (Fin m) K) n ≠ 0 := by
  have hd := ((Matrix.isUnit_iff_isUnit_det _).1 b.isUnit).ne_zero
  rw [det_of_isUpperTriangular hb] at hd
  refine Finset.prod_ne_zero_iff.2 fun r _ => ?_
  split_ifs
  · exact Finset.prod_ne_zero_iff.1 hd r (Finset.mem_univ r)
  · exact one_ne_zero

theorem diagProd_eq_prod (b : Matrix (Fin m) (Fin m) K) {n : ℕ} (hn : n ≤ m) :
    diagProd b n = ∏ r : Fin n, b (Fin.castLE hn r) (Fin.castLE hn r) := by
  rw [diagProd, ← Finset.prod_filter]
  refine (Finset.prod_bij (fun r _ => Fin.castLE hn r) (fun r _ => by simp)
    (fun r _ r' _ h => Fin.castLE_injective hn h) (fun r hr => ?_) fun r _ => rfl).symm
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
  exact ⟨⟨r, hr⟩, Finset.mem_univ _, rfl⟩

/-- A change of frames by upper triangular matrices multiplies a minor by the products of their
leading diagonal entries. -/
theorem wedgeMinor_mul_borel (g b : Fin k → GL (Fin m) K) (hb : ∀ i, b i ∈ borelUpper m K)
    (a : Fin k → ℕ) :
    wedgeMinor (colFrames fun i => g i * b i) a =
      (∏ i, diagProd (b i : Matrix (Fin m) (Fin m) K) (a i)) * wedgeMinor (colFrames g) a := by
  by_cases h : ∑ i, a i = m
  swap
  · simp [wedgeMinor, h]
  simp only [wedgeMinor, dif_pos h]
  set e : ((i : Fin k) × Fin (a i)) ≃ Fin m := finSigmaFinEquiv.trans (finCongr h) with he
  have hle : ∀ i, a i ≤ m := fun i =>
    (Finset.single_le_sum (fun i _ => Nat.zero_le (a i)) (Finset.mem_univ i)).trans h.le
  let Nσ : ((i : Fin k) × Fin (a i)) → ((i : Fin k) × Fin (a i)) → K := fun p q =>
    if p.1 = q.1 then
      (b p.1 : Matrix (Fin m) (Fin m) K) (Fin.castLE (hle _) q.2) (Fin.castLE (hle _) p.2)
    else 0
  let Xσ : ((i : Fin k) × Fin (a i)) → Fin m → K := fun p =>
    (g p.1 : Matrix (Fin m) (Fin m) K)ᵀ (Fin.castLE (hle _) p.2)
  let N : Matrix (Fin m) (Fin m) K := fun j l => Nσ (e.symm j) (e.symm l)
  let X : Matrix (Fin m) (Fin m) K := Matrix.of fun j => Xσ (e.symm j)
  have hprod : (N * X) = Matrix.of fun j =>
      ((g (e.symm j).1 * b (e.symm j).1 : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)ᵀ
        (Fin.castLE (hle _) (e.symm j).2) := by
    ext j c
    obtain ⟨⟨i, r⟩, rfl⟩ := e.surjective j
    simp only [Matrix.of_apply]
    rw [show e.symm (e ⟨i, r⟩) = ⟨i, r⟩ from e.symm_apply_apply _, Matrix.mul_apply, ← e.sum_comp,
      Fintype.sum_sigma]
    simp only [N, X, Matrix.of_apply, Equiv.symm_apply_apply]
    rw [Finset.sum_eq_single i]
    · simp only [Nσ, Xσ, if_true, Units.val_mul, Matrix.transpose_apply, Matrix.mul_apply]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE (hle i))))
        (f := fun x => (g i : Matrix (Fin m) (Fin m) K) c x *
          (b i : Matrix (Fin m) (Fin m) K) x (Fin.castLE (hle i) r))]
      · rw [Finset.sum_image fun _ _ _ _ h => Fin.castLE_injective _ h]
        exact Finset.sum_congr rfl fun s _ => mul_comm _ _
      · intro x _ hx
        rw [hb i (show id (Fin.castLE (hle i) r) < id x from ?_), mul_zero]
        by_contra hlt
        have hlt' : (x : ℕ) ≤ r := not_lt.1 hlt
        exact hx (Finset.mem_image.2 ⟨⟨x, hlt'.trans_lt r.2⟩, Finset.mem_univ _, rfl⟩)
    · intro i' _ hne
      refine Finset.sum_eq_zero fun s _ => ?_
      simp [Nσ, Ne.symm hne]
    · simp
  have htri : N.IsLowerTriangular := by
    intro j l hjl
    obtain ⟨⟨i, r⟩, rfl⟩ := e.surjective j
    obtain ⟨⟨i', s⟩, rfl⟩ := e.surjective l
    simp only [N, Equiv.symm_apply_apply]
    simp only [Nσ]
    split_ifs with hi
    · subst hi
      refine hb i ?_
      have hval : ∀ q, (e q : ℕ) = ∑ t : Fin q.1, a (Fin.castLE q.1.2.le t) + q.2 := fun q =>
        finSigmaFinEquiv_apply q
      have h' : ((e ⟨i, r⟩ : Fin m) : ℕ) < (e ⟨i, s⟩ : Fin m) := hjl
      rw [hval, hval] at h'
      show (r : ℕ) < (s : ℕ)
      simpa using h'
    · rfl
  have hN : N.det = ∏ i, diagProd (b i : Matrix (Fin m) (Fin m) K) (a i) := by
    rw [det_of_isLowerTriangular N htri, ← e.prod_comp, Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [diagProd_eq_prod _ (hle i)]
    exact Finset.prod_congr rfl fun r _ => by
      simp only [N, Equiv.symm_apply_apply]
      simp [Nσ]
  rw [← hN]
  exact (congrArg Matrix.det hprod).symm.trans (Matrix.det_mul N X)

end HigherTeichmuller

namespace FockGoncharov

open HigherTeichmuller

variable {K : Type*} [Field K] {m : ℕ}

/-- The frame of the class of `g` is `g b` for some upper triangular `b`. -/
theorem exists_flagFrame_mk {k : ℕ} (g : Fin k → GL (Fin m) K) :
    ∃ b : Fin k → GL (Fin m) K, (∀ i, b i ∈ borelUpper m K) ∧
      (fun i => flagFrame (g i : Flag K m)) = colFrames fun i => g i * b i := by
  choose b hb using fun i => QuotientGroup.mk_out_eq_mul (borelUpper m K) (g i)
  exact ⟨fun i => b i, fun i => (b i).2, funext fun i => congrArg
    (fun x : GL (Fin m) K => (x : Matrix (Fin m) (Fin m) K)ᵀ) (hb i)⟩

/-- Genericity can be tested on any frames. -/
theorem isGenericTriple_mk_iff (g : Fin 3 → GL (Fin m) K) :
    IsGenericTriple (fun i => (g i : Flag K m)) ↔
      ∀ a : Fin 3 → ℕ, ∑ i, a i = m → wedgeMinor (colFrames g) a ≠ 0 := by
  obtain ⟨b, hb, hf⟩ := exists_flagFrame_mk g
  have hd : ∀ a : Fin 3 → ℕ, ∀ i ∈ Finset.univ,
      diagProd (b i : Matrix (Fin m) (Fin m) K) (a i) ≠ 0 := fun a i _ =>
    diagProd_ne_zero (hb i) (a i)
  simp only [IsGenericTriple, hf, wedgeMinor_mul_borel g b hb, mul_ne_zero_iff,
    Finset.prod_ne_zero_iff]
  exact forall₂_congr fun a _ => and_iff_right (hd a)

/-- The vertex function can be computed on any frames. -/
theorem vertexCoordinate_mk (g : Fin 3 → GL (Fin m) K) (a : Fin 3 → ℕ) :
    vertexCoordinate (fun i => (g i : Flag K m)) a = vertexXRatio (colFrames g) a := by
  obtain ⟨b, hb, hf⟩ := exists_flagFrame_mk g
  simp only [vertexCoordinate, vertexXRatio, hf, wedgeMinor_mul_borel g b hb, Fin.prod_univ_three]
  simp only [Pi.sub_apply, Pi.add_apply, Pi.single_eq_same, ne_eq, Fin.reduceEq, not_false_eq_true,
    Pi.single_eq_of_ne, add_zero, tsub_zero]
  have hd := fun i n => diagProd_ne_zero (hb i) n
  field_simp [hd]

/-- The edge function can be computed on any frames. -/
theorem edgeCoordinate_mk (g : Fin 4 → GL (Fin m) K) (a : ℕ) :
    edgeCoordinate (fun i => (g i : Flag K m)) a = edgeXRatio (colFrames g) a (m - a) := by
  obtain ⟨b, hb, hf⟩ := exists_flagFrame_mk g
  simp only [edgeCoordinate, edgeXRatio, hf, wedgeMinor_mul_borel g b hb, Fin.prod_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hd := fun i n => diagProd_ne_zero (hb i) n
  field_simp [hd]

/-- For `m = 2` the edge function of four lines spanned by the first columns of four matrices is
`Δ(X, T) Δ(Y, Z) / (Δ(Z, T) Δ(X, Y))`. -/
theorem edgeCoordinate_two (g : Fin 4 → GL (Fin 2) K) :
    edgeCoordinate (fun i => (g i : Flag K 2)) 1 =
      ((g 0 : Matrix (Fin 2) (Fin 2) K) 0 0 * (g 3 : Matrix (Fin 2) (Fin 2) K) 1 0 -
          (g 0 : Matrix (Fin 2) (Fin 2) K) 1 0 * (g 3 : Matrix (Fin 2) (Fin 2) K) 0 0) *
        ((g 1 : Matrix (Fin 2) (Fin 2) K) 0 0 * (g 2 : Matrix (Fin 2) (Fin 2) K) 1 0 -
          (g 1 : Matrix (Fin 2) (Fin 2) K) 1 0 * (g 2 : Matrix (Fin 2) (Fin 2) K) 0 0) /
      (((g 2 : Matrix (Fin 2) (Fin 2) K) 0 0 * (g 3 : Matrix (Fin 2) (Fin 2) K) 1 0 -
          (g 2 : Matrix (Fin 2) (Fin 2) K) 1 0 * (g 3 : Matrix (Fin 2) (Fin 2) K) 0 0) *
        ((g 0 : Matrix (Fin 2) (Fin 2) K) 0 0 * (g 1 : Matrix (Fin 2) (Fin 2) K) 1 0 -
          (g 0 : Matrix (Fin 2) (Fin 2) K) 1 0 * (g 1 : Matrix (Fin 2) (Fin 2) K) 0 0)) := by
  have hw : ∀ (a : Fin 4 → ℕ) (i j : Fin 4) (_ : i < j),
      (a = fun l => if l = i ∨ l = j then 1 else 0) → wedgeMinor (colFrames g) a =
        (g i : Matrix (Fin 2) (Fin 2) K) 0 0 * (g j : Matrix (Fin 2) (Fin 2) K) 1 0 -
          (g i : Matrix (Fin 2) (Fin 2) K) 1 0 * (g j : Matrix (Fin 2) (Fin 2) K) 0 0 := by
    rintro a i j hij rfl
    fin_cases i <;> fin_cases j <;>
      first
        | exact absurd hij (by decide)
        | (rw [wedgeMinor, dif_pos (by decide), det_fin_two]; rfl)
  rw [edgeCoordinate_mk, edgeXRatio, hw _ 0 3 (by decide) (by decide),
    hw _ 1 2 (by decide) (by decide), hw _ 2 3 (by decide) (by decide),
    hw _ 0 1 (by decide) (by decide)]

end FockGoncharov
