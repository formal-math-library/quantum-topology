/-
The multiplicity of the eigenvalue zero minus that of the eigenvalue one.
-/
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Matrix.Diagonal
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The spread of a matrix

The spread of a square matrix over a field is the multiplicity of its eigenvalue zero minus that
of its eigenvalue one.  For the projection of a graded space onto its odd part it is the number of
even minus the number of odd dimensions.  It adds up over the blocks of a triangular matrix, and
carrying an odd projection over to a homotopy equivalent complex without differential does not
change it.

## Main definitions

* `FurtherProofs.GraphManifold.spread`: the spread.

## Main results

* `FurtherProofs.GraphManifold.spread_eq_sum`: block triangular matrices.
* `FurtherProofs.GraphManifold.spread_mul_diagonal_mul`: a parity, carried over.
-/

namespace FurtherProofs.GraphManifold

open Module Polynomial

variable {K : Type*} [Field K]

section matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The multiplicity of the eigenvalue zero minus that of the eigenvalue one. -/
noncomputable def spread (M : Matrix n n K) : ℤ :=
  (M.charpoly.rootMultiplicity 0 : ℤ) - M.charpoly.rootMultiplicity 1

/-- The spread adds up over the blocks of a triangular matrix. -/
theorem spread_eq_sum {α : Type*} [LinearOrder α] {b : n → α} {M : Matrix n n K}
    (h : M.BlockTriangular b) :
    spread M = ∑ a ∈ Finset.univ.image b, spread (M.toSquareBlock b a) := by
  have key : ∀ (s : Finset α) (x : K),
      (∏ a ∈ s, (M.toSquareBlock b a).charpoly).rootMultiplicity x =
        ∑ a ∈ s, (M.toSquareBlock b a).charpoly.rootMultiplicity x := fun s x => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ← ih, rootMultiplicity_mul]
      exact mul_ne_zero (Matrix.charpoly_monic _).ne_zero
        (Finset.prod_ne_zero_iff.2 fun a _ => (Matrix.charpoly_monic _).ne_zero)
  simp only [spread, h.charpoly, key]
  push_cast
  rw [Finset.sum_sub_distrib]

/-- The spread is bounded by the size. -/
theorem abs_spread_le (M : Matrix n n K) : |spread M| ≤ Fintype.card n := by
  classical
  have h : ∀ x : K, M.charpoly.rootMultiplicity x ≤ Fintype.card n := fun x => by
    rw [← M.charpoly_natDegree_eq_dim, ← count_roots]
    exact (Multiset.count_le_card _ _).trans M.charpoly.card_roots'
  have h0 := h 0
  have h1 := h 1
  rw [spread, abs_le]
  omega

/-- In characteristic two the complementary matrix has the opposite spread. -/
theorem spread_one_add [CharP K 2] (M : Matrix n n K) : spread (1 + M) = -spread M := by
  have h : (1 + M).charpoly = M.charpoly.comp (X + C 1) := by
    rw [← Matrix.charpoly_sub_scalar, map_one, add_comm]
    refine congrArg Matrix.charpoly (Matrix.ext fun i j => ?_)
    rw [Matrix.add_apply, Matrix.sub_apply, CharTwo.sub_eq_add]
  have h' : (M.charpoly.comp (X + C 1)).comp (X + C 1) = M.charpoly := by
    have : (X + C 1 : K[X]) + C 1 = X := by rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
    rw [comp_assoc, add_comp, X_comp, C_comp, this, comp_X]
  have e : ∀ p : K[X], p.rootMultiplicity 1 = (p.comp (X + C 1)).rootMultiplicity 0 := fun p =>
    rootMultiplicity_eq_rootMultiplicity
  rw [spread, spread, h, e (M.charpoly.comp _), h', e M.charpoly]
  ring

/-- Matrices that a linear equivalence exchanges have one spread. -/
theorem spread_eq_of_linearEquiv {n' : Type*} [Fintype n'] [DecidableEq n'] {M : Matrix n n K}
    {M' : Matrix n' n' K} (Λ : (n → K) ≃ₗ[K] (n' → K))
    (h : ∀ u, Λ (M.mulVec u) = M'.mulVec (Λ u)) : spread M = spread M' := by
  have : M'.charpoly = M.charpoly := by
    rw [← Matrix.charpoly_toLin' M, ← LinearEquiv.charpoly_conj Λ, ← Matrix.charpoly_toLin' M']
    refine congrArg LinearMap.charpoly (LinearMap.ext fun u => ?_)
    rw [LinearEquiv.conj_apply_apply, Matrix.toLin'_apply, Matrix.toLin'_apply, h,
      LinearEquiv.apply_symm_apply]
  rw [spread, spread, this]

/-- The spread adds up over the parts of an index set, if the matrix leads upwards in an order of
the parts. -/
theorem spread_sigma {E α : Type*} [Fintype E] [DecidableEq E] [LinearOrder α] {d : E → ℕ}
    {M : Matrix ((e : E) × Fin (d e)) ((e : E) × Fin (d e)) K} {t : E → α}
    (ht : Function.Injective t) (h : ∀ x y, M x y ≠ 0 → t y.1 ≤ t x.1) :
    spread M = ∑ e, spread (M.submatrix (fun i => ⟨e, i⟩) fun i => ⟨e, i⟩) := by
  let b : (e : E) × Fin (d e) → αᵒᵈ := fun x => OrderDual.toDual (t x.1)
  have hb : M.BlockTriangular b := fun x y hxy => by
    by_contra hne
    exact (h x y hne).not_gt hxy
  have hblock : ∀ e, spread (M.toSquareBlock b (OrderDual.toDual (t e))) =
      spread (M.submatrix (fun i => ⟨e, i⟩) fun i => ⟨e, i⟩) := fun e => by
    let ε : Fin (d e) ≃ {x // b x = OrderDual.toDual (t e)} :=
      { toFun := fun i => ⟨⟨e, i⟩, rfl⟩
        invFun := fun x => Fin.cast (congrArg d (ht x.2)) x.1.2
        left_inv := fun i => rfl
        right_inv := by
          rintro ⟨⟨e', i⟩, hx⟩
          obtain rfl : e' = e := ht hx
          rfl }
    refine spread_eq_of_linearEquiv (LinearEquiv.funCongrLeft K K ε) fun u => funext fun i => ?_
    rw [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply, Matrix.mulVec, Matrix.mulVec,
      dotProduct, dotProduct, ← ε.sum_comp]
    rfl
  have hsub : Finset.univ.image b ⊆ Finset.univ.image fun e => OrderDual.toDual (t e) :=
    Finset.image_subset_iff.2 fun x _ => Finset.mem_image_of_mem _ (Finset.mem_univ x.1)
  rw [spread_eq_sum hb, Finset.sum_subset hsub fun a _ ha => ?_,
    Finset.sum_image (g := fun e => OrderDual.toDual (t e)) fun e _ e' _ he =>
      ht (OrderDual.toDual_inj.1 he)]
  · exact Finset.sum_congr rfl fun e _ => hblock e
  · have : IsEmpty {x // b x = a} :=
      ⟨fun x => ha (Finset.mem_image.2 ⟨x.1, Finset.mem_univ _, x.2⟩)⟩
    have h0 := abs_spread_le (M.toSquareBlock b a)
    rwa [Fintype.card_eq_zero, Nat.cast_zero, abs_nonpos_iff] at h0

/-- The spread of a projection in characteristic two is the dimension of its kernel minus that of
the kernel of the complementary one. -/
theorem spread_eq_of_mul_self [CharP K 2] {M : Matrix n n K} (h : M * M = M) :
    spread M = (finrank K (LinearMap.ker M.mulVecLin) : ℤ) -
      finrank K (LinearMap.ker (1 + M).mulVecLin) := by
  have key : ∀ x : K, M.charpoly.rootMultiplicity x =
      finrank K (Module.End.maxGenEigenspace M.mulVecLin x) := fun x => by
    rw [LinearMap.finrank_maxGenEigenspace_eq, ← Matrix.toLin'_apply', Matrix.charpoly_toLin']
  -- a vector killed by a power of a projection is killed by it
  have hk : ∀ (N : Matrix n n K) (x : K), N * N = N → M.mulVecLin - x • 1 = N.mulVecLin →
      Module.End.maxGenEigenspace M.mulVecLin x = LinearMap.ker N.mulVecLin := fun N x hN hx => by
    refine Submodule.ext fun v => ?_
    have hN' : IsIdempotentElem (N.mulVecLin : Module.End K (n → K)) :=
      (Matrix.mulVecLin_mul N N).symm.trans (congrArg _ hN)
    rw [Module.End.mem_maxGenEigenspace, hx, LinearMap.mem_ker]
    refine ⟨fun ⟨k, hk⟩ => ?_, fun hv => ⟨1, by rwa [pow_one]⟩⟩
    cases k with
    | zero => rw [pow_zero, Module.End.one_apply] at hk; rw [hk, map_zero]
    | succ k => rwa [hN'.pow_succ_eq] at hk
  have h2 : ∀ a : K, a + a = 0 := CharTwo.add_self_eq_zero
  rw [spread, key, key, hk M 0 h (by simp), hk (1 + M) 1 ?_ ?_]
  · rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, h]
    ext i j
    simp [h2]
  · refine LinearMap.ext fun v => funext fun i => ?_
    simp [CharTwo.sub_eq_add, add_comm]

end matrix

section transfer

/-- The dimension of a subspace from its image and its part in the kernel. -/
theorem finrank_eq_map_add {V W : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] (f : V →ₗ[K] W) (S : Submodule K V) :
    finrank K S = finrank K (S.map f) + finrank K ↥(S ⊓ LinearMap.ker f) := by
  rw [← LinearMap.finrank_range_add_finrank_ker (f.domRestrict S), LinearMap.range_domRestrict,
    LinearMap.ker_domRestrict, ← Submodule.finrank_map_subtype_eq S, Submodule.map_comap_subtype]

variable [CharP K 2] {V W : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W]

/-- Let `q` and `p` be inverse homotopy equivalences of a space with the differential `d` and one
without.  For a projection `o` of odd degree the kernels of `o` and of `p o q` differ by images
of the differential. -/
theorem finrank_ker_transfer {d o h : V →ₗ[K] V} {p : V →ₗ[K] W} {q : W →ₗ[K] V}
    (hdd : ∀ v, d (d v) = 0) (hoo : ∀ v, o (o v) = o v) (hdo : ∀ v, d (o v) = d v + o (d v))
    (hpd : ∀ v, p (d v) = 0) (hdq : ∀ w, d (q w) = 0) (hpq : ∀ w, p (q w) = w)
    (hqp : ∀ v, q (p v) = v + d (h v) + h (d v)) :
    finrank K (LinearMap.ker o) = finrank K (LinearMap.ker (p ∘ₗ o ∘ₗ q)) +
      finrank K ((LinearMap.ker o).map d) +
      finrank K ((LinearMap.ker (LinearMap.id + o)).map d) := by
  have h2 : ∀ v : V, v + v = 0 := fun v => by
    rw [← two_smul K v, CharTwo.two_eq_zero, zero_smul]
  have hod : ∀ v, o (d v) = d v + d (o v) := fun v => by
    rw [hdo, ← add_assoc, h2, zero_add]
  have e₁ : (LinearMap.ker o ⊓ LinearMap.ker d).map p = LinearMap.ker (p ∘ₗ o ∘ₗ q) := by
    refine le_antisymm ?_ fun w hw => ⟨q w + o (q w), ⟨?_, ?_⟩, ?_⟩
    · rintro _ ⟨v, ⟨hv, hv'⟩, rfl⟩
      have hv₀ : o v = 0 := hv
      have hv₁ : d v = 0 := hv'
      show p (o (q (p v))) = 0
      rw [hqp, hv₁, map_zero, add_zero, map_add, hv₀, zero_add, hod, map_add, hpd, hpd, add_zero]
    · show o _ = 0
      rw [map_add, hoo, h2]
    · show d _ = 0
      rw [map_add, hdo, hdq, map_zero, add_zero, add_zero]
    · have hw' : p (o (q w)) = 0 := hw
      rw [map_add, hpq, hw', add_zero]
  have e₂ : LinearMap.ker o ⊓ LinearMap.ker d ⊓ LinearMap.ker p =
      (LinearMap.ker (LinearMap.id + o)).map d := by
    refine le_antisymm ?_ ?_
    · rintro v ⟨⟨hv, hv'⟩, hv''⟩
      have hv₀ : o v = 0 := hv
      have hv₁ : d v = 0 := hv'
      have hv₂ : p v = 0 := hv''
      have hv₃ := hqp v
      rw [hv₂, hv₁, map_zero, map_zero, add_zero] at hv₃
      have hv₄ : v = d (h v) :=
        calc v = v + (d (h v) + d (h v)) := by rw [h2, add_zero]
          _ = d (h v) := by rw [← add_assoc, ← hv₃, zero_add]
      refine ⟨o (h v), ?_, ?_⟩
      · show o (h v) + o (o (h v)) = 0
        rw [hoo, h2]
      · rw [hdo, ← hv₄, hv₀, add_zero]
    · rintro _ ⟨u, hu, rfl⟩
      have hu' : u + o u = 0 := hu
      refine ⟨⟨?_, hdd u⟩, hpd u⟩
      show o (d u) = 0
      rw [hod, ← map_add, hu', map_zero]
  rw [finrank_eq_map_add d, finrank_eq_map_add p (LinearMap.ker o ⊓ LinearMap.ker d), e₁, e₂]
  ring

/-- Carrying an odd projection over does not change the even minus the odd dimension. -/
theorem finrank_ker_sub_transfer {d o h : V →ₗ[K] V} {p : V →ₗ[K] W} {q : W →ₗ[K] V}
    (hdd : ∀ v, d (d v) = 0) (hoo : ∀ v, o (o v) = o v) (hdo : ∀ v, d (o v) = d v + o (d v))
    (hpd : ∀ v, p (d v) = 0) (hdq : ∀ w, d (q w) = 0) (hpq : ∀ w, p (q w) = w)
    (hqp : ∀ v, q (p v) = v + d (h v) + h (d v)) :
    (finrank K (LinearMap.ker (p ∘ₗ o ∘ₗ q)) : ℤ) -
        finrank K (LinearMap.ker (LinearMap.id + p ∘ₗ o ∘ₗ q)) =
      (finrank K (LinearMap.ker o) : ℤ) - finrank K (LinearMap.ker (LinearMap.id + o)) := by
  have h2 : ∀ v : V, v + v = 0 := fun v => by
    rw [← two_smul K v, CharTwo.two_eq_zero, zero_smul]
  have h₁ := finrank_ker_transfer hdd hoo hdo hpd hdq hpq hqp
  have h₂ := finrank_ker_transfer (o := LinearMap.id + o) hdd
    (fun v => by simp [hoo, h2])
    (fun v => by simp [hdo, ← add_assoc, h2]) hpd hdq hpq hqp
  have e₁ : p ∘ₗ (LinearMap.id + o) ∘ₗ q = LinearMap.id + p ∘ₗ o ∘ₗ q :=
    LinearMap.ext fun w => by simp [hpq]
  have e₂ : LinearMap.id + (LinearMap.id + o) = o := LinearMap.ext fun v => by
    simp [← add_assoc, h2]
  rw [e₁, e₂] at h₂
  omega

end transfer

section parity

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- The kernel of a diagonal matrix has as many dimensions as there are zeros. -/
theorem finrank_ker_diagonal (o : I → ZMod 2) :
    finrank (ZMod 2) (LinearMap.ker (Matrix.diagonal o).mulVecLin) =
      Fintype.card {i // o i = 0} := by
  have h := LinearMap.finrank_range_add_finrank_ker (Matrix.diagonal o).mulVecLin
  rw [finrank_fintype_fun_eq_card, ← Matrix.rank, Matrix.rank_diagonal, Fintype.card_subtype,
    ← Finset.card_univ] at h
  rw [Fintype.card_subtype]
  exact Nat.add_left_cancel (h.trans ((Finset.card_filter_add_card_filter_not fun i =>
    o i = 0).symm.trans (add_comm _ _)))

/-- A parity of the coordinates that the differential `D` changes, carried over to a homotopy
equivalent space without differential, has the number of even minus odd coordinates as spread. -/
theorem spread_mul_diagonal_mul {o : I → ZMod 2} {D A : Matrix I I (ZMod 2)}
    {F : Matrix J I (ZMod 2)} {H : Matrix I J (ZMod 2)} (hDD : D * D = 0)
    (hD : ∀ i j, D i j ≠ 0 → o i = o j + 1) (hFD : F * D = 0) (hDH : D * H = 0) (hFH : F * H = 1)
    (hHF : H * F = 1 + D * A + A * D) :
    spread (F * Matrix.diagonal o * H) = ∑ i, (-1) ^ (o i).val := by
  have h2 : ∀ M : Matrix I I (ZMod 2), M + M = 0 := fun M =>
    Matrix.ext fun i j => CharTwo.add_self_eq_zero (M i j)
  have hDo : D * Matrix.diagonal o = D + Matrix.diagonal o * D := Matrix.ext fun i j => by
    rw [Matrix.mul_diagonal, Matrix.add_apply, Matrix.diagonal_mul]
    by_cases h : D i j = 0
    · simp [h]
    · rw [hD i j h]
      linear_combination -CharTwo.add_self_eq_zero (D i j)
  have hoD : Matrix.diagonal o * D = D + D * Matrix.diagonal o := by
    rw [hDo, ← add_assoc, h2, zero_add]
  have hoo : Matrix.diagonal o * Matrix.diagonal o = Matrix.diagonal o := by
    rw [Matrix.diagonal_mul_diagonal]
    exact congrArg _ (funext fun i => (by decide : ∀ z : ZMod 2, z * z = z) _)
  have hidem : F * Matrix.diagonal o * H * (F * Matrix.diagonal o * H) =
      F * Matrix.diagonal o * H := by
    have e₁ : F * Matrix.diagonal o * D = 0 := by
      rw [Matrix.mul_assoc, hoD, Matrix.mul_add, ← Matrix.mul_assoc, hFD, Matrix.zero_mul, add_zero]
    have e₂ : D * (Matrix.diagonal o * H) = 0 := by
      rw [← Matrix.mul_assoc, hDo, Matrix.add_mul, Matrix.mul_assoc, hDH, Matrix.mul_zero, add_zero]
    calc F * Matrix.diagonal o * H * (F * Matrix.diagonal o * H)
        = F * Matrix.diagonal o * (H * F) * (Matrix.diagonal o * H) := by
          simp only [Matrix.mul_assoc]
      _ = F * Matrix.diagonal o * (Matrix.diagonal o * H) +
            F * Matrix.diagonal o * D * (A * (Matrix.diagonal o * H)) +
            F * Matrix.diagonal o * A * (D * (Matrix.diagonal o * H)) := by
          rw [hHF]
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = F * Matrix.diagonal o * H := by
          rw [e₁, e₂, Matrix.zero_mul, Matrix.mul_zero, add_zero, add_zero, Matrix.mul_assoc F,
            ← Matrix.mul_assoc _ _ H, hoo, Matrix.mul_assoc]
  have key := finrank_ker_sub_transfer (d := D.mulVecLin) (o := (Matrix.diagonal o).mulVecLin)
    (h := A.mulVecLin) (p := F.mulVecLin) (q := H.mulVecLin)
    (fun v => by simpa using congrArg (fun M => M.mulVec v) hDD)
    (fun v => by simpa using congrArg (fun M => M.mulVec v) hoo)
    (fun v => by simpa [Matrix.add_mulVec] using congrArg (fun M => M.mulVec v) hDo)
    (fun v => by simpa using congrArg (fun M => M.mulVec v) hFD)
    (fun w => by simpa using congrArg (fun M => M.mulVec w) hDH)
    (fun w => by simpa using congrArg (fun M => M.mulVec w) hFH)
    (fun v => by simpa [Matrix.add_mulVec] using congrArg (fun M => M.mulVec v) hHF)
  rw [spread_eq_of_mul_self hidem, Matrix.mulVecLin_add, Matrix.mulVecLin_one,
    Matrix.mulVecLin_mul, Matrix.mulVecLin_mul, LinearMap.comp_assoc, key,
    ← Matrix.mulVecLin_one, ← Matrix.mulVecLin_add, ← Matrix.diagonal_one, Matrix.diagonal_add,
    finrank_ker_diagonal, finrank_ker_diagonal, Fintype.card_subtype, Fintype.card_subtype,
    Finset.card_filter, Finset.card_filter]
  push_cast
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  generalize o i = z
  revert z
  decide

end parity

end FurtherProofs.GraphManifold
