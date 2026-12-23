/-
The rank of a differential unrolled along an operator with exact action on homology.
-/
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# Unrolled differentials

Let `d` be a square-zero matrix over a field and `X` a matrix carrying cycles to cycles whose
action on the homology of `d` has kernel inside its image.  Then `d + t X` has at least half of
the full rank over the rational functions in `t`, and a square-zero matrix over a domain that
reduces to `d + t X` is exact over every field containing the domain.

## Main results

* `FloerLinks.Detection.rank_map_le_rank_map`: reduction does not raise the rank;
* `FloerLinks.Detection.card_le_two_mul_rank_unrolled`: the bound;
* `FloerLinks.Detection.exact_of_unrolled`: exactness of a lift.
-/

namespace FloerLinks.Detection

open Matrix Module Submodule Polynomial

variable {n : Type*} [Fintype n]

/-- A matrix over a field has a square submatrix with nonzero determinant of the size of its
rank. -/
theorem exists_submatrix_det_ne_zero {F m : Type*} [Field F] [Fintype m] (M : Matrix m n F) :
    ∃ (p : Fin M.rank → m) (q : Fin M.rank → n), (M.submatrix p q).det ≠ 0 := by
  obtain ⟨v, hv, -, hli⟩ := exists_fun_fin_finrank_span_eq F (Set.range M.row)
  choose p hp using hv
  let p' : Fin M.rank → m := p ∘ Fin.cast M.rank_eq_finrank_span_row
  have hrow : LinearIndependent F (M.submatrix p' id).row := by
    rw [show (M.submatrix p' id).row = v ∘ Fin.cast M.rank_eq_finrank_span_row from
      funext fun _ => hp _]
    exact hli.comp _ (Fin.cast_injective _)
  have h₁ : (M.submatrix p' id)ᵀ.rank = M.rank := by
    rw [rank_transpose, hrow.rank_matrix, Fintype.card_fin]
  obtain ⟨w, hw, -, hli'⟩ :=
    exists_fun_fin_finrank_span_eq F (Set.range (M.submatrix p' id)ᵀ.row)
  choose q hq using hw
  have e := h₁.symm.trans (Matrix.rank_eq_finrank_span_row _)
  let q' : Fin M.rank → n := q ∘ Fin.cast e
  classical
  refine ⟨p', q', fun h => ?_⟩
  have : LinearIndependent F (M.submatrix p' q')ᵀ.row := by
    rw [show (M.submatrix p' q')ᵀ.row = w ∘ Fin.cast e from funext fun _ => hq _]
    exact hli'.comp _ (Fin.cast_injective e)
  rw [linearIndependent_rows_iff_isUnit, isUnit_iff_isUnit_det, det_transpose, h] at this
  exact not_isUnit_zero this

/-- The rank of a reduction of a matrix over a ring to a field is at most its rank over a field
that contains the ring. -/
theorem rank_map_le_rank_map {A F L m : Type*} [CommRing A] [Field F] [Field L] [Fintype m]
    (f : A →+* F) (g : A →+* L) (hg : Function.Injective g) (M : Matrix m n A) :
    (M.map f).rank ≤ (M.map g).rank := by
  classical
  obtain ⟨p, q, h⟩ := exists_submatrix_det_ne_zero (M.map f)
  have hA : (M.submatrix p q).det ≠ 0 := fun h' => h <| by
    rw [submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h', map_zero]
  have hL : ((M.map g).submatrix p q).det ≠ 0 := by
    rw [submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (map_ne_zero_iff g hg).2 hA
  calc (M.map f).rank = ((M.map g).submatrix p q).rank :=
        ((rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hL))).trans
          (Fintype.card_fin _)).symm
    _ ≤ (M.map g).rank := rank_submatrix_le _ _ _

/-- The family of matrices `d + t X` over the polynomials in `t`. -/
noncomputable abbrev unrolled {K : Type*} [Field K] (d X : Matrix n n K) : Matrix n n K[X] :=
  d.map Polynomial.C + (Polynomial.X : K[X]) • X.map Polynomial.C

/-- **The bound on the rank of an unrolled differential.**  If the action of `X` on the homology
of `d` has kernel inside its image, then `d + t X` has rank at least half the size. -/
theorem card_le_two_mul_rank_unrolled {K : Type*} [Field K] (d X : Matrix n n K)
    (hd : d * d = 0) (hcyc : ∀ w, w ᵥ* d = 0 → w ᵥ* X ᵥ* d = 0)
    (hfree : ∀ w v, w ᵥ* d = 0 → w ᵥ* X = v ᵥ* d →
      ∃ a b, a ᵥ* d = 0 ∧ w = a ᵥ* X + b ᵥ* d) :
    Fintype.card n ≤ 2 * ((unrolled d X).map (algebraMap K[X] (RatFunc K))).rank := by
  let δ : (n → K) →ₗ[K] n → K := d.vecMulLinear
  let Z : Submodule K (n → K) := LinearMap.ker δ
  let B : Submodule K (n → K) := LinearMap.range δ
  let W : Submodule K (n → K) := Z.map X.vecMulLinear ⊔ B
  have hmem : ∀ a b, a ᵥ* d = 0 → a ᵥ* X + b ᵥ* d ∈ W := fun a b ha =>
    add_mem (mem_sup_left (mem_map_of_mem ha)) (mem_sup_right (LinearMap.mem_range_self δ b))
  have hBZ : B ≤ Z := by
    rintro _ ⟨v, rfl⟩
    show v ᵥ* d ᵥ* d = 0
    rw [vecMul_vecMul, hd, vecMul_zero]
  have hWZ : W ≤ Z := sup_le (Submodule.map_le_iff_le_comap.2 fun w hw => hcyc w hw) hBZ
  -- cycles whose image is a boundary lie in `W`
  let f : Z →ₗ[K] (n → K) ⧸ B := B.mkQ ∘ₗ X.vecMulLinear ∘ₗ Z.subtype
  have hker : LinearMap.ker f ≤ W.comap Z.subtype := by
    rintro ⟨w, hw⟩ h
    obtain ⟨v, hv⟩ := (Submodule.Quotient.mk_eq_zero B).1 (LinearMap.mem_ker.1 h)
    obtain ⟨a, b, ha, rfl⟩ := hfree w v hw hv.symm
    exact hmem a b ha
  have hrange : LinearMap.range f ≤ W.map B.mkQ := by
    rintro _ ⟨⟨w, hw⟩, rfl⟩
    exact ⟨_, mem_sup_left ⟨w, hw, rfl⟩, rfl⟩
  have h₁ : finrank K (LinearMap.range f) + finrank K B ≤ finrank K W := by
    have e := LinearMap.finrank_range_add_finrank_ker (B.mkQ ∘ₗ W.subtype)
    have r : LinearMap.range (B.mkQ ∘ₗ W.subtype) = W.map B.mkQ := by
      rw [LinearMap.range_comp, range_subtype]
    have k : finrank K (LinearMap.ker (B.mkQ ∘ₗ W.subtype)) = finrank K B := by
      rw [LinearMap.ker_comp, ker_mkQ]
      exact (comapSubtypeEquivOfLe (le_sup_right : B ≤ W)).finrank_eq
    rw [r, k] at e
    have := Submodule.finrank_mono hrange
    omega
  have h₂ : finrank K (LinearMap.ker f) ≤ finrank K W :=
    (Submodule.finrank_mono hker).trans (comapSubtypeEquivOfLe hWZ).finrank_eq.le
  have h₃ := LinearMap.finrank_range_add_finrank_ker f
  have h₄ : finrank K B + finrank K Z = Fintype.card n := by
    rw [LinearMap.finrank_range_add_finrank_ker δ, finrank_fintype_fun_eq_card]
  have hcard : Fintype.card n ≤ 2 * finrank K W := by omega
  -- a basis of `W` is the value at zero of rows in the span of those of the unrolled matrix
  let b := Module.finBasis K W
  have hsplit : ∀ i, ∃ a v, a ᵥ* d = 0 ∧ a ᵥ* X + v ᵥ* d = (b i : n → K) := fun i => by
    obtain ⟨_, ⟨a, ha, rfl⟩, _, ⟨v, rfl⟩, h⟩ := mem_sup.1 (b i).2
    exact ⟨a, v, ha, h⟩
  choose a v ha hav using hsplit
  let R : Matrix (Fin (finrank K W)) n K[X] :=
    (Matrix.of fun i => (b i : n → K)).map Polynomial.C +
      (Polynomial.X : K[X]) • (Matrix.of fun i => v i ᵥ* X).map Polynomial.C
  have hR₀ : (R.map (evalRingHom (0 : K))).rank = finrank K W := by
    have : LinearIndependent K (R.map (evalRingHom (0 : K))).row := by
      rw [show (R.map (evalRingHom (0 : K))).row = W.subtype ∘ b from
        funext fun i => funext fun j => by simp [R, Matrix.row]]
      exact b.linearIndependent.map' W.subtype (ker_subtype W)
    rw [this.rank_matrix, Fintype.card_fin]
  let ι := algebraMap K[X] (RatFunc K)
  let t : RatFunc K := ι Polynomial.X
  have ht : t ≠ 0 := by
    rw [map_ne_zero_iff ι (RatFunc.algebraMap_injective K)]
    exact Polynomial.X_ne_zero
  let c : K →+* RatFunc K := ι.comp Polynomial.C
  let P : Matrix (Fin (finrank K W)) n (RatFunc K) :=
    (Matrix.of v).map c + t⁻¹ • (Matrix.of a).map c
  have hP : R.map ι = P * (unrolled d X).map ι := by
    have hA : (Matrix.of a).map c * d.map c = 0 := by
      rw [← Matrix.map_mul, show Matrix.of a * d = 0 from funext fun i => ha i,
        Matrix.map_zero _ c.map_zero]
    have hbasis : (Matrix.of fun i => (b i : n → K)) = Matrix.of v * d + Matrix.of a * X := by
      funext i
      show (b i : n → K) = v i ᵥ* d + a i ᵥ* X
      rw [add_comm, hav]
    have hU : (unrolled d X).map ι = d.map c + t • X.map c := by
      ext i j
      simp only [unrolled, c, t, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, map_add, map_mul, RingHom.comp_apply]
    have hR : R.map ι = (Matrix.of fun i => (b i : n → K)).map c +
        t • (Matrix.of v * X).map c := by
      ext i j
      simp only [R, c, t, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        map_add, map_mul, RingHom.comp_apply]
      rfl
    rw [hU, hR, hbasis, Matrix.map_add _ (map_add c), Matrix.map_mul, Matrix.map_mul,
      Matrix.map_mul]
    simp only [P, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, hA,
      smul_zero, smul_add, smul_smul, mul_inv_cancel₀ ht, one_smul]
    abel
  calc Fintype.card n ≤ 2 * finrank K W := hcard
    _ = 2 * (R.map (evalRingHom (0 : K))).rank := by rw [hR₀]
    _ ≤ 2 * (R.map ι).rank := Nat.mul_le_mul_left 2
        (rank_map_le_rank_map _ ι (RatFunc.algebraMap_injective K) R)
    _ ≤ 2 * ((unrolled d X).map ι).rank :=
        Nat.mul_le_mul_left 2 (hP ▸ rank_mul_le_right _ _)

/-- **Exactness of a lift of an unrolled differential.** -/
theorem exact_of_unrolled {A L K : Type*} [CommRing A] [Field K] [Field L]
    (φ : A →+* K[X]) (g : A →+* L) (hg : Function.Injective g) (N : Matrix n n A)
    (hN : N * N = 0) (d X : Matrix n n K) (hφ : N.map φ = unrolled d X) (hd : d * d = 0)
    (hcyc : ∀ w, w ᵥ* d = 0 → w ᵥ* X ᵥ* d = 0)
    (hfree : ∀ w v, w ᵥ* d = 0 → w ᵥ* X = v ᵥ* d →
      ∃ a b, a ᵥ* d = 0 ∧ w = a ᵥ* X + b ᵥ* d)
    (z : n → L) (hz : z ᵥ* N.map g = 0) : ∃ u, u ᵥ* N.map g = z := by
  have hrank : Fintype.card n ≤ 2 * (N.map g).rank := by
    refine (card_le_two_mul_rank_unrolled d X hd hcyc hfree).trans (Nat.mul_le_mul_left 2 ?_)
    rw [← hφ, Matrix.map_map]
    exact rank_map_le_rank_map ((algebraMap K[X] (RatFunc K)).comp φ) g hg N
  let δ : (n → L) →ₗ[L] n → L := (N.map g).vecMulLinear
  have hle : LinearMap.range δ ≤ LinearMap.ker δ := by
    rintro _ ⟨w, rfl⟩
    show w ᵥ* N.map g ᵥ* N.map g = 0
    rw [vecMul_vecMul, ← Matrix.map_mul, hN, Matrix.map_zero _ g.map_zero, vecMul_zero]
  have hr : finrank L (LinearMap.range δ) = (N.map g).rank := by
    rw [range_vecMulLinear, ← Matrix.rank_eq_finrank_span_row]
  have e := LinearMap.finrank_range_add_finrank_ker δ
  rw [finrank_fintype_fun_eq_card] at e
  have heq := Submodule.eq_of_le_of_finrank_le hle (by omega)
  have : z ∈ LinearMap.range δ := heq ▸ LinearMap.mem_ker.2 hz
  exact this

end FloerLinks.Detection
