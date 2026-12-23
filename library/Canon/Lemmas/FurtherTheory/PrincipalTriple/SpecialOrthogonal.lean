/-
The principal triple of the special orthogonal group of dimension six.
-/
import Canon.Lemmas.FurtherTheory.PrincipalTriple.Rank
import Canon.Lemmas.Gauge.RotationGroup

/-!
# Principal triples of the special orthogonal groups

The complexified Lie algebra of `SO(n)` consists of the skew-symmetric complex matrices.  In even
dimension `2 k` a principal triple has an invariant line: `ℂ ^ (2 k)` is the sum of an irreducible
representation of dimension `2 k - 1` and a trivial one.  We show this for `SO(6)`.

## Main results

* `FurtherTheory.PrincipalTriple.mem_span_lieAlgebra_specialOrthogonal_iff`: the complexified
  Lie algebra.
-/

open Module Matrix Gauge
open scoped Matrix.Norms.Frobenius

noncomputable section

namespace FurtherTheory.PrincipalTriple

variable {n : Type*} [Fintype n] [DecidableEq n]

variable (n) in
/-- The group `SO(n)`, as a group of complex matrices. -/
abbrev specialOrthogonal : Submonoid (Matrix n n ℂ) :=
  (specialOrthogonalGroup n ℝ).map
    (Complex.ofRealHom.mapMatrix : Matrix n n ℝ →+* Matrix n n ℂ)

/-- The matrices of `SO(n)` are the special unitary matrices with real entries. -/
theorem mem_specialOrthogonal_iff {U : Matrix n n ℂ} :
    U ∈ specialOrthogonal n ↔ U ∈ specialUnitaryGroup n ℂ ∧ U.map (starRingEnd ℂ) = U := by
  have hstar : ∀ R : Matrix n n ℝ,
      star (R.map Complex.ofRealHom) = (star R).map Complex.ofRealHom := fun R => by
    ext i j
    simp [Matrix.star_apply]
  have hinj : Function.Injective (fun R : Matrix n n ℝ => R.map Complex.ofRealHom) :=
    Matrix.map_injective Complex.ofReal_injective
  constructor
  · rintro ⟨R, hR, rfl⟩
    obtain ⟨h1, h2⟩ := mem_specialOrthogonalGroup_iff.1 hR
    refine ⟨mem_specialUnitaryGroup_iff.2 ⟨mem_unitaryGroup_iff.2 ?_, ?_⟩, ?_⟩
    · change R.map Complex.ofRealHom * star (R.map Complex.ofRealHom) = 1
      rw [hstar, ← Matrix.map_mul, mem_unitaryGroup_iff.1 h1]
      simp
    · change (Complex.ofRealHom.mapMatrix R).det = 1
      rw [← RingHom.map_det, h2, map_one]
    · ext i j
      simp
  · rintro ⟨hU, hreal⟩
    obtain ⟨R, rfl⟩ : ∃ R : Matrix n n ℝ, R.map Complex.ofRealHom = U :=
      ⟨U.map Complex.re, by ext i j; exact Complex.conj_eq_iff_re.1 (congrFun (congrFun hreal i) j)⟩
    obtain ⟨h1, h2⟩ := mem_specialUnitaryGroup_iff.1 hU
    refine ⟨R, mem_specialOrthogonalGroup_iff.2 ⟨mem_unitaryGroup_iff.2 (hinj ?_), ?_⟩, rfl⟩
    · change (R * star R).map Complex.ofRealHom = (1 : Matrix n n ℝ).map _
      rw [Matrix.map_mul, ← hstar, mem_unitaryGroup_iff.1 h1]
      simp
    · change (Complex.ofRealHom.mapMatrix R).det = 1 at h2
      rw [← RingHom.map_det] at h2
      exact Complex.ofReal_injective (by simpa using h2)

/-- The matrices of `SO(n)` are unitary. -/
theorem mem_unitaryGroup_of_mem_specialOrthogonal {U : Matrix n n ℂ}
    (hU : U ∈ specialOrthogonal n) : U ∈ unitaryGroup n ℂ :=
  (mem_specialUnitaryGroup_iff.1 (mem_specialOrthogonal_iff.1 hU).1).1

/-- The group `SO(n)` is closed. -/
theorem isClosed_specialOrthogonal : IsClosed (specialOrthogonal n : Set (Matrix n n ℂ)) := by
  have h : (specialOrthogonal n : Set (Matrix n n ℂ)) =
      (specialUnitaryGroup n ℂ : Set (Matrix n n ℂ)) ∩ {U | U.map (starRingEnd ℂ) = U} := by
    ext U
    exact mem_specialOrthogonal_iff
  rw [h]
  exact isCompact_specialUnitaryGroup.isClosed.inter
    (isClosed_eq (Continuous.matrix_map continuous_id Complex.continuous_conj) continuous_id)

/-- The Lie algebra of `SO(n)` consists of the real skew-symmetric matrices. -/
theorem mem_lieAlgebra_specialOrthogonal_iff {X : Matrix n n ℂ} :
    X ∈ lieAlgebra (specialOrthogonal n) ↔ X.map (starRingEnd ℂ) = X ∧ Xᵀ = -X := by
  have hconj : ∀ Y : Matrix n n ℂ, Y.map (starRingEnd ℂ) = Yᴴᵀ := fun Y => by
    ext i j
    simp
  constructor
  · intro hX
    have h1 : X ∈ lieAlgebra (specialUnitaryGroup n ℂ) := fun t =>
      (mem_specialOrthogonal_iff.1 (hX t)).1
    have h2 := ((mem_lieAlgebra_specialUnitaryGroup_iff X).1 h1).1
    have h3 : X.map (starRingEnd ℂ) = X :=
      map_conj_eq_self_of_forall_exp fun t => (mem_specialOrthogonal_iff.1 (hX t)).2
    refine ⟨h3, ?_⟩
    rw [hconj, h2, transpose_neg] at h3
    exact neg_eq_iff_eq_neg.1 h3
  · rintro ⟨hreal, hskew⟩ t
    have hH : Xᴴ = -X := by
      rw [← hskew, ← transpose_transpose Xᴴ, ← hconj, hreal]
    refine mem_specialOrthogonal_iff.2 ⟨?_, ?_⟩
    · refine (mem_lieAlgebra_specialUnitaryGroup_iff _).2 ⟨hH, ?_⟩ t
      have h := trace_transpose X
      rw [hskew, trace_neg] at h
      exact self_eq_neg.1 h.symm
    · have h : (t • X)ᴴᵀ = t • X := by
        rw [conjTranspose_smul, star_trivial, transpose_smul, ← hconj, hreal]
      have h' : (NormedSpace.exp (t • X))ᴴᵀ = NormedSpace.exp ((t • X)ᴴᵀ) := by
        rw [Matrix.exp_transpose, Matrix.exp_conjTranspose]
      rw [h] at h'
      exact (hconj _).trans h'

/-- The complexified Lie algebra of `SO(n)` consists of the skew-symmetric matrices. -/
theorem mem_span_lieAlgebra_specialOrthogonal_iff {X : Matrix n n ℂ} :
    X ∈ Submodule.span ℂ (lieAlgebra (specialOrthogonal n)) ↔ Xᵀ = -X := by
  constructor
  · intro hX
    induction hX using Submodule.span_induction with
    | mem Y hY => exact (mem_lieAlgebra_specialOrthogonal_iff.1 hY).2
    | zero => simp
    | add Y Z _ _ hY hZ => rw [transpose_add, hY, hZ, neg_add]
    | smul r Y _ hY => rw [transpose_smul, hY, smul_neg]
  · intro hX
    have hX' : ∀ i j, X j i = -X i j := fun i j => congrFun (congrFun hX i) j
    have h1 : X.map (fun z => (z.re : ℂ)) ∈ lieAlgebra (specialOrthogonal n) :=
      mem_lieAlgebra_specialOrthogonal_iff.2 ⟨by ext i j; simp, by ext i j; simp [hX' i j]⟩
    have h2 : X.map (fun z => (z.im : ℂ)) ∈ lieAlgebra (specialOrthogonal n) :=
      mem_lieAlgebra_specialOrthogonal_iff.2 ⟨by ext i j; simp, by ext i j; simp [hX' i j]⟩
    have h3 : X = X.map (fun z => (z.re : ℂ)) + Complex.I • X.map (fun z => (z.im : ℂ)) := by
      ext i j
      simp [mul_comm Complex.I, Complex.re_add_im]
    rw [h3]
    exact add_mem (Submodule.subset_span h1) (Submodule.smul_mem _ _ (Submodule.subset_span h2))

/-- The centraliser of a matrix in the complexified Lie algebra of `SO(n)`. -/
theorem mem_complexCentralizer_specialOrthogonal_iff {x X : Matrix n n ℂ} :
    X ∈ complexCentralizer (specialOrthogonal n) x ↔ Xᵀ = -X ∧ x * X = X * x := by
  rw [complexCentralizer, Submodule.mem_inf, mem_span_lieAlgebra_specialOrthogonal_iff,
    LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
  rfl

/-- A skew-symmetric matrix `e` for which one vector, with its images under the powers of `e` below
`2 l + 1`, and one vector that `e` kills span everything has a centraliser of dimension at most
`l + 1` among the skew-symmetric matrices. -/
theorem finrank_specialOrthogonal_le {e : Matrix n n ℂ} (he : eᵀ = -e) {u z : n → ℂ} (l : ℕ)
    (hu : e ^ (2 * l + 1) *ᵥ u = 0) (hz : e *ᵥ z = 0)
    (hspan : Submodule.span ℂ (insert z (Set.range fun k : ℕ => e ^ k *ᵥ u)) = ⊤) :
    finrank ℂ (complexCentralizer (specialOrthogonal n) e) ≤ l + 1 := by
  set C := complexCentralizer (specialOrthogonal n) e
  let φ : C →ₗ[ℂ] (Fin l → ℂ) × ℂ :=
    { toFun := fun X => (fun j => u ⬝ᵥ ((X : Matrix n n ℂ) * e ^ (2 * (j : ℕ) + 1)) *ᵥ u,
        z ⬝ᵥ (X : Matrix n n ℂ) *ᵥ u)
      map_add' := fun X Y => by
        simp only [Submodule.coe_add, add_mul, add_mulVec, dotProduct_add]
        rfl
      map_smul' := fun r X => by
        simp only [Submodule.coe_smul, smul_mul_assoc, smul_mulVec, dotProduct_smul]
        rfl }
  -- a matrix moved to the other side of the form
  have hmove : ∀ (A : Matrix n n ℂ) (v w : n → ℂ), v ⬝ᵥ A *ᵥ w = (Aᵀ *ᵥ v) ⬝ᵥ w := fun A v w => by
    rw [dotProduct_mulVec, mulVec_transpose]
  have hform : ∀ {A : Matrix n n ℂ}, Aᵀ = -A → ∀ v, v ⬝ᵥ A *ᵥ v = 0 := fun {A} hA v => by
    have h := hmove A v v
    rw [hA, neg_mulVec, neg_dotProduct, dotProduct_comm (A *ᵥ v)] at h
    exact self_eq_neg.1 h
  have hpow : ∀ k : ℕ, (e ^ k)ᵀ = e ^ k ∨ (e ^ k)ᵀ = -e ^ k := fun k => by
    rw [transpose_pow, he]
    rcases Nat.even_or_odd k with h | h
    · exact Or.inl (h.neg_pow e)
    · exact Or.inr (h.neg_pow e)
  have hinj : Function.Injective φ := (injective_iff_map_eq_zero φ).2 fun ⟨X, hX⟩ h0 => by
    obtain ⟨hXs, hXe⟩ := mem_complexCentralizer_specialOrthogonal_iff.1 hX
    have hA : ∀ j < l, u ⬝ᵥ (X * e ^ (2 * j + 1)) *ᵥ u = 0 := fun j hj =>
      congrFun (congrArg Prod.fst h0) ⟨j, hj⟩
    have hB : z ⬝ᵥ X *ᵥ u = 0 := congrArg Prod.snd h0
    have hXk : ∀ k : ℕ, e ^ k * X = X * e ^ k := fun k =>
      ((show Commute e X from hXe).pow_left k).eq
    have h1 : ∀ i : ℕ, u ⬝ᵥ (X * e ^ i) *ᵥ u = 0 := fun i => by
      obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' i
      · refine hform ?_ u
        rw [transpose_mul, hXs, transpose_pow, he, (even_two_mul j).neg_pow, mul_neg, hXk]
      · rcases lt_or_ge j l with hj | hj
        · exact hA j hj
        · rw [show 2 * j + 1 = 2 * (j - l) + (2 * l + 1) by omega, pow_add, ← mul_assoc,
            ← mulVec_mulVec, hu, mulVec_zero, dotProduct_zero]
    have h2 : ∀ a b : ℕ, (e ^ a *ᵥ u) ⬝ᵥ X *ᵥ (e ^ b *ᵥ u) = 0 := fun a b => by
      have h3 := h1 (a + b)
      rw [pow_add, ← mul_assoc, ← hXk, mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, hmove] at h3
      rcases hpow a with h | h
      · rwa [h] at h3
      · rw [h, neg_mulVec, neg_dotProduct, neg_eq_zero] at h3
        exact h3
    have h3 : ∀ b : ℕ, z ⬝ᵥ X *ᵥ (e ^ b *ᵥ u) = 0 := fun b => by
      rcases b with - | b
      · rw [pow_zero, one_mulVec, hB]
      · rw [mulVec_mulVec, ← hXk, pow_succ', mul_assoc, ← mulVec_mulVec, hmove, he, neg_mulVec, hz,
          neg_zero, zero_dotProduct]
    have h4 : ∀ v ∈ insert z (Set.range fun k : ℕ => e ^ k *ᵥ u),
        ∀ w ∈ insert z (Set.range fun k : ℕ => e ^ k *ᵥ u), v ⬝ᵥ X *ᵥ w = 0 := by
      rintro v (rfl | ⟨a, rfl⟩) w (rfl | ⟨b, rfl⟩)
      · exact hform hXs _
      · exact h3 b
      · rw [hmove, hXs, neg_mulVec, neg_dotProduct, dotProduct_comm, h3 a, neg_zero]
      · exact h2 a b
    have h5 : ∀ v w : n → ℂ, v ⬝ᵥ X *ᵥ w = 0 := fun v w => by
      have hv : v ∈ Submodule.span ℂ (insert z (Set.range fun k : ℕ => e ^ k *ᵥ u)) :=
        hspan ▸ Submodule.mem_top
      have hw : w ∈ Submodule.span ℂ (insert z (Set.range fun k : ℕ => e ^ k *ᵥ u)) :=
        hspan ▸ Submodule.mem_top
      induction hv, hw using Submodule.span_induction₂ with
      | mem_mem v w hv hw => exact h4 v hv w hw
      | zero_left w _ => simp
      | zero_right v _ => simp
      | add_left v v' w _ _ _ h h' => rw [add_dotProduct, h, h', add_zero]
      | add_right v w w' _ _ _ h h' => rw [mulVec_add, dotProduct_add, h, h', add_zero]
      | smul_left r v w _ _ h => rw [smul_dotProduct, h, smul_zero]
      | smul_right r v w _ _ h => rw [mulVec_smul, dotProduct_smul, h, smul_zero]
    refine Subtype.ext (Matrix.ext fun i j => ?_)
    have h6 := h5 (Pi.single i 1) (Pi.single j 1)
    rwa [single_one_dotProduct, mulVec_single_one] at h6
  have h := LinearMap.finrank_le_finrank_of_injective hinj
  simpa using h

end FurtherTheory.PrincipalTriple

end
