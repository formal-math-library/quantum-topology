/-
The natural isomorphisms of determinant lines.
-/
import Canon.Lemmas.FurtherNotions.OrientationTransport.CanonicalValue

/-!
# The natural isomorphisms of determinant lines

The natural isomorphism from the determinant line of an operator to that of the stabilised operator
is defined with adapted bases, and so is the canonical isomorphism from the determinant line of a
self-adjoint operator to the real numbers.  Neither depends on the choice of these bases.

## Main results

* `FurtherNotions.OrientationTransport.exists_linearEquiv_isStabilised`: the line of the stabilised
  operator.
* `FurtherNotions.OrientationTransport.exists_linearEquiv_hasCanonicalValue`: the real numbers.
-/

open Module Set
open scoped TensorProduct

noncomputable section

namespace FurtherNotions.OrientationTransport

/-- The determinant of a matrix with a block of zeros. -/
theorem det_eq_mul_of_block {p q : ℕ} (A : Matrix (Fin (p + q)) (Fin (p + q)) ℝ)
    (h : ∀ l i, A (Fin.natAdd p l) (Fin.castAdd q i) = 0) :
    A.det = (Matrix.of fun k i => A (Fin.castAdd q k) (Fin.castAdd q i)).det *
      (Matrix.of fun k i => A (Fin.natAdd p k) (Fin.natAdd p i)).det := by
  rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv A,
    ← Matrix.fromBlocks_toBlocks (A.submatrix finSumFinEquiv finSumFinEquiv),
    show (A.submatrix finSumFinEquiv finSumFinEquiv).toBlocks₂₁ = 0 from Matrix.ext h,
    Matrix.det_fromBlocks_zero₂₁]
  rfl

variable {X 𝓗 : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗] {j T : X →L[ℝ] 𝓗}
  {V : Submodule ℝ 𝓗}

/-- In adapted bases the coordinates of a vector of the kernel. -/
theorem repr_ker_of_isAdapted {p q m : ℕ}
    {ξ : Basis (Fin p) ℝ (LinearMap.ker (T : X →ₗ[ℝ] 𝓗))}
    {f : Basis (Fin m) ℝ (coker T)}
    {b : Basis (Fin (p + q)) ℝ (stabilisedKer T V)} {v : Basis (Fin (q + m)) ℝ V}
    (h : IsAdapted T V ξ f b v) {a : stabilisedKer T V} {x : LinearMap.ker (T : X →ₗ[ℝ] 𝓗)}
    (ha : (a : X × V) = ((x : X), 0)) :
    (∀ i, b.repr a (Fin.castAdd q i) = ξ.repr x i) ∧ ∀ k, b.repr a (Fin.natAdd p k) = 0 := by
  have h1 : a = ∑ i, ξ.repr x i • b (Fin.castAdd q i) := by
    refine Subtype.ext (ha.trans (Eq.trans ?_ (map_sum (stabilisedKer T V).subtype _ _).symm))
    simp only [map_smul, Submodule.subtype_apply, h.1]
    have h2 := congrArg (LinearMap.inl ℝ X V ∘ₗ Submodule.subtype _) (ξ.sum_repr x)
    simp only [map_sum, map_smul] at h2
    exact h2.symm
  rw [h1]
  constructor
  · intro i
    simp [Finsupp.single_apply]
  · intro k
    simp only [map_sum, map_smul, Basis.repr_self, Finsupp.coe_finsetSum, Finset.sum_apply,
      Finsupp.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Finsupp.single_eq_of_ne (by simp [Fin.ext_iff]; omega), mul_zero]

/-- In adapted bases the coordinates of the second part of a vector of the kernel of the stabilised
operator. -/
theorem repr_snd_of_isAdapted {p q m : ℕ}
    {ξ : Basis (Fin p) ℝ (LinearMap.ker (T : X →ₗ[ℝ] 𝓗))}
    {f : Basis (Fin m) ℝ (coker T)}
    {b : Basis (Fin (p + q)) ℝ (stabilisedKer T V)} {v : Basis (Fin (q + m)) ℝ V}
    (h : IsAdapted T V ξ f b v) (a : stabilisedKer T V) :
    (∀ k, v.repr (a : X × V).2 (Fin.castAdd m k) = b.repr a (Fin.natAdd p k)) ∧
      ∀ i, v.repr (a : X × V).2 (Fin.natAdd q i) = 0 := by
  have h1 : (a : X × V).2 = ∑ k, b.repr a (Fin.natAdd p k) • v (Fin.castAdd m k) := by
    have h2 := congrArg (LinearMap.snd ℝ X V ∘ₗ (stabilisedKer T V).subtype) (b.sum_repr a)
    rw [map_sum, Fin.sum_univ_add] at h2
    refine h2.symm.trans ?_
    simp only [map_smul, LinearMap.comp_apply, Submodule.subtype_apply, h.1, h.2.1,
      LinearMap.snd_apply, smul_zero, Finset.sum_const_zero, zero_add]
  rw [h1]
  constructor
  · intro k
    simp [Finsupp.single_apply]
  · intro i
    simp only [map_sum, map_smul, Basis.repr_self, Finsupp.coe_finsetSum, Finset.sum_apply,
      Finsupp.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Finsupp.single_eq_of_ne (by simp [Fin.ext_iff]; omega), mul_zero]

/-- The determinants of the changes between adapted bases. -/
theorem IsAdapted.det_mul_det {p q m : ℕ}
    {ξ ξ' : Basis (Fin p) ℝ (LinearMap.ker (T : X →ₗ[ℝ] 𝓗))}
    {f f' : Basis (Fin m) ℝ (coker T)}
    {b b' : Basis (Fin (p + q)) ℝ (stabilisedKer T V)} {v v' : Basis (Fin (q + m)) ℝ V}
    (h : IsAdapted T V ξ f b v) (h' : IsAdapted T V ξ' f' b' v') :
    b.det b' * f.det f' = ξ.det ξ' * v.det v' := by
  have h1 := fun i => repr_ker_of_isAdapted h (h'.1 i)
  have h2 := fun k => repr_snd_of_isAdapted h (b' (Fin.natAdd p k))
  rw [Basis.det_apply, Basis.det_apply, Basis.det_apply, Basis.det_apply,
    det_eq_mul_of_block (b.toMatrix b') fun l i => (h1 i).2 l,
    det_eq_mul_of_block (v.toMatrix v') fun l i => by
      rw [Basis.toMatrix_apply, h'.2.1]
      exact (h2 i).2 l, mul_assoc]
  congr 1
  · congr 1
    ext k i
    exact (h1 i).1 k
  · congr 2
    · ext k i
      refine ((h2 i).1 k).symm.trans ?_
      rw [← h'.2.1]
      rfl
    · ext k i
      refine Eq.trans ?_ (repr_natAdd_of_isAdapted h _ k).symm
      rw [h'.2.2]
      rfl

/-- Bases of two spaces identify the line `det A ⊗ (det B)^*` with the real numbers. -/
theorem exists_linearEquiv_gen {A B : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup B]
    [Module ℝ B] {m n : ℕ} (a : Basis (Fin m) ℝ A) (b : Basis (Fin n) ℝ B) :
    ∃ L : ℝ ≃ₗ[ℝ] detLine ℝ A ⊗[ℝ] Dual ℝ (detLine ℝ B), ∀ c, L c = c • gen a b :=
  ⟨LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℝ _ (gen a b))
    ⟨fun _ _ h => (smul_gen_inj a b).1 h, exists_smul_gen_eq a b⟩, fun _ => rfl⟩

/-- A linear map which respects one pair of adapted bases gives the natural isomorphism. -/
theorem IsAdapted.apply_eq {p q m : ℕ} {ξ : Basis (Fin p) ℝ (LinearMap.ker (T : X →ₗ[ℝ] 𝓗))}
    {f : Basis (Fin m) ℝ (coker T)}
    {b : Basis (Fin (p + q)) ℝ (stabilisedKer T V)} {v : Basis (Fin (q + m)) ℝ V}
    (h : IsAdapted T V ξ f b v)
    {L : OperatorLine T →ₗ[ℝ] detLine ℝ (stabilisedKer T V) ⊗[ℝ] Dual ℝ (detLine ℝ V)}
    (hL : L (gen ξ f) = (-1 : ℝ) ^ ((m + (q + m)) * (m + (q + m) + 1) / 2) • gen b v)
    {s : OperatorLine T} {s' : detLine ℝ (stabilisedKer T V) ⊗[ℝ] Dual ℝ (detLine ℝ V)}
    (hs : IsStabilised T V s s') : L s = s' := by
  obtain ⟨p', q', m', ξ', f', b', v', c, had, rfl, rfl⟩ := hs
  obtain rfl : p' = p := (finrank_eq_of_basis ξ').symm.trans (finrank_eq_of_basis ξ)
  obtain rfl : m' = m := (finrank_eq_of_basis f').symm.trans (finrank_eq_of_basis f)
  obtain rfl : q' = q := Nat.add_right_cancel
    ((finrank_eq_of_basis v').symm.trans (finrank_eq_of_basis v))
  have h1 : ξ.det ξ' * f'.det f = b.det b' * v'.det v := by
    have h2 := h.det_mul_det had
    have h3 : f.det f' * f'.det f = 1 := by rw [Basis.det_mul_det, Basis.det_self]
    have h4 : v.det v' * v'.det v = 1 := by rw [Basis.det_mul_det, Basis.det_self]
    linear_combination (-f'.det f * v'.det v) * h2 - ξ.det ξ' * f'.det f * h4 +
      b.det b' * v'.det v * h3
  rw [map_smul, gen_eq_smul ξ ξ' f f', map_smul, hL, gen_eq_smul b b' v v', h1, smul_smul,
    smul_smul, smul_smul]
  congr 1
  ring

/-- The determinant line of an operator with closed range and a kernel of finite dimension is
naturally isomorphic to that of the stabilised operator. -/
theorem exists_linearEquiv_isStabilised [FiniteDimensional ℝ V]
    (hker : FiniteDimensional ℝ (LinearMap.ker (T : X →ₗ[ℝ] 𝓗)))
    (hT : IsClosed (LinearMap.range (T : X →ₗ[ℝ] 𝓗) : Set 𝓗))
    (hV : Function.Surjective (stabilised T V)) :
    ∃ L : OperatorLine T ≃ₗ[ℝ] detLine ℝ (stabilisedKer T V) ⊗[ℝ] Dual ℝ (detLine ℝ V),
      ∀ s s', IsStabilised T V s s' ↔ L s = s' := by
  have hcoker : FiniteDimensional ℝ (coker T) :=
    Module.Finite.of_surjective _ (surjective_projection_coker hV)
  set ξ := finBasis ℝ (LinearMap.ker (T : X →ₗ[ℝ] 𝓗))
  set f := finBasis ℝ (coker T)
  obtain ⟨q, b, v, had⟩ := exists_isAdapted_of_bases hT hV ξ f
  obtain ⟨K, hK⟩ := exists_linearEquiv_gen ξ f
  obtain ⟨K', hK'⟩ := exists_linearEquiv_gen b v
  set σ : ℝ := (-1) ^ ((finrank ℝ (coker T) + (q + finrank ℝ (coker T))) *
    (finrank ℝ (coker T) + (q + finrank ℝ (coker T)) + 1) / 2) with hσ
  let L := K.symm ≪≫ₗ LinearEquiv.smulOfNeZero ℝ ℝ σ (by simp [hσ]) ≪≫ₗ K'
  have hL : ∀ c : ℝ, L (c • gen ξ f) = (c * σ) • gen b v := fun c => by
    rw [← hK]
    simp [L, hK', mul_comm]
  refine ⟨L, fun s s' => ⟨fun hs => had.apply_eq (L := L) ?_ hs, ?_⟩⟩
  · have h1 := hL 1
    rwa [one_smul, one_mul] at h1
  · rintro rfl
    obtain ⟨c, rfl⟩ := exists_smul_gen_eq ξ f s
    exact ⟨_, q, _, ξ, f, b, v, c, had, rfl, hL c⟩

/-- The determinant line of a self-adjoint Fredholm operator is canonically isomorphic to the real
numbers. -/
theorem exists_linearEquiv_hasCanonicalValue (h : IsSelfAdjointFredholm j T) :
    ∃ L : OperatorLine T ≃ₗ[ℝ] ℝ, ∀ s r, HasCanonicalValue j T s r ↔ L s = r := by
  obtain ⟨M, hM⟩ := h.exists_equiv_coker
  have := h.finiteDimensional_ker
  obtain ⟨p, ⟨ξ⟩⟩ : ∃ p, Nonempty (Basis (Fin p) ℝ (LinearMap.ker (T : X →ₗ[ℝ] 𝓗))) :=
    ⟨_, ⟨finBasis ℝ _⟩⟩
  obtain ⟨K, hK⟩ := exists_linearEquiv_gen ξ (ξ.map M)
  set σ : ℝ := (-1) ^ (p * (p + 1) / 2) with hσ
  let L := K.symm ≪≫ₗ LinearEquiv.smulOfNeZero ℝ ℝ σ (by simp [hσ])
  have hL : ∀ c : ℝ, L (c • gen ξ (ξ.map M)) = c * σ := fun c => by
    rw [← hK]
    simp [L, mul_comm]
  refine ⟨L, fun s r => ⟨?_, ?_⟩⟩
  · rintro ⟨p', ξ', f', c, hf', rfl, rfl⟩
    obtain rfl : p' = p := (finrank_eq_of_basis ξ').symm.trans (finrank_eq_of_basis ξ)
    have h1 : f' = ξ'.map M := Basis.eq_of_apply_eq fun i => Subtype.ext (by
      rw [hf', Basis.map_apply, hM])
    have h2 : (ξ'.map M).det (ξ.map M) = ξ'.det ξ := by
      rw [Basis.det_map]
      congr 1
      ext i
      simp
    rw [h1, gen_eq_smul ξ ξ' (ξ.map M) (ξ'.map M), h2, Basis.det_mul_det, Basis.det_self, one_smul,
      hL]
  · rintro rfl
    obtain ⟨c, rfl⟩ := exists_smul_gen_eq ξ (ξ.map M) s
    exact ⟨p, ξ, ξ.map M, c, fun i => by rw [Basis.map_apply, hM], rfl, hL c⟩

end FurtherNotions.OrientationTransport
