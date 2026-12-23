/-
The irreducible representation of the moduli algebra.
-/
import Canon.Lemmas.FurtherTheory.AGS.ModuliStar
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The irreducible representation of the moduli algebra

The theorem of Alekseev and Schomerus on the representations of the moduli algebra of a surface of
genus `g` with `m` marked points: for all labels `K₁, …, K_m` of the points the moduli `*`-algebra
has exactly one irreducible `*`-representation, up to unitary equivalence, and it acts on the
invariants of `R^g ⊗ K₁ ⊗ ⋯ ⊗ K_m`, where `R = ⊕ V* ⊗ V` over the irreducible representations `V`.

The symmetry enters through its category of representations, a unitary modular category, in which
`R` is the coend and the invariants are the morphisms from the unit object.

## Main definitions

* `FurtherProofs.IsIrreducibleStarRep π`: the `*`-representation `π` is irreducible.

## Main results

* `FurtherProofs.exists_linearIsometryEquiv_of_matrix`: the matrices have one irreducible
  `*`-representation.
* `FurtherProofs.moduliAlgebra_existsUnique_irreducible`: the theorem.
-/

open scoped InnerProductSpace

namespace FurtherProofs

section

variable {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A `*`-representation on a Hilbert space is irreducible when the space is not zero and has no
closed invariant subspaces but `0` and itself. -/
def IsIrreducibleStarRep (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) : Prop :=
  Nontrivial H ∧ ∀ S : Submodule ℂ H, IsClosed (S : Set H) → (∀ a, ∀ v ∈ S, π a v ∈ S) →
    S = ⊥ ∨ S = ⊤

end

/-- The matrices of size `n ≥ 1` act irreducibly on `ℂⁿ`. -/
theorem isIrreducibleStarRep_matrix {n : ℕ} (hn : n ≠ 0) :
    IsIrreducibleStarRep (StarAlgHomClass.toStarAlgHom
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ))) := by
  have : NeZero n := ⟨hn⟩
  refine ⟨inferInstance, fun S _ hS => or_iff_not_imp_left.2 fun h0 => ?_⟩
  obtain ⟨v, hv, hv0⟩ := S.ne_bot_iff.1 h0
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra h
    exact hv0 (by ext i; exact not_not.1 fun hi => h ⟨i, hi⟩)
  have hb : ∀ j, EuclideanSpace.single j (1 : ℂ) ∈ S := fun j => by
    have h := hS (Matrix.single j i (v i)⁻¹) v hv
    convert h using 1
    ext l
    simp [Matrix.ofLp_toEuclideanCLM, Matrix.single_mulVec, hi, Function.update_apply]
  refine eq_top_iff.2 fun w _ => ?_
  rw [← (EuclideanSpace.basisFun (Fin n) ℂ).sum_repr w]
  exact S.sum_mem fun j _ => S.smul_mem _ (by simpa using hb j)

/-- **Every irreducible `*`-representation of the matrices is the one on `ℂⁿ`.** -/
theorem exists_linearIsometryEquiv_of_matrix {n : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (π : Matrix (Fin n) (Fin n) ℂ →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hπ : IsIrreducibleStarRep π) : ∃ T : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] H,
      ∀ a v, T (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) a v) = π a (T v) := by
  obtain ⟨hH, hirr⟩ := hπ
  obtain ⟨u₀, hu₀⟩ := exists_ne (0 : H)
  have hone : ∑ i, (Matrix.single i i 1 : Matrix (Fin n) (Fin n) ℂ) = 1 := by
    ext i j
    rcases eq_or_ne i j with rfl | h
    · simp [Matrix.sum_apply, Matrix.single_apply]
    · simp only [Matrix.sum_apply, Matrix.one_apply_ne h]
      exact Finset.sum_eq_zero fun l _ => Matrix.single_apply_of_ne _ _ _ _ _ fun e =>
        h (e.1.symm.trans e.2)
  -- a unit vector fixed by a diagonal matrix unit
  obtain ⟨i₀, hi₀⟩ : ∃ i, π (Matrix.single i i 1) u₀ ≠ 0 := by
    by_contra h
    refine hu₀ ?_
    have h1 : π 1 u₀ = u₀ := by simp
    rw [← h1, ← hone, map_sum, sum_apply]
    exact Finset.sum_eq_zero fun i _ => not_not.1 fun hi => h ⟨i, hi⟩
  obtain ⟨v, hv1, hv⟩ : ∃ v : H, ‖v‖ = 1 ∧ π (Matrix.single i₀ i₀ 1) v = v := by
    refine ⟨(‖π (Matrix.single i₀ i₀ 1) u₀‖⁻¹ : ℂ) • π (Matrix.single i₀ i₀ 1) u₀, ?_, ?_⟩
    · rw [norm_smul, norm_inv, Complex.norm_real, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hi₀)]
    · rw [map_smul, ← mul_apply_eq_comp, ← map_mul, Matrix.single_mul_single_same, one_mul]
  let b : Fin n → H := fun i => π (Matrix.single i i₀ 1) v
  have hπb : ∀ a j, π a (b j) = ∑ i, a i j • b i := fun a j => by
    have h : a * Matrix.single j i₀ 1 = ∑ i, a i j • Matrix.single i i₀ 1 := by
      ext l m
      rcases eq_or_ne m i₀ with rfl | h
      · simp [Matrix.sum_apply, Matrix.single_apply]
      · simp [Matrix.sum_apply, Matrix.mul_single_apply_of_ne _ _ _ _ _ h, h.symm]
    show π a (π _ v) = _
    rw [← mul_apply_eq_comp, ← map_mul, h, map_sum, sum_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul]; rfl
  have hb : Orthonormal ℂ b := by
    rw [orthonormal_iff_ite]
    intro i j
    have h : ⟪b i, b j⟫_ℂ = ⟪v, π (Matrix.single i₀ i 1 * Matrix.single j i₀ 1) v⟫_ℂ := by
      show ⟪π _ v, _⟫_ℂ = _
      rw [map_mul, mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_right,
        ← ContinuousLinearMap.star_eq_adjoint, ← map_star, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_single, star_one]
    rw [h]
    split_ifs with hij
    · rw [hij, Matrix.single_mul_single_same, one_mul, hv, inner_self_eq_norm_sq_to_K, hv1]
      simp
    · rw [Matrix.single_mul_single_of_ne _ _ _ _ hij, map_zero, zero_apply, inner_zero_right]
  have htop : ⊤ ≤ Submodule.span ℂ (Set.range b) := by
    have hfin : FiniteDimensional ℂ (Submodule.span ℂ (Set.range b)) :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_range b)
    refine ((hirr _ (Submodule.closed_of_finiteDimensional _) fun a w hw => ?_).resolve_left
      fun h0 => ?_).ge
    · induction hw using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨j, rfl⟩ := hw
        rw [hπb]
        exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
      | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
    · have : v ∈ Submodule.span ℂ (Set.range b) := Submodule.subset_span ⟨i₀, hv⟩
      rw [h0, Submodule.mem_bot] at this
      rw [this, norm_zero] at hv1
      exact zero_ne_one hv1
  let B := OrthonormalBasis.mk hb htop
  refine ⟨B.repr.symm, fun a w => ?_⟩
  rw [← B.sum_repr_symm, ← B.sum_repr_symm, map_sum]
  simp only [map_smul, B, OrthonormalBasis.coe_mk, hπb, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  simp [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, mul_comm]

section ModuliAlgebra

open CategoryTheory Limits MonoidalCategory BraidedCategory TensorCat
open _root_.AGS FurtherTheory.AGS

universe w v u

attribute [local instance 2000] IsMultitensor.toIsLocallyFinite IsMultifusion.toIsMultitensor

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [DaggerCategory C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [IsFusion ℂ C]
  [IsUnitaryBraidedFusion C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [HasFiniteBiproducts C]
  [Finite (TensorCat.SimpleClass C)]
  [∀ X : C, (tensorLeft X).IsLeftAdjoint]

/-- **Representations of the moduli algebra** (Alekseev and Schomerus).

Let `C` be a unitary modular category, `g` a genus and `K₁, …, K_m` labels of marked points, and let
`F = ⊕ V* ⊗ V` be the coend of `C`.  The moduli algebra is a `*`-algebra, with the `*` of the graph
algebra.  If `F^g ⊗ K₁ ⊗ ⋯ ⊗ K_m` has invariants other than `0`, it has an irreducible
`*`-representation on the space of these invariants, for some scalar product, and every irreducible
`*`-representation on a Hilbert space is unitarily equivalent to it.
If there are no invariants the moduli algebra is `0` and has no irreducible representation. -/
theorem moduliAlgebra_existsUnique_irreducible {θ κ : 𝟭 C ≅ 𝟭 C} (h : IsModular ℂ θ)
    (hκ : κ ≪≫ κ = θ.symm) {F : CoendAlgebra C} {g m : ℕ} {K : Fin m → TensorCat.SimpleClass C}
    {M : Monodromy (graphAlgebra F g m).X} (hM : IsBoundaryMonodromy κ F g m M) {𝔸 : Type*}
    [Ring 𝔸] [Algebra ℂ 𝔸] [StarRing 𝔸] {e : (𝟙_ C ⟶ (graphAlgebra F g m).X) →ₗ[ℂ] 𝔸}
    (he : IsCornerMap ℂ (markedProjection ℂ κ F g K M) e)
    {s : ∀ X Y : C, (X ⟶ Y ⊗ (graphAlgebra F g m).X) → (Y ⟶ X ⊗ (graphAlgebra F g m).X)}
    (hs : IsGraphStar κ F g m s) (hes : ∀ x, e (invariantStar s x) = star (e x))
    (hK : Nontrivial (𝟙_ C ⟶ labelSpace F g K)) :
    ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℂ W) (_ : CompleteSpace W)
      (π : 𝔸 →⋆ₐ[ℂ] (W →L[ℂ] W)),
        Nonempty ((𝟙_ C ⟶ labelSpace F g K) ≃ₗ[ℂ] W) ∧ IsIrreducibleStarRep π ∧
          ∀ (H : Type w) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
            (ρ : 𝔸 →⋆ₐ[ℂ] (H →L[ℂ] H)), IsIrreducibleStarRep ρ →
              ∃ T : W ≃ₗᵢ[ℂ] H, ∀ a v, T (π a v) = ρ a (T v) := by
  have := Fintype.ofFinite (TensorCat.SimpleClass C)
  have : Module.Finite ℂ (𝟙_ C ⟶ labelSpace F g K) := IsLocallyFinite.finite_hom _ _
  obtain ⟨φ, hφ⟩ := exists_algEquiv_star h hκ hM he hs hes rfl
  let Φ : 𝔸 ≃⋆ₐ[ℂ]
      Matrix (Fin (Module.finrank ℂ (𝟙_ C ⟶ labelSpace F g K))) (Fin _) ℂ :=
    StarAlgEquiv.ofAlgEquiv φ hφ
  let E := Matrix.toEuclideanCLM
    (n := Fin (Module.finrank ℂ (𝟙_ C ⟶ labelSpace F g K))) (𝕜 := ℂ)
  refine ⟨EuclideanSpace ℂ (Fin (Module.finrank ℂ (𝟙_ C ⟶ labelSpace F g K))),
    inferInstance, inferInstance, inferInstance, (Φ.trans E).toStarAlgHom,
    ⟨LinearEquiv.ofFinrankEq _ _ (by simp)⟩, ?_, fun H _ _ _ ρ hρ => ?_⟩
  · obtain ⟨h0, hirr⟩ := isIrreducibleStarRep_matrix (Module.finrank_pos (R := ℂ)
      (M := (𝟙_ C ⟶ labelSpace F g K))).ne'
    exact ⟨h0, fun S hS hinv => hirr S hS fun a v hv => by
      simpa using hinv (Φ.symm a) v hv⟩
  · obtain ⟨T, hT⟩ := exists_linearIsometryEquiv_of_matrix (ρ.comp Φ.symm.toStarAlgHom)
      ⟨hρ.1, fun S hS hinv => hρ.2 S hS fun a v hv => by simpa using hinv (Φ a) v hv⟩
    exact ⟨T, fun a v => (hT (Φ a) v).trans (by simp)⟩

end ModuliAlgebra

end FurtherProofs
