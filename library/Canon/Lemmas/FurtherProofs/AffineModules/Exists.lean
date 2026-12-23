/-
The data of the affine algebra of a simple Lie algebra.
-/
import Canon.Lemmas.Lie.BasisRootBase
import Canon.Lemmas.Lie.HighestWeightCharacter.WeylFormula
import Canon.Lemmas.LieAlgebra.Classification.ExistsBasis
import Canon.Lemmas.FurtherProofs.AffineModules.Datum
import Canon.Lemmas.RootSystem.HighestLong
import Canon.Lemmas.Tilting.Linkage.Separation

/-!
# The affine data of a simple Lie algebra

Let `b` be a base of the roots of a simple complex Lie algebra with respect to a Cartan subalgebra
`H`, and `C` the Cartan datum of finite type with the Cartan matrix of `b`.  The Chevalley
generators of the simple roots, root vectors of the highest root and of its negative, and the
invariant form with the value `1` at them are the data of an affine algebra.  Their comarks are
those of `C`, and the long roots have square length `2` in the form.

## Main results

* `LieAlgebra.AffineDatum.exists_of_base`: the data.
* `QuantumGroup.CartanDatum.IsFiniteType.natCast_mem_levelWeights_iff`: the weights of level `K`.
-/

noncomputable section

open LieModule Module QuantumGroup

namespace QuantumGroup.CartanDatum

variable {I : Type*} [Fintype I] {C : CartanDatum I}

/-- The dominant weights of level `K` in terms of the comarks. -/
theorem IsFiniteType.natCast_mem_levelWeights_iff [DecidableEq I] (hC : C.IsFiniteType)
    (hI : C.IsIndecomposable) {K : ℕ} (w : I → ℕ) :
    (fun i => (w i : ℤ)) ∈ C.levelWeights K ↔ ∑ i, C.comark i * w i ≤ K := by
  rw [C.mem_levelWeights_iff, C.corootPairing_highestRoot_eq_sum_comark]
  refine ⟨fun h => by exact_mod_cast h.2.2.2, fun h => ⟨hC, hI, fun i => Int.natCast_nonneg _, ?_⟩⟩
  exact_mod_cast h

/-- The square length of the highest root is a multiple of that of each simple root. -/
theorem IsFiniteType.exists_rootNorm_highestRoot_eq_mul (hC : C.IsFiniteType)
    (hI : C.IsIndecomposable) :
    ∃ r : I → ℕ, (∀ i, 0 < r i) ∧ ∀ i, C.rootNorm C.highestRoot = 2 * (r i * C.d i : ℕ) := by
  classical
  obtain ⟨k, hk⟩ := C.exists_rootNorm_eq_of_mem_roots (hC.isGreatest_highestRoot hI).1
  have hle : ∀ i, C.d i ≤ C.d k := fun i => by
    have h := hC.rootNorm_le_rootNorm_highestRoot C hI (C.single_mem_roots i)
    rw [hk, C.rootNorm_single] at h
    omega
  have hdvd : ∀ i, C.d i ∣ C.d k := fun i =>
    (hC.d_dvd_or_dvd hI i k).elim id fun h =>
      dvd_of_eq (le_antisymm (hle i) (Nat.le_of_dvd (C.d_pos i) h))
  refine ⟨fun i => C.d k / C.d i, fun i => Nat.div_pos (hle i) (C.d_pos i), fun i => ?_⟩
  rw [hk, Nat.div_mul_cancel (hdvd i)]

end QuantumGroup.CartanDatum

namespace LieAlgebra.IsKilling

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [IsKilling ℂ L] [FiniteDimensional ℂ L]
  {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra] [IsTriangularizable ℂ H L]
  {b : (rootSystem H).Base} {ι : Type*} [Fintype ι] {e : ι ≃ ↥b.support} {C : CartanDatum ι}
  {ω : (ι → ℤ) →+ Dual ℂ H}

/-- The coroot of a root of the datum. -/
theorem weightHom_coroot (hω : ∀ y i, ω y ((rootSystem H).coroot (e i : H.root)) = y i)
    (hA : ∀ i j, (rootSystem H).pairing (e j : H.root) (e i : H.root) = (C.cartan i j : ℂ))
    {β : ι → ℤ} (hβ : β ∈ C.roots) :
    ∀ {α : H.root}, ω (C.toWeight β) = (rootSystem H).root α →
      ∀ y, ω y ((rootSystem H).coroot α) = C.corootPairing β y := by
  classical
  refine C.roots_induction (P := fun β => ∀ {α : H.root}, ω (C.toWeight β) = (rootSystem H).root α →
      ∀ y, ω y ((rootSystem H).coroot α) = C.corootPairing β y) (fun i α hα y => ?_)
    (fun i β hβ ih α hα y => ?_) hβ
  · rw [CartanDatum.toWeight_single, weightHom_simpleRoot hω hA] at hα
    rw [← (rootSystem H).root.injective hα, hω, C.corootPairing_single_left]
  · obtain ⟨α', hα'⟩ := exists_root_eq_weightHom hω hA hβ
    rw [CartanDatum.toWeight_rootReflection, weightHom_simpleReflection hω hA, hα',
      ← RootPairing.root_reflectionPerm] at hα
    rw [← (rootSystem H).root.injective hα, RootPairing.coroot_reflectionPerm]
    have h := ih hα' (C.simpleReflection i y)
    rw [weightHom_simpleReflection hω hA, RootPairing.reflection_apply, LinearMap.sub_apply,
      LinearMap.smul_apply] at h
    rw [CartanDatum.corootPairing, C.form_rootReflection, C.rootNorm_rootReflection,
      RootPairing.coreflection_apply, map_sub, map_smul]
    refine Eq.trans ?_ h
    rw [smul_eq_mul, smul_eq_mul, mul_comm]
    rfl

omit [Fintype ι] in
/-- Chevalley generators numbered by `ι`, with the simple coroots and the matrix of the datum. -/
theorem exists_basis_of_base [Finite ι]
    (hA : ∀ i j, (rootSystem H).pairing (e j : H.root) (e i : H.root) = (C.cartan i j : ℂ)) :
    ∃ B : LieAlgebra.Basis ι H, (∀ i j, B.A i j = C.cartan j i) ∧
      ∀ i, B.h i = ((rootSystem H).coroot (e i : H.root) : H) := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨B, hB, hh⟩ := exists_basis_cartanMatrix_coroot b
  refine ⟨{ A := B.A.submatrix e e
            h := B.h ∘ e
            e := B.e ∘ e
            f := B.f ∘ e
            cartan_eq_lieSpan := by rw [e.surjective.range_comp]; exact B.cartan_eq_lieSpan
            span_ef := by
              rw [e.surjective.range_comp, e.surjective.range_comp]
              exact B.span_ef
            linInd := B.linInd.comp e e.injective
            nondegen := Matrix.nondegenerate_iff_det_ne_zero.2
              ((Matrix.det_submatrix_equiv_self e B.A).trans_ne B.nondegen.det_ne_zero)
            sl2 := fun i => B.sl2 (e i)
            lie_h_h := fun i j => B.lie_h_h (e i) (e j)
            lie_h_e := fun i j => B.lie_h_e (e i) (e j)
            lie_h_f := fun i j => B.lie_h_f (e i) (e j)
            lie_e_f_ne := fun i j hij => B.lie_e_f_ne _ _ (e.injective.ne hij) },
    fun i j => Int.cast_injective (α := ℂ) ?_, fun i => hh (e i)⟩
  rw [← hA j i]
  exact (congrArg (fun M => ((M (e i) (e j) : ℤ) : ℂ)) hB).trans
    (b.algebraMap_cartanMatrixIn_apply ℤ (e i) (e j))

/-- The coroot of the highest root in terms of the comarks. -/
theorem coroot_eq_sum_comark [DecidableEq ι]
    (hω : ∀ y i, ω y ((rootSystem H).coroot (e i : H.root)) = y i)
    (hA : ∀ i j, (rootSystem H).pairing (e j : H.root) (e i : H.root) = (C.cartan i j : ℂ))
    (hθ : C.highestRoot ∈ C.roots) {α : H.root}
    (hα : ω (C.toWeight C.highestRoot) = (rootSystem H).root α) :
    (rootSystem H).coroot α = ∑ i, C.comark i • (rootSystem H).coroot (e i : H.root) := by
  have h : Dual.eval ℂ H ((rootSystem H).coroot α) =
      Dual.eval ℂ H (∑ i, C.comark i • (rootSystem H).coroot (e i : H.root)) := by
    refine b.toWeightBasis.ext fun j => ?_
    obtain ⟨i, rfl⟩ := e.surjective j
    rw [RootPairing.Base.toWeightBasis_apply, ← weightHom_simpleRoot hω hA, Dual.eval_apply,
      Dual.eval_apply, weightHom_coroot hω hA hθ hα, C.corootPairing_highestRoot_eq_sum_comark,
      map_sum, Int.cast_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_nsmul, hω, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
  exact eval_apply_injective ℂ h

omit [IsKilling ℂ L] [FiniteDimensional ℂ L] [H.IsCartanSubalgebra] [IsTriangularizable ℂ H L] in
/-- The values of an invariant form on the Chevalley generators, when the coroot of the highest root
represents the highest root. -/
theorem two_mul_d_mul_apply_f_e [DecidableEq ι] {B : LieAlgebra.Basis ι H}
    (hB : ∀ i j, B.A i j = C.cartan j i) (hC : C.IsFiniteType) (hI : C.IsIndecomposable)
    {κ : LinearMap.BilinForm ℂ L} (hκ : κ.lieInvariant L) (hs : ∀ x y, κ x y = κ y x)
    (hθ : ∀ j, κ (∑ i, C.comark i • B.h i) (B.h j) = C.toWeight C.highestRoot j) (i : ι) :
    2 * (C.d i : ℂ) * κ (B.f i) (B.e i) = C.rootNorm C.highestRoot := by
  have hh : ∀ i j, κ (B.h i) (B.h j) = C.cartan j i * κ (B.f i) (B.e i) := fun i j => by
    rw [← hB, ← B.baseSupp_apply_h']
    exact B.apply_h_of_lieInvariant hκ i (B.h' j)
  have hd : ∀ i j, (C.d i : ℂ) * C.cartan i j = C.d j * C.cartan j i := fun i j => by
    exact_mod_cast C.symm i j
  have hconst : ∀ j, C.d j * κ (B.f j) (B.e j) = C.d i * κ (B.f i) (B.e i) := by
    classical
    have h := hI.2 {j | C.d j * κ (B.f j) (B.e j) = C.d i * κ (B.f i) (B.e i)} ⟨i, by simp⟩
      fun j hj k hk => by
        by_contra h0
        refine hk (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
        rw [← (Finset.mem_filter.1 hj).2]
        refine mul_right_cancel₀ (Int.cast_ne_zero.2 h0 : (C.cartan j k : ℂ) ≠ 0) ?_
        have h1 := hs (B.h j) (B.h k)
        rw [hh, hh] at h1
        linear_combination -(C.d k : ℂ) * h1 - κ (B.f j) (B.e j) * hd j k
    exact fun j => by simpa using h.ge (Finset.mem_univ j)
  obtain ⟨j, hj⟩ : ∃ j, C.toWeight C.highestRoot j ≠ 0 := by
    by_contra! h
    have h0 := C.rootNorm_pos_of_mem_roots (hC.isGreatest_highestRoot hI).1
    rw [CartanDatum.rootNorm, show C.toWeight C.highestRoot = 0 from funext h,
      C.form_zero_right] at h0
    exact h0.false
  refine mul_right_cancel₀ (Int.cast_ne_zero.2 hj : (C.toWeight C.highestRoot j : ℂ) ≠ 0) ?_
  conv_rhs => rw [← hθ, map_sum, LinearMap.sum_apply, Finset.mul_sum]
  rw [C.toWeight_apply, Int.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : (C.comark k : ℂ) * C.rootNorm C.highestRoot = C.highestRoot k * (2 * C.d k) := by
    exact_mod_cast C.comark_mul_rootNorm k
  rw [map_nsmul, LinearMap.smul_apply, hh, nsmul_eq_mul]
  push_cast
  linear_combination -(C.cartan j k * κ (B.f k) (B.e k) : ℂ) * h1 -
    2 * (C.highestRoot k * C.cartan j k : ℂ) * hconst k

/-- The weights of Chevalley generators with the simple coroots are the simple roots. -/
theorem baseSupp_eq_root {B : LieAlgebra.Basis ι H}
    (hA : ∀ i j, (rootSystem H).pairing (e j : H.root) (e i : H.root) = (C.cartan i j : ℂ))
    (hB : ∀ i j, B.A i j = C.cartan j i)
    (hh : ∀ i, B.h i = ((rootSystem H).coroot (e i : H.root) : H)) (i : ι) :
    B.baseSupp i = (rootSystem H).root (e i : H.root) :=
  dual_ext_simpleCoroots e fun j => by
    rw [← show B.h' j = (rootSystem H).coroot (e j : H.root) from Subtype.ext (hh j),
      B.baseSupp_apply_h', hB, ← hA]
    rw [show B.h' j = (rootSystem H).coroot (e j : H.root) from Subtype.ext (hh j)]
    rfl

/-- The square lengths of the roots in a form whose values on the Chevalley generators are those of
the symmetrizers. -/
theorem dualForm_weightHom_self {B : LieAlgebra.Basis ι H}
    (hω : ∀ y i, ω y ((rootSystem H).coroot (e i : H.root)) = y i)
    (hA : ∀ i j, (rootSystem H).pairing (e j : H.root) (e i : H.root) = (C.cartan i j : ℂ))
    (hB : ∀ i j, B.A i j = C.cartan j i)
    (hh : ∀ i, B.h i = ((rootSystem H).coroot (e i : H.root) : H))
    {κ : LinearMap.BilinForm ℂ L} (hκ : κ.lieInvariant L) {N : ℂ} (hN : N ≠ 0)
    (hd : ∀ i, 2 * (C.d i : ℂ) * κ (B.f i) (B.e i) = N) (β : ι → ℤ) :
    N * H.dualForm κ (ω (C.toWeight β)) (ω (C.toWeight β)) = 2 * C.rootNorm β := by
  have h0 : ∀ i, κ (B.f i) (B.e i) ≠ 0 := fun i h => hN (by rw [← hd i, h, mul_zero])
  rw [weightHom_toWeight hω hA, CartanDatum.rootNorm, CartanDatum.form]
  simp only [← baseSupp_eq_root hA hB hh, map_sum, LinearMap.sum_apply, map_zsmul,
    LinearMap.smul_apply, B.dualForm_baseSupp_of_lieInvariant hκ h0, hB, Finset.mul_sum]
  rw [Int.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [C.toWeight_apply]
  push_cast
  simp only [zsmul_eq_mul, ← hd i, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  field_simp [h0 i]

/-- A form is normalised when its values on the Chevalley generators are those of the symmetrizers,
in which the highest root has square length `2`. -/
theorem isLongRootNormalized_of_apply_f_e [IsSimple ℂ L] {B : LieAlgebra.Basis ι H}
    (hω : ∀ y i, ω y ((rootSystem H).coroot (e i : H.root)) = y i)
    (hA : ∀ i j, (rootSystem H).pairing (e j : H.root) (e i : H.root) = (C.cartan i j : ℂ))
    (hB : ∀ i j, B.A i j = C.cartan j i)
    (hh : ∀ i, B.h i = ((rootSystem H).coroot (e i : H.root) : H))
    (hC : C.IsFiniteType) (hI : C.IsIndecomposable)
    {κ : LinearMap.BilinForm ℂ L} (hκ : κ.lieInvariant L) (hs : κ.IsSymm)
    (hd : ∀ i, 2 * (C.d i : ℂ) * κ (B.f i) (B.e i) = C.rootNorm C.highestRoot) :
    H.IsLongRootNormalized κ := by
  classical
  refine ⟨inferInstance, inferInstance, hs, hκ, fun J hJ β hβ hmax => ?_⟩
  have hθ := (hC.isGreatest_highestRoot hI).1
  have hθ0 := C.rootNorm_pos_of_mem_roots hθ
  have hN : (C.rootNorm C.highestRoot : ℂ) ≠ 0 := Int.cast_ne_zero.2 hθ0.ne'
  have hform := dualForm_weightHom_self hω hA hB hh hκ hN hd
  -- the form `β` is a root
  obtain ⟨hβ0, x, -, hx0, hx⟩ := hβ
  obtain ⟨δ, hδ, hδβ⟩ : ∃ δ ∈ C.roots, ω (C.toWeight δ) = β := by
    let w : Weight ℂ H L := ⟨β, fun h => hx0 (by
      have h1 := weightSpace_le_genWeightSpace L β ((mem_weightSpace _ _).2 hx)
      rw [h] at h1
      exact (LieSubmodule.mem_bot _).1 h1)⟩
    have hw : w.IsNonZero := fun h => hβ0 (LinearMap.ext fun y => congrFun h y)
    obtain ⟨δ, hδ, -⟩ := exists_toWeight_eq_root hω hA ⟨w, by simpa using hw⟩
    exact ⟨δ, mem_roots_of_weightHom_eq hω hA hδ, hδ⟩
  -- the highest root is a root
  obtain ⟨α, hα⟩ := exists_root_eq_weightHom hω hA hθ
  have hJ' : J = ⊤ := (IsSimple.eq_bot_or_eq_top J).resolve_left fun h => by
    subst h
    exact hJ.non_abelian (by infer_instance)
  obtain ⟨y, hy, hy0⟩ := (α : Weight ℂ H L).exists_ne_zero
  have hαJ : H.IsRootOf J (ω (C.toWeight C.highestRoot)) :=
    ⟨hα ▸ (rootSystem H).ne_zero α, y, hJ' ▸ LieSubmodule.mem_top y, hy0, fun h => by
      rw [hα]
      exact lie_eq_smul_of_mem_rootSpace hy h⟩
  obtain ⟨r, hr, h⟩ := hmax _ hαJ
  have h1 := hform C.highestRoot
  have h2 := hform δ
  rw [hδβ] at h2
  have h3 : (C.rootNorm C.highestRoot : ℚ) = r * C.rootNorm δ := by
    have h4 : (C.rootNorm C.highestRoot : ℂ) = r * C.rootNorm δ := by
      rw [h] at h1
      linear_combination (r : ℂ) * h2 / 2 - h1 / 2
    exact_mod_cast h4
  have h5 : C.rootNorm δ = C.rootNorm C.highestRoot := by
    refine le_antisymm (hC.rootNorm_le_rootNorm_highestRoot C hI hδ) ?_
    have h6 : (0 : ℚ) < C.rootNorm δ := by exact_mod_cast C.rootNorm_pos_of_mem_roots hδ
    have h7 : (C.rootNorm C.highestRoot : ℚ) ≤ C.rootNorm δ := by nlinarith
    exact_mod_cast h7
  rw [h5] at h2
  exact mul_left_cancel₀ hN (h2.trans (mul_comm _ _))

/-- The sum of a simple root and the highest root is not a weight. -/
theorem coe_ne_root_add_highestRoot {w : Weight ℂ H L}
    (hω : ∀ y i, ω y ((rootSystem H).coroot (e i : H.root)) = y i)
    (hA : ∀ i j, (rootSystem H).pairing (e j : H.root) (e i : H.root) = (C.cartan i j : ℂ))
    (hC : C.IsFiniteType) (hI : C.IsIndecomposable) {α : H.root}
    (hα : ω (C.toWeight C.highestRoot) = (rootSystem H).root α) (i : ι) :
    (w : H → ℂ) ≠ ((e i : H.root) : Weight ℂ H L) + (α : Weight ℂ H L) := by
  classical
  intro hw
  have hsum : ω (C.toWeight (Pi.single i 1 + C.highestRoot)) = Weight.toLinear ℂ H L w := by
    rw [C.toWeight_add, map_add, hα, CartanDatum.toWeight_single, weightHom_simpleRoot hω hA]
    exact LinearMap.ext fun y => (congrFun hw y).symm
  have hpos : ¬ (Pi.single i 1 + C.highestRoot ≤ C.highestRoot) := fun h => by
    have := h i
    simp at this
  have hw0 : w.IsNonZero := fun h => by
    have h0 : Weight.toLinear ℂ H L w = ω (C.toWeight 0) := by
      rw [C.toWeight_zero, map_zero]
      exact LinearMap.ext fun y => congrFun h y
    have h1 : Pi.single i 1 + C.highestRoot = 0 :=
      weightHom_toWeight_injective hω hA (hsum.trans h0)
    exact hpos (h1.le.trans C.highestRoot_nonneg)
  exact hpos ((hC.isGreatest_highestRoot hI).2
    (mem_roots_of_weightHom_eq hω hA (α := ⟨w, by simpa using hw0⟩) hsum))

end LieAlgebra.IsKilling

namespace LieAlgebra.AffineDatum

open IsKilling

/-- **The affine data of a simple Lie algebra**: Chevalley generators of a base with the Cartan
matrix of `C` have an affine algebra, with the comarks of `C`, and the long roots have square length
`2` in its form. -/
theorem exists_of_base {L : Type*} [LieRing L] [LieAlgebra ℂ L] [IsKilling ℂ L] [IsSimple ℂ L]
    [FiniteDimensional ℂ L] (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra]
    [IsTriangularizable ℂ H L] (b : (rootSystem H).Base) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : CartanDatum ι) (hC : C.IsFiniteType) (hI : C.IsIndecomposable) (e : ι ≃ b.support)
    (he : ∀ i j, (rootSystem H).pairing (e j : H.root) (e i : H.root) = (C.cartan i j : ℂ)) :
    ∃ D : AffineDatum ι L, D.cartan = H ∧
      (∀ i, D.gen.h i = ((rootSystem H).coroot (e i : H.root) : H)) ∧
      (∀ i, D.gen.e i ∈ rootSpace H (((e i : H.root) : Weight ℂ H L) : H → ℂ)) ∧
      (∀ i, D.gen.f i ∈ rootSpace H (-(((e i : H.root) : Weight ℂ H L) : H → ℂ))) ∧
      (∀ i j, D.gen.A i j = C.cartan j i) ∧ D.comark = C.comark ∧
      H.IsLongRootNormalized D.form := by
  obtain ⟨ω, hω⟩ := exists_weightHom H e
  obtain ⟨B, hB, hh⟩ := exists_basis_of_base (e := e) he
  have hθ := (hC.isGreatest_highestRoot hI).1
  obtain ⟨α, hα⟩ := exists_root_eq_weightHom hω he hθ
  have hα0 : (α : Weight ℂ H L).IsNonZero := (Finset.mem_filter.1 α.2).2
  obtain ⟨h, E, F, hsl, hE, hF⟩ := exists_isSl2Triple_of_weight_isNonZero hα0
  obtain rfl := hsl.h_eq_coroot hα0 hE hF
  -- the generators are root vectors
  have hbase := baseSupp_eq_root he hB hh
  have hBe : ∀ i, B.e i ∈ rootSpace H (((e i : H.root) : Weight ℂ H L) : H → ℂ) := fun i =>
    weightSpace_le_genWeightSpace L _ ((mem_weightSpace _ _).2 fun x => by
      rw [← B.baseSupp_apply_smul_e, hbase]
      rfl)
  have hBf : ∀ i, B.f i ∈ rootSpace H (-(((e i : H.root) : Weight ℂ H L) : H → ℂ)) := fun i =>
    weightSpace_le_genWeightSpace L _ ((mem_weightSpace _ _).2 fun x => by
      rw [Pi.neg_apply, neg_smul, eq_neg_iff_add_eq_zero, ← neg_eq_iff_add_eq_zero,
        ← B.baseSupp_apply_smul_f, hbase]
      rfl)
  -- the form
  have hEF : killingForm ℂ L E F ≠ 0 := fun h0 => by
    have h1 := lie_eq_killingForm_smul_of_mem_rootSpace_of_mem_rootSpace_neg hE hF
    rw [h0, zero_smul, hsl.lie_e_f] at h1
    exact hsl.h_ne_zero h1
  obtain ⟨κ, hκ⟩ : ∃ κ : LinearMap.BilinForm ℂ L, κ = (killingForm ℂ L E F)⁻¹ • killingForm ℂ L :=
    ⟨_, rfl⟩
  have hκ1 : κ E F = 1 := by
    rw [hκ, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hEF]
  have hκs : ∀ x y, κ x y = κ y x := fun x y => by
    rw [hκ]
    simp only [LinearMap.smul_apply, LieModule.traceForm_comm ℂ L L x y]
  have hκi : κ.lieInvariant L := fun x y z => by
    rw [hκ]
    simp only [LinearMap.smul_apply, LieModule.traceForm_lieInvariant ℂ L L x y z, smul_neg]
  have hcor : (coroot (α : Weight ℂ H L) : L) = ∑ i, C.comark i • B.h i := by
    have h1 := congrArg (Subtype.val : H → L) (coroot_eq_sum_comark hω he hθ hα)
    rw [rootSystem_coroot_apply] at h1
    rw [h1]
    simp [hh]
  have hαh : ∀ i, (α : Weight ℂ H L) (B.h' i) = C.toWeight C.highestRoot i := fun i => by
    rw [← hω, hα, show B.h' i = (rootSystem H).coroot (e i : H.root) from Subtype.ext (hh i)]
    rfl
  have hhE : ∀ i, ⁅B.h i, E⁆ = C.toWeight C.highestRoot i • E := fun i => by
    rw [← Int.cast_smul_eq_zsmul ℂ, ← hαh]
    exact lie_eq_smul_of_mem_rootSpace hE (B.h' i)
  have hhF : ∀ i, ⁅B.h i, F⁆ = -(C.toWeight C.highestRoot i • F) := fun i => by
    rw [← Int.cast_smul_eq_zsmul ℂ, ← hαh, ← neg_smul]
    exact lie_eq_smul_of_mem_rootSpace hF (B.h' i)
  have hval := two_mul_d_mul_apply_f_e hB hC hI hκi hκs fun j => by
    rw [← hcor, ← hsl.lie_e_f, hκi, ← lie_skew, hhE, map_neg, neg_neg, map_zsmul, hκs, hκ1]
    simp
  obtain ⟨r, hr, hθr⟩ := hC.exists_rootNorm_highestRoot_eq_mul hI
  refine ⟨{ cartan := H
            gen := B
            form := κ
            form_inv := hκi
            form_symm := ⟨hκs⟩
            E := E
            F := F
            form_E_F := hκ1
            e_lie_E := fun i => ?_
            f_lie_F := fun i => ?_
            comark := C.comark
            E_lie_F := hsl.lie_e_f.trans hcor
            mark := C.toWeight C.highestRoot
            h_lie_E := hhE
            h_lie_F := hhF
            sum_comark_mul_mark := ?_
            ratio := r
            ratio_pos := hr
            form_e_f := fun i => ?_ }, rfl, hh, hBe, hBf, hB, rfl,
    isLongRootNormalized_of_apply_f_e hω he hB hh hC hI hκi ⟨hκs⟩ hval⟩
  · by_contra h0
    have h1 := lie_mem_genWeightSpace_of_mem_genWeightSpace (hBe i) hE
    exact coe_ne_root_add_highestRoot (w := ⟨_, fun h => h0 ((LieSubmodule.mem_bot _).1 (h ▸ h1))⟩)
      hω he hC hI hα i rfl
  · by_contra h0
    have h1 := lie_mem_genWeightSpace_of_mem_genWeightSpace (hBf i) hF
    refine coe_ne_root_add_highestRoot
      (w := -⟨_, fun h => h0 ((LieSubmodule.mem_bot _).1 (h ▸ h1))⟩) hω he hC hI hα i ?_
    rw [Weight.coe_neg]
    funext x
    simp [add_comm]
  · have h1 := C.corootPairing_mul_rootNorm hθ (C.toWeight C.highestRoot)
    rw [← C.corootPairing_highestRoot_eq_sum_comark]
    exact mul_right_cancel₀ (C.rootNorm_pos_of_mem_roots hθ).ne' h1
  · have h1 := hval i
    rw [hθr i, Int.cast_mul, Int.cast_natCast, Nat.cast_mul] at h1
    have h2 : (C.d i : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (C.d_pos i).ne'
    rw [hκs]
    refine mul_left_cancel₀ (mul_ne_zero two_ne_zero h2) (h1.trans ?_)
    push_cast
    ring

end LieAlgebra.AffineDatum
