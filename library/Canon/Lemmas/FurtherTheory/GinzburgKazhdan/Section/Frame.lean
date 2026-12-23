/-
The grading of a semisimple Lie algebra by half the sum of the positive coroots, and simple
reflections of the slice.
-/
import Canon.Lemmas.ClassicalLanglands.NilpotentCone.WeylReflections
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Section.Retraction

/-!
# Principal triples in a root decomposition

Let `G = Spec H` have a root decomposition for a torus `T`, and let `(h, e, f)` be an `sl₂`-triple
with `h` in `Lie T`, every simple root having the value `2` at `h`, and with `e` a combination of
all simple root vectors with nonzero coefficients.  Then the degrees for `h / 2` are the heights of
the roots, `Lie T` is the part of degree zero, and an exponential of degree minus one carries
`e + x`, for `x` in `Lie T`, to `e + s x` for every simple reflection `s`.

## Main definitions

* `FurtherTheory.KostantSection.IsPrincipalFrame F b y e`: the hypotheses on `h` and `e`.

## Main results

* `FurtherTheory.KostantSection.IsPrincipalFrame.iSup_weightPiece_eq_top`: the grading.
* `FurtherTheory.KostantSection.IsPrincipalFrame.weightPiece_zero`: its part of degree zero.
* `FurtherTheory.KostantSection.IsPrincipalFrame.exists_adjoint_add_eq`: simple reflections.
-/

noncomputable section

open HopfAlgebra Module RootPairing WithConv

universe u

namespace FurtherTheory.KostantSection

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] {φ : H →ₐc[k] AddMonoidAlgebra k X} {ι Y : Type*} [AddCommGroup Y]
  {R : RootDatum ι X Y}

/-- Every simple root has the value `2` at the vector `y` of the torus, and `e` is a combination of
all simple root vectors with nonzero coefficients. -/
structure IsPrincipalFrame (F : RootDecomposition φ R) (b : R.Base)
    (y : PointDerivation k (AddMonoidAlgebra k X)) (e : PointDerivation k H) : Prop where
  /-- The values of the simple roots. -/
  root_eq : ∀ i ∈ b.support, characterDifferential (R.root i) y = 2
  /-- The simple root vectors. -/
  exists_eq_sum : ∃ c : ι → k, (∀ i ∈ b.support, c i ≠ 0) ∧ e = ∑ i ∈ b.support, c i • F.rootVec i

namespace IsPrincipalFrame

variable {F : RootDecomposition φ R} {b : R.Base} {y : PointDerivation k (AddMonoidAlgebra k X)}
  {e : PointDerivation k H} (hF : IsPrincipalFrame F b y e)

include hF

/-- The value of a root is twice its height. -/
theorem root_eq_height [R.IsReduced] (i : ι) :
    characterDifferential (R.root i) y = (2 * b.height i : k) := by
  obtain ⟨l, rfl⟩ := exists_torusVector_eq y
  obtain ⟨f, -, -, hf⟩ := b.exists_root_eq_sum_int i
  rw [characterDifferential_torusVector, Base.height_eq_sum hf, hf, map_sum, Int.cast_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [map_zsmul, ← characterDifferential_torusVector (k := k), hF.root_eq j hj, zsmul_eq_mul,
    mul_comm]

variable [CharZero k]

/-- A root vector has the degree of the height of its root. -/
theorem rootVec_mem_weightPiece [R.IsReduced] (i : ι) : F.rootVec i ∈
    weightPiece (k := k) (halfNeutral k (PointDerivation.map φ y)) (b.height i) := by
  rw [mem_weightPiece_halfNeutral, F.lie_map_rootVec, hF.root_eq_height]

omit hF in
/-- The torus has degree zero. -/
theorem map_mem_weightPiece_zero (x : PointDerivation k (AddMonoidAlgebra k X)) :
    PointDerivation.map φ x ∈
      weightPiece (k := k) (halfNeutral k (PointDerivation.map φ y)) 0 := by
  obtain ⟨l, rfl⟩ := exists_torusVector_eq x
  obtain ⟨m, rfl⟩ := exists_torusVector_eq y
  rw [mem_weightPiece_halfNeutral, map_torusVector, map_torusVector, lie_torusLie_torusLie]
  simp

/-- The heights grade the Lie algebra. -/
theorem iSup_weightPiece_eq_top [R.IsReduced] :
    ⨆ n, weightPiece (k := k) (halfNeutral k (PointDerivation.map φ y)) n = ⊤ := by
  rw [eq_top_iff, ← F.span_eq_top, range_torusLieHom]
  refine sup_le ?_ (Submodule.span_le.2 ?_)
  · rintro _ ⟨x, rfl⟩
    exact Submodule.mem_iSup_of_mem 0 (map_mem_weightPiece_zero x)
  · rintro _ ⟨i, rfl⟩
    exact Submodule.mem_iSup_of_mem _ (hF.rootVec_mem_weightPiece i)

/-- The part of degree zero is the torus. -/
theorem weightPiece_zero [Finite ι] [R.IsReduced] :
    weightPiece (k := k) (halfNeutral k (PointDerivation.map φ y)) 0 =
      LinearMap.range (PointDerivation.map φ).toLinearMap := by
  refine le_antisymm (fun x hx ↦ ?_) (by rintro _ ⟨x, rfl⟩; exact map_mem_weightPiece_zero x)
  refine F.isRootSpanned.mem_of_lie_eq_zero (h := ⟨PointDerivation.map φ y, y, rfl⟩) (fun l ↦ ?_) ?_
  · rw [Function.comp_apply, F.rootForm_map, hF.root_eq_height]
    exact mul_ne_zero two_ne_zero (Int.cast_ne_zero.2 (b.height_ne_zero _))
  · rw [mem_weightPiece_halfNeutral] at hx
    simpa using hx

omit hF in
/-- The vectors of a simple root and of the negative of another one commute. -/
theorem lie_rootVec_neg_eq_zero [Finite ι] [Module.Free ℤ X] {i j : ι} (hi : i ∈ b.support)
    (hj : j ∈ b.support) (hij : i ≠ j) :
    ⁅F.rootVec (R.reflectionPerm i i), F.rootVec j⁆ = 0 := by
  by_contra h0
  rcases F.eigen_cases h0 (x := R.root j - R.root i) (fun l ↦ by
    rw [leibniz_lie, F.lie_torus, F.lie_torus, smul_lie, lie_smul, root_reflectionPerm,
      RootPairing.reflection_apply_self, map_neg, map_sub, ← add_smul, neg_add_eq_sub])
    with ⟨h, -⟩ | ⟨p, hp, -⟩
  · exact hij (R.root.injective (sub_eq_zero.1 h)).symm
  · exact b.sub_notMem_range_root hj hi ⟨p, hp⟩

variable [IsAlgClosed k] [Algebra.FiniteType k H]

/-- **Simple reflections.** A point, unipotent of negative degree, carries `e + x`, for `x` in the
torus, to `e + s x`, for `s` the reflection of a simple root. -/
theorem exists_adjoint_add_eq [Finite ι] [Module.Free ℤ X] [R.IsReduced] {i : ι}
    (hi : i ∈ b.support) (x : PointDerivation k (AddMonoidAlgebra k X)) :
    ∃ g : WithConv (H →ₐ[k] k),
      IsShiftUnipotent (halfNeutral k (PointDerivation.map φ y)) (Set.Iic (-1))
        (lieAdjointRepresentation k H g) ∧
      lieAdjointRepresentation k H g (e + PointDerivation.map φ x) = e + PointDerivation.map φ
        (x - characterDifferential (R.root i) x • torusVector k X (corootMap k R i)) := by
  obtain ⟨c, hc, he⟩ := hF.exists_eq_sum
  set j := R.reflectionPerm i i with hj
  have hjd : F.rootVec j ∈
      weightPiece (k := k) (halfNeutral k (PointDerivation.map φ y)) (-b.height i) := by
    rw [← b.height_reflectionPerm_self i]
    exact hF.rootVec_mem_weightPiece j
  rw [b.height_one_of_mem_support hi] at hjd
  have h1 : ⁅F.rootVec j, e⁆ = -(c i • torusLie φ (corootMap k R i)) := by
    rw [he, lie_sum, Finset.sum_eq_single i (fun l hl hli ↦ by
      rw [lie_smul, lie_rootVec_neg_eq_zero hi hl hli.symm, smul_zero]) (fun h ↦ absurd hi h),
      lie_smul, ← lie_skew, F.lie_neg, smul_neg]
  have h2 : ⁅F.rootVec j, torusLie φ (corootMap k R i)⁆ = (2 : k) • F.rootVec j := by
    rw [← lie_skew, F.lie_corootMap_neg, neg_smul, neg_neg]
  have h3 : ⁅F.rootVec j, PointDerivation.map φ x⁆ =
      characterDifferential (R.root i) x • F.rootVec j := by
    rw [← lie_skew, F.lie_map_rootVec, hj, root_reflectionPerm,
      RootPairing.reflection_apply_self]
    obtain ⟨l, rfl⟩ := exists_torusVector_eq x
    rw [characterDifferential_torusVector, characterDifferential_torusVector, map_neg, neg_smul,
      neg_neg]
  refine ⟨toConv (expPoint (F.rootVec j) (F.exists_iterate_rootVec_eq_zero j)
    (characterDifferential (R.root i) x / c i)), ?_, ?_⟩
  · exact isShiftUnipotent_adjoint_expPoint _ (by norm_num) hjd _ (fun n hn ↦ by
      simp only [Set.mem_Iic]; omega) _
  · rw [lieAdjointRepresentation_apply, ofConv_toConv, adjoint_expPoint_of_lie_lie_lie_eq_zero]
    · simp only [lie_add, h1, h3, lie_neg, lie_smul, h2, lie_self, map_sub, map_smul,
        map_torusVector]
      have hci := hc i hi
      match_scalars <;> field_simp
      ring
    · simp only [lie_add, h1, h3, lie_neg, lie_smul, h2, lie_self]
      simp

end IsPrincipalFrame

end FurtherTheory.KostantSection
