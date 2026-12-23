import Canon.Lemmas.TensorCat.DeligneGenerators
import Canon.Lemmas.TensorCat.Dual.DeligneSlices
import Canon.Lemmas.TensorCat.Dual.VectRelativeDeligne
import Canon.Lemmas.TensorCat.Dual.ZigzagSemisimple

/-!
# Factors of semisimple Deligne tensor products

If a Deligne tensor product `M ⊠ N` of finite linear categories over a field is semisimple and
`N` has a non-zero object, then `M` is semisimple: for a non-zero object `n` a section of
`f ⊠ n` has a coordinate that is, up to a non-zero scalar, a section of `f`. In particular an
invertible bimodule category between vector spaces is semisimple. No perfectness is needed.

## Main results

* `FusionFieldTheory.isSemisimple_of_isDeligneTensorProduct`: the left factor of a semisimple
  Deligne tensor product is semisimple.
* `FusionFieldTheory.isSemisimple_of_composite_vect`: the left factor of a semisimple, non-zero
  composite over vector spaces is semisimple.
-/

namespace FusionFieldTheory

open CategoryTheory CategoryTheory.Limits TensorCat

universe w

variable {k : Type w} [Field k]

section Deligne

variable {M : Type (w + 1)} [Category.{w} M] [Preadditive M] [Linear k M] [IsFiniteAbelian k M]
variable {N : Type (w + 1)} [Category.{w} N] [Preadditive N] [Linear k N] [IsFiniteAbelian k N]
variable {P : Type (w + 1)} [Category.{w} P] [Preadditive P] [Linear k P] [IsLocallyFinite k P]

omit [IsFiniteAbelian k M] [IsFiniteAbelian k N] in
/-- If a Deligne tensor product is not zero, the second factor has a non-zero object. -/
theorem exists_not_isZero_of_isDeligneTensorProduct {T : M ⥤ N ⥤ P}
    (hT : IsDeligneTensorProduct k T) (z : P) (hz : ¬IsZero z) : ∃ n : N, ¬IsZero n := by
  by_contra! h
  have h0 : ∀ (m : M) (n : N), IsZero ((T.obj m).obj n) := fun m n => by
    have := (hT.isRightExactBilinear.1 m).1
    exact (T.obj m).map_isZero (h n)
  have hP : IsRightExactLinear k (𝟭 P) := ⟨inferInstance, inferInstance, inferInstance⟩
  have : IsIso (0 : 𝟭 P ⟶ 𝟭 P) :=
    hT.isIso_of_isIso_app (IsLocallyFinite.abelian (k := k) (C := P)) hP hP 0
      fun m n => ⟨0, (h0 m n).eq_of_src _ _, (h0 m n).eq_of_src _ _⟩
  have hz' : IsIso (0 : z ⟶ z) := inferInstanceAs (IsIso ((0 : 𝟭 P ⟶ 𝟭 P).app z))
  exact hz ((IsZero.iff_id_eq_zero z).2 ((isIsoZeroEquiv z z) hz').1)

/-- **Factors of semisimple Deligne tensor products.** The left factor of a semisimple Deligne
tensor product is semisimple if the right factor has a non-zero object. -/
theorem isSemisimple_of_isDeligneTensorProduct [IsSemisimple P] {T : M ⥤ N ⥤ P}
    (hT : IsDeligneTensorProduct k T) (n : N) (hn : ¬IsZero n) : IsSemisimple M := by
  refine IsFiniteAbelian.isSemisimple_of_forall_projective k M fun m => ?_
  have := IsFiniteAbelian.enoughProjectives (k := k) (C := M)
  let π : Projective.over m ⟶ m := Projective.π m
  have := (hT.isRightExactBilinear.2 n).2.2
  have : Epi ((T.flip.obj n).map π) := inferInstance
  have hπ : Epi ((T.map π).app n) := this
  have := IsSemisimple.isSplitEpi_of_epi_of_isLocallyFinite k ((T.map π).app n)
  have := IsLocallyFinite.finite_hom (k := k) n n
  let b := Module.finBasis k (n ⟶ n)
  obtain ⟨S, hS, hcomp, -, -⟩ := hT.exists_coordinates b
  obtain ⟨i, hi⟩ : ∃ i, b.repr (𝟙 n) i ≠ 0 := by
    by_contra! h
    exact hn ((IsZero.iff_id_eq_zero n).2 (b.repr.map_eq_zero_iff.1 (Finsupp.ext h)))
  have key : S m _ (section_ ((T.map π).app n)) i ≫ π = b.repr (𝟙 n) i • 𝟙 m := by
    rw [← hcomp, IsSplitEpi.id, ← hS]
    simp
  exact Retract.projective
    { i := (b.repr (𝟙 n) i)⁻¹ • S m _ (section_ ((T.map π).app n)) i
      r := π
      retract := by rw [Linear.smul_comp, key, inv_smul_smul₀ hi] }

end Deligne

/-- The left factor of a semisimple composite over vector spaces that is not zero is semisimple.
In particular an invertible bimodule category between vector spaces is semisimple. -/
theorem isSemisimple_of_composite_vect {A B : FinTensorCat.{w, w, w + 1} k}
    {M : FinBimodCat k A (FinTensorCat.vect k)} {N : FinBimodCat k (FinTensorCat.vect k) B}
    {Z : FinBimodCat k A B} (c : FinBimodCat.Composite M N Z) [IsSemisimple Z.carrier]
    (z : Z.carrier) (hz : ¬IsZero z) : IsSemisimple M.carrier := by
  obtain ⟨n, hn⟩ := exists_not_isZero_of_isDeligneTensorProduct
    c.isDeligneTensorProduct_vect z hz
  exact isSemisimple_of_isDeligneTensorProduct c.isDeligneTensorProduct_vect n hn

end FusionFieldTheory
