import Canon.Lemmas.FloerLinks.Webster.ClassFactorGram
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Canon.Lemmas.QuantumGroup.IntegerExpansion
import Canon.Lemmas.QuantumGroup.IntegrableTensor
import Canon.Lemmas.QuantumGroup.QuasiRMatrix
import Canon.Lemmas.QuantumGroup.TwistedShapovalov
import Canon.Lemmas.QuantumGroup.TensorLower
import Canon.Lemmas.QuantumGroup.CanonicalAction
import Canon.Lemmas.Tilting.Ribbon.TensorBar
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# The determinant of the twisted form on a tensor product

The quasi-R-matrix is the identity plus operators that raise one factor, so it has determinant
`1`.  On the tensor products of orthonormal bases of the factors the factor-wise form is the
identity at `q = 0`.  So the twisted form has a Gram matrix with determinant in `1 + q ℤ[[q]]`.

## Main results

* `FloerLinks.Webster.det_quasiRBar`: the quasi-R-matrix has determinant `1`.
* `FloerLinks.Webster.span_range_piTensorBasis`: the pure tensors of bases of Lusztig's forms
  span the integral form.
* `FloerLinks.Webster.isOnePlusExpansion_det_gram`: the determinant of the twisted form.
-/

open QuantumGroup QuantumGroup.IntegrableModule QuantumGroup.IntegrableModule.RootForm

open Crystal (regularAtZero evalZero)

open scoped TensorProduct

namespace FloerLinks.Webster

variable {I : Type*} (C : CartanDatum I) {l : ℕ} (lam : Fin l → I → ℕ) {N : Fin l → ℕ}
  (e : ∀ m, Module.Basis (Fin (N m)) (RatFunc ℚ) (IntegrableModule.RootForm C (lam m)))

/-- The action of `f` on the first factors commutes with operators on a later factor. -/
theorem lowerUpTo_commute (r : ℕ) (m : Fin l) (hm : r ≤ m)
    (g : Module.End (RatFunc ℚ) (IntegrableModule.RootForm C (lam m))) (a : LusztigAlgebraB C) :
    Commute (lowerUpTo C lam r a) (factorEnd C lam m g) := by
  induction a using LusztigAlgebraB.induction_on with
  | h P =>
    rw [lowerUpTo_mk]
    induction P using LusztigFree.induction_word with
    | hw w =>
      induction w with
      | nil =>
        rw [LusztigFree.word_nil, map_one]
        exact Commute.one_left _
      | cons i w ih =>
        rw [LusztigFree.word_cons, map_mul, FreeAlgebra.lift_ι_apply]
        exact (lowerGen_commute C lam r i m hm g).mul_left ih
    | hadd a b ha hb =>
      rw [map_add]
      exact ha.add_left hb
    | hsmul c a ha =>
      rw [map_smul]
      exact ha.smul_left c

section Unipotent

variable (deg : ∀ m, Fin (N m) → I →₀ ℕ) (he : ∀ m s, e m s ∈ weightSpace C (lam m) (deg m s))

include he

/-- The coordinates of a weight vector are supported on the basis vectors of its weight. -/
theorem repr_eq_zero_of_weight (m : Fin l) {μ : I →₀ ℕ}
    {x : IntegrableModule.RootForm C (lam m)} (hx : x ∈ weightSpace C (lam m) μ)
    {s : Fin (N m)} (hs : deg m s ≠ μ) : (e m).repr x s = 0 := by
  classical
  have hsum := (e m).sum_repr x
  let a := ∑ t ∈ Finset.univ.filter (fun t => deg m t = μ), (e m).repr x t • e m t
  let b := ∑ t ∈ Finset.univ.filter (fun t => ¬deg m t = μ), (e m).repr x t • e m t
  have hab : a + b = x := by rw [Finset.sum_filter_add_sum_filter_not, hsum]
  have ha : a ∈ weightSpace C (lam m) μ := Submodule.sum_mem _ fun t ht =>
    Submodule.smul_mem _ _ ((Finset.mem_filter.1 ht).2 ▸ he m t)
  have hb : b ∈ ⨆ (ν) (_ : ν ≠ μ), weightSpace C (lam m) ν := Submodule.sum_mem _ fun t ht =>
    Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem (deg m t)
      (Submodule.mem_iSup_of_mem (Finset.mem_filter.1 ht).2 (he m t)))
  have hb0 : b = 0 := Submodule.disjoint_def.1 (iSupIndep_weightSpace C (lam m) μ) b
    (by rw [← sub_eq_of_eq_add' hab.symm]; exact sub_mem hx ha) hb
  exact linearIndependent_iff'.1 (e m).linearIndependent _ _ hb0 s
    (Finset.mem_filter.2 ⟨Finset.mem_univ s, hs⟩)

/-- A term of nonzero weight of the quasi-R-matrix at a factor has no coordinate at a basis
tensor whose component there is at least as deep as that of the argument. -/
theorem repr_canonicalAction_eq_zero (m : Fin l) {ν : I →₀ ℕ} (hν : ν ≠ 0)
    (J K : ∀ m, Fin (N m)) (hd : (deg m (J m)).degree ≤ (deg m (K m)).degree) :
    (Basis.piTensorProduct e).repr
      (canonicalAction C lam m ν (Basis.piTensorProduct e J)) K = 0 := by
  classical
  set μ := deg m (J m) with hμ
  rw [Basis.piTensorProduct_apply]
  by_cases hle : ν ≤ μ
  swap
  · rw [canonicalAction_tprod_eq_zero_of_not_le C lam m hle _ (he m (J m)), map_zero,
      Finsupp.zero_apply]
  let g : Module.End (RatFunc ℚ) (IntegrableModule.RootForm C (lam m)) :=
    (e m).constr (RatFunc ℚ) fun s => if s = K m then 0 else e m s
  have hfix : ∀ w, factorEnd C lam m g w = w →
      (Basis.piTensorProduct e).repr w K = 0 := by
    intro w hw
    have key : (Basis.piTensorProduct e).coord K ∘ₗ factorEnd C lam m g = 0 := by
      refine (Basis.piTensorProduct e).ext fun L => ?_
      rw [LinearMap.comp_apply, LinearMap.zero_apply, Basis.piTensorProduct_apply,
        factorEnd_tprod, Module.Basis.coord_apply, Basis.piTensorProduct_repr_tprod_apply]
      refine Finset.prod_eq_zero (Finset.mem_univ m) ?_
      rw [Function.update_self, Module.Basis.constr_basis]
      split_ifs with h
      · rw [map_zero, Finsupp.zero_apply]
      · rw [(e m).repr_self, Finsupp.single_eq_of_ne (Ne.symm h)]
    have h := LinearMap.congr_fun key w
    rwa [LinearMap.comp_apply, hw] at h
  refine hfix _ ?_
  obtain ⟨s, hs⟩ := LusztigAlgebraB.canonicalElement_mem_range C ν
  have hsm : ∀ b ∈ LusztigAlgebraB.weightSpace C ν,
      g (raiseHom C (lam m) b (e m (J m))) = raiseHom C (lam m) b (e m (J m)) := by
    intro b hb
    have hz := raiseHom_mem_weightSpace C (lam m) hb (he m (J m))
    have hKne : deg m (K m) ≠ μ - ν := fun h => by
      have hdeg := congrArg Finsupp.degree (tsub_add_cancel_of_le hle)
      rw [map_add] at hdeg
      have h0 : ν.degree ≠ 0 := fun h0 => hν ((Finsupp.degree_eq_zero_iff ν).1 h0)
      have h1 := congrArg Finsupp.degree h
      omega
    conv_lhs => rw [← (e m).sum_repr (raiseHom C (lam m) b (e m (J m)))]
    conv_rhs => rw [← (e m).sum_repr (raiseHom C (lam m) b (e m (J m)))]
    rw [map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_smul, Module.Basis.constr_basis]
    split_ifs with h
    · rw [repr_eq_zero_of_weight C lam e deg he m hz (h ▸ hKne), zero_smul, zero_smul]
    · rfl
  rw [canonicalAction, ← hs]
  clear hs
  induction s using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | tmul a b =>
    simp only [TensorProduct.map_tmul, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply,
      LinearMap.mul_apply', Module.End.mul_apply, AlgHom.toLinearMap_apply,
      Submodule.subtype_apply]
    rw [← Module.End.mul_apply,
      ← (lowerUpTo_commute C lam m m le_rfl g a).eq, Module.End.mul_apply, raiseAt_tprod,
      factorEnd_tprod, Function.update_self, Function.update_idem, hsm b b.2]
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]

/-- The operator at one factor has determinant `1`. -/
theorem det_canonicalSum (m : Fin l) (c : (I →₀ ℕ) → RatFunc ℚ) (hc : c 0 = 1) :
    LinearMap.det (canonicalSum C lam m c) = 1 := by
  classical
  let b := Basis.piTensorProduct e
  let d : (∀ m, Fin (N m)) → ℕ := fun J => (deg m (J m)).degree
  have key : ∀ J K, d J ≤ d K → LinearMap.toMatrix b b (canonicalSum C lam m c) K J =
      (1 : Matrix (∀ m, Fin (N m)) (∀ m, Fin (N m)) (RatFunc ℚ)) K J := by
    intro J K hJK
    have hfin := finite_support_canonicalAction C lam m (b J)
    rw [LinearMap.toMatrix_apply, canonicalSum_apply_eq_sum C lam m c (b J)
      (insert 0 hfin.toFinset) (fun ν hν => by
        simpa [Function.mem_support] using (fun h => hν (Finset.mem_insert_of_mem h))), map_sum,
      Finsupp.finsetSum_apply, Finset.sum_eq_single (0 : I →₀ ℕ)]
    · rw [canonicalAction_zero, hc, one_smul, Module.End.one_apply, b.repr_self,
        Finsupp.single_apply, Matrix.one_apply]
      simp only [eq_comm]
    · intro ν _ hν
      rw [map_smul, Finsupp.smul_apply, repr_canonicalAction_eq_zero C lam e deg he m hν J K hJK,
        smul_zero]
    · exact fun h => absurd (Finset.mem_insert_self _ _) h
  rw [← LinearMap.det_toMatrix b]
  have htri : (LinearMap.toMatrix b b (canonicalSum C lam m c)).BlockTriangular d := by
    intro K J hlt
    rw [key J K hlt.le, Matrix.one_apply_ne fun h => hlt.ne (congrArg d h).symm]
  rw [htri.det]
  refine Finset.prod_eq_one fun a _ => ?_
  have h1 : (LinearMap.toMatrix b b (canonicalSum C lam m c)).toSquareBlock d a = 1 := by
    ext K J
    rw [Matrix.toSquareBlock, Matrix.toSquareBlockProp]
    show LinearMap.toMatrix b b (canonicalSum C lam m c) K.1 J.1 = _
    rw [key J.1 K.1 (le_of_eq (J.2.trans K.2.symm)), Matrix.one_apply, Matrix.one_apply]
    simp only [Subtype.ext_iff]
  rw [h1, Matrix.det_one]

/-- **The quasi-R-matrix has determinant `1`.** -/
theorem det_quasiRBar : LinearMap.det (Carrier.quasiRBar C lam) = 1 := by
  rw [Carrier.quasiRBar, map_list_prod]
  refine List.prod_eq_one fun x hx => ?_
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hx
  obtain ⟨m, rfl⟩ := List.mem_ofFn.1 hf
  exact det_canonicalSum C lam e deg he m _ (quasiRBarCoeff_zero C)

end Unipotent

/-- The pure tensors of bases of Lusztig's forms span the integral form of the tensor product. -/
theorem span_range_piTensorBasis
    (hspan : ∀ m, Submodule.span (laurentSubalgebra ℤ ℚ) (Set.range (e m)) =
      integralForm C (lam m)) :
    Submodule.span (laurentSubalgebra ℤ ℚ) (Set.range (Basis.piTensorProduct e)) =
      Carrier.piTensorIntegralForm C lam := by
  classical
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨J, rfl⟩
    rw [Basis.piTensorProduct_apply]
    exact tprod_mem_piTensorIntegralForm C lam fun m => hspan m ▸ Submodule.subset_span ⟨_, rfl⟩
  · rintro _ ⟨y, hy, rfl⟩
    rw [SetLike.mem_coe, Module.Basis.mem_span_iff_repr_mem]
    intro J
    rw [Basis.piTensorProduct_repr_tprod_apply]
    have h : ∀ m, (e m).repr (y m) (J m) ∈ laurentSubalgebra ℤ ℚ := fun m => by
      obtain ⟨a, ha⟩ := ((e m).mem_span_iff_repr_mem (laurentSubalgebra ℤ ℚ) (y m)).1
        ((hspan m).symm ▸ hy m) (J m)
      exact ha ▸ a.2
    exact ⟨⟨∏ m, (e m).repr (y m) (J m), prod_mem fun m _ => h m⟩, rfl⟩

/-- The Gram matrix of the twisted form on the basis of pure tensors. -/
noncomputable def twistedGram : Matrix (∀ m, Fin (N m)) (∀ m, Fin (N m)) (RatFunc ℚ) :=
  Matrix.of fun J K => Carrier.twistedShapovalov C lam (Basis.piTensorProduct e J)
    (Basis.piTensorProduct e K)

/-- **The determinant of the twisted form** on tensor products of orthonormal bases lies in
`1 + q ℤ[[q]]`. -/
theorem isOnePlusExpansion_det_gram (deg : ∀ m, Fin (N m) → I →₀ ℕ)
    (he : ∀ m s, e m s ∈ weightSpace C (lam m) (deg m s))
    (hint : ∀ m s t, Carrier.shapovalov C (lam m) (e m s) (e m t) ∈ laurentSubalgebra ℤ ℚ)
    (horth : ∀ m s t, Carrier.shapovalov C (lam m) (e m s) (e m t) ∈ regularAtZero ∧
      evalZero (Carrier.shapovalov C (lam m) (e m s) (e m t)) = if s = t then 1 else 0) :
    IsOnePlusExpansion (twistedGram C lam e).det := by
  classical
  let b := Basis.piTensorProduct e
  let M : Matrix (∀ m, Fin (N m)) (∀ m, Fin (N m)) (RatFunc ℚ) := Matrix.of fun J K =>
    ∏ m, Carrier.shapovalov C (lam m) (e m (K m)) (e m (J m))
  have hM : ∀ J K, Carrier.piTensorShapovalovFlip C lam (b J) (b K) = M J K := fun J K => by
    rw [Basis.piTensorProduct_apply, Basis.piTensorProduct_apply]
    exact piTensorShapovalovFlip_tprod C lam _ _
  have hG : twistedGram C lam e =
      (LinearMap.toMatrix b b (Carrier.quasiRBar C lam)).transpose * M := by
    ext J K
    rw [twistedGram, Matrix.of_apply, Matrix.mul_apply, Carrier.twistedShapovalov,
      LinearMap.comp_apply]
    conv_lhs => rw [← b.sum_repr (Carrier.quasiRBar C lam (b J))]
    rw [map_sum, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun L _ => by
      rw [map_smul, LinearMap.smul_apply, hM, Matrix.transpose_apply, LinearMap.toMatrix_apply,
        smul_eq_mul]
  rw [hG, Matrix.det_mul, Matrix.det_transpose, LinearMap.det_toMatrix,
    det_quasiRBar C lam e deg he, one_mul]
  let M' : Matrix (∀ m, Fin (N m)) (∀ m, Fin (N m)) regularAtZero := Matrix.of fun J K =>
    ⟨∏ m, Carrier.shapovalov C (lam m) (e m (K m)) (e m (J m)),
      prod_mem fun m _ => (horth m _ _).1⟩
  have hdet : M.det = (M'.det : regularAtZero) := by
    have h := (regularAtZero.val).map_det M'
    exact h.symm
  have hres : Crystal.residue M'.det = 1 := by
    rw [AlgHom.map_det]
    have h1 : Crystal.residue.mapMatrix M' = 1 := by
      ext J K
      rw [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.one_apply]
      have h2 : M' J K = ∏ m, (⟨_, (horth m (K m) (J m)).1⟩ : regularAtZero) := by
        refine Subtype.ext ?_
        rw [SubmonoidClass.coe_finsetProd]
        rfl
      rw [h2, map_prod]
      have h3 : ∀ m, Crystal.residue (⟨_, (horth m (K m) (J m)).1⟩ : regularAtZero) =
          if K m = J m then 1 else 0 := fun m => by
        rw [← Crystal.evalZero_of_mem (horth m (K m) (J m)).1]
        exact (horth m _ _).2
      rw [Finset.prod_congr rfl fun m _ => h3 m, Fintype.prod_ite_zero, Finset.prod_const_one]
      simp only [funext_iff, eq_comm]
    rw [h1, Matrix.det_one]
  refine isOnePlusExpansion_of_mem_integerExpansion ?_ (hdet ▸ (M'.det).2) ?_
  · refine mem_integerExpansion_of_mem_laurentSubalgebra ?_
    rw [Matrix.det_apply']
    refine sum_mem fun σ _ => mul_mem (intCast_mem _ _) (prod_mem fun J _ => ?_)
    show ∏ m, Carrier.shapovalov C (lam m) (e m (J m)) (e m (σ J m)) ∈ laurentSubalgebra ℤ ℚ
    exact prod_mem fun m _ => hint m _ _
  · rw [hdet, Crystal.evalZero_of_mem (M'.det).2]
    exact hres

end FloerLinks.Webster
