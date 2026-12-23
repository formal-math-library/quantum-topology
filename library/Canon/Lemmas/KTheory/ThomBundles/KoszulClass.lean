/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.ThomBundles.FibreGenerators
import Canon.Lemmas.KTheory.ThomBundles.VectorFamily

/-!
# The Thom class of two copies of a complement

Let an equivariant vector bundle be an orthogonal summand of the product with a representation.  Two
copies of its complement are a complex vector bundle, the complexification of the complement, and
have a Thom class.

## Main results

* `KTheory.EquivariantVectorBundle.Splitting.exists_koszulClass`: the Thom class.
-/

noncomputable section

open Matrix Topology FurtherNotions.TwistedDegree

namespace KTheory

open CompactOperatorBundle Spinors

section complexMatrix

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : ℕ}
  (b : OrthonormalBasis (Fin n) ℝ V)

/-- The complex coordinates `v + i w` of a pair of vectors. -/
def pairCoords : (V × V) ≃ₗ[ℝ] (Fin n → ℂ) :=
  complexify b.toBasis.equivFun

/-- The matrix of the complexification of a linear map. -/
def complexMatrix (f : V →ₗ[ℝ] V) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => ((inner ℝ (b i) (f (b j)) : ℝ) : ℂ)

/-- It is the matrix in the complex coordinates. -/
theorem complexMatrix_mulVec (f : V →ₗ[ℝ] V) (v w : V) :
    complexMatrix b f *ᵥ pairCoords b (v, w) = pairCoords b (f v, f w) := by
  have h (v : V) (i : Fin n) : b.toBasis.equivFun (f v) i =
      ∑ j, inner ℝ (b i) (f (b j)) * b.toBasis.equivFun v j := by
    conv_lhs => rw [← b.sum_repr v, map_sum]
    simp [Finset.sum_apply, b.repr_apply_apply, mul_comm]
  refine funext fun i => Complex.ext ?_ ?_
  · refine Eq.trans ?_ (h v i).symm
    simp [mulVec, dotProduct, complexMatrix, pairCoords, complexify]
  · refine Eq.trans ?_ (h w i).symm
    simp [mulVec, dotProduct, complexMatrix, pairCoords, complexify]

/-- Matrices are determined by their values on pairs of vectors. -/
theorem ext_of_pairCoords {A B : Matrix (Fin n) (Fin n) ℂ}
    (h : ∀ v w, A *ᵥ pairCoords b (v, w) = B *ᵥ pairCoords b (v, w)) : A = B :=
  toLin'.injective (LinearMap.ext fun z => by
    obtain ⟨⟨v, w⟩, rfl⟩ := (pairCoords b).surjective z
    exact h v w)

/-- The length of a vector in the complex coordinates. -/
theorem linesNorm_pairCoords (v w : V) : linesNorm (pairCoords b (v, w)) = ‖v‖ ^ 2 + ‖w‖ ^ 2 := by
  have h (v : V) : b.toBasis.equivFun v ⬝ᵥ b.toBasis.equivFun v = ‖v‖ ^ 2 := by
    rw [← b.sum_sq_norm_inner_right v]
    exact Finset.sum_congr rfl fun i _ => by simp [b.repr_apply_apply, sq]
  exact (linesNorm_complexify _ _).trans (congrArg₂ (· + ·) (h v) (h w))

/-- The complexification of an isometry is unitary. -/
theorem complexMatrix_mem_unitaryGroup (f : V →ₗᵢ[ℝ] V) :
    complexMatrix b f.toLinearMap ∈ Matrix.unitaryGroup (Fin n) ℂ :=
  mem_unitaryGroup_of_linesNorm fun z => by
    obtain ⟨⟨v, w⟩, rfl⟩ := (pairCoords b).surjective z
    rw [complexMatrix_mulVec, linesNorm_pairCoords, linesNorm_pairCoords]
    simp

/-- The complexification of a self-adjoint map is self-adjoint. -/
theorem conjTranspose_complexMatrix {f : V →ₗ[ℝ] V} (hf : f.IsSymmetric) :
    (complexMatrix b f)ᴴ = complexMatrix b f :=
  Matrix.ext fun i j => (Complex.conj_ofReal _).trans
    (congrArg Complex.ofReal ((real_inner_comm _ _).trans (hf (b i) (b j))))

end complexMatrix

namespace EquivariantVectorBundle.Splitting

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] {E : EquivariantVectorBundle G X} (S : E.Splitting)

/-- The complex coordinates of a pair of vectors of the representation. -/
abbrev coords : (S.Space × S.Space) ≃ₗ[ℝ] (Fin (Module.finrank ℝ S.Space) → ℂ) :=
  pairCoords (stdOrthonormalBasis ℝ S.Space)

/-- The matrix of an element of the group on the complexification. -/
def groupMatrix (g : G) : Matrix.unitaryGroup (Fin (Module.finrank ℝ S.Space)) ℂ :=
  ⟨complexMatrix (stdOrthonormalBasis ℝ S.Space) (S.exists_linearIsometry g).choose.toLinearMap,
    complexMatrix_mem_unitaryGroup _ _⟩

/-- It acts as the element of the group. -/
theorem groupMatrix_mulVec (g : G) (v w : S.Space) :
    (S.groupMatrix g).1 *ᵥ S.coords (v, w) = S.coords (g • v, g • w) := by
  have h := (S.exists_linearIsometry g).choose_spec
  refine (complexMatrix_mulVec _ _ v w).trans ?_
  rw [← h, ← h]
  rfl

/-- The unitary representation on the complexification. -/
def complexRep : G →* Matrix.unitaryGroup (Fin (Module.finrank ℝ S.Space)) ℂ where
  toFun := S.groupMatrix
  map_one' := Subtype.ext (ext_of_pairCoords (stdOrthonormalBasis ℝ S.Space) fun v w => by
    refine (S.groupMatrix_mulVec 1 v w).trans ?_
    rw [one_smul, one_smul]
    exact (one_mulVec _).symm)
  map_mul' g h := Subtype.ext (ext_of_pairCoords (stdOrthonormalBasis ℝ S.Space) fun v w => by
    refine (S.groupMatrix_mulVec (g * h) v w).trans ?_
    refine Eq.trans ?_ (mulVec_mulVec _ _ _)
    rw [S.groupMatrix_mulVec, S.groupMatrix_mulVec, mul_smul, mul_smul])

/-- It is continuous. -/
theorem continuous_complexRep : Continuous S.complexRep := by
  refine Continuous.subtype_mk (continuous_matrix fun i j => ?_) _
  have h (g : G) := (S.exists_linearIsometry g).choose_spec
  have h' (g : G) : complexMatrix (stdOrthonormalBasis ℝ S.Space)
      (S.exists_linearIsometry g).choose.toLinearMap i j = ((inner ℝ
        (stdOrthonormalBasis ℝ S.Space i) (g • stdOrthonormalBasis ℝ S.Space j) : ℝ) : ℂ) :=
    congrArg (fun v => ((inner ℝ (stdOrthonormalBasis ℝ S.Space i) v : ℝ) : ℂ)) (h g _)
  simp only [h']
  exact Complex.continuous_ofReal.comp
    (continuous_const.inner (continuous_id.smul continuous_const))

/-- The vectors orthogonal to a fibre are fixed by the projection. -/
theorem retr_eq_zero_iff {x : X} {v : S.Space} : S.retr x v = 0 ↔ S.coproj x v = v := by
  change _ ↔ v - S.incl x (S.retr x v) = v
  rw [sub_eq_self]
  refine ⟨fun h => by rw [h, map_zero], fun h => ?_⟩
  rw [← S.retr_incl x (S.retr x v), h, map_zero]

/-- Two copies of the complement are closed in the product with two copies of the representation. -/
theorem isClosed_complement : IsClosed (S.complement : Set (X × S.Space × S.Space)) := by
  have h : (S.complement : Set (X × S.Space × S.Space)) =
      {t | S.coproj t.1 t.2.1 = t.2.1 ∧ S.coproj t.1 t.2.2 = t.2.2} :=
    Set.ext fun t => and_congr S.retr_eq_zero_iff S.retr_eq_zero_iff
  have hc := S.continuous_coproj.comp (continuous_fst (X := X) (Y := S.Space × S.Space))
  rw [h]
  exact (isClosed_eq (hc.clm_apply continuous_snd.fst) continuous_snd.fst).inter
    (isClosed_eq (hc.clm_apply continuous_snd.snd) continuous_snd.snd)

/-- The vectors of two copies of the complement, in complex coordinates. -/
theorem isVectorFamily [CompactSpace X] : IsVectorFamily S.complexRep
    (fun t : S.complement => complexMatrix (stdOrthonormalBasis ℝ S.Space) (S.coproj t.1.1))
    (fun t => S.coords t.1.2) where
  continuous_rep := S.continuous_complexRep
  continuous_proj := by
    refine continuous_matrix fun i j => Complex.continuous_ofReal.comp
      (continuous_const.inner ?_)
    exact (S.continuous_coproj.comp continuous_subtype_val.fst).clm_apply continuous_const
  conjTranspose_proj t := conjTranspose_complexMatrix _
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1
      (S.isStarProjection_coproj t.1.1).isSelfAdjoint)
  proj_mul_self t := ext_of_pairCoords (stdOrthonormalBasis ℝ S.Space) fun v w => by
    have h := DFunLike.congr_fun (S.isStarProjection_coproj t.1.1).isIdempotentElem.eq
    rw [← mulVec_mulVec, complexMatrix_mulVec, complexMatrix_mulVec]
    exact congrArg₂ (fun v w => S.coords (v, w)) (h v) (h w)
  rep_proj g t := ext_of_pairCoords (stdOrthonormalBasis ℝ S.Space) fun v w => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, complexMatrix_mulVec]
    refine (S.groupMatrix_mulVec g _ _).trans (Eq.trans ?_ (congrArg (_ *ᵥ ·)
      (S.groupMatrix_mulVec g v w)).symm)
    refine Eq.trans ?_ (complexMatrix_mulVec _ _ _ _).symm
    exact congrArg₂ (fun v w => S.coords (v, w)) (S.coproj_smul g t.1.1 v).symm
      (S.coproj_smul g t.1.1 w).symm
  continuous_vec :=
    S.coords.toLinearMap.continuous_of_finiteDimensional.comp continuous_subtype_val.snd
  proj_vec t := (complexMatrix_mulVec _ _ _ _).trans (congrArg₂ (fun v w => S.coords (v, w))
    (S.retr_eq_zero_iff.1 t.2.1) (S.retr_eq_zero_iff.1 t.2.2))
  rep_vec g t := S.groupMatrix_mulVec g _ _
  exists_isCompact r := by
    let e := S.coords.toContinuousLinearEquiv.toHomeomorph
    refine ⟨Subtype.val ⁻¹' (Set.univ ×ˢ (e ⁻¹' Metric.closedBall 0 r)),
      S.isClosed_complement.isClosedEmbedding_subtypeVal.isCompact_preimage
        (isCompact_univ.prod (e.isCompact_preimage.2 (isCompact_closedBall _ _))), fun t ht => ?_⟩
    exact not_le.1 fun h => ht ⟨Set.mem_univ _, mem_closedBall_zero_iff.2 h⟩

/-- **Two copies of the complement have a Thom class**: a class with compact supports that restricts
to the Thom class of spinors over each point. -/
theorem exists_koszulClass [CompactSpace G] [T2Space X] [CompactSpace X] :
    ∃ l : (trivialTwisting G S.complement ℂ).twistedK, ∀ x : X, ∃ (r : S.Perp x × S.Perp x → ℝ)
      (T : SpinorModule (MulAction.stabilizer G x) (S.Perp x × S.Perp x) r),
      scalarPull (ψ := (MulAction.stabilizer G x).subtype) continuous_subtype_val
        (S.isProperMap_perpMap x) (S.perpMap_smul x) l.1 = T.thomClass := by
  refine ⟨⟨S.isVectorFamily.isProjectionFamily.compactClass,
    S.isVectorFamily.isProjectionFamily.augmentation_compactClass⟩, fun x => ?_⟩
  have hF : IsBundleMap (trivialTwisting (MulAction.stabilizer G x) (S.Perp x × S.Perp x) ℂ)
      ((trivialTwisting G S.complement ℂ).along (stabilizerHom x))
      (fun v => Along.mk _ (S.perpMap x v)) (fun p => Along.mk _ (S.perpMap x p.1, p.2)) :=
    { continuous_map :=
        ((S.isProperMap_perpMap x).continuous.comp continuous_fst).prodMk continuous_snd
      proj_map := fun _ => rfl
      map_act := fun _ _ => rfl
      map_smul := fun k p => Prod.ext (S.perpMap_smul x k p.1) rfl }
  obtain ⟨r, T, hT⟩ := S.isVectorFamily.exists_k0Map_eq hF (S.isProperMap_perpMap x)
    (fun k v => congrArg (Along.mk _) (S.perpMap_smul x k v))
    (L := S.coords.toLinearMap ∘ₗ (S.Perp x).subtype.prodMap (S.Perp x).subtype)
    (p₀ := complexMatrix (stdOrthonormalBasis ℝ S.Space) (S.coproj x))
    (S.coords.injective.comp (Subtype.val_injective.prodMap Subtype.val_injective))
    (fun v => rfl) (fun v => rfl) fun w hw => by
      obtain ⟨⟨v, v'⟩, rfl⟩ := S.coords.surjective w
      have h := S.coords.injective ((complexMatrix_mulVec _ _ _ _).symm.trans hw)
      exact ⟨(⟨v, S.retr_eq_zero_iff.2 (congrArg Prod.fst h)⟩,
        ⟨v', S.retr_eq_zero_iff.2 (congrArg Prod.snd h)⟩), rfl⟩
  exact ⟨r, T, (k0Map_eq_pullClass hF (S.isProperMap_perpMap x) _).symm.trans hT⟩

end EquivariantVectorBundle.Splitting

end KTheory
