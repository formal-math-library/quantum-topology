/-
Coordinates on the Grassmannian of a complex vector space.
-/
import Canon.Lemmas.Grassmannian.CoframeSection
import Canon.Lemmas.FurtherNotions.WeightFiltration.Pairs.Regular

/-!
# Affine charts of a Grassmannian

A subspace that is complementary to `c` chosen vectors of a basis has exactly one coframe that is
the identity on these vectors.  The entries of this coframe are coordinates on the open set of these
subspaces.

## Main definitions

* `FurtherNotions.WeightFiltration.normalSet B I`: the subspaces complementary to the vectors `B ∘ I`.
* `FurtherNotions.WeightFiltration.normalCoord B I W`: the entries of the coframe.

## Main results

* `FurtherNotions.WeightFiltration.isOpen_normalSet`,
  `FurtherNotions.WeightFiltration.exists_mem_normalSet`: these sets are an open cover.
* `FurtherNotions.WeightFiltration.continuousOn_normalCoord`: the entries depend continuously on the
  subspace.
-/

open Module Module.Grassmannian Set Topology Matrix

open scoped ComplexOrder

noncomputable section

namespace FurtherNotions.WeightFiltration

attribute [local instance] Grassmannian.classicalTopology

variable {V : Type} [AddCommGroup V] [Module ℂ V] {D c : ℕ} (B : Basis (Fin D) ℂ V)
  (I : Fin c → Fin D)

/-- The entries of the coframe of a subspace that is the identity on `c` chosen basis vectors. -/
def normalCoord (W : Grassmannian ℂ V c) (s : Fin c × Fin D) : ℂ :=
  pluckerCoord (exists_isCoframe W).choose (Function.update (B ∘ I) s.1 (B s.2)) /
    pluckerCoord (exists_isCoframe W).choose (B ∘ I)

variable {B I} {W : Grassmannian ℂ V c} {φ : Fin c → Dual ℂ V}

theorem normalCoord_eq (hφ : W.IsCoframe φ) (s : Fin c × Fin D) : normalCoord B I W s =
    pluckerCoord φ (Function.update (B ∘ I) s.1 (B s.2)) / pluckerCoord φ (B ∘ I) := by
  obtain ⟨k, hk⟩ := hφ.pluckerCoord_proportional (exists_isCoframe W).choose_spec
  obtain ⟨v, hv⟩ := (exists_isCoframe W).choose_spec.exists_pluckerCoord_ne_zero
  rw [normalCoord, hk, hk, mul_div_mul_left _ _ (left_ne_zero_of_mul (hk v ▸ hv))]

theorem isCoframe_normalCoord (hφ : W.IsCoframe φ) (h : pluckerCoord φ (B ∘ I) ≠ 0) :
    W.IsCoframe (rowForms B (Matrix.of (Function.curry (normalCoord B I W)))) := by
  have hrow (i : Fin c) : rowForms B (Matrix.of (Function.curry (normalCoord B I W))) i =
      (pluckerCoord φ (B ∘ I))⁻¹ • cramerForm φ (B ∘ I) i := B.ext fun k => by
    rw [Basis.constr_basis, LinearMap.smul_apply, cramerForm_apply, smul_eq_mul, ← div_eq_inv_mul]
    exact normalCoord_eq hφ (i, k)
  rw [funext hrow, IsCoframe]
  simp only [LinearMap.ker_smul _ _ (inv_ne_zero h)]
  exact isCoframe_cramerForm hφ h

/-- The coframe is the identity on the chosen basis vectors. -/
theorem normalCoord_apply (hφ : W.IsCoframe φ) (h : pluckerCoord φ (B ∘ I) ≠ 0) (i j : Fin c) :
    normalCoord B I W (i, I j) = (1 : Matrix (Fin c) (Fin c) ℂ) i j := by
  rw [normalCoord_eq hφ]
  by_cases hij : i = j
  · subst hij
    rw [show Function.update (B ∘ I) i (B (I i)) = B ∘ I from Function.update_eq_self i (B ∘ I),
      div_self h, Matrix.one_apply_eq]
  · rw [Matrix.one_apply_ne hij, pluckerCoord, Matrix.det_zero_of_column_eq hij fun k => by
      simp [Function.update_of_ne (Ne.symm hij)], zero_div]

/-- Plücker coordinates near the chosen ones of a coframe that is the identity there. -/
theorem pluckerCoord_rowForms_update {A : Matrix (Fin c) (Fin D) ℂ} (hA : A.submatrix id I = 1)
    (i : Fin c) (k : Fin D) :
    pluckerCoord (rowForms B A) (Function.update (B ∘ I) i (B k)) = A i k := by
  have h1 : (Matrix.of fun i k => rowForms B A i ((B ∘ I) k)) = 1 := by
    rw [← hA]
    exact Matrix.ext fun i j => B.constr_basis ℂ _ _
  rw [pluckerCoord_update, h1, Matrix.cramer_one]
  exact B.constr_basis ℂ _ _

theorem pluckerCoord_rowForms {A : Matrix (Fin c) (Fin D) ℂ} (hA : A.submatrix id I = 1) :
    pluckerCoord (rowForms B A) (B ∘ I) = 1 := by
  have h1 : (Matrix.of fun i k => rowForms B A i ((B ∘ I) k)) = 1 := by
    rw [← hA]
    exact Matrix.ext fun i j => B.constr_basis ℂ _ _
  rw [pluckerCoord, h1, Matrix.det_one]

/-- Every matrix that is the identity on the chosen columns comes from a subspace. -/
theorem exists_normalCoord_eq (B : Basis (Fin D) ℂ V) {A : Matrix (Fin c) (Fin D) ℂ}
    (hA : A.submatrix id I = 1) :
    ∃ W : Grassmannian ℂ V c, W.IsCoframe (rowForms B A) ∧
      ∀ s, normalCoord B I W s = A s.1 s.2 := by
  have hi : LinearIndependent ℂ (rowForms B A) := by
    refine Fintype.linearIndependent_iff.2 fun g hg j => ?_
    have := LinearMap.congr_fun hg (B (I j))
    have hA' (i : Fin c) : rowForms B A i (B (I j)) = (1 : Matrix (Fin c) (Fin c) ℂ) i j := by
      rw [← hA]
      exact B.constr_basis ℂ _ _
    simpa [hA', Matrix.one_apply] using this
  obtain ⟨W, hW⟩ := exists_isCoframe_rowForms hi
  exact ⟨W, hW, fun s => by
    rw [normalCoord_eq hW, pluckerCoord_rowForms_update hA, pluckerCoord_rowForms hA, div_one]⟩

variable (B I) in
/-- The subspaces that are complementary to `c` chosen basis vectors. -/
def normalSet : Set (Grassmannian ℂ V c) :=
  {W | ∃ φ, W.IsCoframe φ ∧ pluckerCoord φ (B ∘ I) ≠ 0}

theorem mem_normalSet_iff (hφ : W.IsCoframe φ) :
    W ∈ normalSet B I ↔ pluckerCoord φ (B ∘ I) ≠ 0 := by
  refine ⟨?_, fun h => ⟨φ, hφ, h⟩⟩
  rintro ⟨ψ, hψ, h⟩
  obtain ⟨k, hk⟩ := hφ.pluckerCoord_proportional hψ
  exact right_ne_zero_of_mul (hk _ ▸ h)

theorem mem_normalSet_iff_det {p : Matrix (Fin D) (Fin D) ℂ} (hp : IsProjector B W p) :
    W ∈ normalSet B I ↔ (p.submatrix I I).det ≠ 0 := by
  have hd : pluckerCoord (rowForms B (p.submatrix I id)) (B ∘ I) = (p.submatrix I I).det :=
    congrArg Matrix.det (Matrix.ext fun i j => B.constr_basis ℂ _ _)
  refine ⟨?_, fun h => ⟨_, hp.isCoframe_rows h, hd.trans_ne h⟩⟩
  rintro ⟨φ, hφ, h⟩ h0
  obtain ⟨y, hy, hy0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  rw [← hp.gram_submatrix, Matrix.self_mul_conjTranspose_mulVec_eq_zero,
    Matrix.conjTranspose_submatrix, hp.2.1] at hy0
  have hx : (∑ j, y j • B (I j)) ∈ W.toSubmodule := by
    rw [hp.2.2, map_sum]
    refine Eq.trans ?_ hy0
    ext k
    simp only [Matrix.mulVec, dotProduct, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, Basis.equivFun_apply, Basis.repr_self, Matrix.submatrix_apply, id_eq]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => by simp [Finsupp.single_apply]
  refine h (Matrix.exists_mulVec_eq_zero_iff.1 ⟨y, hy, funext fun i => ?_⟩)
  have := hφ.mem_iff.1 hx i
  simp only [map_sum, map_smul, smul_eq_mul] at this
  exact (Finset.sum_congr rfl fun j _ => mul_comm _ _).trans this

theorem continuous_pluckerCoord_rowForms {X : Type*} [TopologicalSpace X]
    {A : X → Matrix (Fin c) (Fin D) ℂ} (hA : Continuous A) (v : Fin c → V) :
    Continuous fun x => pluckerCoord (rowForms B (A x)) v := by
  refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
  simp only [Matrix.of_apply, rowForms_apply]
  exact (continuous_apply i).comp (hA.matrix_mulVec continuous_const)

variable (B I) in
theorem isOpen_normalSet : IsOpen (normalSet B I) := by
  obtain ⟨e, he⟩ := exists_homeomorph_projectors B c
  have hc : Continuous fun W => (e W).1 := continuous_subtype_val.comp e.continuous
  rw [show normalSet B I = {W | ((e W).1.submatrix I I).det ≠ 0} from
    Set.ext fun W => mem_normalSet_iff_det (he W)]
  exact isOpen_ne_fun (hc.matrix_submatrix I I).matrix_det continuous_const

variable (B I) in
theorem continuousOn_normalCoord : ContinuousOn (normalCoord B I) (normalSet B I) := by
  obtain ⟨e, he⟩ := exists_homeomorph_projectors B c
  have hc : Continuous fun W => (e W).1.submatrix I id :=
    (continuous_subtype_val.comp e.continuous).matrix_submatrix I id
  have hco (W) (hW : W ∈ normalSet B I) : W.IsCoframe (rowForms B ((e W).1.submatrix I id)) :=
    (he W).isCoframe_rows ((mem_normalSet_iff_det (he W)).1 hW)
  refine continuousOn_pi.2 fun s => ContinuousOn.congr ?_ fun W hW => normalCoord_eq (hco W hW) s
  exact (continuous_pluckerCoord_rowForms hc _).continuousOn.div
    (continuous_pluckerCoord_rowForms hc _).continuousOn fun W hW =>
      (mem_normalSet_iff (hco W hW)).1 hW

variable (B) in
/-- Every subspace is complementary to some basis vectors. -/
theorem exists_mem_normalSet (W : Grassmannian ℂ V c) : ∃ I, W ∈ normalSet B I := by
  obtain ⟨p, hp, -⟩ := exists_isProjector B W
  obtain ⟨I, -, hI⟩ := hp.exists_rows
  exact ⟨I, (mem_normalSet_iff_det hp).2 hI⟩

end FurtherNotions.WeightFiltration
