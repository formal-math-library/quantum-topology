/-
Summands of unitary corepresentations: inclusions in a direct sum and isometric intertwiners.
-/
import Canon.QuantumGroup.Corepresentation

/-!
# Summands of a unitary corepresentation

The inclusions `W_i ⟶ W₁ ⊕ ⋯ ⊕ W_N` are isometric intertwiners whose range projections sum to the
identity, and a nonzero intertwiner that starts at an irreducible corepresentation is a multiple of
an isometry.
-/

noncomputable section

universe u

namespace Published.CompactQuantumGroup

open CategoryTheory MonoidalCategory Matrix UnitaryCorep TensorCat.DaggerCategory

variable {n : ℕ} {G : CompactMatrixQuantumGroup.{u} n}

/-- A nonzero intertwiner that starts at an irreducible corepresentation is a multiple of an
isometric intertwiner. -/
theorem exists_isometry_of_ne_zero {V W : UnitaryCorep G} (hV : V.IsIrreducible) {f : V ⟶ W}
    (hf : f ≠ 0) : ∃ g : V ⟶ W, g ≫ dagger g = 𝟙 V := by
  obtain ⟨c, hc⟩ := hV.2 (f ≫ dagger f)
  have hm : (Hom.matrix f).conjTranspose * Hom.matrix f = c • (1 : Matrix _ _ ℂ) :=
    congrArg Hom.matrix hc
  have hne : Hom.matrix f ≠ 0 := fun h => hf (hom_ext h)
  obtain ⟨b, hb⟩ : ∃ b, (fun a => Hom.matrix f a b) ≠ 0 := by
    by_contra! h
    exact hne (Matrix.ext fun a b => congrFun (h b) a)
  have hcb : c = ((∑ a, ‖Hom.matrix f a b‖ ^ 2 : ℝ) : ℂ) := by
    have h := congrFun (congrFun hm b) b
    rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h
    rw [← h, Matrix.mul_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  set r : ℝ := ∑ a, ‖Hom.matrix f a b‖ ^ 2 with hr
  have hpos : 0 < r := by
    obtain ⟨a, ha⟩ := Function.ne_iff.1 hb
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨a, Finset.mem_univ a, by
      have : 0 < ‖Hom.matrix f a b‖ := norm_pos_iff.2 ha
      positivity⟩
  refine ⟨(((Real.sqrt r)⁻¹ : ℝ) : ℂ) • f, ?_⟩
  rw [LinearMap.map_smulₛₗ, Linear.smul_comp, Linear.comp_smul, smul_smul, hc, hcb, smul_smul]
  have h1 : (((Real.sqrt r)⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) (((Real.sqrt r)⁻¹ : ℝ) : ℂ) * (r : ℂ) =
      1 := by
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne', Complex.ofReal_one]
  rw [h1, one_smul]

/-- The composition of two isometric intertwiners is isometric. -/
theorem isometry_comp {U V W : UnitaryCorep G} {g : U ⟶ V} {f : V ⟶ W} (hg : g ≫ dagger g = 𝟙 U)
    (hf : f ≫ dagger f = 𝟙 V) : (g ≫ f) ≫ dagger (g ≫ f) = 𝟙 U := by
  rw [dagger_comp, Category.assoc, ← Category.assoc f, hf, Category.id_comp, hg]

/-- The tensor product of a corepresentation with an isometric intertwiner is isometric. -/
theorem isometry_whiskerLeft (U : UnitaryCorep G) {V W : UnitaryCorep G} {f : V ⟶ W}
    (hf : f ≫ dagger f = 𝟙 V) : (U ◁ f) ≫ dagger (U ◁ f) = 𝟙 (U ⊗ V) := by
  have hd : dagger (U ◁ f) = U ◁ dagger f :=
    hom_ext ((Matrix.conjTranspose_finKron _ _).trans
      (congrArg (fun T => Matrix.finKron T (Hom.matrix f).conjTranspose) Matrix.conjTranspose_one))
  rw [hd, ← whiskerLeft_comp, hf, whiskerLeft_id]

variable {N : ℕ} (W : Fin N → UnitaryCorep G)

/-- The numbering of the basis vectors of a direct sum. -/
def directSumEquiv : (Σ i, Fin (W i).dim) ≃ Fin (directSum W).dim :=
  finSigmaFinEquiv

theorem directSum_mat_apply (x y : Σ i, Fin (W i).dim) :
    (directSum W).mat (directSumEquiv W x) (directSumEquiv W y) =
      Matrix.blockDiagonal' (fun i => (W i).mat) x y :=
  congrArg₂ (Matrix.blockDiagonal' fun i => (W i).mat) (Equiv.symm_apply_apply _ x)
    (Equiv.symm_apply_apply _ y)

/-- The matrix of the inclusion of a summand in a direct sum. -/
def inclusionMatrix (i : Fin N) : Matrix (Fin (directSum W).dim) (Fin (W i).dim) ℂ :=
  Matrix.of fun p q => if (directSumEquiv W).symm p = ⟨i, q⟩ then 1 else 0

theorem inclusionMatrix_mem_intertwiners (i : Fin N) :
    inclusionMatrix W i ∈ intertwiners (W i) (directSum W) := by
  rw [mem_intertwiners]
  refine Matrix.ext fun p q => ?_
  obtain ⟨x, rfl⟩ := (directSumEquiv W).surjective p
  rw [Matrix.mul_apply, Matrix.mul_apply, ← (directSumEquiv W).sum_comp,
    Finset.sum_eq_single (⟨i, q⟩ : Σ i, Fin (W i).dim)]
  · obtain ⟨j, k⟩ := x
    rw [directSum_mat_apply]
    simp only [scalarMat, Matrix.map_apply, inclusionMatrix, Matrix.of_apply,
      Equiv.symm_apply_apply, if_true, map_one, mul_one]
    rcases eq_or_ne j i with rfl | hij
    · rw [Matrix.blockDiagonal'_apply_eq, Finset.sum_eq_single k]
      · simp
      · intro l _ hl
        rw [if_neg, map_zero, zero_mul]
        simpa using fun h => hl h.symm
      · simp
    · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hij]
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [if_neg, map_zero, zero_mul]
      exact fun h => hij (congrArg Sigma.fst h)
  · intro r _ hr
    simp only [scalarMat, Matrix.map_apply, inclusionMatrix, Matrix.of_apply,
      Equiv.symm_apply_apply, if_neg hr, map_zero, mul_zero]
  · simp

/-- The inclusion of a summand in a direct sum. -/
def inclusion (i : Fin N) : W i ⟶ directSum W :=
  homMk (inclusionMatrix W i) (inclusionMatrix_mem_intertwiners W i)

/-- The inclusion of a summand is isometric. -/
theorem inclusion_dagger (i : Fin N) : inclusion W i ≫ dagger (inclusion W i) = 𝟙 (W i) := by
  refine hom_ext (Matrix.ext fun p q => ?_)
  rw [matrix_comp, matrix_dagger, inclusion, matrix_homMk, matrix_id, Matrix.mul_apply,
    ← (directSumEquiv W).sum_comp, Finset.sum_eq_single (⟨i, q⟩ : Σ i, Fin (W i).dim)]
  · simp [inclusionMatrix, Matrix.one_apply, eq_comm]
  · intro r _ hr
    simp [inclusionMatrix, hr]
  · simp

/-- The ranges of the inclusions of two different summands are orthogonal. -/
theorem inclusion_dagger_of_ne {i j : Fin N} (hij : i ≠ j) :
    inclusion W i ≫ dagger (inclusion W j) = 0 := by
  refine hom_ext (Matrix.ext fun p q => ?_)
  rw [matrix_comp, matrix_dagger, inclusion, inclusion, matrix_homMk, matrix_homMk, matrix_zero,
    Matrix.mul_apply]
  refine Finset.sum_eq_zero fun r _ => ?_
  simp only [inclusionMatrix, Matrix.conjTranspose_apply, Matrix.of_apply]
  split_ifs with h h'
  · exact absurd (congrArg Sigma.fst (h'.symm.trans h)) hij
  all_goals simp

/-- The range projections of the inclusions sum to the identity. -/
theorem sum_dagger_inclusion :
    ∑ i, dagger (inclusion W i) ≫ inclusion W i = 𝟙 (directSum W) := by
  refine hom_ext (Matrix.ext fun p q => ?_)
  obtain ⟨x, rfl⟩ := (directSumEquiv W).surjective p
  obtain ⟨y, rfl⟩ := (directSumEquiv W).surjective q
  refine (congrFun (congrFun (map_sum (AddMonoidHom.mk' Hom.matrix matrix_add) _ _) _) _).trans ?_
  rw [Matrix.sum_apply, matrix_id, Matrix.one_apply]
  simp only [AddMonoidHom.mk'_apply, matrix_comp, matrix_dagger, inclusion, matrix_homMk,
    Matrix.mul_apply, Matrix.conjTranspose_apply, inclusionMatrix, Matrix.of_apply,
    Equiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq]
  refine (Fintype.sum_sigma' fun i r => (if x = ⟨i, r⟩ then (1 : ℂ) else 0) *
    star (if y = ⟨i, r⟩ then (1 : ℂ) else 0)).symm.trans ?_
  simp

/-- The direct sum of corepresentations with the inclusions and projections. -/
def directSumBicone : Limits.Bicone W where
  pt := directSum W
  π i := dagger (inclusion W i)
  ι := inclusion W
  ι_π i j := by
    split_ifs with h
    · subst h
      exact inclusion_dagger W i
    · exact inclusion_dagger_of_ne W h

/-- The direct sum is a biproduct. -/
def isBilimitDirectSum : (directSumBicone W).IsBilimit :=
  Limits.isBilimitOfTotal _ (sum_dagger_inclusion W)

/-- A nonzero intertwiner to a direct sum has a nonzero component. -/
theorem exists_component_ne_zero {V : UnitaryCorep G} {f : V ⟶ directSum W} (hf : f ≠ 0) :
    ∃ i, f ≫ dagger (inclusion W i) ≠ 0 := by
  by_contra! h
  refine hf ?_
  rw [← Category.comp_id f, ← sum_dagger_inclusion, Preadditive.comp_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [← Category.assoc, h i, Limits.zero_comp]

/-- A direct sum of pieces of corepresentations is a piece of their direct sum. -/
def retractDirectSum {U : Fin N → UnitaryCorep G} (f : ∀ i, W i ⟶ U i)
    (hf : ∀ i, f i ≫ dagger (f i) = 𝟙 (W i)) : Retract (directSum W) (directSum U) where
  i := ∑ i, dagger (inclusion W i) ≫ f i ≫ inclusion U i
  r := ∑ i, dagger (inclusion U i) ≫ dagger (f i) ≫ inclusion W i
  retract := by
    rw [Preadditive.sum_comp, ← sum_dagger_inclusion W]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Preadditive.comp_sum, Finset.sum_eq_single i]
    · simp only [Category.assoc]
      rw [← Category.assoc (inclusion U i), inclusion_dagger, Category.id_comp,
        ← Category.assoc (f i), hf, Category.id_comp]
    · intro j _ hj
      simp only [Category.assoc]
      rw [← Category.assoc (inclusion U i), inclusion_dagger_of_ne U hj.symm, Limits.zero_comp,
        Limits.comp_zero, Limits.comp_zero]
    · exact fun h => absurd (Finset.mem_univ i) h

/-- The identity of a corepresentation is zero exactly in dimension zero. -/
theorem id_eq_zero_iff (V : UnitaryCorep G) : 𝟙 V = 0 ↔ V.dim = 0 := by
  constructor
  · intro h
    by_contra h0
    have h1 := congrFun (congrFun (congrArg Hom.matrix h) ⟨0, Nat.pos_of_ne_zero h0⟩)
      ⟨0, Nat.pos_of_ne_zero h0⟩
    rw [matrix_id, matrix_zero, Matrix.one_apply_eq, Matrix.zero_apply] at h1
    exact one_ne_zero h1
  · intro h
    have : IsEmpty (Fin V.dim) := by rw [h]; infer_instance
    exact hom_ext (Subsingleton.elim _ _)

/-- An isometric intertwiner that starts at a corepresentation of positive dimension is not zero. -/
theorem ne_zero_of_isometry {V U : UnitaryCorep G} (hV : V.dim ≠ 0) {f : V ⟶ U}
    (hf : f ≫ dagger f = 𝟙 V) : f ≠ 0 := by
  rintro rfl
  exact hV ((id_eq_zero_iff V).1 (hf.symm.trans Limits.zero_comp))

/-- The embedding of a piece of positive dimension is not zero. -/
theorem retract_ne_zero {V U : UnitaryCorep G} (hV : V.dim ≠ 0) (r : Retract V U) : r.i ≠ 0 :=
  fun h => hV ((id_eq_zero_iff V).1 (by rw [← r.retract, h, Limits.zero_comp]))

/-- A corepresentation of positive dimension that is a direct sum has a nonzero intertwiner to one
of the summands. -/
theorem exists_ne_zero_to_summand {V : UnitaryCorep G} (hV : V.dim ≠ 0) (e : V ≅ directSum W) :
    ∃ (i : Fin N) (g : V ⟶ W i), g ≠ 0 := by
  obtain ⟨i, hi⟩ := exists_component_ne_zero W (retract_ne_zero hV (Retract.ofIso e))
  exact ⟨i, _, hi⟩

end Published.CompactQuantumGroup

end
