import Canon.Lemmas.JonesRep.Cable.CoarseGen
import Canon.Lemmas.Links3.FaceModel.JonesModel
import Canon.Published3.FaceModel.Fusion

/-!
# Fusion of the path model of Aharonov, Jones and Landau

The path model is a braided face model on the walks between any two vertices, and it can be fused
in any number `m ≠ 0` of steps: the fused model has an edge from `a` to `b` exactly when the step
from `a` to `b` is admissible for cables of `m` strands.

## Main definitions

* `Published3.FaceModel.walkOfSeg`: the walks between two vertices are the walks on the line graph.
* `Published3.FaceModel.jonesEdges`: the edges of the fused model, the normalised top vectors.

## Main results

* `Published3.FaceModel.forall_isUnitaryBraided_jonesWeight`: the path model is braided on the walks
  between any two vertices.
* `Published3.FaceModel.jonesEdges_vec_ne_zero_iff`: the edges of the fused model are the admissible
  steps.
-/

namespace Published3.FaceModel

open JonesRep JonesRep.Cable Matrix

variable {r n m : ℕ} {a b : Fin r}

/-! ### The generators on the walks between two vertices -/

/-- The walks of the path model between two vertices are the walks of the face model on the line
graph. -/
def walkOfSeg (ha : (a : ℕ) ≠ 0) : Seg r a n b ≃ Walk (lineAdj r) n a b where
  toFun p := ⟨p.1, Fin.ext p.2.1, Fin.ext p.2.2.1, fun j =>
    ⟨p.2.2.2.1 _, p.2.2.2.1 _, p.2.2.2.2 j⟩⟩
  invFun p := ⟨p.1, congrArg Fin.val p.2.1, congrArg Fin.val p.2.2.1, fun j => by
    induction j using Fin.cases with
    | zero => exact (congrArg Fin.val p.2.1).trans_ne ha
    | succ j => exact (p.2.2.2 j).2.1, fun j => (p.2.2.2 j).2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The generators of the face model with the weights of Aharonov, Jones and Landau are the braid
matrices of the walks between two vertices. -/
theorem generator_jonesWeight_eq_segGen (ha : (a : ℕ) ≠ 0) (i : Fin (n - 1)) :
    generator (lineAdj r) (jonesWeight r) n a b i =
      (segGen r a n b i).submatrix (walkOfSeg ha).symm (walkOfSeg ha).symm := by
  ext1 p q
  obtain ⟨p, rfl⟩ := (walkOfSeg ha).surjective p
  obtain ⟨q, rfl⟩ := (walkOfSeg ha).surjective q
  rw [submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply, segGen, Matrix.add_apply,
    Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, one_apply]
  by_cases h : ∀ j : Fin (n + 1), (j : ℕ) ≠ i + 1 → p.1 j = q.1 j
  · rw [generator_of_forall (p := walkOfSeg ha p) (q := walkOfSeg ha q) _ i h]
    have hpq : p = q ↔ p.1 ⟨i + 1, by omega⟩ = q.1 ⟨i + 1, by omega⟩ := by
      refine ⟨fun h' => by rw [h'], fun h' => Subtype.ext (funext fun j => ?_)⟩
      by_cases hj : (j : ℕ) = i + 1
      · rwa [show j = ⟨i + 1, by omega⟩ from Fin.ext hj]
      · exact h j hj
    have ht : segTL r a n b i p q = if q.1 ⟨i, by omega⟩ = q.1 ⟨i + 2, by omega⟩ then
        ((Real.sqrt (weight r (p.1 ⟨i + 1, by omega⟩) * weight r (q.1 ⟨i + 1, by omega⟩)) /
          weight r (q.1 ⟨i, by omega⟩) : ℝ) : ℂ) else 0 := by
      unfold segTL
      rw [q.vertex_eq (j := i) (by omega), q.vertex_eq (j := i + 2) (by omega),
        q.vertex_eq (j := i + 1) (by omega), p.vertex_eq (j := i + 1) (by omega)]
      exact if_congr ⟨fun h' => Fin.ext h'.2.2,
        fun h' => ⟨by omega, h, congrArg Fin.val h'⟩⟩ rfl rfl
    rw [ht, jonesWeight]
    congr 2
    exact if_congr hpq.symm rfl rfl
  · rw [if_neg fun h' => h fun j _ => by rw [h'], segTL, if_neg fun h' => h h'.2.1, mul_zero,
      mul_zero, add_zero]
    exact if_neg h

/-! ### Walks from `1` in front -/

/-- The walk from `1` that climbs to the vertex `a`. -/
def climb (ha : (a : ℕ) ≠ 0) : JonesRep.Path r (a - 1) a :=
  Seg.ofFun (fun j => j + 1)
    { start := rfl
      stop := Nat.succ_pred_eq_of_ne_zero ha
      ne_zero := fun _ _ => Nat.succ_ne_zero _
      lt := fun _ _ => by omega
      step := fun _ _ => Or.inl rfl }

/-- The map that puts a walk from `1` in front of a walk is an isometry. -/
theorem transpose_glueRight_mul_glueRight {N M c k ℓ : ℕ} (π : JonesRep.Path r N c)
    (h : N + k = M) : (glueRight π h : Matrix _ (Seg r c k ℓ) ℂ)ᵀ * glueRight (ℓ := ℓ) π h = 1 := by
  ext t t'
  have h1 := transpose_glueRight_mulVec π h (fun p => glueRight π h p t') t
  refine h1.trans ?_
  rw [glueRight, one_apply]
  exact if_congr ⟨fun e => (Path.glue_injective e).2, fun e => by rw [e]⟩ rfl rfl

/-- The path model of Aharonov, Jones and Landau is braided on the walks between any two
vertices. -/
theorem forall_isUnitaryBraided_jonesWeight (r n : ℕ) (a b : Fin r) :
    IsUnitaryBraided (lineAdj r) (jonesWeight r) n a b := by
  by_cases ha : (a : ℕ) = 0
  · have hempty (i : Fin (n - 1)) : IsEmpty (Walk (lineAdj r) n a b) := ⟨fun p => by
      have h1 := (p.2.2.2 ⟨0, by have := i.2; omega⟩).1
      exact h1 ((congrArg Fin.val p.2.1).trans ha)⟩
    exact ⟨fun i => mem_unitaryGroup_iff.2 (haveI := hempty i; Subsingleton.elim _ _),
      fun i j _ => haveI := hempty i; Subsingleton.elim _ _⟩
  -- the matrix that puts the walk from `1` to `a` in front
  set G : Matrix _ (Seg r a n b) ℂ := glueRight (climb ha) rfl
  have hG : Gᵀ * G = 1 := transpose_glueRight_mul_glueRight (climb ha) rfl
  have hG' : Gᵀᴴ = G := by
    ext p t
    simp only [conjTranspose_apply, transpose_apply, G, glueRight]
    split_ifs <;> simp
  let F (i : ℕ) : Matrix (JonesRep.Path r (a - 1 + n) b) (JonesRep.Path r (a - 1 + n) b) ℂ :=
    (fineGen r (a - 1 + n) b (a - 1 + i)).1
  have hF (i : Fin (n - 1)) : Gᵀ * F i = segGen r a n b i * Gᵀ :=
    transpose_glueRight_mul_fineGen (climb ha) rfl (by omega)
  constructor
  · intro i
    have hU : F i * (F i)ᴴ = 1 := mem_unitaryGroup_iff.1 (fineGen r (a - 1 + n) b (a - 1 + i)).2
    have hS : segGen r a n b i * (segGen r a n b i)ᴴ = 1 := calc
      _ = segGen r a n b i * Gᵀ * (segGen r a n b i * Gᵀ)ᴴ := by
        rw [conjTranspose_mul, hG', Matrix.mul_assoc, ← Matrix.mul_assoc Gᵀ, hG, Matrix.one_mul]
      _ = 1 := by
        rw [← hF, conjTranspose_mul, hG', Matrix.mul_assoc, ← Matrix.mul_assoc (F i), hU,
          Matrix.one_mul, hG]
    rw [generator_jonesWeight_eq_segGen ha, mem_unitaryGroup_iff, star_eq_conjTranspose,
      conjTranspose_submatrix, submatrix_mul_equiv, hS, submatrix_one_equiv]
  · intro i j hij
    have hB : F i * F j * F i = F j * F i * F j := by
      have h := congrArg Subtype.val
        ((fineGen_rel r (a - 1 + n) b).braid (a - 1 + i) (by omega))
      rwa [Nat.add_assoc, hij] at h
    have hX (i : Fin (n - 1)) (X : Matrix _ (Seg r a n b) ℂ) :
        Gᵀ * (F i * X) = segGen r a n b i * (Gᵀ * X) := by
      rw [← Matrix.mul_assoc, hF, Matrix.mul_assoc]
    have h3 (i j : Fin (n - 1)) : segGen r a n b i * segGen r a n b j * segGen r a n b i =
        Gᵀ * (F i * F j * F i * G) := by
      simp only [Matrix.mul_assoc, hX, hG, Matrix.mul_one]
    simp only [generator_jonesWeight_eq_segGen ha, submatrix_mul_equiv, h3, hB]

/-! ### The vectors that all generators multiply by `A⁻¹` -/

/-- The functions that a generator multiplies by `A⁻¹` are those killed by the Temperley–Lieb
matrix. -/
theorem generator_mulVec_eq_smul_iff (ha : (a : ℕ) ≠ 0) (f : Walk (lineAdj r) n a b → ℂ)
    (i : Fin (n - 1)) :
    generator (lineAdj r) (jonesWeight r) n a b i *ᵥ f = (kauffmanA r)⁻¹ • f ↔
      segTL r a n b i *ᵥ (f ∘ walkOfSeg ha) = 0 := by
  rw [generator_jonesWeight_eq_segGen ha, submatrix_mulVec_equiv, Equiv.symm_symm,
    Equiv.comp_symm_eq, segGen, add_mulVec, smul_mulVec, smul_mulVec, one_mulVec]
  exact add_eq_right.trans (smul_eq_zero_iff_right (kauffmanA_ne_zero r))

section Glue

variable {N M c k ℓ : ℕ} (π : JonesRep.Path r N c) (h : N + k = M)

/-- The product of the factors over the second piece of a walk. -/
theorem eta_glue_eq_segEta (t : Seg r c k ℓ) : eta r N k (π.glue t h) = segEta t := by
  have e : Finset.Ioo N (N + k) = (Finset.Ioo 0 k).map (addLeftEmbedding N) := by
    rw [Finset.map_add_left_Ioo, Nat.add_zero]
  rw [eta, e, Finset.prod_map]
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [addLeftEmbedding_apply, Path.vertex_glue_add π t h (Finset.mem_Ioo.1 hj).2.le]

/-- The value at a walk with a given beginning. -/
theorem glueRight_mulVec_glue (f : Seg r c k ℓ → ℂ) (t : Seg r c k ℓ) :
    (glueRight π h *ᵥ f) (π.glue t h) = f t := by
  rw [← transpose_glueRight_mulVec π h (glueRight π h *ᵥ f) t, mulVec_mulVec,
    transpose_glueRight_mul_glueRight, one_mulVec]

end Glue

/-- The top vector of an admissible step is killed by the Temperley–Lieb matrices. -/
theorem segTL_mulVec_segEta (h : Adm r m a b) {i : ℕ} (hi : i + 2 ≤ m) :
    segTL r a m b i *ᵥ (fun t => (segEta t : ℂ)) = 0 := by
  set π := climb h.1.ne'
  set w : JonesRep.Path r (a - 1 + m) b → ℂ := fun p => if p.vertex (a - 1) = a then
    ((∏ j ∈ Finset.Ioo ((a : ℕ) - 1) (a - 1 + m), etaFactor r (p.vertex j) : ℝ) : ℂ) else 0
  have h1 : fineTL r (a - 1 + m) b (a - 1 + i) *ᵥ w = 0 := by
    rw [fineTL_of_lt (by omega)]
    refine tl_mulVec_indicator_prod_etaFactor _ _ (fun p q hpq => ?_) (fun p hp j hj hj' => ?_) _
      (Finset.mem_Ioo.2 ⟨by simp only; omega, by simp only; omega⟩)
    · rw [p.vertex_eq (by omega : (a : ℕ) - 1 < _), q.vertex_eq (by omega : (a : ℕ) - 1 < _),
        hpq ⟨a - 1, by omega⟩ (by simp)]
    · rw [Finset.mem_Ioo] at hj
      have h2 := h.2.2.2.2.2
      have h3 := Path.vertex_last p
      exact ⟨p.two_le_of_window le_rfl hj.1 hj.2 hj' (by omega),
        p.add_two_le_of_window le_rfl hj.1 hj.2 hj' (by omega)⟩
  have h2 : (glueRight (ℓ := b) π rfl)ᵀ *ᵥ w = fun t : Seg r a m b => (segEta t : ℂ) := by
    funext t
    rw [transpose_glueRight_mulVec, ← eta_glue_eq_segEta π rfl t]
    exact if_pos (Path.vertex_glue_mid π t rfl)
  have h3 := congrArg Matrix.transpose (fineTL_mul_glueRight (k := m) (ℓ := b) π rfl i)
  rw [transpose_mul, transpose_mul, transpose_fineTL, transpose_segTL] at h3
  rw [← h2, mulVec_mulVec, ← h3, ← mulVec_mulVec, h1, mulVec_zero]

/-- A function killed by the Temperley–Lieb matrices, on the walks with a walk from `1` in front. -/
theorem tl_mulVec_glueRight_mulVec (ha : (a : ℕ) ≠ 0) {f : Seg r a m b → ℂ}
    (hf : ∀ i, i + 2 ≤ m → segTL r a m b i *ᵥ f = 0) (i : Fin (a - 1 + m - 1))
    (h1 : (a : ℕ) - 1 ≤ i) (h2 : (i : ℕ) + 2 ≤ a - 1 + m) :
    (tl r (a - 1 + m) b i).map Complex.ofReal *ᵥ (glueRight (climb ha) rfl *ᵥ f) = 0 := by
  obtain ⟨j, hj⟩ : ∃ j, (i : ℕ) = a - 1 + j := ⟨i - (a - 1), by omega⟩
  rw [← fineTL_of_lt i.2, hj, mulVec_mulVec, fineTL_mul_glueRight, ← mulVec_mulVec,
    hf j (by omega), mulVec_zero]

/-- A function killed by the Temperley–Lieb matrices is proportional to the top vector. -/
theorem mul_segEta_eq (h : Adm r m a b) {f : Seg r a m b → ℂ}
    (hf : ∀ i, i + 2 ≤ m → segTL r a m b i *ᵥ f = 0) (t t' : Seg r a m b) :
    f t * segEta t' = f t' * segEta t := by
  set π := climb h.1.ne'
  have h1 := mul_eta_eq_mul_eta _ le_rfl (tl_mulVec_glueRight_mulVec h.1.ne' hf)
    (π.glue t rfl) (π.glue t' rfl) (fun j hj => Fin.ext ?_) ?_
  · rwa [glueRight_mulVec_glue, glueRight_mulVec_glue, eta_glue_eq_segEta,
      eta_glue_eq_segEta] at h1
  · rw [← Path.vertex_eq _ j.isLt, ← Path.vertex_eq _ j.isLt]
    rcases hj with hj | hj
    · rw [Path.vertex_glue_of_le π t _ hj, Path.vertex_glue_of_le π t' _ hj]
    · rw [show (j : ℕ) = a - 1 + m by omega, Path.vertex_last, Path.vertex_last]
  · rw [Path.vertex_glue_mid, Path.vertex_last]
    exact h.2.2.2.2.2.1

/-- A function killed by the Temperley–Lieb matrices vanishes if the step is not admissible. -/
theorem eq_zero_of_not_adm_seg (ha : (a : ℕ) ≠ 0) (h : ¬ Adm r m a b) {f : Seg r a m b → ℂ}
    (hf : ∀ i, i + 2 ≤ m → segTL r a m b i *ᵥ f = 0) : f = 0 := by
  funext t
  have h1 := eq_zero_of_not_admissible _ le_rfl (tl_mulVec_glueRight_mulVec ha hf)
    ((climb ha).glue t rfl) ?_
  · rwa [glueRight_mulVec_glue] at h1
  · rw [Path.vertex_glue_mid, Path.vertex_last]
    by_contra! h'
    exact h (adm_of_seg t h'.1 h'.2)

/-! ### The edges of the fused model -/

/-- The edges of the face model that arises from the path model by fusion of `m` steps: for an
admissible step from `a` to `b` the normalised top vector. -/
noncomputable def jonesEdges (r : ℕ) (hm : m ≠ 0) :
    FusedEdges (lineAdj r) (jonesWeight r) m (kauffmanA r)⁻¹ where
  vec a b := if h : Adm r m a b then fun p =>
    ((segEta ((walkOfSeg h.1.ne').symm p) / Real.sqrt (segNorm r a m b) : ℝ) : ℂ) else 0
  generator_mulVec a b i := by
    split_ifs with h
    · rw [generator_mulVec_eq_smul_iff h.1.ne']
      have h1 : (fun p : Walk (lineAdj r) m a b => ((segEta ((walkOfSeg h.1.ne').symm p) /
          Real.sqrt (segNorm r a m b) : ℝ) : ℂ)) ∘ walkOfSeg h.1.ne' =
            ((Real.sqrt (segNorm r a m b) : ℝ) : ℂ)⁻¹ • fun t => (segEta t : ℂ) := by
        funext t
        simp [div_eq_inv_mul]
      rw [h1, mulVec_smul, segTL_mulVec_segEta h (by omega), smul_zero]
    · rw [mulVec_zero, smul_zero]
  norm a b := by
    split_ifs with h
    · right
      have h1 : ∑ t : Seg r a m b, (segEta t / Real.sqrt (segNorm r a m b)) ^ 2 = 1 := by
        simp only [div_pow, Real.sq_sqrt h.segNorm_pos.le, ← Finset.sum_div]
        exact div_self h.segNorm_pos.ne'
      rw [dotProduct, ← (walkOfSeg h.1.ne').sum_comp, ← Complex.ofReal_one, ← h1,
        Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Pi.star_apply, Equiv.symm_apply_apply, Complex.star_def, Complex.conj_ofReal, sq,
        Complex.ofReal_mul]
    · exact Or.inl rfl
  exists_eq_smul a b f hf := by
    by_cases ha : (a : ℕ) = 0
    · exact ⟨0, funext fun p =>
        absurd ((congrArg Fin.val p.2.1).trans ha) (p.2.2.2 ⟨0, Nat.pos_of_ne_zero hm⟩).1⟩
    have hf' : ∀ i, i + 2 ≤ m → segTL r a m b i *ᵥ (f ∘ walkOfSeg ha) = 0 := fun i hi =>
      (generator_mulVec_eq_smul_iff ha f ⟨i, by omega⟩).1 (hf _)
    split_ifs with h
    · obtain ⟨t⟩ := h.nonempty_seg
      refine ⟨f (walkOfSeg ha t) * Real.sqrt (segNorm r a m b) / segEta t, funext fun p => ?_⟩
      have h1 := mul_segEta_eq h hf' t ((walkOfSeg ha).symm p)
      rw [Function.comp_apply, Function.comp_apply, Equiv.apply_symm_apply] at h1
      have h2 : (segEta t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (segEta_ne_zero t)
      have h3 : ((Real.sqrt (segNorm r a m b) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 h.segNorm_pos).ne'
      rw [Pi.smul_apply, smul_eq_mul, Complex.ofReal_div]
      field_simp
      exact h1.symm
    · refine ⟨0, funext fun p => ?_⟩
      have h1 := congrFun (eq_zero_of_not_adm_seg ha h hf') ((walkOfSeg ha).symm p)
      rw [Function.comp_apply, Equiv.apply_symm_apply] at h1
      rw [h1, zero_smul]
      rfl

/-- The function of an admissible step is its normalised top vector. -/
theorem jonesEdges_vec_apply (hm : m ≠ 0) (h : Adm r m a b) (t : Seg r a m b) :
    (jonesEdges r hm).vec a b (walkOfSeg h.1.ne' t) =
      ((segEta t / Real.sqrt (segNorm r a m b) : ℝ) : ℂ) :=
  congrFun (dif_pos h) _

/-- A step that is not admissible is not an edge of the fused model. -/
theorem jonesEdges_vec_of_not_adm (hm : m ≠ 0) (h : ¬ Adm r m a b) :
    (jonesEdges r hm).vec a b = 0 :=
  dif_neg h

/-- The edges of the fused model are the admissible steps. -/
theorem jonesEdges_vec_ne_zero_iff (hm : m ≠ 0) : (jonesEdges r hm).vec a b ≠ 0 ↔ Adm r m a b := by
  refine ⟨fun h => by_contra fun h' => h (jonesEdges_vec_of_not_adm hm h'), fun h h0 => ?_⟩
  obtain ⟨t⟩ := h.nonempty_seg
  have h1 := jonesEdges_vec_apply hm h t
  rw [h0, Pi.zero_apply, eq_comm, Complex.ofReal_eq_zero] at h1
  exact div_ne_zero (segEta_ne_zero t) (Real.sqrt_pos.2 h.segNorm_pos).ne' h1

end Published3.FaceModel
