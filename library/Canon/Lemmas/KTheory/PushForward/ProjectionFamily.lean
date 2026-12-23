/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.GroupRestriction
import Canon.KTheory.ThomClass
import Canon.Lemmas.KTheory.Banach.IdempotentOps

/-!
# Classes with compact supports of families of projections

An equivariant continuous family of idempotent matrices over a space, with a limit at infinity, has
a class in the equivariant `K`-theory with compact supports of the space: the class of the family
minus that of the limit.  The Thom class of a representation with spinors is the class of the
graphs of Clifford multiplication.

## Main results

* `KTheory.IsProjectionFamily.compactClass`: the class of a family.
* `KTheory.IsProjectionFamily.k0Map_compactClass`: its pull-back along a proper map.
* `KTheory.IsProjectionFamily.compactClass_summand`: a constant summand does not change the class.
* `KTheory.SpinorModule.compactClass_isProjectionFamily`: Thom classes.
-/

noncomputable section

open Matrix Topology

namespace KTheory

open CompactOperatorBundle SpinorModule

section summand

variable {G : Type*} [Group G] [TopologicalSpace G] {A : Type*} [Semiring A] [Algebra ℂ A]
  {σ : G →* (A →ₐ[ℂ] A)} {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {ρ : G →* Matrix ι ι ℂ} {π : G →* Matrix κ κ ℂ} {i : Matrix κ ι ℂ} {q : Matrix ι κ ℂ}
  {R : Matrix κ κ ℂ}

omit [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ] in
/-- The image of a scalar matrix under a map of algebras. -/
theorem map_algHom_algebraMap {B : Type*} [Semiring B] [Algebra ℂ B] (N : Matrix ι κ ℂ)
    (f : A →ₐ[ℂ] B) : (N.map (algebraMap ℂ A)).map f = N.map (algebraMap ℂ B) :=
  Matrix.ext fun _ _ => f.commutes _

/-- The class of an idempotent on a direct summand plus a constant one. -/
theorem idemClass_summand_add (hρ : Continuous ρ) (hπ : Continuous π) (hqi : q * i = 1)
    (hi : ∀ g, π g * i = i * ρ g) (hq : ∀ g, ρ g * q = q * π g)
    (hR : IsIdempotentElem (R.map (algebraMap ℂ A))) (hRi : R * i = 0) (hqR : q * R = 0)
    (hπR : ∀ g, π g * R = R * π g) {e : Matrix ι ι A} (he : IsIdempotentElem e)
    (heq : Intertwines σ ρ ρ e) {e' : Matrix κ κ A} (he' : IsIdempotentElem e')
    (heq' : Intertwines σ π π e')
    (hee : e' = i.map (algebraMap ℂ A) * e * q.map (algebraMap ℂ A) + R.map (algebraMap ℂ A)) :
    idemClass σ π hπ e' he' heq' = idemClass σ ρ hρ e he heq +
      idemClass σ π hπ (R.map (algebraMap ℂ A)) hR (intertwines_map_algebraMap hπR) := by
  have hqi' : q.map (algebraMap ℂ A) * i.map (algebraMap ℂ A) = 1 := by
    rw [← Matrix.map_mul, hqi, Matrix.map_one _ (map_zero _) (map_one _)]
  have hRi' : R.map (algebraMap ℂ A) * i.map (algebraMap ℂ A) = 0 := by
    rw [← Matrix.map_mul, hRi, Matrix.map_zero _ (map_zero _)]
  have hqR' : q.map (algebraMap ℂ A) * R.map (algebraMap ℂ A) = 0 := by
    rw [← Matrix.map_mul, hqR, Matrix.map_zero _ (map_zero _)]
  have hI : Intertwines σ π ρ (i.map (algebraMap ℂ A)) := intertwines_map_algebraMap hi
  have hQ : Intertwines σ ρ π (q.map (algebraMap ℂ A)) := intertwines_map_algebraMap hq
  have hRR : Intertwines σ π π (R.map (algebraMap ℂ A)) := intertwines_map_algebraMap hπR
  rw [← idemClass_fromBlocks hρ hπ he hR heq hRR]
  refine idemClass_congr _ _ _ _ _ _
    ⟨fromRows (e * q.map (algebraMap ℂ A)) (R.map (algebraMap ℂ A)),
      fromCols (i.map (algebraMap ℂ A) * e) (R.map (algebraMap ℂ A)), ?_, ?_, fun g => ?_,
      fun g => ?_⟩
  · rw [fromCols_mul_fromRows, hR.eq, hee]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc e e, he.eq]
  · rw [fromRows_mul_fromCols, hR.eq, ← Matrix.mul_assoc (R.map (algebraMap ℂ A)), hRi',
      Matrix.zero_mul, Matrix.mul_assoc e _ (R.map (algebraMap ℂ A)), hqR', Matrix.mul_zero,
      Matrix.mul_assoc e, ← Matrix.mul_assoc (q.map (algebraMap ℂ A)), hqi', Matrix.one_mul, he.eq]
  · have hmap (s : Matrix ι κ A) (t : Matrix κ κ A) :
        (fromRows s t).map (σ g) = fromRows (s.map (σ g)) (t.map (σ g)) := by
      ext (i | i) j <;> simp
    rw [hmap, blockRep_apply, fromBlocks_map, fromBlocks_mul_fromRows, Matrix.fromRows_mul,
      Matrix.map_zero _ (map_zero _), Matrix.map_zero _ (map_zero _), Matrix.zero_mul,
      Matrix.zero_mul, add_zero, zero_add, (heq.mul hQ) g, hRR g]
  · have hmap (s : Matrix κ ι A) (t : Matrix κ κ A) :
        (fromCols s t).map (σ g) = fromCols (s.map (σ g)) (t.map (σ g)) := by
      ext i (j | j) <;> simp
    rw [hmap, blockRep_apply, fromBlocks_map, fromCols_mul_fromBlocks, Matrix.mul_fromCols,
      Matrix.map_zero _ (map_zero _), Matrix.map_zero _ (map_zero _), Matrix.mul_zero,
      Matrix.mul_zero, add_zero, zero_add, (hI.mul heq) g, hRR g]

end summand

section family

variable {G T ι κ : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace T] [MulAction G T]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- An equivariant continuous family `M` of idempotent matrices that tends to `D` at infinity. -/
structure IsProjectionFamily (ρ : G →* Matrix ι ι ℂ) (M : T → Matrix ι ι ℂ) (D : Matrix ι ι ℂ) :
    Prop where
  /-- The representation is continuous. -/
  continuous_rep : Continuous ρ
  /-- The family is continuous. -/
  continuous_values : Continuous M
  /-- Its values are idempotent. -/
  mul_self : ∀ t, M t * M t = M t
  /-- So is the limit. -/
  limit_mul_self : D * D = D
  /-- The family is equivariant. -/
  rep_values : ∀ g t, ρ g * M t = M (g • t) * ρ g
  /-- The limit is fixed. -/
  rep_limit : ∀ g, ρ g * D = D * ρ g
  /-- The family tends to the limit at infinity. -/
  small : ∀ i j (ε : ℝ), 0 < ε → ∃ K : Set T, IsCompact K ∧ ∀ t ∉ K, ‖M t i j - D i j‖ < ε

namespace IsProjectionFamily

variable [ContinuousSMul G T] {ρ : G →* Matrix ι ι ℂ} {M : T → Matrix ι ι ℂ} {D : Matrix ι ι ℂ}
  (h : IsProjectionFamily ρ M D)

/-- The family as a matrix over the functions on the space with a unit adjoined. -/
def matrix : Matrix ι ι (Unitization ℂ (trivialTwisting G T ℂ).sectionAlgebra) :=
  Matrix.of fun i j => algebraMap ℂ _ (D i j) + ↑(scalarSection (G := G) (fun t => M t i j - D i j)
    ((h.continuous_values.matrix_elem i j).sub continuous_const) (h.small i j))

/-- Its scalar part is the limit. -/
theorem map_fst_matrix : h.matrix.map (Unitization.fstHom ℂ _) = D := by
  ext i j
  simp [matrix, Unitization.algebraMap_eq_inl]

/-- Its values are those of the family. -/
theorem map_evalAt_matrix (r : (trivialProjectiveRep G ℂ).Frames T) :
    h.matrix.map (evalAt r) = (M r.1).map (algebraMap ℂ (ℂ →L[ℂ] ℂ)) := by
  ext i j
  simp only [matrix, map_apply, of_apply, evalAt, map_add, AlgHom.commutes,
    Unitization.lift_apply, NonUnitalAlgHom.toAlgHom_apply, Unitization.fst_inr, map_zero,
    Unitization.snd_inr, zero_add]
  simp [scalarSection, Algebra.algebraMap_eq_smul_one, ← add_smul]

/-- The matrix is idempotent. -/
theorem isIdempotentElem_matrix : IsIdempotentElem h.matrix :=
  matrix_ext (by rw [Matrix.map_mul, h.map_fst_matrix, h.limit_mul_self])
    fun r => by rw [Matrix.map_mul, h.map_evalAt_matrix, ← Matrix.map_mul, h.mul_self]

/-- The matrix is fixed by the group. -/
theorem intertwines_matrix : Intertwines (trivialTwisting G T ℂ).action ρ ρ h.matrix := fun g => by
  have hr : ∀ {B : Type} [Semiring B] [Algebra ℂ B]
      (f : Unitization ℂ (trivialTwisting G T ℂ).sectionAlgebra →ₐ[ℂ] B),
      ((ρ g).map (algebraMap ℂ _)).map f = (ρ g).map (algebraMap ℂ B) := fun f => by
    ext i j
    simp
  refine matrix_ext ?_ fun r => ?_
  · have hfst : (h.matrix.map ((trivialTwisting G T ℂ).action g)).map (Unitization.fstHom ℂ _) =
        D := by
      ext i j
      simp [matrix, CompactOperatorBundle.action, Unitization.algebraMap_eq_inl]
    rw [Matrix.map_mul, Matrix.map_mul, hfst, h.map_fst_matrix]
    have he : ((ρ g).map (algebraMap ℂ (Unitization ℂ
        (trivialTwisting G T ℂ).sectionAlgebra))).map (Unitization.fstHom ℂ _) = ρ g := by
      ext i j
      simp
    rw [he, h.rep_limit g]
  · have hev : (h.matrix.map ((trivialTwisting G T ℂ).action g)).map (evalAt r) =
        h.matrix.map (evalAt (g⁻¹ • r)) := by
      ext i j
      simp [matrix, evalAt, CompactOperatorBundle.action, CompactOperatorBundle.translate,
        Unitization.algebraMap_eq_inl]
    rw [Matrix.map_mul, Matrix.map_mul, hev, hr, h.map_evalAt_matrix, h.map_evalAt_matrix,
      ← Matrix.map_mul, ← Matrix.map_mul]
    refine congrArg (fun M => Matrix.map M (algebraMap ℂ (ℂ →L[ℂ] ℂ))) ?_
    change ρ g * M (g⁻¹ • r.1) = M r.1 * ρ g
    rw [h.rep_values, smul_inv_smul]

omit [ContinuousSMul G T] in
include h in
/-- The matrix of the limit is idempotent. -/
theorem isIdempotentElem_limit {R : Type*} [Semiring R] [Algebra ℂ R] :
    IsIdempotentElem (D.map (algebraMap ℂ R)) := by
  rw [IsIdempotentElem, ← Matrix.map_mul, h.limit_mul_self]

/-- **The class with compact supports of a family of idempotents** with a limit at infinity: the
class of the family minus that of the limit. -/
def compactClass : equivariantK0 (trivialTwisting G T ℂ).action :=
  idemClass _ ρ h.continuous_rep h.matrix h.isIdempotentElem_matrix h.intertwines_matrix -
    idemClass _ ρ h.continuous_rep (D.map (algebraMap ℂ _)) h.isIdempotentElem_limit
      (intertwines_map_algebraMap h.rep_limit)

/-- The class depends only on the representation, the family and the limit. -/
theorem compactClass_congr {ρ' : G →* Matrix ι ι ℂ} {M' : T → Matrix ι ι ℂ} {D' : Matrix ι ι ℂ}
    (h' : IsProjectionFamily ρ' M' D') (hρ : ρ = ρ') (hM : M = M') (hD : D = D') :
    h.compactClass = h'.compactClass := by
  subst hρ hM hD
  rfl

/-- The class has compact supports. -/
theorem augmentation_compactClass : (trivialTwisting G T ℂ).augmentation h.compactClass = 0 := by
  rw [compactClass, map_sub, augmentation, map_idemClass, map_idemClass, sub_eq_zero]
  exact idemClass_of_eq _ _ _ _ _ (h.map_fst_matrix.trans
    (map_algHom_algebraMap D (Unitization.fstHom ℂ _)).symm)

section pull

variable {K T' : Type*} [Group K] [TopologicalSpace K] [TopologicalSpace T'] [MulAction K T']
  {φ : K →ₜ* G} {f : T' → Along φ T}

omit [ContinuousSMul G T] in
include h in
/-- The pull-back of a family along a proper map. -/
theorem comp (hf : IsProperMap f) (hφ : ∀ (k : K) t, f (k • t) = k • f t) :
    IsProjectionFamily (ρ.comp φ.toMonoidHom) (fun t => M (f t).out) D where
  continuous_rep := h.continuous_rep.comp (map_continuous φ)
  continuous_values := h.continuous_values.comp hf.continuous
  mul_self _ := h.mul_self _
  limit_mul_self := h.limit_mul_self
  rep_values k t := (h.rep_values (φ k) (f t).out).trans
    (congrArg (fun s => M (Along.out s) * ρ (φ k)) (hφ k t).symm)
  rep_limit k := h.rep_limit (φ k)
  small i j ε hε := by
    obtain ⟨C, hC, hs⟩ := h.small i j ε hε
    exact ⟨f ⁻¹' C, hf.isCompact_preimage hC, fun t ht => hs _ ht⟩

variable [ContinuousSMul K T']

/-- **The pull-back of the class of a family** is the class of the pulled back family. -/
theorem k0Map_compactClass {F : (trivialProjectiveRep K ℂ).Frames T' →
      Along φ ((trivialProjectiveRep G ℂ).Frames T)}
    (hF : IsBundleMap (trivialTwisting K T' ℂ) ((trivialTwisting G T ℂ).along φ) f F)
    (hf : IsProperMap f) (hφ : ∀ (k : K) t, f (k • t) = k • f t) :
    hF.k0Map hf h.compactClass = (h.comp hf hφ).compactClass := by
  have hr : hF.k0Map hf = restrictMap (φ := φ.toMonoidHom) (hF.unitMap_action hf)
      (map_continuous φ) := equivariantK0.hom_ext fun P => by
    rw [restrictMap_of, IsBundleMap.k0Map, AddMonoidHom.comp_apply, equivariantK0.restrict_of,
      equivariantK0.map_of]
    rfl
  rw [hr, compactClass, map_sub, restrictMap_idemClass, restrictMap_idemClass, compactClass]
  refine congrArg₂ (· - ·) (idemClass_of_eq _ _ _ _ _ ?_) (idemClass_of_eq _ _ _ _ _ ?_)
  · refine Matrix.ext fun i j => (map_add (hF.unitMap hf) _ _).trans
      (congrArg₂ (· + ·) (AlgHom.commutes (hF.unitMap hf) _) ?_)
    simp only [IsBundleMap.unitMap, Unitization.lift_apply, NonUnitalAlgHom.toAlgHom_apply,
      Unitization.fst_inr, map_zero, zero_add, Unitization.snd_inr]
    refine congrArg Unitization.inr (Subtype.ext (funext fun p => ?_))
    have hp : (F p).out.1 = (f p.1).out := congrArg Along.out (hF.proj_map p)
    change (M (F p).out.1 i j - D i j) • (1 : ℂ →L[ℂ] ℂ) = _
    rw [hp]
    rfl
  · exact Matrix.ext fun i j => AlgHom.commutes (hF.unitMap hf) _

end pull

section summand

variable {π : G →* Matrix κ κ ℂ} {i : Matrix κ ι ℂ} {q : Matrix ι κ ℂ} {R : Matrix κ κ ℂ}

/-- The matrix of a family on a direct summand plus a constant one. -/
theorem matrix_eq_summand {M' : T → Matrix κ κ ℂ} {D' : Matrix κ κ ℂ}
    (hM : ∀ t, M' t = i * M t * q + R) (hD : D' = i * D * q + R)
    (h' : IsProjectionFamily π M' D') : h'.matrix =
      i.map (algebraMap ℂ _) * h.matrix * q.map (algebraMap ℂ _) + R.map (algebraMap ℂ _) := by
  refine matrix_ext ?_ fun r => ?_
  · rw [h'.map_fst_matrix, Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_mul,
      h.map_fst_matrix, map_algHom_algebraMap, map_algHom_algebraMap, map_algHom_algebraMap, hD]
    rfl
  · rw [h'.map_evalAt_matrix, Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_mul,
      h.map_evalAt_matrix, map_algHom_algebraMap, map_algHom_algebraMap, map_algHom_algebraMap, hM,
      Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_mul]

/-- **A family on a direct summand plus a constant one** has the class of the family. -/
theorem compactClass_summand (hqi : q * i = 1) (hi : ∀ g, π g * i = i * ρ g)
    (hq : ∀ g, ρ g * q = q * π g) (hR : R * R = R) (hRi : R * i = 0) (hqR : q * R = 0)
    (hπR : ∀ g, π g * R = R * π g) {M' : T → Matrix κ κ ℂ} {D' : Matrix κ κ ℂ}
    (hM : ∀ t, M' t = i * M t * q + R) (hD : D' = i * D * q + R)
    (h' : IsProjectionFamily π M' D') : h'.compactClass = h.compactClass := by
  have hR' : IsIdempotentElem (R.map (algebraMap ℂ
      (Unitization ℂ (trivialTwisting G T ℂ).sectionAlgebra))) := by
    rw [IsIdempotentElem, ← Matrix.map_mul, hR]
  have h₁ := idemClass_summand_add h.continuous_rep h'.continuous_rep hqi hi hq hR' hRi hqR hπR
    h.isIdempotentElem_matrix h.intertwines_matrix h'.isIdempotentElem_matrix h'.intertwines_matrix
    (h.matrix_eq_summand hM hD h')
  have h₂ := idemClass_summand_add (σ := (trivialTwisting G T ℂ).action) h.continuous_rep
    h'.continuous_rep hqi hi hq hR' hRi hqR hπR h.isIdempotentElem_limit
    (intertwines_map_algebraMap h.rep_limit) h'.isIdempotentElem_limit
    (intertwines_map_algebraMap h'.rep_limit)
    (by rw [hD, Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_mul])
  rw [compactClass, compactClass, h₁, h₂, add_sub_add_right_eq_sub]

end summand

end IsProjectionFamily

end family

section spinors

variable {G V : Type*} [Group G] [TopologicalSpace G] [AddCommGroup V] [Module ℝ V]
  [TopologicalSpace V] [MulAction G V] {q : V → ℝ} (S : SpinorModule G V q)

/-- The graph projections of Clifford multiplication are a family with the odd projection as its
limit. -/
theorem SpinorModule.isProjectionFamily : IsProjectionFamily S.rep S.graphProj S.oddProj where
  continuous_rep := S.continuous_rep
  continuous_values := by
    have hq : Continuous fun v => (q v : ℂ) := Complex.continuous_ofReal.comp S.continuous_form
    refine Continuous.smul (Continuous.inv₀ (Complex.continuous_ofReal.comp
      (continuous_const.add S.continuous_form)) fun v => Complex.ofReal_ne_zero.2
        (ne_of_gt (add_pos_of_pos_of_nonneg one_pos (S.form_nonneg v)))) ?_
    exact (continuous_const.add S.continuous_clifford).add (hq.smul continuous_const)
  mul_self := S.graphProj_mul_self
  limit_mul_self := S.oddProj_mul_self.1
  rep_values := S.rep_graphProj
  rep_limit g := (S.rep_oddProj g).1
  small := S.exists_isCompact_graphProj_le

/-- The Thom class is the class of the graph projections. -/
theorem SpinorModule.compactClass_isProjectionFamily [ContinuousSMul G V] :
    S.isProjectionFamily.compactClass = S.thomClass :=
  congrArg₂ (· - ·) (idemClass_matrix S.graphIdempotent) (idemClass_matrix S.oddIdempotent)

end spinors

end KTheory
