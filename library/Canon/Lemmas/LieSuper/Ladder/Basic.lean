import Canon.Lemmas.LieSuper.Ladder.Defs
import Canon.Lemmas.LieSuper.Supertrace

/-!
# The rung, the Casimir tensor and the ladder operators do not depend on the basis

The Casimir tensor `∑ c, d c ⊗ b c` of a non-degenerate form is the inverse of the form, so a sum
`∑ c, F (d c) (b c)` of a bilinear map over a basis and its dual vectors is the same for every
basis. For a homogeneous basis of a metrized Lie superalgebra this also holds when the bilinear
map is allowed to depend on the degree of the basis vector. Hence the rung operator, the Casimir
tensor and the ladder operators are the same in every homogeneous basis, and the relations
`HasRungCubic`, `HasVogelParameters` and `HasLadderValue` hold in every homogeneous basis once
they hold in one.

## Main results

* `LieSuperalgebraB.sum_dualVec_basis_congr`: `∑ c, F (d c) (b c)` does not depend on the basis.
* `LieSuperalgebraB.sum_degree_dualVec_basis_congr`: the same for a homogeneous basis and a
  bilinear map that depends on the degree.
* `LieSuperalgebraB.sum_dualVec_eq_sum_of_forall`, `LieSuperalgebraB.casimirTensor_eq_sum_tmul`,
  `LieSuperalgebraB.rung_eq_sum_of_forall`, `LieSuperalgebraB.supertrace_eq_sum_of_forall`: the
  Casimir tensor, the rung and the supertrace from any family of pairs of vectors `(u k, v k)`
  with `∑ k, B X (u k) • v k = X`.
* `LieSuperalgebraB.casimirTensor_congr`, `LieSuperalgebraB.rung_congr`,
  `LieSuperalgebraB.ladderOp_congr`: independence of the basis.
* `LieSuperalgebraB.ladderOpHom`: the ladder operator as a linear map of its argument.
* `LieSuperalgebraB.HasVogelParameters.hasRungCubic`, `LieSuperalgebraB.HasLadderValue.exists`:
  the relations in an arbitrary homogeneous basis.
* `LieSuperalgebraB.nonempty_homogeneousBasis`: a Lie superalgebra of finite dimension has a
  finite homogeneous basis.
-/

noncomputable section

open TensorProduct

namespace LieSuperalgebraB

section Ring

variable {R : Type*} [CommRing R] {L : Type*} [AddCommGroup L] [Module R L]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {ι' : Type*} [Fintype ι'] [DecidableEq ι']
  {M : Type*} [AddCommGroup M] [Module R M] {B : LinearMap.BilinForm R L}

/-- The sum `∑ c, F (d c) (w c)` of a bilinear map `F` over a basis `w` and its dual vectors `d`
with respect to a form whose matrix is invertible does not depend on the basis. -/
theorem sum_dualVec_basis_congr {w : Module.Basis ι R L} {w' : Module.Basis ι' R L}
    (hG : IsUnit (LinearMap.BilinForm.toMatrix w B).det)
    (hG' : IsUnit (LinearMap.BilinForm.toMatrix w' B).det) (F : L →ₗ[R] L →ₗ[R] M) :
    ∑ c, F (dualVec B w' c) (w' c) = ∑ c, F (dualVec B w c) (w c) := by
  have h1 : ∀ c, F (dualVec B w' c) (w' c) = ∑ j, ∑ k,
      (B (w j) (dualVec B w' c) * B (w' c) (dualVec B w k)) • F (dualVec B w j) (w k) := by
    intro c
    have e1 := sum_form_smul_dualVec hG (dualVec B w' c)
    have e2 := sum_form_dualVec_smul hG (w' c)
    calc F (dualVec B w' c) (w' c)
        = F (∑ j, B (w j) (dualVec B w' c) • dualVec B w j)
            (∑ k, B (w' c) (dualVec B w k) • w k) := by rw [e1, e2]
      _ = _ := bilin_sum_smul F _ _ _ _
  have h2 : ∀ j k, ∑ c, B (w j) (dualVec B w' c) * B (w' c) (dualVec B w k) =
      if j = k then 1 else 0 := by
    intro j k
    rw [← form_basis_dualVec hG j k]
    conv_rhs => rw [← sum_form_dualVec_smul hG' (w j)]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, h2, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]

/-- A finite family of pairs of vectors `(u k, v k)` with `∑ k, B X (u k) • v k = X` for every
`X` replaces the dual vectors and the vectors of a basis in the sum of a bilinear map: the
tensor `∑ k, u k ⊗ v k` is the Casimir tensor. -/
theorem sum_dualVec_eq_sum_of_forall {κ : Type*} [Fintype κ] {w : Module.Basis ι R L}
    (hG : IsUnit (LinearMap.BilinForm.toMatrix w B).det) (u v : κ → L)
    (huv : ∀ X : L, ∑ k, B X (u k) • v k = X) (F : L →ₗ[R] L →ₗ[R] M) :
    ∑ c, F (dualVec B w c) (w c) = ∑ k, F (u k) (v k) := by
  have h1 : ∀ c, F (dualVec B w c) (w c) =
      ∑ k, B (w c) (u k) • F (dualVec B w c) (v k) := by
    intro c
    conv_lhs => rw [← huv (w c)]
    simp only [map_sum, map_smul]
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  conv_rhs => rw [← sum_form_smul_dualVec hG (u k)]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]

/-- The coordinates of a vector in a basis are its pairings with the dual vectors. -/
theorem repr_eq_form_dualVec {w : Module.Basis ι R L}
    (hG : IsUnit (LinearMap.BilinForm.toMatrix w B).det) (X : L) (c : ι) :
    w.repr X c = B X (dualVec B w c) := by
  conv_rhs => rw [← w.sum_repr X]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    form_basis_dualVec hG, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]

end Ring

section Field

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {ι' : Type*} [Fintype ι'] [DecidableEq ι']
  {M : Type*} [AddCommGroup M] [Module K M]
  {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L}

/-- The Casimir tensor of a non-degenerate form does not depend on the basis. -/
theorem casimirTensor_congr (hB : B.Nondegenerate) (w : Module.Basis ι K L)
    (w' : Module.Basis ι' K L) : casimirTensor B w' = casimirTensor B w :=
  sum_dualVec_basis_congr
    (isUnit_iff_ne_zero.mpr ((LinearMap.BilinForm.nondegenerate_iff_det_ne_zero w).mp hB))
    (isUnit_iff_ne_zero.mpr ((LinearMap.BilinForm.nondegenerate_iff_det_ne_zero w').mp hB))
    (TensorProduct.mk K L L)

/-- A bilinear map that depends on a degree, evaluated at a vector of that degree in its second
argument, is one bilinear map: the two maps are combined through the projections onto the even
and the odd part. -/
theorem degree_bilin_eq (g : LieSuperalgebraB K L) (F : ZMod 2 → L →ₗ[K] L →ₗ[K] M) {i : ZMod 2}
    (u : L) {v : L} (hv : v ∈ g.part i) :
    F i u v = ((F 0).compl₂ ((g.part 0).projection (g.part 1) g.isCompl) +
      (F 1).compl₂ ((g.part 1).projection (g.part 0) g.isCompl.symm)) u v := by
  have h01 : ∀ i : ZMod 2, i = 0 ∨ i = 1 := by decide
  simp only [LinearMap.add_apply, LinearMap.compl₂_apply]
  rcases h01 i with rfl | rfl
  · rw [Submodule.projection_apply_of_mem_left _ hv,
      Submodule.projection_apply_of_mem_right _ hv, map_zero, add_zero]
  · rw [Submodule.projection_apply_of_mem_left _ hv,
      Submodule.projection_apply_of_mem_right _ hv, map_zero, zero_add]

/-- The sum `∑ c, F |c| (d c) (b c)` over a homogeneous basis `b` of a metrized Lie superalgebra
and its dual vectors `d`, for a bilinear map `F` that depends on the degree `|c|` of the vector,
does not depend on the homogeneous basis. -/
theorem sum_degree_dualVec_basis_congr (h : g.IsMetrized B) (b : g.HomogeneousBasis ι)
    (b' : g.HomogeneousBasis ι') (F : ZMod 2 → L →ₗ[K] L →ₗ[K] M) :
    ∑ c, F (b'.degree c) (dualVec B b'.basis c) (b'.basis c) =
      ∑ c, F (b.degree c) (dualVec B b.basis c) (b.basis c) := by
  simp only [degree_bilin_eq g F _ (b.mem_part _), degree_bilin_eq g F _ (b'.mem_part _)]
  exact sum_dualVec_basis_congr (h.isUnit_det_toMatrix b.basis) (h.isUnit_det_toMatrix b'.basis) _

/-- A finite family of pairs of vectors `(u k, v k)`, with `v k` homogeneous of degree `q k` and
`∑ k, B X (u k) • v k = X` for every `X`, replaces the dual vectors and the vectors of a
homogeneous basis of a metrized Lie superalgebra in the sum of a bilinear map that depends on
the degree. -/
theorem sum_degree_dualVec_eq_sum_of_forall {κ : Type*} [Fintype κ] (h : g.IsMetrized B)
    (b : g.HomogeneousBasis ι) (u v : κ → L) (q : κ → ZMod 2) (hv : ∀ k, v k ∈ g.part (q k))
    (huv : ∀ X : L, ∑ k, B X (u k) • v k = X) (F : ZMod 2 → L →ₗ[K] L →ₗ[K] M) :
    ∑ c, F (b.degree c) (dualVec B b.basis c) (b.basis c) = ∑ k, F (q k) (u k) (v k) := by
  simp only [degree_bilin_eq g F _ (b.mem_part _), degree_bilin_eq g F _ (hv _)]
  exact sum_dualVec_eq_sum_of_forall (h.isUnit_det_toMatrix b.basis) u v huv _

/-- The Casimir tensor of a non-degenerate form is `∑ k, u k ⊗ v k` for every finite family of
pairs of vectors with `∑ k, B X (u k) • v k = X` for every `X`. -/
theorem casimirTensor_eq_sum_tmul {κ : Type*} [Fintype κ] (hB : B.Nondegenerate)
    (w : Module.Basis ι K L) (u v : κ → L) (huv : ∀ X : L, ∑ k, B X (u k) • v k = X) :
    casimirTensor B w = ∑ k, u k ⊗ₜ[K] v k :=
  sum_dualVec_eq_sum_of_forall
    (isUnit_iff_ne_zero.mpr ((LinearMap.BilinForm.nondegenerate_iff_det_ne_zero w).mp hB))
    u v huv (TensorProduct.mk K L L)

/-- The bilinear map whose sum over the dual vectors and the vectors of a homogeneous basis is
the rung operator: `(u, v) ↦ (ad u ∘ P^i) ⊗ ad v` for a degree `i`, where `P` is the parity
operator. -/
def rungBilin (g : LieSuperalgebraB K L) (i : ZMod 2) :
    L →ₗ[K] L →ₗ[K] Module.End K (L ⊗[K] L) :=
  LinearMap.mk₂ K
    (fun u v => TensorProduct.map (g.bracket u ∘ₗ g.parityOperator ^ i.val) (g.bracket v))
    (fun u u' v => by rw [map_add, LinearMap.add_comp, TensorProduct.map_add_left])
    (fun c u v => by rw [map_smul, LinearMap.smul_comp, TensorProduct.map_smul_left])
    (fun u v v' => by rw [map_add, TensorProduct.map_add_right])
    (fun c u v => by rw [map_smul, TensorProduct.map_smul_right])

/-- The rung operator of a metrized Lie superalgebra from a finite family of pairs of vectors
`(u k, v k)`, with `v k` homogeneous of degree `q k` and `∑ k, B X (u k) • v k = X` for every
`X`: it is `∑ k, (ad (u k) ∘ P^(q k)) ⊗ ad (v k)`. -/
theorem rung_eq_sum_of_forall {κ : Type*} [Fintype κ] (h : g.IsMetrized B)
    (b : g.HomogeneousBasis ι) (u v : κ → L) (q : κ → ZMod 2) (hv : ∀ k, v k ∈ g.part (q k))
    (huv : ∀ X : L, ∑ k, B X (u k) • v k = X) :
    rung g B b = ∑ k, TensorProduct.map (g.bracket (u k) ∘ₗ g.parityOperator ^ (q k).val)
      (g.bracket (v k)) :=
  sum_degree_dualVec_eq_sum_of_forall h b u v q hv huv (rungBilin g)

/-- The supertrace of an endomorphism of a metrized Lie superalgebra in a homogeneous basis `b`
with dual vectors `d`: it is `∑ c, (-1)^|c| B (f (b c)) (d c)`. -/
theorem supertrace_eq_sum_form (h : g.IsMetrized B) (b : g.HomogeneousBasis ι)
    (f : Module.End K L) :
    g.supertrace f =
      ∑ c, (-1 : K) ^ (b.degree c).val * B (f (b.basis c)) (dualVec B b.basis c) := by
  rw [LieSuper.supertrace_eq_matrix_supertrace g.part g.isCompl b.basis b.degree b.mem_part,
    Matrix.supertrace_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [LinearMap.toMatrix_apply, repr_eq_form_dualVec (h.isUnit_det_toMatrix b.basis)]

/-- The supertrace of an endomorphism of a metrized Lie superalgebra from a finite family of
pairs of vectors `(u k, v k)`, with `v k` homogeneous of degree `q k` and
`∑ k, B X (u k) • v k = X` for every `X`: it is `∑ k, (-1)^(q k) B (f (v k)) (u k)`. -/
theorem supertrace_eq_sum_of_forall {κ : Type*} [Fintype κ] (h : g.IsMetrized B)
    (b : g.HomogeneousBasis ι) (u v : κ → L) (q : κ → ZMod 2) (hv : ∀ k, v k ∈ g.part (q k))
    (huv : ∀ X : L, ∑ k, B X (u k) • v k = X) (f : Module.End K L) :
    g.supertrace f = ∑ k, (-1 : K) ^ (q k).val * B (f (v k)) (u k) := by
  rw [supertrace_eq_sum_form h b]
  exact sum_degree_dualVec_eq_sum_of_forall h b u v q hv huv fun i =>
    (-1 : K) ^ i.val • (B.compl₁₂ f LinearMap.id).flip

/-- The rung operator of a metrized Lie superalgebra does not depend on the homogeneous basis. -/
theorem rung_congr (h : g.IsMetrized B) (b : g.HomogeneousBasis ι) (b' : g.HomogeneousBasis ι') :
    rung g B b' = rung g B b :=
  sum_degree_dualVec_basis_congr h b b' (rungBilin g)

/-- The ladder operator `M_k` as a linear map of its argument. -/
def ladderOpHom (g : LieSuperalgebraB K L) (B : LinearMap.BilinForm K L)
    (b : g.HomogeneousBasis ι) : ℕ → Module.End K L →ₗ[K] Module.End K L
  | 0 => g.supertrace.smulRight LinearMap.id
  | k + 1 => ∑ a, LinearMap.mulRight K (g.bracket (dualVec B b.basis a)) ∘ₗ
      ladderOpHom g B b k ∘ₗ LinearMap.mulRight K (g.bracket (b.basis a))

/-- The linear map `ladderOpHom` has the values of the ladder operator. -/
theorem ladderOpHom_apply (g : LieSuperalgebraB K L) (B : LinearMap.BilinForm K L)
    (b : g.HomogeneousBasis ι) (k : ℕ) (X : Module.End K L) :
    ladderOpHom g B b k X = ladderOp g B b k X := by
  induction k generalizing X with
  | zero => rfl
  | succ k ih =>
    simp only [ladderOpHom, ladderOp, LinearMap.sum_apply, LinearMap.comp_apply,
      LinearMap.mulRight_apply, ih, Module.End.mul_eq_comp]

/-- The ladder operators of a metrized Lie superalgebra do not depend on the homogeneous
basis. -/
theorem ladderOp_congr (h : g.IsMetrized B) (b : g.HomogeneousBasis ι)
    (b' : g.HomogeneousBasis ι') (k : ℕ) (X : Module.End K L) :
    ladderOp g B b' k X = ladderOp g B b k X := by
  induction k generalizing X with
  | zero => rfl
  | succ k ih =>
    let F : L →ₗ[K] L →ₗ[K] Module.End K L :=
      LinearMap.mk₂ K (fun u v => ladderOpHom g B b k (X ∘ₗ g.bracket v) ∘ₗ g.bracket u)
        (fun u u' v => by rw [map_add, LinearMap.comp_add])
        (fun c u v => by rw [map_smul, LinearMap.comp_smul])
        (fun u v v' => by rw [map_add, LinearMap.comp_add, map_add, LinearMap.add_comp])
        (fun c u v => by rw [map_smul, LinearMap.comp_smul, map_smul, LinearMap.smul_comp])
    have h1 := sum_dualVec_basis_congr (h.isUnit_det_toMatrix b.basis)
      (h.isUnit_det_toMatrix b'.basis) F
    simp only [F, LinearMap.mk₂_apply, ladderOpHom_apply] at h1
    simp only [ladderOp, ih]
    exact h1

/-- A cubic relation for the rung in one homogeneous basis of a metrized Lie superalgebra holds
in every homogeneous basis. -/
theorem HasRungCubic.congr (h : g.IsMetrized B) {b : g.HomogeneousBasis ι}
    (b' : g.HomogeneousBasis ι') {e₁ e₂ e₃ κ : K} (hc : g.HasRungCubic B b e₁ e₂ e₃ κ) :
    g.HasRungCubic B b' e₁ e₂ e₃ κ := by
  intro x y
  rw [rung_congr h b b', casimirTensor_congr h.nondegenerate b.basis b'.basis]
  exact hc x y

/-- A metrized Lie superalgebra with Vogel parameters `a`, `b`, `c` satisfies the cubic relation
for the rung in every homogeneous basis. -/
theorem HasVogelParameters.hasRungCubic (h : g.IsMetrized B) {a b c : K}
    (hv : g.HasVogelParameters B a b c) (w : g.HomogeneousBasis ι) :
    g.HasRungCubic B w (-(a + b + c)) (a * b + b * c + c * a) (-(a * b * c)) (a * b * c) := by
  obtain ⟨_, n, w₀, hw⟩ := hv
  exact hw.congr h w

/-- The Vogel parameters of a metrized Lie superalgebra from the Killing form and the cubic
relation for the rung in a homogeneous basis indexed by any finite type. -/
theorem HasVogelParameters.of_hasRungCubic (h : g.IsMetrized B) {a b c : K}
    (hk : ∀ x y : L, g.supertrace (g.bracket x ∘ₗ g.bracket y) = 2 * (a + b + c) * B x y)
    (w : g.HomogeneousBasis ι)
    (hc : g.HasRungCubic B w (-(a + b + c)) (a * b + b * c + c * a) (-(a * b * c)) (a * b * c)) :
    g.HasVogelParameters B a b c := by
  let e := Fintype.equivFin ι
  let w' : g.HomogeneousBasis (Fin (Fintype.card ι)) :=
    ⟨w.basis.reindex e, fun j => w.degree (e.symm j), fun j => by
      rw [Module.Basis.reindex_apply]
      exact w.mem_part _⟩
  exact ⟨hk, _, w', hc.congr h w'⟩

/-- A ladder value of a metrized Lie superalgebra is attained in every homogeneous basis. -/
theorem HasLadderValue.exists (h : g.IsMetrized B) {k : ℕ} {c : K}
    (hv : g.HasLadderValue B k c) (w : g.HomogeneousBasis ι) :
    ∃ z y : L, z ∈ g.part 0 ∧ g.bracket z y ≠ 0 ∧
      ladderOp g B w k (g.bracket z) y = c • g.bracket z y := by
  obtain ⟨n, w₀, z, y, hz, hzy, hl⟩ := hv
  exact ⟨z, y, hz, hzy, by rw [ladderOp_congr h w₀ w, hl]⟩

/-- A Lie superalgebra of finite dimension over a field has a finite homogeneous basis, made of
a basis of the even part and a basis of the odd part. -/
theorem nonempty_homogeneousBasis [FiniteDimensional K L] (g : LieSuperalgebraB K L) :
    ∃ n : ℕ, Nonempty (g.HomogeneousBasis (Fin n)) := by
  classical
  have h01 : ∀ i : ZMod 2, i = 0 ∨ i = 1 := by decide
  have hint : DirectSum.IsInternal g.part :=
    (DirectSum.isInternal_submodule_iff_isCompl g.part (i := 0) (j := 1) (by decide)
      (Set.ext fun x => ⟨fun _ => h01 x, fun _ => Set.mem_univ x⟩)).mpr g.isCompl
  let v : ∀ i : ZMod 2, Module.Basis (Fin (Module.finrank K (g.part i))) K (g.part i) :=
    fun i => Module.finBasis K (g.part i)
  let e := Fintype.equivFin (Σ i : ZMod 2, Fin (Module.finrank K (g.part i)))
  refine ⟨_, ⟨⟨(hint.collectedBasis v).reindex e, fun j => (e.symm j).1, fun j => ?_⟩⟩⟩
  rw [Module.Basis.reindex_apply]
  exact hint.collectedBasis_mem v _

end Field

end LieSuperalgebraB
