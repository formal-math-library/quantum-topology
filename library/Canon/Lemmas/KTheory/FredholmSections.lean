/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.GroupRestriction
import Canon.Lemmas.KTheory.ConjugationContinuity
import Canon.Lemmas.KTheory.ProjectiveSections
import Canon.Lemmas.KTheory.TwistingClasses
import Mathlib.Tactic.NoncommRing

/-!
# Sections of Fredholm operators

Twisted `K`-theory can also be described by the invariant sections of the bundle of Fredholm
operators of a twisting, up to homotopy.  Such a section, unitary up to compact operators, has an
index in the group of idempotent matrices over the sections of compact operators.  Pull-back of
classes takes the index of a section to the index of the pulled back section.

## Main results

* `KTheory.CompactOperatorBundle.FredholmSection`: invariant sections of Fredholm operators.
* `KTheory.CompactOperatorBundle.FredholmSection.index`: the class of such a section.
* `KTheory.CompactOperatorBundle.FredholmSection.twistedMap_index`,
  `KTheory.CompactOperatorBundle.FredholmSection.pullbackClass_index`: pull-back.
* `KTheory.CompactOperatorBundle.FredholmSection.alongClass_index`: restriction.
* `KTheory.CompactOperatorBundle.FredholmSection.ofIsometry`: constant sections, such as the shift.
* `KTheory.CompactOperatorBundle.FredholmSection.index_eq_of_kernel`: for surjective operators the
  class is that of the bundle of kernels.
-/

noncomputable section

open Matrix
open scoped Topology

namespace KTheory.CompactOperatorBundle

/-- A function applied to the entries of a matrix with two rows. -/
theorem map_matrix_two {R S : Type*} (f : R → S) (a b c d : R) :
    (!![a, b; c, d]).map f = !![f a, f b; f c, f d] :=
  Matrix.ext fun i j => by fin_cases i <;> fin_cases j <;> rfl

/-- Equivariant idempotents with equal representations and equal matrices are equal. -/
theorem idempotent_congr {G R : Type*} [Group G] [TopologicalSpace G] [Semiring R] [Algebra ℂ R]
    {α : G →* (R →ₐ[ℂ] R)} {n : ℕ} {ρ ρ' : G →* Matrix (Fin n) (Fin n) ℂ} {hc : Continuous ρ}
    {hc' : Continuous ρ'} {M M' : Matrix (Fin n) (Fin n) R} (hρ : ρ = ρ') (hM : M = M')
    {h₁ : IsIdempotentElem M}
    {h₂ : ∀ g, (ρ g).map (algebraMap ℂ R) * M.map (α g) = M * (ρ g).map (algebraMap ℂ R)}
    {h₁' : IsIdempotentElem M'}
    {h₂' : ∀ g, (ρ' g).map (algebraMap ℂ R) * M'.map (α g) = M' * (ρ' g).map (algebraMap ℂ R)} :
    (⟨n, ρ, hc, M, h₁, h₂⟩ : EquivariantIdempotent α) = ⟨n, ρ', hc', M', h₁', h₂'⟩ := by
  subst hρ hM
  rfl

variable {G X H P : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G X H P}

/-- A section vanishing at infinity stays one after composition with a strongly continuous
equivariant family of contractions. -/
theorem IsSection.contraction_mul {B : P → H →L[ℂ] H} (hb : ∀ p, ‖B p‖ ≤ 1)
    (hB : ∀ v : H, Continuous fun p => B p v)
    (ha : ∀ p (u : unitary (H →L[ℂ] H)), B (τ.act p u) = star (u : H →L[ℂ] H) * B p * u)
    {s : P → H →L[ℂ] H} (hs : τ.IsSection s) : τ.IsSection fun p => B p * s p := by
  refine ⟨continuous_iff_continuousAt.2 fun p => ?_, fun p => (hs.2.1 p).clm_comp (B p),
    fun p u => ?_, fun ε hε => ?_⟩
  · have h₁ := tendsto_iff_norm_sub_tendsto_zero.1 (hs.1.tendsto p)
    have h₂ := tendsto_iff_norm_sub_tendsto_zero.1
      ((continuous_mul_of_isCompactOperator hb hB (hs.2.1 p)).tendsto p)
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun q => ?_)
      (by simpa only [add_zero] using h₁.add h₂))
    calc ‖B q * s q - B p * s p‖ = ‖B q * (s q - s p) + (B q * s p - B p * s p)‖ := by
          rw [mul_sub, sub_add_sub_cancel]
      _ ≤ ‖B q * (s q - s p)‖ + ‖B q * s p - B p * s p‖ := norm_add_le _ _
      _ ≤ ‖s q - s p‖ + ‖B q * s p - B p * s p‖ := by
          gcongr
          exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hb q))
  · have hu : (u : H →L[ℂ] H) * star (u : H →L[ℂ] H) = 1 := Unitary.mul_star_self_of_mem u.2
    change B (τ.act p u) * s (τ.act p u) = _
    rw [ha, hs.2.2.1]
    calc star (u : H →L[ℂ] H) * B p * u * (star (u : H →L[ℂ] H) * s p * u)
        = star (u : H →L[ℂ] H) * B p * (u * star (u : H →L[ℂ] H)) * s p * u := by
          simp only [mul_assoc]
      _ = star (u : H →L[ℂ] H) * (B p * s p) * u := by rw [hu, mul_one, mul_assoc _ (B p)]
  · obtain ⟨K, hK, h⟩ := hs.2.2.2 ε hε
    exact ⟨K, hK, fun p hp => ((norm_mul_le _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (hb p))).trans_lt (h p hp)⟩

variable (τ) in
/-- An **invariant section of the bundle of Fredholm operators** of a twisting: a family of
contractions `T p` of the Hilbert space, one for each frame `p`, that is continuous at each vector
together with its adjoint, with `T (p u) = u⁻¹ T(p) u` for unitary `u`, fixed by the group, for
which `1 - T*T` and `1 - TT*` are sections of compact operators that vanish at infinity. -/
structure FredholmSection where
  /-- The operator at a frame. -/
  op : P → H →L[ℂ] H
  /-- The operators are contractions. -/
  norm_op_le_one : ∀ p, ‖op p‖ ≤ 1
  /-- They are strongly continuous. -/
  continuous_op : ∀ v : H, Continuous fun p => op p v
  /-- Their adjoints are strongly continuous. -/
  continuous_star_op : ∀ v : H, Continuous fun p => star (op p) v
  /-- They are the values of a section. -/
  op_act : ∀ p (u : unitary (H →L[ℂ] H)), op (τ.act p u) = star (u : H →L[ℂ] H) * op p * u
  /-- The section is invariant. -/
  op_smul : ∀ (g : G) p, op (g • p) = op p
  /-- The operators are injective up to compact operators. -/
  isSection_left : τ.IsSection fun p => 1 - star (op p) * op p
  /-- They are surjective up to compact operators. -/
  isSection_right : τ.IsSection fun p => 1 - op p * star (op p)

namespace FredholmSection

variable (T : τ.FredholmSection)

/-- The section `1 - T*T`; for a partial isometry it is the projection on the kernel. -/
def left : τ.sectionAlgebra :=
  ⟨_, T.isSection_left⟩

/-- The section `1 - TT*`; for a partial isometry it is the projection on the cokernel. -/
def right : τ.sectionAlgebra :=
  ⟨_, T.isSection_right⟩

/-- The composites of a section with the Fredholm operators. -/
def mulLeft (s : τ.sectionAlgebra) : τ.sectionAlgebra :=
  ⟨_, IsSection.contraction_mul T.norm_op_le_one T.continuous_op T.op_act s.2⟩

/-- The composites of a section with the adjoints of the Fredholm operators. -/
def starMulLeft (s : τ.sectionAlgebra) : τ.sectionAlgebra :=
  ⟨fun p => star (T.op p) * s.1 p, IsSection.contraction_mul
    (fun p => (norm_star (T.op p)).trans_le (T.norm_op_le_one p)) T.continuous_star_op
    (fun p u => by rw [T.op_act, star_mul, star_mul, star_star, mul_assoc]) s.2⟩

/-- Values of the adjoint at a translated frame. -/
theorem translate_left (g : G) : τ.translate g T.left = T.left :=
  Subtype.ext (funext fun p => by
    change 1 - star (T.op (g⁻¹ • p)) * T.op (g⁻¹ • p) = 1 - star (T.op p) * T.op p
    rw [T.op_smul])

/-- The section `1 - TT*` is invariant. -/
theorem translate_right (g : G) : τ.translate g T.right = T.right :=
  Subtype.ext (funext fun p => by
    change 1 - T.op (g⁻¹ • p) * star (T.op (g⁻¹ • p)) = 1 - T.op p * star (T.op p)
    rw [T.op_smul])

/-- Composition with the Fredholm operators commutes with the translations. -/
theorem translate_mulLeft (g : G) (s : τ.sectionAlgebra) :
    τ.translate g (T.mulLeft s) = T.mulLeft (τ.translate g s) :=
  Subtype.ext (funext fun p => by
    change T.op (g⁻¹ • p) * s.1 (g⁻¹ • p) = T.op p * s.1 (g⁻¹ • p)
    rw [T.op_smul])

/-- Composition with the adjoints commutes with the translations. -/
theorem translate_starMulLeft (g : G) (s : τ.sectionAlgebra) :
    τ.translate g (T.starMulLeft s) = T.starMulLeft (τ.translate g s) :=
  Subtype.ext (funext fun p => by
    change star (T.op (g⁻¹ • p)) * s.1 (g⁻¹ • p) = star (T.op p) * s.1 (g⁻¹ • p)
    rw [T.op_smul])

/-- The products of the entries of the idempotent of a section of Fredholm operators. -/
theorem entries_mul : T.left * T.left * (T.left * T.left) +
      T.starMulLeft (T.right + T.right * T.right) * T.mulLeft T.left = T.left * T.left ∧
    T.left * T.left * T.starMulLeft (T.right + T.right * T.right) +
        (T.starMulLeft (T.right + T.right * T.right) +
          T.starMulLeft (T.right + T.right * T.right) * -(T.right * T.right)) =
      T.starMulLeft (T.right + T.right * T.right) ∧
    T.mulLeft T.left * (T.left * T.left) +
        (T.mulLeft T.left + -(T.right * T.right) * T.mulLeft T.left) = T.mulLeft T.left ∧
    T.mulLeft T.left * T.starMulLeft (T.right + T.right * T.right) + (-(T.right * T.right) +
        (-(T.right * T.right) + -(T.right * T.right) * -(T.right * T.right))) =
      -(T.right * T.right) := by
  have key (A B : H →L[ℂ] H) :
      (1 - B * A) * (1 - B * A) * ((1 - B * A) * (1 - B * A)) +
          B * (1 - A * B + (1 - A * B) * (1 - A * B)) * (A * (1 - B * A)) =
        (1 - B * A) * (1 - B * A) ∧
      (1 - B * A) * (1 - B * A) * (B * (1 - A * B + (1 - A * B) * (1 - A * B))) +
          (B * (1 - A * B + (1 - A * B) * (1 - A * B)) +
            B * (1 - A * B + (1 - A * B) * (1 - A * B)) * -((1 - A * B) * (1 - A * B))) =
        B * (1 - A * B + (1 - A * B) * (1 - A * B)) ∧
      A * (1 - B * A) * ((1 - B * A) * (1 - B * A)) +
          (A * (1 - B * A) + -((1 - A * B) * (1 - A * B)) * (A * (1 - B * A))) =
        A * (1 - B * A) ∧
      A * (1 - B * A) * (B * (1 - A * B + (1 - A * B) * (1 - A * B))) +
          (-((1 - A * B) * (1 - A * B)) + (-((1 - A * B) * (1 - A * B)) +
            -((1 - A * B) * (1 - A * B)) * -((1 - A * B) * (1 - A * B)))) =
        -((1 - A * B) * (1 - A * B)) := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> noncomm_ring
  exact ⟨Subtype.ext (funext fun p => (key (T.op p) (star (T.op p))).1),
    Subtype.ext (funext fun p => (key (T.op p) (star (T.op p))).2.1),
    Subtype.ext (funext fun p => (key (T.op p) (star (T.op p))).2.2.1),
    Subtype.ext (funext fun p => (key (T.op p) (star (T.op p))).2.2.2)⟩

/-- The equivariant idempotent `(a², T*(b + b²); Ta, 1 - b²)` of a section of Fredholm operators,
where `a = 1 - T*T` and `b = 1 - TT*`. -/
def idempotent : EquivariantIdempotent τ.action where
  rank := 2
  rep := 1
  continuous_rep := continuous_const
  matrix := !![((T.left * T.left : τ.sectionAlgebra) : Unitization ℂ τ.sectionAlgebra),
    (T.starMulLeft (T.right + T.right * T.right) : τ.sectionAlgebra);
    (T.mulLeft T.left : τ.sectionAlgebra), 1 + (-(T.right * T.right) : τ.sectionAlgebra)]
  isIdempotentElem := by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := T.entries_mul
    rw [IsIdempotentElem, Matrix.mul_fin_two]
    simp only [mul_add, add_mul, mul_one, one_mul, add_assoc]
    simp only [← Unitization.inr_mul, ← Unitization.inr_add, add_left_comm _ (1 : Unitization ℂ _)]
    rw [h₁, h₂, h₃, h₄]
  equivariant g := by
    rw [MonoidHom.one_apply, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul,
      Matrix.mul_one, map_matrix_two, map_add, map_one, action_inr, action_inr, action_inr,
      action_inr, T.translate_starMulLeft, T.translate_mulLeft, map_neg, map_add, map_mul, map_mul,
      T.translate_left, T.translate_right]

variable (τ) in
/-- The constant section of the identity operator. -/
def one : τ.FredholmSection where
  op _ := 1
  norm_op_le_one _ := ContinuousLinearMap.norm_id_le
  continuous_op _ := continuous_const
  continuous_star_op _ := continuous_const
  op_act _ u := by rw [mul_one, Unitary.star_mul_self_of_mem u.2]
  op_smul _ _ := rfl
  isSection_left := by
    rw [star_one, mul_one, sub_self]
    exact isSection_zero
  isSection_right := by
    rw [star_one, mul_one, sub_self]
    exact isSection_zero

section surjective

variable {T} (h : ∀ p, T.op p * star (T.op p) = 1)

include h in
/-- Where the operators are surjective partial isometries, `1 - T*T` is the projection on their
kernels. -/
theorem left_mul_left : T.left * T.left = T.left :=
  Subtype.ext (funext fun p => by
    change (1 - star (T.op p) * T.op p) * (1 - star (T.op p) * T.op p) = 1 - star (T.op p) * T.op p
    refine IsIdempotentElem.one_sub ?_
    rw [IsIdempotentElem, mul_assoc, ← mul_assoc (T.op p), h, one_mul])

include h in
/-- The idempotent of a section of surjective partial isometries is diagonal. -/
theorem idempotent_matrix_eq : T.idempotent.matrix =
    !![(T.left : Unitization ℂ τ.sectionAlgebra), 0; 0, 1] := by
  have hr : T.right = 0 := Subtype.ext (funext fun p => sub_eq_zero.2 (h p).symm)
  have hm : T.mulLeft T.left = 0 := Subtype.ext (funext fun p => by
    change T.op p * (1 - star (T.op p) * T.op p) = 0
    rw [mul_sub, ← mul_assoc, h, mul_one, one_mul, sub_self])
  have hs : T.starMulLeft 0 = 0 := Subtype.ext (funext fun p => mul_zero (star (T.op p)))
  simp only [idempotent, left_mul_left h, hr, hm, mul_zero, add_zero, hs, neg_zero,
    Unitization.inr_zero]

include h in
/-- The idempotent of a section of surjective partial isometries is the direct sum of the projection
on the kernels and of the unit. -/
theorem of_idempotent_eq : equivariantK0.of T.idempotent =
    equivariantK0.of (τ.idempotentOfSection T.left (left_mul_left h) T.translate_left) +
      equivariantK0.of (EquivariantIdempotent.ofRep τ.action (1 : G →* Matrix (Fin 1) (Fin 1) ℂ)
        continuous_const) := by
  have hρ : (1 : G →* Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℂ) =
      EquivariantIdempotent.sumRep (1 : G →* Matrix (Fin 1) (Fin 1) ℂ) 1 :=
    MonoidHom.ext fun g => by
      change (1 : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℂ) = reindex finSumFinEquiv finSumFinEquiv
        (fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 (1 : Matrix (Fin 1) (Fin 1) ℂ))
      rw [fromBlocks_one, reindex_apply, submatrix_one_equiv]
  have hM : T.idempotent.matrix = reindex finSumFinEquiv finSumFinEquiv
      (fromBlocks (τ.idempotentOfSection T.left (left_mul_left h) T.translate_left).matrix 0 0
        (1 : Matrix (Fin 1) (Fin 1) (Unitization ℂ τ.sectionAlgebra))) := by
    rw [idempotent_matrix_eq h]
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> rfl
  rw [← equivariantK0.of_sum]
  exact congrArg equivariantK0.of (idempotent_congr hρ hM)

end surjective

section index

variable [IsTopologicalGroup G] [CompactSpace G]

/-- The difference of the idempotents of a section of Fredholm operators and of the identity has
rank zero. -/
theorem sub_mem_twistedK : equivariantK0.of T.idempotent - equivariantK0.of (one τ).idempotent ∈
    τ.twistedK := by
  rw [twistedK, AddMonoidHom.mem_ker, map_sub, sub_eq_zero, augmentation, equivariantK0.map_of,
    equivariantK0.map_of]
  refine congrArg equivariantK0.of (EquivariantIdempotent.mk_congr ?_)
  simp only [idempotent, map_matrix_two, map_add, map_one, Unitization.fstHom_apply,
    Unitization.fst_inr]

/-- The **index** of a section of Fredholm operators. -/
def index : τ.twistedK :=
  ⟨_, T.sub_mem_twistedK⟩

/-- Where the operators are surjective partial isometries, the index is the class of the projection
on their kernels. -/
theorem index_eq_of_kernel (h : ∀ p, T.op p * star (T.op p) = 1) :
    (T.index : equivariantK0 τ.action) =
      equivariantK0.of (τ.idempotentOfSection T.left (left_mul_left h) T.translate_left) := by
  have h₁ (p : P) : (one τ).op p * star ((one τ).op p) = 1 := by
    change (1 : H →L[ℂ] H) * star 1 = 1
    rw [star_one, mul_one]
  have h₂ : (one τ).left = 0 := Subtype.ext (funext fun p => by
    change (1 : H →L[ℂ] H) - star 1 * 1 = 0
    rw [star_one, mul_one, sub_self])
  have h₃ : equivariantK0.of (τ.idempotentOfSection (one τ).left (left_mul_left h₁)
      (one τ).translate_left) = 0 :=
    equivariantK0.of_eq_zero_of_matrix_eq_zero _ (Matrix.ext fun _ _ =>
      (congrArg _ h₂).trans (Unitization.inr_zero ℂ))
  change equivariantK0.of T.idempotent - equivariantK0.of (one τ).idempotent = _
  rw [of_idempotent_eq h, of_idempotent_eq h₁, h₃, zero_add, add_sub_cancel_right]

end index

section comp

variable {G' Y Q : Type*} [Group G'] [TopologicalSpace G'] [TopologicalSpace Y] [MulAction G' Y]
  [ContinuousSMul G' Y] [TopologicalSpace Q] [MulAction G' Q] {σ : CompactOperatorBundle G' Y H Q}
  {φ : G' →ₜ* G} {f : Y → Along φ X} {F : Q → Along φ P} (hF : IsBundleMap σ (τ.along φ) f F)
  (hf : IsProperMap f)

/-- A section of Fredholm operators pulled back along a map of twistings. -/
def comp : σ.FredholmSection where
  op q := T.op (F q).out
  norm_op_le_one _ := T.norm_op_le_one _
  continuous_op v := (T.continuous_op v).comp hF.continuous_map
  continuous_star_op v := (T.continuous_star_op v).comp hF.continuous_map
  op_act q u := by
    rw [hF.map_act]
    exact T.op_act _ u
  op_smul g q := by
    rw [hF.map_smul]
    exact T.op_smul (φ g) _
  isSection_left := hF.isSection_comp hf T.isSection_left
  isSection_right := hF.isSection_comp hf T.isSection_right

/-- The idempotent of a section of Fredholm operators is pulled back to that of the section that is
pulled back. -/
theorem k0Map_of_idempotent : hF.k0Map hf (equivariantK0.of T.idempotent) =
    equivariantK0.of (T.comp hF hf).idempotent := by
  have hu (s : τ.sectionAlgebra) : hF.unitMap hf (s : Unitization ℂ τ.sectionAlgebra) =
      (hF.sectionMap hf s : σ.sectionAlgebra) := by
    simp [IsBundleMap.unitMap]
  rw [IsBundleMap.k0Map, AddMonoidHom.comp_apply, equivariantK0.restrict_of, equivariantK0.map_of]
  refine congrArg equivariantK0.of (EquivariantIdempotent.mk_congr ?_)
  simp only [idempotent, equivariantK0.restrictIdempotent, map_matrix_two, map_add, map_one, hu]
  rfl

variable [IsTopologicalGroup G] [CompactSpace G] [IsTopologicalGroup G'] [CompactSpace G']

/-- The index of a section of Fredholm operators is pulled back to the index of the section that is
pulled back. -/
theorem twistedMap_index : hF.twistedMap hf T.index = (T.comp hF hf).index :=
  Subtype.ext ((map_sub (hF.k0Map hf) _ _).trans
    (congrArg₂ _ (T.k0Map_of_idempotent hF hf) ((one τ).k0Map_of_idempotent hF hf)))

/-- **Pull-back in the model of Fredholm operators.**  The class in degree `-d` of an invariant
section `T` of Fredholm operators over `X × ℝ^d` is pulled back along `f` to the class of the
composite of `T` and `f × id`. -/
theorem pullbackClass_index [T2Space X] [CompactSpace X] [CompactSpace Y]
    (f : EquivariantMap G' Y (Along φ X)) (d : ℕ) (T : (τ.suspension d).FredholmSection) :
    ∃ T' : (((τ.along φ).pullback f).suspension d).FredholmSection,
      (∀ q, T'.op q = T.op ⟨(((f.1 q.1.1.1).out, WithTrivialAction.mk q.1.1.2.out),
        q.1.2.1.2.out), (congrArg f.1 q.2).trans q.1.2.2⟩) ∧
          τ.pullbackClass φ f d T.index = T'.index :=
  ⟨_, fun _ => rfl, T.twistedMap_index _ _⟩

/-- **Restriction in the model of Fredholm operators.**  The class in degree `-d` of an invariant
section of Fredholm operators over `X × ℝ^d` restricts along `φ` to the class of the same operators,
on whose frames the group `G'` acts through `φ`. -/
theorem alongClass_index (φ : G' →ₜ* G) (d : ℕ) (T : (τ.suspension d).FredholmSection) :
    ∃ T' : ((τ.along φ).suspension d).FredholmSection,
      (∀ q, T'.op q = T.op ⟨((q.1.1.1.out, WithTrivialAction.mk q.1.1.2.out), q.1.2.out), q.2⟩) ∧
        τ.alongClass φ d T.index = T'.index :=
  ⟨_, fun _ => rfl, T.twistedMap_index _ _⟩

end comp

section isometry

omit [CompleteSpace H] [Nontrivial H] in
/-- Each vector is fixed by a compact operator. -/
theorem exists_isCompactOperator_apply_eq (v : H) :
    ∃ K : H →L[ℂ] H, IsCompactOperator K ∧ K v = v := by
  refine ⟨InnerProductSpace.rankOne ℂ (((‖v‖ : ℂ) ^ 2)⁻¹ • v) v,
    (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℂ v)).clm_comp
      (ContinuousLinearMap.toSpanSingleton ℂ (((‖v‖ : ℂ) ^ 2)⁻¹ • v)), ?_⟩
  rcases eq_or_ne v 0 with rfl | hv
  · exact map_zero _
  · rw [InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K]
    exact smul_inv_smul₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hv))) v

omit [Nontrivial H] in
/-- The value of a frame at an operator is strongly continuous. -/
theorem continuous_frame_apply (T : H →L[ℂ] H) (v : H) :
    Continuous fun ψ : Frame H => ψ.1 T v := by
  refine continuous_iff_continuousAt.2 fun ψ => ?_
  obtain ⟨R, hR, hv⟩ := exists_isCompactOperator_apply_eq v
  obtain ⟨K, hK, rfl⟩ : ∃ K : H →L[ℂ] H, IsCompactOperator K ∧ ψ.1 K = R :=
    ⟨ψ.inverse R, ψ.isCompactOperator_inverse hR, ψ.apply_inverse R⟩
  have h₁ := tendsto_iff_norm_sub_tendsto_zero.1
    (((Frame.continuous_apply hK).clm_apply (continuous_const (y := v))).tendsto ψ)
  have h₂ := tendsto_iff_norm_sub_tendsto_zero.1
    (((Frame.continuous_apply (show IsCompactOperator (T * K : H →L[ℂ] H) from
      hK.clm_comp T)).clm_apply (continuous_const (y := v))).tendsto ψ)
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun χ => ?_)
    (by simpa only [mul_zero, add_zero] using (h₁.const_mul ‖T‖).add h₂))
  have e (ξ : Frame H) : ξ.1 (T * K) v = ξ.1 T (ξ.1 K v) := by
    rw [ξ.map_mul]
    rfl
  calc ‖χ.1 T v - ψ.1 T v‖ = ‖χ.1 T (ψ.1 K v - χ.1 K v) + (χ.1 (T * K) v - ψ.1 (T * K) v)‖ := by
        rw [e, e, map_sub, hv]
        abel_nf
    _ ≤ ‖χ.1 T‖ * ‖ψ.1 K v - χ.1 K v‖ + ‖χ.1 (T * K) v - ψ.1 (T * K) v‖ :=
        (norm_add_le _ _).trans (add_le_add_left ((χ.1 T).le_opNorm _) _)
    _ = ‖T‖ * ‖χ.1 K v - ψ.1 K v‖ + ‖χ.1 (T * K) v - ψ.1 (T * K) v‖ := by
        rw [χ.norm_apply, norm_sub_rev]

omit [Nontrivial H] in
/-- A frame commutes with adjoints. -/
theorem star_frame_apply (ψ : Frame H) (T : H →L[ℂ] H) : star (ψ.1 T) = ψ.1 (star T) := by
  obtain ⟨w, hw⟩ := ψ.2
  rw [hw, hw, star_mul, star_mul, star_star, mul_assoc]

variable (G X) [CompactSpace X] {V : H →L[ℂ] H} (hV : star V * V = 1)
  (hc : IsCompactOperator (1 - V * star V : H →L[ℂ] H))

omit [Nontrivial H] hc in
include hV in
/-- The value of a frame at the adjoint of an isometry is surjective. -/
theorem frame_apply_mul_star (ψ : Frame H) : ψ.1 (star V) * star (ψ.1 (star V)) = 1 := by
  rw [star_frame_apply, star_star, ← ψ.map_mul, hV, ψ.map_one]

omit [Nontrivial H] in
/-- The projection on the kernel of the value of a frame at the adjoint of an isometry. -/
theorem one_sub_star_mul_frame_apply (V : H →L[ℂ] H) (ψ : Frame H) :
    1 - star (ψ.1 (star V)) * ψ.1 (star V) = ψ.1 (1 - V * star V) := by
  rw [star_frame_apply, star_star, ψ.map_sub, ψ.map_one, ψ.map_mul]

/-- The adjoint of an isometry whose range has finite codimension, as a constant section of Fredholm
operators of the untwisted bundle over a compact space. -/
def ofIsometry : (trivialTwisting G X H).FredholmSection where
  op p := p.2.1 (star V)
  norm_op_le_one p := by
    have h : ‖V‖ * ‖V‖ ≤ 1 := by
      rw [← CStarRing.norm_star_mul_self, hV]
      exact ContinuousLinearMap.norm_id_le
    exact (p.2.norm_apply _).trans_le ((norm_star V).trans_le (by nlinarith [norm_nonneg V]))
  continuous_op v := (continuous_frame_apply _ v).comp continuous_snd
  continuous_star_op v := by
    simp only [star_frame_apply, star_star]
    exact (continuous_frame_apply _ v).comp continuous_snd
  op_act _ _ := rfl
  op_smul g p := by
    rw [smul_trivialTwisting]
  isSection_left := by
    simp only [one_sub_star_mul_frame_apply]
    exact ⟨(Frame.continuous_apply hc).comp continuous_snd, fun p => p.2.isCompactOperator hc,
      fun _ _ => rfl, fun _ _ => ⟨Set.univ, isCompact_univ, fun p hp => absurd (Set.mem_univ _) hp⟩⟩
  isSection_right := by
    simp only [frame_apply_mul_star hV, sub_self]
    exact isSection_zero

end isometry

end FredholmSection

end KTheory.CompactOperatorBundle

end
