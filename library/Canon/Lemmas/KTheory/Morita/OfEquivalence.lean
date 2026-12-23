/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.TwistedPairing.MoritaEquivalence
import Canon.Lemmas.KTheory.Morita.Corner
import Canon.Lemmas.KTheory.FHT.TwistedRepresentation

/-!
# The bimodule of a stable isomorphism

## Main results

* `KTheory.CompactOperatorBundle.MoritaEquivalence.nonempty_moritaBimodule`: stably isomorphic
  bundles of algebras of compact operators have a Morita bimodule.
-/

open InnerProductSpace MulOpposite

noncomputable section

namespace KTheory.CompactOperatorBundle

namespace Pairing

variable {G X Y H₁ H₂ H V P₁ P₂ P Q : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] [Nontrivial V]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace Q] [MulAction G Q]
  {σ : CompactOperatorBundle G X H₁ P₁} {τ : CompactOperatorBundle G X H₂ P₂}
  {κ : CompactOperatorBundle G Y V Q} {ρ : CompactOperatorBundle G X H P}
  {f : EquivariantMap G (X × Y) X} (μ : Pairing σ κ ρ f) (ν : Pairing τ κ ρ f)
  (hf : IsHomeomorph f.1) (q : Q) {v : V}

/-- The translate of a multiple from the right. -/
theorem sectionsTranslate_mulRight (g : G) (b : κ.Sections) (c : ρ.Sections) :
    ρ.sectionsTranslate g (μ.mulRight hf b c) =
      μ.mulRight hf (κ.sectionsTranslate g b) (ρ.sectionsTranslate g c) :=
  Sections.ext fun r => congrArg star
    (DFunLike.congr_fun (μ.sectionsTranslate_mulLeft hf g (star b) (star c)) r)

/-- The translate of a tensor product. -/
theorem sectionsTranslate_tensorSection (g : G) (a : σ.Sections) (b : κ.Sections) :
    ρ.sectionsTranslate g (μ.tensorSection hf a b) =
      μ.tensorSection hf (σ.sectionsTranslate g a) (κ.sectionsTranslate g b) :=
  μ.sections_ext hf fun p q => by
    rw [sectionsTranslate_apply, ← μ.frame_smul, tensorSection_frame, tensorSection_frame,
      sectionsTranslate_apply, sectionsTranslate_apply]

variable [Subsingleton Y] {π : G →* unitary (V →L[ℂ] V)}

variable (π v) in
/-- The action of the group on the bimodule between two stabilisations, on all sections. -/
def linkingSMul (g : G) (c : ρ.Sections) : ρ.Sections :=
  μ.mulLeft hf (κ.matrixUnit q v ((π g : V →L[ℂ] V) v))
    (ν.mulRight hf (κ.matrixUnit q ((π g : V →L[ℂ] V) v) v) (ρ.sectionsTranslate g c))

variable {μ ν hf q}

/-- The criterion for lying in the bimodule. -/
theorem mem_linking {c : ρ.Sections} : c ∈ μ.linking ν hf q v ↔
    μ.mulLeft hf (κ.matrixUnit q v v) c = c ∧ ν.mulRight hf (κ.matrixUnit q v v) c = c :=
  and_congr_right fun _ => by
    rw [mulRight, star_matrixUnit, star_eq_iff_star_eq, eq_comm]

/-- The product of an element and the adjoint of another comes from its slice. -/
theorem tensorSection_slice_of_mem {x y : ρ.Sections} (hx : x ∈ μ.linking ν hf q v)
    (hy : y ∈ μ.linking ν hf q v) :
    μ.tensorSection hf (μ.sliceSection hf q v v (y * star x)) (κ.matrixUnit q v v) =
      y * star x := by
  rw [tensorSection_sliceSection, mulRight_mul, mulLeft_mul, hy.1, mulRight, star_matrixUnit,
    star_star, hx.1]

/-- The sections of the first bundle multiply the bimodule from the left. -/
theorem tensorSection_mul_mem (hv : ‖v‖ = 1) (a : σ.Sections) {x : ρ.Sections}
    (hx : x ∈ μ.linking ν hf q v) :
    μ.tensorSection hf a (κ.matrixUnit q v v) * x ∈ μ.linking ν hf q v := by
  refine ⟨?_, by rw [star_mul, mulLeft_mul, hx.2]⟩
  rw [mulLeft_mul, mulLeft_tensorSection, matrixUnit_mul, inner_self_eq_norm_sq_to_K, hv]
  simp

/-- The adjoint of a tensor product. -/
theorem star_tensorSection (a : σ.Sections) (w : V) :
    star (μ.tensorSection hf a (κ.matrixUnit q w w)) =
      μ.tensorSection hf (star a) (κ.matrixUnit q w w) :=
  μ.eq_of_frame_eq hf.surjective q fun p => by
    rw [tensorSection_frame]
    change star (μ.tensorSection hf a _ (μ.frame p q)) = μ.left (star (a p)) * _
    rw [tensorSection_frame, star_mul, ← μ.left_star, ← μ.right_star, matrixUnit_apply,
      ContinuousLinearMap.star_eq_adjoint (rankOne ℂ w w), adjoint_rankOne,
      (μ.commute_left_right _ _).eq]

/-- Slices of multiples from the right. -/
theorem sliceSection_mul_tensorSection (hv : ‖v‖ = 1) (a : σ.Sections) (c : ρ.Sections) :
    μ.sliceSection hf q v v (c * μ.tensorSection hf a (κ.matrixUnit q v v)) =
      μ.sliceSection hf q v v c * a := by
  refine star_injective ?_
  rw [star_sliceSection, star_mul, star_mul, star_tensorSection,
    sliceSection_tensorSection_mul μ hf q hv, star_sliceSection]

/-- The sections of the second bundle multiply the bimodule from the right. -/
theorem mul_tensorSection_mem (hv : ‖v‖ = 1) (b : τ.Sections) {x : ρ.Sections}
    (hx : x ∈ μ.linking ν hf q v) :
    x * ν.tensorSection hf b (κ.matrixUnit q v v) ∈ μ.linking ν hf q v := by
  have h := star_mem_linking (tensorSection_mul_mem hv (star b) (star_mem_linking hx))
  rwa [star_mul, star_star, star_tensorSection, star_star] at h

/-- An element with inner product zero with itself is zero. -/
theorem sliceSection_mul_star_eq_zero {x : ρ.Sections} (hx : x ∈ μ.linking ν hf q v) :
    μ.sliceSection hf q v v (x * star x) = 0 ↔ x = 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h' := tensorSection_slice_of_mem hx hx
    rw [h] at h'
    refine CStarRing.mul_star_self_eq_zero_iff x |>.1 (h'.symm.trans ?_)
    exact μ.sections_ext hf fun p q => by simp [tensorSection_frame]
  · rw [h, zero_mul]
    exact map_zero (μ.sliceMap hf q v)

/-- The norm of an element is that of its inner product. -/
theorem norm_eq_sqrt_norm_slice (hv : ‖v‖ = 1) {x : ρ.Sections} (hx : x ∈ μ.linking ν hf q v) :
    ‖x‖ = √‖μ.sliceSection hf q v v (x * star x)‖ := by
  have h : ‖κ.matrixUnit q v v‖ = 1 := by
    rw [← κ.norm_frameEval q, frameEval_apply, matrixUnit_apply, norm_rankOne, hv, mul_one]
  have h' : ‖μ.sliceSection hf q v v (x * star x)‖ = ‖x * star x‖ := by
    refine le_antisymm (μ.norm_sliceSection_le hf q hv _) ?_
    conv_lhs => rw [← tensorSection_slice_of_mem hx hx]
    simpa [h] using μ.norm_tensorSection_le hf (μ.sliceSection hf q v v (x * star x))
      (κ.matrixUnit q v v)
  rw [h', CStarRing.norm_self_mul_star, Real.sqrt_mul_self (norm_nonneg x)]

/-- The adjoint of the action. -/
theorem star_linkingSMul (g : G) (c : ρ.Sections) :
    star (μ.linkingSMul ν hf q v π g c) = ν.linkingSMul μ hf q v π g (star c) := by
  rw [linkingSMul, linkingSMul, star_mulLeft, star_mulRight, star_matrixUnit, star_matrixUnit,
    ← mulLeft_mulRight]
  rfl

/-- The identity acts trivially. -/
theorem linkingSMul_one {c : ρ.Sections} (hc : c ∈ μ.linking ν hf q v) :
    μ.linkingSMul ν hf q v π 1 c = c := by
  have h : ρ.sectionsTranslate 1 c = c := Sections.ext fun p => by simp
  rw [mem_linking] at hc
  rw [linkingSMul, h, map_one, OneMemClass.coe_one, one_apply_eq_self, hc.2, hc.1]

variable (hv : ‖v‖ = 1)

include hv

omit [TopologicalSpace G] [Nontrivial V] in
/-- The vector has inner product one with itself after a unitary operator. -/
theorem inner_rep_self (g : G) :
    inner ℂ ((π g : V →L[ℂ] V) v) ((π g : V →L[ℂ] V) v) = 1 := by
  rw [inner_self_eq_norm_sq_to_K, Unitary.norm_map (π g) v, hv]
  simp

/-- The action preserves the bimodule. -/
theorem linkingSMul_mem (g : G) (c : ρ.Sections) :
    μ.linkingSMul ν hf q v π g c ∈ μ.linking ν hf q v := by
  have h1 : inner ℂ v v = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hv]
    simp
  refine mem_linking.2 ⟨?_, ?_⟩
  · rw [linkingSMul, mulLeft_mulLeft, matrixUnit_mul, h1, one_smul]
  · rw [linkingSMul, ← mulLeft_mulRight, mulRight_mulRight, matrixUnit_mul, h1, one_smul]

variable (hq : ∀ g, g • q = κ.act q (π g))

include hq

/-- The action is multiplicative. -/
theorem linkingSMul_mul (g h : G) (c : ρ.Sections) :
    μ.linkingSMul ν hf q v π (g * h) c =
      μ.linkingSMul ν hf q v π g (μ.linkingSMul ν hf q v π h c) := by
  have hgh : ρ.sectionsTranslate (g * h) c = ρ.sectionsTranslate g (ρ.sectionsTranslate h c) :=
    Sections.ext fun p => by simp [mul_smul]
  rw [linkingSMul, linkingSMul, linkingSMul, sectionsTranslate_mulLeft, sectionsTranslate_mulRight,
    κ.sectionsTranslate_matrixUnit q hq, κ.sectionsTranslate_matrixUnit q hq, ← mulLeft_mulRight,
    mulLeft_mulLeft, mulRight_mulRight, matrixUnit_mul, matrixUnit_mul, inner_rep_self hv, one_smul,
    one_smul, hgh, map_mul]
  rfl

/-- The action preserves the inner products. -/
theorem sliceSection_linkingSMul (g : G) {x y : ρ.Sections} (hx : x ∈ μ.linking ν hf q v)
    (hy : y ∈ μ.linking ν hf q v) :
    μ.sliceSection hf q v v (μ.linkingSMul ν hf q v π g y * star (μ.linkingSMul ν hf q v π g x)) =
      σ.sectionsTranslate g (μ.sliceSection hf q v v (y * star x)) := by
  have h1 : inner ℂ v v = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hv]
    simp
  have hstar : star (ρ.sectionsTranslate g x) = ρ.sectionsTranslate g (star x) := rfl
  have hx' : ν.mulLeft hf (κ.matrixUnit q ((π g : V →L[ℂ] V) v) ((π g : V →L[ℂ] V) v))
      (ρ.sectionsTranslate g (star x)) = ρ.sectionsTranslate g (star x) := by
    rw [← κ.sectionsTranslate_matrixUnit q hq, ← sectionsTranslate_mulLeft, hx.2]
  have hmul : ρ.sectionsTranslate g y * ρ.sectionsTranslate g (star x) =
      ρ.sectionsTranslate g (y * star x) := rfl
  have key : μ.linkingSMul ν hf q v π g y * star (μ.linkingSMul ν hf q v π g x) =
      μ.tensorSection hf (σ.sectionsTranslate g (μ.sliceSection hf q v v (y * star x)))
        (κ.matrixUnit q v v) := by
    rw [linkingSMul, linkingSMul, star_mulLeft, star_mulRight, star_matrixUnit, star_matrixUnit,
      ← mulLeft_mul, ← mulRight_mul, mulRight_mul_eq, mulLeft_mulLeft, matrixUnit_mul, h1, one_smul,
      hstar, hx', hmul, ← tensorSection_slice_of_mem hx hy, sectionsTranslate_tensorSection,
      κ.sectionsTranslate_matrixUnit q hq, mulRight_tensorSection, mulLeft_tensorSection,
      matrixUnit_mul, inner_rep_self hv, one_smul, matrixUnit_mul, inner_rep_self hv, one_smul,
      tensorSection_slice_of_mem hx hy]
  rw [key, sliceSection_tensorSection μ hf q hv]

omit hq in
/-- The inner products with values in the sections of the first bundle are dense. -/
theorem dense_span_slice_left [IsTopologicalGroup G] [CompactSpace G] :
    Dense (Submodule.span ℂ (Set.range fun z : μ.linking ν hf q v × μ.linking ν hf q v =>
      μ.sliceMap hf q v (z.2 * star (z.1 : ρ.Sections))) : Set σ.Sections) :=
  fun a => Metric.mem_closure_iff.2 fun ε hε => by
    obtain ⟨n, x, y, h⟩ :=
      exists_norm_sum_slice_sub_lt (μ := μ) (ν := ν) (hf := hf) (q := q) hv a hε
    refine ⟨_, Submodule.sum_mem (t := Finset.univ) _ fun k _ =>
      Submodule.subset_span ⟨(y k, x k), rfl⟩, ?_⟩
    rwa [dist_comm, dist_eq_norm]

omit hq in
/-- The inner products with values in the sections of the second bundle are dense. -/
theorem dense_span_slice_right [IsTopologicalGroup G] [CompactSpace G] :
    Dense (Submodule.span ℂ (Set.range fun z : μ.linking ν hf q v × μ.linking ν hf q v =>
      ν.sliceMap hf q v (star (z.1 : ρ.Sections) * z.2)) : Set τ.Sections) := by
  refine (dense_span_slice_left (μ := ν) (ν := μ) (hf := hf) (q := q) hv).mono
    (Submodule.span_mono ?_)
  rintro _ ⟨⟨x, y⟩, rfl⟩
  refine ⟨(⟨star y, star_mem_linking y.2⟩, ⟨star x, star_mem_linking x.2⟩), ?_⟩
  simp only [star_star]

omit hv hq in
/-- The action is continuous. -/
theorem continuous_linkingSMul [IsTopologicalGroup G] [CompactSpace G]
    (hπ : ∀ w, Continuous fun g => (π g : V →L[ℂ] V) w) :
    Continuous fun z : G × ρ.Sections => μ.linkingSMul ν hf q v π z.1 z.2 := by
  have h : Continuous fun z : G × ρ.Sections => κ.matrixUnit q v ((π z.1 : V →L[ℂ] V) v) :=
    (κ.continuous_matrixUnit q v).comp ((hπ v).comp continuous_fst)
  have hT : Continuous fun z : G × ρ.Sections => ρ.sectionsTranslate z.1 z.2 :=
    ρ.sectionsAction.continuous
  refine (μ.mulLeft hf).continuous₂.comp (h.prodMk (Continuous.star
    ((ν.mulLeft hf).continuous₂.comp ((h.congr fun z => ?_).prodMk hT.star))))
  exact (κ.star_matrixUnit q _ _).symm

end Pairing

section Bimodule

variable {G X Y H₁ H₂ H V P₁ P₂ P Q : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] [Subsingleton Y]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] [Nontrivial V]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace Q] [MulAction G Q]
  {σ : CompactOperatorBundle G X H₁ P₁} {τ : CompactOperatorBundle G X H₂ P₂}
  {κ : CompactOperatorBundle G Y V Q} {ρ : CompactOperatorBundle G X H P}

/-- The action of the sections of the first bundle. -/
abbrev linkingSMulLeft (μ : Pairing σ κ ρ EquivariantMap.fst) (ν : Pairing τ κ ρ EquivariantMap.fst)
    (hf : IsHomeomorph (EquivariantMap.fst : EquivariantMap G (X × Y) X).1) (q : Q) {v : V}
    (hv : ‖v‖ = 1) : SMul σ.Sections (μ.linking ν hf q v) :=
  ⟨fun a x => ⟨_, Pairing.tensorSection_mul_mem hv a x.2⟩⟩

/-- The action of the sections of the second bundle. -/
abbrev linkingSMulRight (μ : Pairing σ κ ρ EquivariantMap.fst)
    (ν : Pairing τ κ ρ EquivariantMap.fst)
    (hf : IsHomeomorph (EquivariantMap.fst : EquivariantMap G (X × Y) X).1) (q : Q) {v : V}
    (hv : ‖v‖ = 1) : SMul τ.Sectionsᵐᵒᵖ (μ.linking ν hf q v) :=
  ⟨fun b x => ⟨_, Pairing.mul_tensorSection_mem hv b.unop x.2⟩⟩

/-- The inner product with values in the sections of the first bundle. -/
abbrev linkingModuleLeft (μ : Pairing σ κ ρ EquivariantMap.fst)
    (ν : Pairing τ κ ρ EquivariantMap.fst)
    (hf : IsHomeomorph (EquivariantMap.fst : EquivariantMap G (X × Y) X).1) (q : Q) {v : V}
    (hv : ‖v‖ = 1) : letI := linkingSMulLeft μ ν hf q hv
      CStarModule σ.Sections (μ.linking ν hf q v) :=
  letI := linkingSMulLeft μ ν hf q hv
  { inner := fun x y => μ.sliceMap hf q v (y * star (x : ρ.Sections))
    inner_add_right := fun {x y z} => by
      rw [Submodule.coe_add, add_mul, map_add]
    inner_self_nonneg := fun {x} => μ.sliceSection_mul_star_nonneg hf q _
    inner_self := fun {x} => (Pairing.sliceSection_mul_star_eq_zero x.2).trans Submodule.coe_eq_zero
    inner_op_smul_right := fun {a x y} =>
      (congrArg _ (mul_assoc _ _ _)).trans (μ.sliceSection_tensorSection_mul hf q hv a _)
    inner_smul_right_complex := fun {z x y} => by
      rw [Submodule.coe_smul, smul_mul_assoc, map_smul]
    star_inner := fun x y => (μ.star_sliceSection hf q _).trans (by
      rw [star_mul, star_star]
      rfl)
    norm_eq_sqrt_norm_inner_self := fun x => Pairing.norm_eq_sqrt_norm_slice hv x.2 }

/-- The inner product with values in the sections of the second bundle. -/
abbrev linkingModuleRight (μ : Pairing σ κ ρ EquivariantMap.fst)
    (ν : Pairing τ κ ρ EquivariantMap.fst)
    (hf : IsHomeomorph (EquivariantMap.fst : EquivariantMap G (X × Y) X).1) (q : Q) {v : V}
    (hv : ‖v‖ = 1) : letI := linkingSMulRight μ ν hf q hv
      CStarModule τ.Sectionsᵐᵒᵖ (μ.linking ν hf q v) :=
  letI := linkingSMulRight μ ν hf q hv
  { inner := fun x y => op (ν.sliceMap hf q v (star (x : ρ.Sections) * y))
    inner_add_right := fun {x y z} => by
      rw [Submodule.coe_add, mul_add, map_add, op_add]
    inner_self_nonneg := fun {x} => by
      have h := ν.sliceSection_mul_star_nonneg hf q (v := v) (star (x : ρ.Sections))
      rw [star_star] at h
      exact h
    inner_self := fun {x} => by
      have h := Pairing.sliceSection_mul_star_eq_zero (Pairing.star_mem_linking x.2)
      rw [star_star, star_eq_zero] at h
      exact (op_eq_zero_iff _).trans (h.trans Submodule.coe_eq_zero)
    inner_op_smul_right := fun {b x y} => congrArg op ((congrArg _ (mul_assoc _ _ _).symm).trans
      (Pairing.sliceSection_mul_tensorSection hv b.unop _))
    inner_smul_right_complex := fun {z x y} => by
      rw [Submodule.coe_smul, mul_smul_comm, map_smul, op_smul]
    star_inner := fun x y => congrArg op ((ν.star_sliceSection hf q _).trans (by
      rw [star_mul, star_star]
      rfl))
    norm_eq_sqrt_norm_inner_self := fun x => by
      have h := Pairing.norm_eq_sqrt_norm_slice hv (Pairing.star_mem_linking x.2)
      rw [star_star, norm_star] at h
      exact h }

/-- The action of the group on the bimodule. -/
abbrev linkingMulAction (μ : Pairing σ κ ρ EquivariantMap.fst)
    (ν : Pairing τ κ ρ EquivariantMap.fst)
    (hf : IsHomeomorph (EquivariantMap.fst : EquivariantMap G (X × Y) X).1) (q : Q) {v : V}
    (hv : ‖v‖ = 1) (π : G →* unitary (V →L[ℂ] V)) (hq : ∀ g, g • q = κ.act q (π g)) :
    MulAction G (μ.linking ν hf q v) where
  smul g x := ⟨μ.linkingSMul ν hf q v π g x, Pairing.linkingSMul_mem hv g _⟩
  one_smul x := Subtype.ext (Pairing.linkingSMul_one (π := π) x.2)
  mul_smul g h x := Subtype.ext (Pairing.linkingSMul_mul hv hq g h (x : ρ.Sections))

omit [IsTopologicalGroup G] [CompactSpace G] [Subsingleton Y] in
/-- The tensor product with a section multiplied by a function on the base. -/
theorem tensorSection_apply_eq_smul (μ : Pairing σ κ ρ EquivariantMap.fst)
    (hf : IsHomeomorph (EquivariantMap.fst : EquivariantMap G (X × Y) X).1) {φ : X → ℂ}
    {a a' : σ.Sections} (h : ∀ p, a' p = φ (σ.proj p) • a p) (b : κ.Sections) (r : P) :
    μ.tensorSection hf a' b r = φ (ρ.proj r) • μ.tensorSection hf a b r := by
  obtain ⟨p, q, u, rfl⟩ := μ.exists_act_frame_eq hf.surjective r
  have hp : ρ.proj (μ.frame p q) = σ.proj p := μ.proj_frame p q
  rw [Sections.isSection _ |>.2.2.1, Sections.isSection _ |>.2.2.1, Pairing.tensorSection_frame,
    Pairing.tensorSection_frame, h, ρ.proj_act, hp, map_smul, smul_mul_assoc, mul_smul_comm,
    smul_mul_assoc]

/-- The action of the group on the bimodule is continuous. -/
theorem continuousSMul_linking (μ : Pairing σ κ ρ EquivariantMap.fst)
    (ν : Pairing τ κ ρ EquivariantMap.fst)
    (hf : IsHomeomorph (EquivariantMap.fst : EquivariantMap G (X × Y) X).1) (q : Q) {v : V}
    (hv : ‖v‖ = 1) (π : G →* unitary (V →L[ℂ] V)) (hq : ∀ g, g • q = κ.act q (π g))
    (hπ : ∀ w, Continuous fun g => (π g : V →L[ℂ] V) w) :
    letI : SMul G (μ.linking ν hf q v) := (linkingMulAction μ ν hf q hv π hq).toSMul
    ContinuousSMul G (μ.linking ν hf q v) :=
  letI : SMul G (μ.linking ν hf q v) := (linkingMulAction μ ν hf q hv π hq).toSMul
  ⟨by
    have h1 : Continuous fun z : G × μ.linking ν hf q v => (z.1, (z.2 : ρ.Sections)) :=
      continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
    have h2 := (Pairing.continuous_linkingSMul (μ := μ) (ν := ν) (hf := hf) (q := q) (v := v)
      hπ).comp h1
    exact continuous_induced_rng.2 h2⟩

/-- The bimodule between two stabilisations is a Morita bimodule. -/
def linkingBimodule (μ : Pairing σ κ ρ EquivariantMap.fst) (ν : Pairing τ κ ρ EquivariantMap.fst)
    (hf : IsHomeomorph (EquivariantMap.fst : EquivariantMap G (X × Y) X).1) (q : Q) {v : V}
    (hv : ‖v‖ = 1) (π : G →* unitary (V →L[ℂ] V)) (hq : ∀ g, g • q = κ.act q (π g))
    (hπ : ∀ w, Continuous fun g => (π g : V →L[ℂ] V) w) : MoritaBimodule σ τ :=
  letI := linkingSMulLeft μ ν hf q hv
  letI := linkingSMulRight μ ν hf q hv
  letI := linkingModuleLeft μ ν hf q hv
  letI := linkingModuleRight μ ν hf q hv
  letI act := linkingMulAction μ ν hf q hv π hq
  letI : SMul G (μ.linking ν hf q v) := act.toSMul
  have hl (x y : μ.linking ν hf q v) : inner σ.Sections x y =
    μ.sliceMap hf q v (y * star (x : ρ.Sections)) := rfl
  have hr (x y : μ.linking ν hf q v) : inner τ.Sectionsᵐᵒᵖ x y =
    op (ν.sliceMap hf q v (star (x : ρ.Sections) * y)) := rfl
  have hg (g : G) (x : μ.linking ν hf q v) :
    ((g • x : μ.linking ν hf q v) : ρ.Sections) = μ.linkingSMul ν hf q v π g x := rfl
  { Carrier := μ.linking ν hf q v
    completeSpace := Pairing.isClosed_linking.completeSpace_coe
    inner_smul := fun x y z => Subtype.ext <| by
      have h := Pairing.tensorSection_slice_of_mem y.2 x.2
      have h' := Pairing.tensorSection_slice_of_mem (Pairing.star_mem_linking z.2)
        (Pairing.star_mem_linking y.2)
      rw [star_star] at h'
      exact (congrArg (· * (z : ρ.Sections)) h).trans
        ((mul_assoc _ _ _).trans (congrArg ((x : ρ.Sections) * ·) h').symm)
    dense_left := by
      simp only [hl]
      exact Pairing.dense_span_slice_left hv
    dense_right := by
      simp only [hr, unop_op]
      exact Pairing.dense_span_slice_right hv
    central := fun f a a' b b' x ha hb => Subtype.ext <| Sections.ext fun r => by
      have h := tensorSection_apply_eq_smul μ hf ha (κ.matrixUnit q v v) r
      have h' := tensorSection_apply_eq_smul ν hf hb (κ.matrixUnit q v v) r
      change μ.tensorSection hf a' _ r * ((x : ρ.Sections) r * ν.tensorSection hf b _ r) =
        μ.tensorSection hf a _ r * ((x : ρ.Sections) r * ν.tensorSection hf b' _ r)
      rw [h, h', smul_mul_assoc, mul_smul_comm, mul_smul_comm]
    continuousSMul := continuousSMul_linking μ ν hf q hv π hq hπ
    inner_translate_left := fun g x y => by
      rw [hl, hl, hg, hg]
      exact Pairing.sliceSection_linkingSMul (π := π) hv hq g x.2 y.2
    inner_translate_right := fun g x y => by
      have h := Pairing.sliceSection_linkingSMul (π := π) hv hq g (Pairing.star_mem_linking y.2)
        (Pairing.star_mem_linking x.2)
      rw [← Pairing.star_linkingSMul, ← Pairing.star_linkingSMul, star_star, star_star] at h
      rw [hr, hr, hg, hg, unop_op, unop_op]
      exact h }

end Bimodule

/-- **Stably isomorphic bundles have a Morita bimodule.** -/
theorem MoritaEquivalence.nonempty_moritaBimodule {G X H₁ H₂ P₁ P₂ : Type} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TopologicalSpace X]
    [MulAction G X] [ContinuousSMul G X] [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [CompleteSpace H₁] [Nontrivial H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    [CompleteSpace H₂] [Nontrivial H₂] [TopologicalSpace P₁] [MulAction G P₁]
    [TopologicalSpace P₂] [MulAction G P₂] {σ : CompactOperatorBundle G X H₁ P₁}
    {τ : CompactOperatorBundle G X H₂ P₂} (e : MoritaEquivalence σ τ) :
    Nonempty (MoritaBimodule σ τ) := by
  obtain ⟨q, π, _, _, hπ, hq, -⟩ :=
    e.left.isRepresentationClass_unit.isSplitRepresentationClass_one
  obtain ⟨v, hv⟩ := exists_norm_eq e.left.Space zero_le_one
  exact ⟨linkingBimodule e.left.pairing e.pairing (Homeomorph.prodUnique _ _).isHomeomorph q hv π
    hq hπ⟩

end KTheory.CompactOperatorBundle
