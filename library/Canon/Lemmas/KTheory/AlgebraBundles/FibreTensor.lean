/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.AlgebraBundles.FrameContinuity
import Canon.Lemmas.KTheory.AlgebraBundles.RankOne
import Canon.Lemmas.KTheory.FHT.ProductSections
import Mathlib.LinearAlgebra.BilinearMap

/-!
# The isomorphism of bundles of algebras of a pairing of twistings

A pairing of two twistings with a third identifies the exterior tensor product of their bundles of
algebras of compact operators with the pull-back of the third.

## Main definitions

* `KTheory.CompactOperatorBundle.IsTensorIso`: such isomorphisms, on elementary tensors.
* `KTheory.CompactOperatorBundle.Pairing.fibreTensor`: the one of a pairing.

## Main results

* `KTheory.CompactOperatorBundle.Pairing.isTensorIso_fibreTensor`: it is an isomorphism.
-/

noncomputable section

open Checks.CompactQuantumGroup Bundle Topology Set

namespace KTheory.CompactOperatorBundle

variable {G X₁ X₂ X H₁ H₂ H P₁ P₂ P : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X₁] [MulAction G X₁] [ContinuousSMul G X₁]
  [TopologicalSpace X₂] [MulAction G X₂] [ContinuousSMul G X₂]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  [TopologicalSpace P] [MulAction G P]
  {τ₁ : CompactOperatorBundle G X₁ H₁ P₁} {τ₂ : CompactOperatorBundle G X₂ H₂ P₂}
  {τ : CompactOperatorBundle G X H P} {f : EquivariantMap G (X₁ × X₂) X}

/-- Bilinear maps of the fibres of two bundles of algebras to those of a third as a map of the total
spaces. -/
def totalTensor (f : EquivariantMap G (X₁ × X₂) X)
    (m : ∀ x y, τ₁.Fibre x →ₗ[ℂ] τ₂.Fibre y →ₗ[ℂ] τ.Fibre (f.1 (x, y))) (a : τ₁.AlgebraTotal)
    (b : τ₂.AlgebraTotal) : τ.AlgebraTotal :=
  ⟨f.1 (a.1, b.1), m a.1 b.1 a.2 b.2⟩

/-- Bilinear maps `m` of the fibres of two bundles of algebras of compact operators over `X₁` and
`X₂` to those of a third over `X` are **an isomorphism of the exterior tensor product with the
pull-back** along `f : X₁ × X₂ → X`, given on elementary tensors, if they are multiplicative and
compatible with the involutions, their values span a dense subspace of each fibre, and they are
continuous and equivariant. -/
structure IsTensorIso (f : EquivariantMap G (X₁ × X₂) X)
    (m : ∀ x y, τ₁.Fibre x →ₗ[ℂ] τ₂.Fibre y →ₗ[ℂ] τ.Fibre (f.1 (x, y))) : Prop where
  /-- The maps are multiplicative. -/
  map_mul : ∀ x y a a' b b', m x y (a * a') (b * b') = m x y a b * m x y a' b'
  /-- They are compatible with the involutions. -/
  map_star : ∀ x y a b, m x y (star a) (star b) = star (m x y a b)
  /-- The values span a dense subspace of the algebra over a point, identified with that of the
  compact operators by any frame. -/
  dense : ∀ x y r, τ.proj r = f.1 (x, y) → (Submodule.span ℂ
    (range fun q : τ₁.Fibre x × τ₂.Fibre y => (m x y q.1 q.2).1 r)).topologicalClosure = ⊤
  /-- The maps are continuous on the total spaces. -/
  continuous : Continuous fun q : τ₁.AlgebraTotal × τ₂.AlgebraTotal => totalTensor f m q.1 q.2
  /-- They commute with the group. -/
  map_smul : ∀ (g : G) (a : τ₁.AlgebraTotal) (b : τ₂.AlgebraTotal),
    totalTensor f m (g • a) (g • b) = g • totalTensor f m a b

/-- The evaluation at a frame as an isomorphism of vector spaces. -/
def evalLinear {x : X} {p : P} (hp : τ.proj p = x) : τ.Fibre x ≃ₗ[ℂ] compactOperators H where
  toFun := evalFrame hp
  invFun := (evalFrame hp).symm
  left_inv := (evalFrame hp).left_inv
  right_inv := (evalFrame hp).right_inv
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

namespace Pairing

variable (μ : Pairing τ₁ τ₂ τ f)

/-- The operator `A ⊗ B` of two compact operators, as a compact operator. -/
def compactTensor : compactOperators H₁ →ₗ[ℂ] compactOperators H₂ →ₗ[ℂ] compactOperators H :=
  LinearMap.mk₂ ℂ
    (fun A B => ⟨μ.left A * μ.right B, μ.isCompactOperator_left_mul_right A.2 B.2⟩)
    (fun A A' B => Subtype.ext ((congrArg (· * μ.right B) (map_add μ.left A.1 A'.1)).trans
      (add_mul _ _ _)))
    (fun c A B => Subtype.ext ((congrArg (· * μ.right B) (map_smul μ.left c A.1)).trans
      (smul_mul_assoc _ _ _)))
    (fun A B B' => Subtype.ext ((congrArg (μ.left A * ·) (map_add μ.right B.1 B'.1)).trans
      (mul_add _ _ _)))
    (fun c A B => Subtype.ext ((congrArg (μ.left A * ·) (map_smul μ.right c B.1)).trans
      (mul_smul_comm _ _ _)))

/-- The value of the tensor product of two compact operators. -/
theorem coe_compactTensor (A : compactOperators H₁) (B : compactOperators H₂) :
    (μ.compactTensor A B : H →L[ℂ] H) = μ.left A * μ.right B :=
  rfl

/-- The tensor product is multiplicative. -/
theorem compactTensor_mul (A A' : compactOperators H₁) (B B' : compactOperators H₂) :
    μ.compactTensor (A * A') (B * B') = μ.compactTensor A B * μ.compactTensor A' B' :=
  Subtype.ext ((congrArg₂ (· * ·) (map_mul μ.left A.1 A'.1) (map_mul μ.right B.1 B'.1)).trans
    ((μ.commute_left_right A'.1 B.1).mul_mul_mul_comm _ _))

/-- The tensor product is compatible with the involutions. -/
theorem compactTensor_star (A : compactOperators H₁) (B : compactOperators H₂) :
    μ.compactTensor (star A) (star B) = star (μ.compactTensor A B) := by
  refine Subtype.ext ?_
  change μ.left (star A.1) * μ.right (star B.1) = star (μ.left A.1 * μ.right B.1)
  rw [(μ.commute_left_right _ _).eq, star_mul, μ.left_star, μ.right_star]

/-- The tensor product is continuous. -/
theorem continuous_compactTensor :
    Continuous fun q : compactOperators H₁ × compactOperators H₂ => μ.compactTensor q.1 q.2 :=
  ((μ.continuous_left.comp (continuous_subtype_val.comp continuous_fst)).mul
    (μ.continuous_right.comp (continuous_subtype_val.comp continuous_snd))).subtype_mk _

/-- The tensor product of two operators of rank one. -/
theorem compactTensor_compactRankOne (v v' : H₁) (w w' : H₂) :
    μ.compactTensor (compactRankOne v v') (compactRankOne w w') =
      compactRankOne (μ.tensor v w) (μ.tensor v' w') :=
  Subtype.ext (μ.left_rankOne_mul_right_rankOne v v' w w')

/-- The conjugation of `A ⊗ B` by `u ⊗ v`. -/
theorem star_mul_tensor_mul (u A : H₁ →L[ℂ] H₁) (v B : H₂ →L[ℂ] H₂) :
    star (μ.left u * μ.right v) * (μ.left A * μ.right B) * (μ.left u * μ.right v) =
      μ.left (star u * A * u) * μ.right (star v * B * v) :=
  μ.ext_of_tensor fun x y => by
    simp only [star_mul, ← μ.left_star, ← μ.right_star, mul_apply_eq_comp, μ.left_tensor,
      μ.right_tensor]

/-- Over two points there is a bilinear map of the fibres that takes the elements with the values
`A` and `B` at any two frames to that with the value `A ⊗ B` at their product. -/
theorem exists_fibreTensor (x : X₁) (y : X₂) :
    ∃ m : τ₁.Fibre x →ₗ[ℂ] τ₂.Fibre y →ₗ[ℂ] τ.Fibre (f.1 (x, y)), ∀ a b p q, τ₁.proj p = x →
      τ₂.proj q = y → (m a b).1 (μ.frame p q) = μ.compactTensor (a.1 p) (b.1 q) := by
  obtain ⟨p, hp⟩ := τ₁.surjective_proj x
  obtain ⟨q, hq⟩ := τ₂.surjective_proj y
  have h : τ.proj (μ.frame p q) = f.1 (x, y) := (μ.proj_frame p q).trans (by rw [hp, hq])
  obtain ⟨m, hm⟩ : ∃ m : τ₁.Fibre x →ₗ[ℂ] τ₂.Fibre y →ₗ[ℂ] τ.Fibre (f.1 (x, y)), ∀ a b,
      (m a b).1 (μ.frame p q) = μ.compactTensor (a.1 p) (b.1 q) :=
    ⟨(μ.compactTensor.compl₁₂ (evalLinear hp).toLinearMap (evalLinear hq).toLinearMap).compr₂
      (evalLinear h).symm.toLinearMap, fun a b => (evalLinear h).apply_symm_apply _⟩
  refine ⟨m, fun a b p' q' hp' hq' => ?_⟩
  obtain ⟨u, rfl⟩ := τ₁.exists_act_eq p p' (hp.trans hp'.symm)
  obtain ⟨v, rfl⟩ := τ₂.exists_act_eq q q' (hq.trans hq'.symm)
  obtain ⟨w, hw, hf⟩ := μ.exists_frame_act p q u v
  refine Subtype.ext ?_
  rw [hf, Fibre.apply_act, hm, hw]
  exact (μ.star_mul_tensor_mul _ _ _ _).trans (congrArg₂ (fun S T => μ.left S * μ.right T)
    (Fibre.apply_act a p u).symm (Fibre.apply_act b q v).symm)

/-- **The isomorphism of bundles of algebras of a pairing**, on elementary tensors: the elements
with the values `A` and `B` at two frames go to that with the value `A ⊗ B` at their product. -/
def fibreTensor (x : X₁) (y : X₂) : τ₁.Fibre x →ₗ[ℂ] τ₂.Fibre y →ₗ[ℂ] τ.Fibre (f.1 (x, y)) :=
  (μ.exists_fibreTensor x y).choose

/-- The value of the tensor product at a product of frames. -/
theorem fibreTensor_apply {x : X₁} {y : X₂} {p : P₁} {q : P₂} (hp : τ₁.proj p = x)
    (hq : τ₂.proj q = y) (a : τ₁.Fibre x) (b : τ₂.Fibre y) :
    (μ.fibreTensor x y a b).1 (μ.frame p q) = μ.compactTensor (a.1 p) (b.1 q) :=
  (μ.exists_fibreTensor x y).choose_spec a b p q hp hq

/-- The bilinear maps of a pairing are continuous. -/
theorem continuous_fibreTensor : Continuous fun q : τ₁.AlgebraTotal × τ₂.AlgebraTotal =>
    totalTensor f μ.fibreTensor q.1 q.2 := by
  refine continuous_iff_continuousAt.2 fun q₀ => ?_
  obtain ⟨U₁, hU₁, h₁, σ₁, hσ₁, hs₁⟩ := τ₁.exists_section q₀.1.1
  obtain ⟨U₂, hU₂, h₂, σ₂, hσ₂, hs₂⟩ := τ₂.exists_section q₀.2.1
  let V : Set (τ₁.AlgebraTotal × τ₂.AlgebraTotal) := {q | q.1.1 ∈ U₁ ∧ q.2.1 ∈ U₂}
  have hV : IsOpen V := ((isOpen_total hU₁).preimage continuous_fst).inter
    ((isOpen_total hU₂).preimage continuous_snd)
  refine ContinuousOn.continuousAt ?_ (hV.mem_nhds ⟨h₁, h₂⟩)
  rw [continuousOn_iff_continuous_domRestrict]
  have hf : Continuous fun q : V => (q.1.1 : τ₁.AlgebraTotal) :=
    continuous_fst.comp continuous_subtype_val
  have hg : Continuous fun q : V => (q.1.2 : τ₂.AlgebraTotal) :=
    continuous_snd.comp continuous_subtype_val
  have hp₁ : Continuous fun q : V => σ₁ q.1.1.1 :=
    hσ₁.comp_continuous ((continuous_total_proj τ₁).comp hf) fun q => q.2.1
  have hp₂ : Continuous fun q : V => σ₂ q.1.2.1 :=
    hσ₂.comp_continuous ((continuous_total_proj τ₂).comp hg) fun q => q.2.2
  refine (continuous_total_iff (s := fun q : V => μ.frame (σ₁ q.1.1.1) (σ₂ q.1.2.1))
    (μ.continuous_frame.comp (hp₁.prodMk hp₂)) fun q => ?_).2 ?_
  · rw [μ.proj_frame, hs₁ _ q.2.1, hs₂ _ q.2.2]
    rfl
  · refine (μ.continuous_compactTensor.comp (((continuous_total_iff hp₁ fun q => hs₁ _ q.2.1).1
      hf).prodMk ((continuous_total_iff hp₂ fun q => hs₂ _ q.2.2).1 hg))).congr fun q => ?_
    exact (μ.fibreTensor_apply (hs₁ _ q.2.1) (hs₂ _ q.2.2) _ _).symm

/-- **A pairing of twistings is an isomorphism** of the exterior tensor product of their bundles of
algebras with the pull-back of the bundle of the third. -/
theorem isTensorIso_fibreTensor : IsTensorIso f μ.fibreTensor where
  map_mul x y a a' b b' := by
    obtain ⟨p, hp⟩ := τ₁.surjective_proj x
    obtain ⟨q, hq⟩ := τ₂.surjective_proj y
    refine Fibre.ext (p := μ.frame p q) (by rw [μ.proj_frame, hp, hq]) ?_
    rw [μ.fibreTensor_apply hp hq]
    exact (μ.compactTensor_mul _ _ _ _).trans (congrArg₂ (· * ·)
      (μ.fibreTensor_apply hp hq a b).symm (μ.fibreTensor_apply hp hq a' b').symm)
  map_star x y a b := by
    obtain ⟨p, hp⟩ := τ₁.surjective_proj x
    obtain ⟨q, hq⟩ := τ₂.surjective_proj y
    refine Fibre.ext (p := μ.frame p q) (by rw [μ.proj_frame, hp, hq]) ?_
    rw [μ.fibreTensor_apply hp hq]
    exact (μ.compactTensor_star _ _).trans (congrArg star (μ.fibreTensor_apply hp hq a b).symm)
  dense x y r hr := by
    obtain ⟨p, hp⟩ := τ₁.surjective_proj x
    obtain ⟨q, hq⟩ := τ₂.surjective_proj y
    obtain ⟨w, rfl⟩ := τ.exists_act_eq (μ.frame p q) r (by rw [μ.proj_frame, hp, hq, hr])
    let W : H →L[ℂ] H := star (w : H →L[ℂ] H)
    refine eq_top_of_compactRankOne_mem_of_dense
      (S := W '' range fun q : H₁ × H₂ => μ.tensor q.1 q.2) ?_
      (Submodule.isClosed_topologicalClosure _) ?_
    · have hw : Function.Surjective W := fun v => ⟨(w : H →L[ℂ] H) v,
        congrArg (fun T : H →L[ℂ] H => T v) (Unitary.star_mul_self_of_mem w.2)⟩
      refine Submodule.dense_iff_topologicalClosure_eq_top.1 ?_
      rw [← ContinuousLinearMap.coe_coe, ← Submodule.map_span]
      exact hw.denseRange.dense_image W.continuous
        (Submodule.dense_iff_topologicalClosure_eq_top.2 μ.dense_tensor)
    · rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩ _ ⟨_, ⟨v', rfl⟩, rfl⟩
      obtain ⟨a, ha⟩ := Fibre.exists_apply_eq hp (compactRankOne v.1 v'.1)
      obtain ⟨b, hb⟩ := Fibre.exists_apply_eq hq (compactRankOne v.2 v'.2)
      refine Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(a, b), Subtype.ext ?_⟩)
      refine (Fibre.apply_act _ _ w).trans ?_
      rw [μ.fibreTensor_apply hp hq, ha, hb, μ.compactTensor_compactRankOne]
      refine ContinuousLinearMap.ext fun z => ?_
      rw [mul_apply_eq_comp, mul_apply_eq_comp, compactRankOne_apply, compactRankOne_apply,
        map_smul]
      exact congrArg (· • W (μ.tensor v.1 v.2)) (ContinuousLinearMap.adjoint_inner_left
        (w : H →L[ℂ] H) z (μ.tensor v'.1 v'.2)).symm
  continuous := μ.continuous_fibreTensor
  map_smul g a b := by
    obtain ⟨p, hp⟩ := τ₁.surjective_proj a.1
    obtain ⟨q, hq⟩ := τ₂.surjective_proj b.1
    have h : τ.proj (μ.frame p q) = f.1 (a.1, b.1) := by rw [μ.proj_frame, hp, hq]
    have hp' : τ₁.proj (g • p) = (g • a).1 := (τ₁.proj_smul g p).trans (congrArg (g • ·) hp)
    have hq' : τ₂.proj (g • q) = (g • b).1 := (τ₂.proj_smul g q).trans (congrArg (g • ·) hq)
    refine total_ext (p := μ.frame (g • p) (g • q)) (by rw [μ.proj_frame, hp', hq']; rfl)
      (by rw [μ.frame_smul, τ.proj_smul, h]; rfl) ?_
    rw [smul_apply, μ.frame_smul, inv_smul_smul, ← μ.frame_smul]
    refine (μ.fibreTensor_apply hp' hq' _ _).trans (Eq.trans ?_
      (μ.fibreTensor_apply hp hq a.2 b.2).symm)
    rw [smul_apply, smul_apply, inv_smul_smul, inv_smul_smul]

end Pairing

end KTheory.CompactOperatorBundle

end
