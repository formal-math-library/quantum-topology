/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.ConjugationTwisting
import Canon.Lemmas.KTheory.FHT.RepresentationClass
import Canon.Lemmas.KTheory.FHT.Trivialisation.RegularAbsorption

/-!
# The factors of a multiplication as unitary operators

The operators `u ⊗ 1` and `1 ⊗ v` of a multiplication move the products of frames; they are
unitary and depend strongly continuously on `u` and `v`.  As a group without characters has only
one representation that moves a frame over `1`, the multiplication makes that representation
equivalent to its tensor square.

## Main results

* `KTheory.continuous_apply_of_dense`: strong continuity is seen on a dense span.
* `KTheory.MultiplicationIso.exists_leftUnitary`: the operator `u ⊗ 1`.
* `KTheory.MultiplicationIso.nonempty_tensorSquare`: the representation is its own square.
-/

open scoped Topology Uniformity

noncomputable section

namespace KTheory

/-- **A family of unitary operators is strongly continuous if it is continuous on vectors that
span a dense subspace.** -/
theorem continuous_apply_of_dense {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {Z : Type*} [TopologicalSpace Z] (U : Z → unitary (K →L[ℂ] K)) {κ : Type*}
    {b : κ → K} (hb : (Submodule.span ℂ (Set.range b)).topologicalClosure = ⊤)
    (h : ∀ i, Continuous fun z => (U z : K →L[ℂ] K) (b i)) (v : K) :
    Continuous fun z => (U z : K →L[ℂ] K) v := by
  let S : Submodule ℂ K :=
    { carrier := {v | Continuous fun z => (U z : K →L[ℂ] K) v}
      add_mem' := fun {x y} hx hy =>
        (hx.add hy).congr fun z => (map_add (U z : K →L[ℂ] K) x y).symm
      zero_mem' := show Continuous fun z => (U z : K →L[ℂ] K) 0 by
        simpa only [map_zero] using continuous_const
      smul_mem' := fun c x hx =>
        (hx.const_smul c).congr fun z => (map_smul (U z : K →L[ℂ] K) c x).symm }
  have hS : IsClosed (S : Set K) := isClosed_of_closure_subset fun x hx => by
    refine continuous_of_uniform_approx_of_continuous fun s hs => ?_
    obtain ⟨ε, hε, hεs⟩ := Metric.mem_uniformity_dist.1 hs
    obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.1 hx ε hε
    refine ⟨fun z => (U z : K →L[ℂ] K) y, hy, fun z => hεs ?_⟩
    rwa [dist_eq_norm, ← map_sub, Unitary.norm_map, ← dist_eq_norm]
  exact Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 (Set.range_subset_iff.2 h)) hS
    (hb ▸ (trivial : v ∈ (⊤ : Submodule ℂ K)))

namespace MultiplicationIso

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {K P : Type*}
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K]
  [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G (Conjugation G) K P}
  (μ : MultiplicationIso τ)

/-- The tensor product as a bounded bilinear map. -/
def tensorL : K →L[ℂ] K →L[ℂ] K :=
  μ.tensor.mkContinuous₂ 1 fun v w => by
    rw [one_mul]
    refine le_of_sq_le_sq ?_ (by positivity)
    have h := μ.inner_tensor v v w w
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
    norm_cast at h
    rw [mul_pow]
    linarith

/-- The bounded bilinear map is the tensor product. -/
@[simp]
theorem tensorL_apply (v w : K) : tensorL μ v w = μ.tensor v w := rfl

variable (p : P)

include p in
/-- The operator `u ⊗ 1` moves all products of frames. -/
theorem exists_leftUnitary (u : unitary (K →L[ℂ] K)) : ∃ w : unitary (K →L[ℂ] K),
    (w : K →L[ℂ] K) = μ.left (u : K →L[ℂ] K) ∧
      ∀ a b, μ.frame (τ.act a u) b = τ.act (μ.frame a b) w := by
  obtain ⟨w, hw, -⟩ := μ.frame_act_left p p u
  refine ⟨w, hw, fun a b => ?_⟩
  obtain ⟨w', hw', h⟩ := μ.frame_act_left a b u
  rwa [show w = w' from Subtype.ext (hw.trans hw'.symm)]

include p in
/-- The operator `1 ⊗ v` moves all products of frames. -/
theorem exists_rightUnitary (v : unitary (K →L[ℂ] K)) : ∃ w : unitary (K →L[ℂ] K),
    (w : K →L[ℂ] K) = μ.right (v : K →L[ℂ] K) ∧
      ∀ a b, μ.frame a (τ.act b v) = τ.act (μ.frame a b) w := by
  obtain ⟨w, hw, -⟩ := μ.frame_act_right p p v
  refine ⟨w, hw, fun a b => ?_⟩
  obtain ⟨w', hw', h⟩ := μ.frame_act_right a b v
  rwa [show w = w' from Subtype.ext (hw.trans hw'.symm)]

/-- The operator `u ⊗ 1` as a homomorphism of unitary groups. -/
def leftUnitary : unitary (K →L[ℂ] K) →* unitary (K →L[ℂ] K) where
  toFun u := ⟨μ.left (u : K →L[ℂ] K), by
    obtain ⟨w, hw, -⟩ := exists_leftUnitary μ p u
    exact hw ▸ w.2⟩
  map_one' := Subtype.ext (map_one μ.left)
  map_mul' u v := Subtype.ext (map_mul μ.left (u : K →L[ℂ] K) v)

/-- The operator `1 ⊗ v` as a homomorphism of unitary groups. -/
def rightUnitary : unitary (K →L[ℂ] K) →* unitary (K →L[ℂ] K) where
  toFun v := ⟨μ.right (v : K →L[ℂ] K), by
    obtain ⟨w, hw, -⟩ := exists_rightUnitary μ p v
    exact hw ▸ w.2⟩
  map_one' := Subtype.ext (map_one μ.right)
  map_mul' u v := Subtype.ext (map_mul μ.right (u : K →L[ℂ] K) v)

/-- The operator of `u ⊗ 1` on a tensor. -/
@[simp]
theorem leftUnitary_tensor (u : unitary (K →L[ℂ] K)) (v w : K) :
    (leftUnitary μ p u : K →L[ℂ] K) (μ.tensor v w) = μ.tensor ((u : K →L[ℂ] K) v) w :=
  μ.left_tensor _ v w

/-- The operator of `1 ⊗ u` on a tensor. -/
@[simp]
theorem rightUnitary_tensor (u : unitary (K →L[ℂ] K)) (v w : K) :
    (rightUnitary μ p u : K →L[ℂ] K) (μ.tensor v w) = μ.tensor v ((u : K →L[ℂ] K) w) :=
  μ.right_tensor _ v w

/-- The product of moved frames. -/
theorem frame_act (a b : P) (u v : unitary (K →L[ℂ] K)) :
    μ.frame (τ.act a u) (τ.act b v) =
      τ.act (μ.frame a b) (leftUnitary μ p u * rightUnitary μ p v) := by
  obtain ⟨w, hw, h⟩ := exists_leftUnitary μ p u
  obtain ⟨w', hw', h'⟩ := exists_rightUnitary μ p v
  rw [h, h', τ.act_mul]
  refine congrArg _ (Subtype.ext ?_)
  show (w' : K →L[ℂ] K) * (w : K →L[ℂ] K) = μ.left (u : K →L[ℂ] K) * μ.right (v : K →L[ℂ] K)
  rw [hw, hw']
  exact (μ.commute_left_right _ _).eq.symm

/-- `u ⊗ 1` depends strongly continuously on `u`. -/
theorem continuous_leftUnitary {Z : Type*} [TopologicalSpace Z] {U : Z → unitary (K →L[ℂ] K)}
    (hU : ∀ v, Continuous fun z => (U z : K →L[ℂ] K) v) (v : K) :
    Continuous fun z => (leftUnitary μ p (U z) : K →L[ℂ] K) v :=
  continuous_apply_of_dense _ μ.dense_tensor
    (fun q => (((tensorL μ).flip q.2).continuous.comp (hU q.1)).congr fun z =>
      (leftUnitary_tensor μ p (U z) q.1 q.2).symm) v

/-- `1 ⊗ u` depends strongly continuously on `u`. -/
theorem continuous_rightUnitary {Z : Type*} [TopologicalSpace Z] {U : Z → unitary (K →L[ℂ] K)}
    (hU : ∀ v, Continuous fun z => (U z : K →L[ℂ] K) v) (v : K) :
    Continuous fun z => (rightUnitary μ p (U z) : K →L[ℂ] K) v :=
  continuous_apply_of_dense _ μ.dense_tensor
    (fun q => ((tensorL μ q.1).continuous.comp (hU q.2)).congr fun z =>
      (rightUnitary_tensor μ p (U z) q.1 q.2).symm) v

include μ in
/-- **The representation that moves a frame over `1` is its own tensor square.** -/
theorem nonempty_tensorSquare (hchar : ∀ χ : G →* Circle, Continuous χ → χ = 1)
    {π : G →* unitary (K →L[ℂ] K)} (hπc : ∀ v, Continuous fun g => (π g : K →L[ℂ] K) v)
    (hp : τ.proj p = Conjugation.mk 1) (hπ : ∀ g, g • p = τ.act p (π g)) :
    Nonempty (TensorSquare π) := by
  obtain ⟨w, hw⟩ := τ.exists_act_eq p (μ.frame p p) (by
    rw [μ.proj_frame, hp]
    exact congrArg Conjugation.mk (mul_one (1 : G)).symm)
  have hcomm : ∀ g, Commute (leftUnitary μ p (π g)) (rightUnitary μ p (π g)) := fun g =>
    Subtype.ext (by
      show (leftUnitary μ p (π g) : K →L[ℂ] K) * (rightUnitary μ p (π g) : K →L[ℂ] K) = _
      refine μ.ext_of_tensor fun x y => ?_
      simp [mul_apply_eq_comp])
  let T : G →* unitary (K →L[ℂ] K) :=
    { toFun := fun g => leftUnitary μ p (π g) * rightUnitary μ p (π g)
      map_one' := by simp
      map_mul' := fun g h => by
        have hgh : Commute (rightUnitary μ p (π g)) (leftUnitary μ p (π h)) := Subtype.ext (by
          show (rightUnitary μ p (π g) : K →L[ℂ] K) * (leftUnitary μ p (π h) : K →L[ℂ] K) = _
          refine μ.ext_of_tensor fun x y => ?_
          simp [mul_apply_eq_comp])
        rw [map_mul, map_mul, map_mul, hgh.symm.mul_mul_mul_comm] }
  let π' : G →* unitary (K →L[ℂ] K) :=
    { toFun := fun g => w⁻¹ * π g * w
      map_one' := by simp
      map_mul' := fun g h => by simp [mul_assoc] }
  have heq : π' = T := by
    refine CompactOperatorBundle.eq_of_smul_eq_act (σ := τ) hchar (p := μ.frame p p) (fun v => ?_)
      (fun v => ?_) (fun g => ?_) fun g => ?_
    · exact ((w⁻¹ : unitary (K →L[ℂ] K)) : K →L[ℂ] K).continuous.comp (hπc _)
    · exact continuous_unitary_apply (continuous_leftUnitary μ p hπc)
        (continuous_rightUnitary μ p hπc v)
    · show g • μ.frame p p = τ.act (μ.frame p p) (w⁻¹ * π g * w)
      rw [← hw, τ.smul_act, hπ, τ.act_mul, τ.act_mul, mul_assoc, mul_inv_cancel_left]
    · show g • μ.frame p p = τ.act (μ.frame p p) (leftUnitary μ p (π g) * rightUnitary μ p (π g))
      rw [← μ.frame_smul, hπ, frame_act μ p]
  refine ⟨{ tensor := μ.tensor.compr₂ ((w : K →L[ℂ] K) : K →ₗ[ℂ] K)
            inner_tensor := fun v v' x x' =>
              (Unitary.inner_map_map w _ _).trans (μ.inner_tensor v v' x x')
            map_tensor := fun g v x => ?_ }⟩
  have h := congrArg (fun A : K →L[ℂ] K => (w : K →L[ℂ] K) (A (μ.tensor v x)))
    (congrArg Subtype.val (DFunLike.congr_fun heq g))
  simp only [π', T, MonoidHom.coe_mk, OneHom.coe_mk, Submonoid.coe_mul, mul_apply_eq_comp,
    rightUnitary_tensor, leftUnitary_tensor, ← Unitary.star_eq_inv, Unitary.coe_star,
    apply_star_apply] at h
  exact h

end MultiplicationIso

end KTheory
