/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.ThomBundles.SubspaceGraph

/-!
# Thom classes of families of subspaces of a unitary representation

Let an equivariant family of subspaces of a unitary representation be given, and a vector in each of
them, which tends to infinity at infinity.  The graphs of Clifford multiplication by the vectors on
the spinors of the subspaces have a class with compact supports.  Where the vectors run through one
of the subspaces it is the Thom class of spinors.

## Main definitions

* `KTheory.IsVectorFamily`: families of vectors in subspaces.

## Main results

* `KTheory.IsVectorFamily.isProjectionFamily`: the family of the graphs.
* `KTheory.IsVectorFamily.exists_k0Map_eq`: its class on a subspace.
-/

noncomputable section

open Matrix Topology

namespace KTheory

open CompactOperatorBundle SpinorModule Spinors LineFamily

open SubspaceGraph

variable {G W : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace W] [MulAction G W] {n : ℕ}

/-- An equivariant continuous family `z` of vectors in subspaces of a unitary representation, the
images of the projections `p`, that tends to infinity at infinity. -/
structure IsVectorFamily (γ : G →* Matrix.unitaryGroup (Fin n) ℂ)
    (p : W → Matrix (Fin n) (Fin n) ℂ) (z : W → Fin n → ℂ) : Prop where
  /-- The representation is continuous. -/
  continuous_rep : Continuous γ
  /-- The projections are continuous. -/
  continuous_proj : Continuous p
  /-- They are self-adjoint. -/
  conjTranspose_proj : ∀ t, (p t)ᴴ = p t
  /-- They are idempotent. -/
  proj_mul_self : ∀ t, p t * p t = p t
  /-- They are equivariant. -/
  rep_proj : ∀ g t, (γ g).1 * p t = p (g • t) * (γ g).1
  /-- The vectors are continuous. -/
  continuous_vec : Continuous z
  /-- They lie in the images of the projections. -/
  proj_vec : ∀ t, p t *ᵥ z t = z t
  /-- They are equivariant. -/
  rep_vec : ∀ g t, (γ g).1 *ᵥ z t = z (g • t)
  /-- They tend to infinity at infinity. -/
  exists_isCompact : ∀ r : ℝ, ∃ K, IsCompact K ∧ ∀ t ∉ K, r < ‖z t‖

namespace IsVectorFamily

variable {γ : G →* Matrix.unitaryGroup (Fin n) ℂ} {p : W → Matrix (Fin n) (Fin n) ℂ}
  {z : W → Fin n → ℂ} (h : IsVectorFamily γ p z)

/-- The projections on the spinors of the subspaces. -/
def spinorProj (t : W) : Matrix (Fin (2 ^ (0 + n))) (Fin (2 ^ (0 + n))) ℂ :=
  (exists_isSpinorProj (h.conjTranspose_proj t) (h.proj_mul_self t)).choose

/-- They are these projections. -/
theorem isSpinorProj (t : W) : IsSpinorProj (p t) (h.spinorProj t) :=
  (exists_isSpinorProj (h.conjTranspose_proj t) (h.proj_mul_self t)).choose_spec

/-- The graphs of Clifford multiplication by the vectors. -/
theorem isProjectionFamily : IsProjectionFamily ((vacuumLift n).comp γ)
    (fun t => graphValue (h.spinorProj t) (z t)) (oddSpinors n) where
  continuous_rep := continuous_vacuumLift.comp h.continuous_rep
  continuous_values := by
    have hT := continuous_of_isSpinorProj h.continuous_proj h.conjTranspose_proj h.proj_mul_self
      h.isSpinorProj
    have hz := h.continuous_vec
    have hs : Continuous fun t => linesNorm (z t) :=
      continuous_finsetSum _ fun a _ => ((continuous_apply a).comp hz).norm.pow 2
    have hc : Continuous fun t => unitaryClifford n (z t) :=
      (LinearMap.continuous_of_finiteDimensional (unitaryClifford n)).comp hz
    exact continuous_const.add (((Complex.continuous_ofReal.comp (continuous_const.add hs)).inv₀
      fun t => Complex.ofReal_ne_zero.2
        (add_pos_of_pos_of_nonneg one_pos (linesNorm_nonneg _)).ne').smul
          ((continuous_const.add hc).matrix_mul hT))
  mul_self t := by
    have hT := h.isSpinorProj t
    have hc := hT.clifford (z t)
    rw [h.proj_vec] at hc
    exact graphValue_mul_self hT.mul_self
      (hT.grading (h.conjTranspose_proj t) (h.proj_mul_self t)) hc
  limit_mul_self := oddSpinors_mul_self
  rep_values g t := by
    have hL := isVacuumLift (γ g)
    have hT := (h.isSpinorProj t).lift_mul (h.conjTranspose_proj t) (h.proj_mul_self t)
      (h.isSpinorProj (g • t)) (h.rep_proj g t)
    change vacuumLift n (γ g) * graphValue _ _ = graphValue _ _ * vacuumLift n (γ g)
    have hA : vacuumLift n (γ g) * (spinorGrading (0 + n) + unitaryClifford n (z t)) =
        (spinorGrading (0 + n) + unitaryClifford n (z (g • t))) * vacuumLift n (γ g) := by
      rw [mul_add, add_mul, hL.commute.eq, hL.clifford, h.rep_vec]
    rw [graphValue, graphValue, ← h.rep_vec, linesNorm_mulVec (γ g).2, h.rep_vec, mul_add,
      add_mul _ _ (vacuumLift n (γ g)), vacuumLift_mul_oddSpinors, mul_smul_comm, smul_mul_assoc,
      ← mul_assoc, hA, mul_assoc, hT, mul_assoc]
  rep_limit g := vacuumLift_mul_oddSpinors (γ g)
  small a b ε hε := by
    obtain ⟨K, hK, hKz⟩ := h.exists_isCompact ε⁻¹
    refine ⟨K, hK, fun t ht => ?_⟩
    have hT := h.isSpinorProj t
    have hs : (ε⁻¹) ^ 2 < 1 + linesNorm (z t) := by
      have h₁ := pow_lt_pow_left₀ (hKz t ht) (inv_nonneg.2 hε.le) two_ne_zero
      linarith [norm_sq_le_linesNorm (z t)]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le (lt_of_le_of_lt
      (norm_graphValue_sub_le hT.conjTranspose hT.mul_self a b)
        (inv_lt_of_inv_lt₀ (by positivity) (by rwa [← inv_pow])))

section fibre

variable [ContinuousSMul G W] {K V : Type*} [Group K] [TopologicalSpace K] [AddCommGroup V]
  [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V]
  [MulAction K V] [ContinuousSMul K V] {φ : K →ₜ* G} {f : V → Along φ W}
  {F : (trivialProjectiveRep K ℂ).Frames V → Along φ ((trivialProjectiveRep G ℂ).Frames W)}

/-- **The class on a fibre** is the Thom class of spinors: if the vectors `z (f v)` depend linearly
on `v` and are those of one subspace, the class of the graphs pulls back to a Thom class. -/
theorem exists_k0Map_eq (hF : IsBundleMap (trivialTwisting K V ℂ)
      ((trivialTwisting G W ℂ).along φ) f F) (hf : IsProperMap f)
    (hfφ : ∀ (k : K) v, f (k • v) = k • f v) {L : V →ₗ[ℝ] (Fin n → ℂ)}
    (hL : Function.Injective L) (hLz : ∀ v, z (f v).out = L v) {p₀ : Matrix (Fin n) (Fin n) ℂ}
    (hp₀ : ∀ v, p (f v).out = p₀) (hLr : ∀ w, p₀ *ᵥ w = w → w ∈ LinearMap.range L) :
    ∃ (q : V → ℝ) (S : SpinorModule K V q),
      hF.k0Map hf h.isProjectionFamily.compactClass = S.thomClass := by
  have hh : p₀ᴴ = p₀ := hp₀ 0 ▸ h.conjTranspose_proj _
  have hi : p₀ * p₀ = p₀ := hp₀ 0 ▸ h.proj_mul_self _
  have hpL (v : V) : p₀ *ᵥ L v = L v := by
    rw [← hp₀ v, ← hLz]
    exact h.proj_vec _
  have hγ (k : K) : (γ (φ k)).1 * p₀ = p₀ * (γ (φ k)).1 := by
    have h₁ := h.rep_proj (φ k) (f 0).out
    rwa [hp₀, show φ k • (f 0).out = (f (k • 0)).out from congrArg Along.out (hfφ k 0).symm, hp₀]
      at h₁
  obtain ⟨d, b, hb, hbp⟩ := exists_isometry hh hi
  obtain ⟨i, hi⟩ := exists_isSpinorInclusion hb
  have hbL (v : V) : b *ᵥ (bᴴ *ᵥ L v) = L v := by rw [mulVec_mulVec, hbp, hpL]
  let e : V ≃ₗ[ℝ] (Fin d → ℂ) := LinearEquiv.ofBijective (bᴴ.mulVecLin.restrictScalars ℝ ∘ₗ L)
    ⟨fun v w hvw => hL ((hbL v).symm.trans ((congrArg (b *ᵥ ·) hvw).trans (hbL w))), fun w => by
      obtain ⟨v, hv⟩ := hLr (b *ᵥ w) (by
        rw [← hbp, mulVec_mulVec, Matrix.mul_assoc, hb, Matrix.mul_one])
      refine ⟨v, ?_⟩
      change bᴴ *ᵥ L v = w
      rw [hv, mulVec_mulVec, hb, one_mulVec]⟩
  have hγb (k : K) : (γ (φ k)).1 * b = b * (bᴴ * (γ (φ k)).1 * b) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hbp, ← hγ, ← hbp, Matrix.mul_assoc,
      Matrix.mul_assoc b, hb, Matrix.mul_one]
  let δ : K →* Matrix.unitaryGroup (Fin d) ℂ :=
    { toFun := fun k => ⟨bᴴ * (γ (φ k)).1 * b, mem_unitaryGroup_iff'.2 (by
        have h₁ : (γ (φ k)).1ᴴ * (γ (φ k)).1 = 1 := mem_unitaryGroup_iff'.1 (γ (φ k)).2
        rw [star_eq_conjTranspose, conjTranspose_mul, conjTranspose_mul,
          conjTranspose_conjTranspose, Matrix.mul_assoc, Matrix.mul_assoc, ← hγb,
          ← Matrix.mul_assoc (γ (φ k)).1ᴴ, h₁, Matrix.one_mul, hb])⟩
      map_one' := Subtype.ext (by simp [hb])
      map_mul' := fun k l => Subtype.ext (by
        have h₁ : (γ (φ (k * l))).1 = (γ (φ k)).1 * (γ (φ l)).1 :=
          congrArg Subtype.val ((congrArg γ (map_mul φ k l)).trans (map_mul γ _ _))
        change bᴴ * (γ (φ (k * l))).1 * b = bᴴ * (γ (φ k)).1 * b * (bᴴ * (γ (φ l)).1 * b)
        rw [Matrix.mul_assoc _ b, ← hγb, h₁]
        simp only [Matrix.mul_assoc]) }
  have hδ : Continuous δ := Continuous.subtype_mk ((continuous_const.matrix_mul
    (continuous_subtype_val.comp (h.continuous_rep.comp (map_continuous φ)))).matrix_mul
      continuous_const) _
  have he (k : K) (v : V) : e (k • v) = (δ k).1 *ᵥ e v := by
    change bᴴ *ᵥ L (k • v) = (bᴴ * (γ (φ k)).1 * b) *ᵥ (bᴴ *ᵥ L v)
    rw [← mulVec_mulVec, hbL, ← mulVec_mulVec, ← hLz, ← hLz, h.rep_vec]
    exact congrArg (fun t => bᴴ *ᵥ z (Along.out t)) (hfφ k v)
  refine ⟨_, unitarySpinors hδ e he fun v => rfl,
    (h.isProjectionFamily.k0Map_compactClass hF hf hfφ).trans
      (SubspaceGraph.compactClass_eq_thomClass hδ e he (fun v => rfl) hb hi
        (γ := γ.comp φ.toMonoidHom) hγb (fun v => ?_) _)⟩
  have hT := h.isSpinorProj (f v).out
  rw [hp₀, ← hbp] at hT
  rw [hT.eq_mul_conjTranspose hb hi, hLz, ← hbL v]
  rfl

end fibre

end IsVectorFamily

end KTheory
