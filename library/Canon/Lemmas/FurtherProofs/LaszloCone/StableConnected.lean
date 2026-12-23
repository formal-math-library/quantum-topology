/-
The stable tuples form a path connected set.
-/
import Canon.Lemmas.FurtherProofs.LaszloCone.AvoidingImages
import Canon.Lemmas.FurtherProofs.LaszloCone.Stable
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-!
# The stable tuples form a path connected set

A tuple that is not stable preserves the range of an orthogonal projection `P` that commutes with
`S`.  There are countably many projections `Q` such that each `P` is at a distance less than one
from one of them.  Then the range of `P` is the graph of a map from the range of `Q` to its
complement, so the tuple is conjugate by a unipotent matrix to one that preserves the range of `Q`.
So the tuples that are not stable lie in countably many smooth images, and they leave a path
connected complement when the dimensions of these are small enough.

## Main definition

* `LaszloCone.IsBimodel.unipotentMap`: the smooth images.

## Main results

* `LaszloCone.IsBimodel.exists_countable_cover`: the tuples that are not stable lie in them.
* `LaszloCone.IsBimodel.isPathConnected_stable`: the stable tuples form a path connected set.
-/

open Matrix Module Set
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace LaszloCone

section Projections

variable {A : Type*} [NormedRing A] [StarRing A] [CStarRing A] [CompleteSpace A] {P Q : A}

/-- The range of a projection near the projection `Q` is the graph of a map `T` from the range of
`Q` to its complement. -/
theorem exists_graph (hP : IsStarProjection P) (hQ : IsStarProjection Q) (h : ‖P - Q‖ < 1) :
    ∃ T, (1 - Q) * T * Q = T ∧ P * ((1 + T) * Q) = (1 + T) * Q ∧ (1 - Q) * (1 - T) * P = 0 ∧
      ∀ s, Commute s P → Commute s Q → Commute s T := by
  have hP₂ : P * P = P := hP.isIdempotentElem
  have hQ₂ : Q * Q = Q := hQ.isIdempotentElem
  have hB : ‖Q * (Q - P) * Q‖ < 1 := by
    have hQn := IsStarProjection.norm_le Q hQ
    calc ‖Q * (Q - P) * Q‖ ≤ ‖Q‖ * ‖Q - P‖ * ‖Q‖ := norm_mul₃_le
      _ ≤ 1 * ‖Q - P‖ * 1 := by gcongr
      _ < 1 := by rwa [one_mul, mul_one, norm_sub_rev]
  let B : Aˣ := Units.oneSub (Q * (Q - P) * Q) hB
  have hBv : (B : A) = 1 - Q * (Q - P) * Q := rfl
  have hQB : Q * (B : A) = Q * P * Q := by
    rw [hBv]
    simp only [mul_sub, sub_mul, mul_one, ← mul_assoc, hQ₂]
    abel
  have hBQ : (B : A) * Q = Q * P * Q := by
    rw [hBv]
    simp only [mul_sub, sub_mul, one_mul, mul_assoc, hQ₂]
    abel
  have hC : Commute Q (↑B⁻¹ : A) := Commute.units_inv_right (hQB.trans hBQ.symm)
  have hQC : Q * P * Q * (↑B⁻¹ : A) = Q := by rw [← hQB, mul_assoc, B.mul_inv, mul_one]
  have hT : (1 - Q) * P * Q * (↑B⁻¹ : A) * Q = (1 - Q) * P * Q * (↑B⁻¹ : A) := by
    rw [mul_assoc _ (↑B⁻¹ : A), ← hC.eq, ← mul_assoc, mul_assoc _ Q Q, hQ₂]
  refine ⟨(1 - Q) * P * Q * (↑B⁻¹ : A), ?_, ?_, ?_, fun s hsP hsQ => ?_⟩
  · rw [mul_assoc (1 - Q), hT]
    simp only [← mul_assoc, hQ.one_sub.isIdempotentElem.eq]
  · have h1 : (1 + (1 - Q) * P * Q * (↑B⁻¹ : A)) * Q = P * Q * (↑B⁻¹ : A) := by
      rw [add_mul, one_mul, hT]
      simp only [sub_mul, one_mul, hQC]
      abel
    rw [h1]
    simp only [← mul_assoc, hP₂]
  · have h1 : (P - Q) * (P - P * Q * (↑B⁻¹ : A) * P) = P - P * Q * (↑B⁻¹ : A) * P := by
      simp only [sub_mul, mul_sub, ← mul_assoc, hP₂, hQC]
      abel
    have h2 : P - P * Q * (↑B⁻¹ : A) * P = 0 := by
      by_contra h3
      have h4 := norm_mul_le (P - Q) (P - P * Q * (↑B⁻¹ : A) * P)
      rw [h1] at h4
      exact absurd h4 (not_le.2 (mul_lt_of_lt_one_left (norm_pos_iff.2 h3) h))
    have h3 : (1 - Q) * (1 - (1 - Q) * P * Q * (↑B⁻¹ : A)) * P =
        (1 - Q) * (P - P * Q * (↑B⁻¹ : A) * P) := by
      simp only [mul_sub, sub_mul, one_mul, mul_one, ← mul_assoc, hQ₂]
      abel
    rw [h3, h2, mul_zero]
  · have hsB : Commute s (B : A) := by
      rw [hBv]
      exact (Commute.one_right s).sub_right ((hsQ.mul_right (hsQ.sub_right hsP)).mul_right hsQ)
    exact ((((Commute.one_right s).sub_right hsQ).mul_right hsP).mul_right hsQ).mul_right
      hsB.units_inv_right

end Projections

variable {n : ℕ} {κ : Type*} {S : Set (Matrix (Fin n) (Fin n) ℂ)}

/-- The orthogonal projection to a space of column vectors. -/
theorem exists_isStarProjection (F : Submodule ℂ (Fin n → ℂ)) :
    ∃ P : Matrix (Fin n) (Fin n) ℂ, IsStarProjection P ∧ (∀ y, P *ᵥ y ∈ F) ∧
      ∀ y ∈ F, P *ᵥ y = y := by
  let e := (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).symm
  let K : Submodule ℂ (EuclideanSpace ℂ (Fin n)) := F.map e.toLinearMap
  let φ := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)
  have hφ : ∀ y, e (φ.symm K.starProjection *ᵥ y) = K.starProjection (e y) := fun y =>
    congrArg (fun p => p (e y)) (φ.apply_symm_apply K.starProjection)
  refine ⟨φ.symm K.starProjection, isStarProjection_starProjection.map φ.symm, fun y => ?_,
    fun y hy => e.injective ?_⟩
  · obtain ⟨z, hz, hze⟩ := K.starProjection_apply_mem (e y)
    rwa [← e.injective (hze.trans (hφ y).symm)]
  · rw [hφ, Submodule.starProjection_eq_self_iff]
    exact ⟨y, hy, rfl⟩

variable {𝕍 : Type*} [NormedAddCommGroup 𝕍] [InnerProductSpace ℂ 𝕍]
  {j : 𝕍 →ₗ[ℂ] κ → Matrix (Fin n) (Fin n) ℂ}

variable (j) in
/-- The multiplications depend linearly on the matrices. -/
def actMap : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] 𝕍 →ₗ[ℂ] 𝕍 :=
  LinearMap.mk₂ ℂ (act j)
    (fun A A' B => by
      ext v
      simp only [act, LinearMap.comp_apply, LinearMap.add_apply, ← map_add]
      congr 1
      ext i : 1
      simp [add_mul])
    (fun c A B => by
      ext v
      simp only [act, LinearMap.comp_apply, LinearMap.smul_apply, ← map_smul]
      congr 1
      ext i : 1
      simp)
    (fun A B B' => by
      ext v
      simp only [act, LinearMap.comp_apply, LinearMap.add_apply, ← map_add]
      congr 1
      ext i : 1
      simp [mul_add])
    fun c A B => by
      ext v
      simp only [act, LinearMap.comp_apply, LinearMap.smul_apply, ← map_smul]
      congr 1
      ext i : 1
      simp

namespace IsBimodel

/-- A vector whose matrices are not stable preserves the range of a non-trivial projection that
commutes with `S`. -/
theorem exists_mem_preserving (hj : IsBimodel S j) {v : 𝕍} (hv : ¬ IsStable S (j v)) :
    ∃ P ∈ Subalgebra.centralizer ℂ S, IsStarProjection P ∧ P ≠ 0 ∧ P ≠ 1 ∧ v ∈ preserving j P := by
  simp only [IsStable, not_forall, not_or] at hv
  obtain ⟨F, hF, hvF, h0, h1⟩ := hv
  obtain ⟨P, hP, hPF, hFP⟩ := exists_isStarProjection F
  have key : ∀ A : Matrix (Fin n) (Fin n) ℂ, (∀ y ∈ F, A *ᵥ y ∈ F) → P * (A * P) = A * P :=
    fun A hA => Matrix.toLin'.injective (LinearMap.ext fun y => by
      simpa using hFP _ (hA _ (hPF y)))
  refine ⟨P, fun s hs => ?_, hP, ?_, ?_, ?_⟩
  · have h := congrArg star (key (star s) (hF _ (hj.star_mem s hs)))
    simp only [star_mul, star_star, hP.isSelfAdjoint.star_eq] at h
    rw [← key s (hF s hs), ← mul_assoc, h]
  · rintro rfl
    exact h0 ((Submodule.eq_bot_iff F).2 fun y hy => by simpa using (hFP y hy).symm)
  · rintro rfl
    exact h1 (Submodule.eq_top_iff'.2 fun y => by simpa using hPF y)
  · refine LinearMap.mem_ker.2 (funext fun i => ?_)
    rw [LinearMap.comp_apply, sandwich_apply, sub_mul, sub_mul, one_mul, mul_assoc P,
      key _ (hvF i), sub_self]
    rfl

/-- A vector that preserves the range of a projection near `Q` comes from one that preserves the
range of `Q`. -/
theorem exists_act_eq (hj : IsBimodel S j) {P Q : Matrix (Fin n) (Fin n) ℂ}
    (hPS : P ∈ Subalgebra.centralizer ℂ S) (hQS : Q ∈ Subalgebra.centralizer ℂ S)
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) (h : ‖P - Q‖ < 1) {v : 𝕍}
    (hv : v ∈ preserving j P) :
    ∃ T ∈ lowerPart S Q, ∃ w ∈ preserving j Q, act j (1 + T) (1 - T) w = v := by
  obtain ⟨T, hT, hT₁, hT₂, hTc⟩ := exists_graph hP hQ h
  have hTS : T ∈ Subalgebra.centralizer ℂ S := fun s hs => hTc s (hPS s hs) (hQS s hs)
  have hp : 1 + T ∈ Subalgebra.centralizer ℂ S := add_mem (one_mem _) hTS
  have hm : 1 - T ∈ Subalgebra.centralizer ℂ S := sub_mem (one_mem _) hTS
  have hTT : T * T = 0 := by
    rw [← hT]
    simp only [mul_assoc]
    rw [← mul_assoc Q (1 - Q), hQ.mul_one_sub_self]
    simp
  have h1 : (1 + T) * (1 - T) = 1 := by
    rw [mul_sub, mul_one, add_mul, one_mul, hTT]
    abel
  refine ⟨T, ⟨hTS, hT⟩, act j (1 - T) (1 + T) v, LinearMap.mem_ker.2 (funext fun i => ?_), ?_⟩
  · have hvi : (1 - P) * j v i * P = 0 := congrFun (LinearMap.mem_ker.1 hv) i
    have hvi' : j v i * P = P * (j v i * P) := by
      rw [sub_mul, sub_mul, one_mul, sub_eq_zero, mul_assoc P] at hvi
      exact hvi
    rw [LinearMap.comp_apply, sandwich_apply, hj.apply_act hm hp, Pi.zero_apply]
    calc (1 - Q) * ((1 - T) * j v i * (1 + T)) * Q
        = (1 - Q) * (1 - T) * (j v i * P) * ((1 + T) * Q) := by
          rw [mul_assoc _ (j v i * P), mul_assoc (j v i) P, hT₁]
          simp only [mul_assoc]
      _ = 0 := by
          rw [hvi', ← mul_assoc _ P, hT₂, zero_mul, zero_mul]
  · rw [hj.act_act hp hm hm hp, h1, hj.act_one]

variable [FiniteDimensional ℂ 𝕍]

variable (S) in
/-- The orthogonal projections that commute with `S`, except the trivial ones. -/
def projections : Set (Matrix (Fin n) (Fin n) ℂ) :=
  {P | P ∈ Subalgebra.centralizer ℂ S ∧ IsStarProjection P ∧ P ≠ 0 ∧ P ≠ 1}

variable (S j) in
/-- The vectors that come by unipotent matrices from those that preserve the range of `P`. -/
def unipotentMap (P : Matrix (Fin n) (Fin n) ℂ) (e : lowerPart S P × preserving j P) : 𝕍 :=
  act j (1 + e.1) (1 - e.1) e.2

variable (S j) in
/-- These vectors depend smoothly on the matrices. -/
theorem contDiff_unipotentMap (P : Matrix (Fin n) (Fin n) ℂ) :
    ContDiff ℝ 1 (unipotentMap S j P) := by
  let M := ((actMap j).compr₂ LinearMap.toContinuousLinearMap.toLinearMap).toContinuousBilinearMap
  have hT : ContDiff ℂ 1 fun e : lowerPart S P × preserving j P =>
      (e.1 : Matrix (Fin n) (Fin n) ℂ) := (lowerPart S P).subtypeL.contDiff.comp contDiff_fst
  have hw : ContDiff ℂ 1 fun e : lowerPart S P × preserving j P => (e.2 : 𝕍) :=
    (preserving j P).subtypeL.contDiff.comp contDiff_snd
  exact (((M.contDiff.comp (contDiff_const.add hT)).clm_apply
    (contDiff_const.sub hT)).clm_apply hw).restrict_scalars ℝ

omit [FiniteDimensional ℂ 𝕍] in
/-- **Countably many projections** are enough for all vectors that are not stable. -/
theorem exists_countable_cover (hj : IsBimodel S j) : ∃ D : Set (Matrix (Fin n) (Fin n) ℂ),
    D.Countable ∧ D ⊆ projections S ∧
      {v | ¬ IsStable S (j v)} ⊆ ⋃ P : D, range (unipotentMap S j P) := by
  have := FiniteDimensional.proper ℂ (Matrix (Fin n) (Fin n) ℂ)
  have : SecondCountableTopology (Matrix (Fin n) (Fin n) ℂ) := secondCountable_of_proper
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (projections S)
  refine ⟨(↑) '' D, hDc.image _, ?_, fun v hv => ?_⟩
  · rintro _ ⟨P, -, rfl⟩
    exact P.2
  · obtain ⟨P, hPS, hP, hP0, hP1, hPv⟩ := hj.exists_mem_preserving hv
    obtain ⟨Q, hQD, hQ⟩ := hDd.exists_dist_lt (⟨P, hPS, hP, hP0, hP1⟩ : projections S) one_pos
    obtain ⟨T, hT, w, hw, rfl⟩ := hj.exists_act_eq hPS Q.2.1 hP Q.2.2.1
      (by rwa [← dist_eq_norm]) hPv
    exact mem_iUnion.2 ⟨⟨Q, Q, hQD, rfl⟩, (⟨T, hT⟩, ⟨w, hw⟩), rfl⟩

/-- **The stable tuples form a path connected set** when those that preserve the range of a
projection, together with the unipotent matrices that move this range, have small dimension. -/
theorem isPathConnected_stable (hj : IsBimodel S j)
    (hdim : ∀ P ∈ Subalgebra.centralizer ℂ S, IsStarProjection P → P ≠ 0 → P ≠ 1 →
      finrank ℂ (lowerPart S P) + finrank ℂ (preserving j P) < finrank ℂ 𝕍) :
    IsPathConnected {v : 𝕍 | IsStable S (j v)} := by
  obtain ⟨D, hDc, hD, hU⟩ := hj.exists_countable_cover
  have := hDc.to_subtype
  have h := isPathConnected_compl_of_subset_iUnion_range
    (fun P : D => contDiff_unipotentMap S j P.1) (fun P => ?_) hU
  · simpa only [compl_ofPred, not_not] using h
  · obtain ⟨h1, h2, h3, h4⟩ := hD P.2
    have := hdim P.1 h1 h2 h3 h4
    rw [finrank_prod, finrank_real_of_complex, finrank_real_of_complex, finrank_real_of_complex]
    omega

end IsBimodel

end LaszloCone

end
