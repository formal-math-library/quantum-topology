/-
Horizontal fusions of constant vacuum sectors with the line.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.TwoPointFusion
import Canon.FieldTheoryResults.ConformalNets.Fused

/-!
# Horizontal fusions with the line

Over the trivial net the line fused with itself is the line by every unitary of `ℂ`, and the
two-point defect fused with the line is that defect by every unitary that commutes with its algebra.
A linear map from `ℂ` to a standard space is completely positive if it sends `1` into the cone.

## Main definitions

* `FurtherNotions.ConformalNets.LineFusions.line`, `FurtherNotions.ConformalNets.LineFusions.plane`: the two
  fusions of vacuum sectors.

## Main results

* `FurtherNotions.ConformalNets.LineFusions.sum_nonneg_of_mem_cone`,
  `FurtherNotions.ConformalNets.LineFusions.mem_cone_of_sum_nonneg`: complete positivity.
-/

open VonNeumannAlgebra VonNeumannAlgebra.ScalarBimodule ConformalNet
open ConformalNet.ZeroDefect ConformalNet.LineTensor FieldTheoryResults.ConformalNets
open FieldTheoryResults.ConformalNets.LineFusion
open scoped InnerProductSpace ComplexConjugate ComplexOrder

noncomputable section

namespace FurtherNotions.ConformalNets.LineFusions

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

/-- The line fused with itself is the line, by any unitary of `ℂ`. -/
def line (V : ℂ ≃ₗᵢ[ℂ] ℂ) :
    HorizontalFusion standard lineFusion lineFusion lineSector₀ lineSector₀ lineSector₀ where
  product := lineRight _
  iso := V
  isHorizontalFusionUnitary := by
    have hV : ∀ x (v : ℂ), V.symm (act ℂ x (V v)) = act ℂ x v := fun x v =>
      V.symm_apply_eq.2 (map_smul V _ v).symm
    exact ⟨fun _ _ x ξ ξ' η h => (hV x _).trans ((lineRight _).left_tmul x ξ ξ' η h),
      fun _ _ y ξ η => (hV y _).trans ((lineRight _).tmul_right y ξ η),
      fun _ _ x ξ ξ' η h => (hV x _).trans ((lineRight _).left_tmul x ξ ξ' η h),
      fun _ _ y ξ η => (hV y _).trans ((lineRight _).tmul_right y ξ η),
      fun _ _ x ξ ξ' η h => (hV x _).trans ((lineRight _).left_tmul x ξ ξ' η h),
      fun _ _ y ξ η => (hV y _).trans ((lineRight _).tmul_right y ξ η)⟩

/-- The fusion of a bounded vector over scalars with a number. -/
theorem line_tmul (ξ : standard.boundedVectors lineSector₀.firstBimodule) :
    ∃ a : ℂ, (∀ v : ℂ, (ξ.1 v : ℂ) = v * a) ∧
      ∀ V (η : ℂ), (line V).iso ((line V).product.tmul ξ η) = V (η * a) :=
  ⟨ξ.1 (show standard.space from (1 : ℂ)),
    fun v => (congrArg ξ.1 (show (show standard.space from v) =
      v • (show standard.space from (1 : ℂ)) from (mul_one (M := ℂ) v).symm)).trans
        (map_smul ξ.1 v _), fun _ _ => rfl⟩

/-- Every number is the value of a bounded vector over scalars. -/
theorem exists_line_tmul (a : ℂ) : ∃ ξ : standard.boundedVectors lineSector₀.firstBimodule,
    (∀ v : ℂ, (ξ.1 v : ℂ) = v * a) ∧
      ∀ V (η : ℂ), (line V).iso ((line V).product.tmul ξ η) = V (η * a) := by
  have h : ∀ v : ℂ, ⟪(1 : ℂ), v⟫_ℂ • a = v * a := fun v => by simp
  exact ⟨isScalar.vector standard lineSector₀.firstBimodule (1 : ℂ) a, h,
    fun V η => congrArg (fun b : ℂ => V (η * b)) ((h 1).trans (one_mul a))⟩

variable (S : StandardForm Exchange.alg.alg)

/-- The two-point defect fused with the line is that defect, by any unitary that commutes with its
algebra. -/
def plane (V : S.space ≃ₗᵢ[ℂ] S.space) (hV : ∀ x v, V (S.rep x v) = S.rep x (V v)) :
    HorizontalFusion standard (twoPointFusion S) (twoPointFusion S) (standardSector S) lineSector₀
      (standardSector S) where
  product := lineRight _
  iso := V
  isHorizontalFusionUnitary := by
    have hV' : ∀ x v, V.symm (S.rep x (V v)) = S.rep x v := fun x v =>
      V.symm_apply_eq.2 (hV x v).symm
    have hr : ∀ y ξ η, S.rep (unitHom.toStarAlgHom y)
        ((lineRight (standardSector S).firstBimodule).tmul ξ η) = _ := fun y ξ η =>
      (congrArg (fun T : S.space →L[ℂ] S.space =>
        T ((lineRight (standardSector S).firstBimodule).tmul ξ η)) (apply_unitMap S.rep y)).trans
          ((lineRight (standardSector S).firstBimodule).tmul_right y ξ η)
    have hs : ∀ y v, V.symm (act S.space y (V v)) = act S.space y v := fun y v =>
      V.symm_apply_eq.2 (map_smul V _ v).symm
    exact ⟨fun _ _ x ξ ξ' η h => (hs x _).trans
        ((congrArg (fun T : S.space →L[ℂ] S.space =>
          T ((lineRight (standardSector S).firstBimodule).tmul ξ η))
            (apply_unitMap S.rep x).symm).trans ((lineRight _).left_tmul _ ξ ξ' η (h.trans (congrArg
              (fun T : S.space →L[ℂ] S.space => T ∘L (ξ.1 : standard.space →L[ℂ] S.space))
                (apply_unitMap S.rep x).symm)))),
      fun _ _ y ξ η => (hs y _).trans ((lineRight _).tmul_right y ξ η),
      fun _ _ x ξ ξ' η h => (hV' x _).trans ((lineRight _).left_tmul x ξ ξ' η h),
      fun _ _ y ξ η => (hV' _ _).trans (hr y ξ η),
      fun _ _ x ξ ξ' η h => (hV' x _).trans ((lineRight _).left_tmul x ξ ξ' η h),
      fun _ _ y ξ η => (hV' _ _).trans (hr y ξ η)⟩

/-- Every vector is the value of a bounded vector over scalars. -/
theorem exists_plane_tmul (a : S.space) :
    ∃ ξ : standard.boundedVectors (standardSector S).firstBimodule, (ξ.1 (1 : ℂ) : S.space) = a ∧
      ∀ V hV, (plane S V hV).iso ((plane S V hV).product.tmul ξ (1 : ℂ)) = V a := by
  have h : ⟪(1 : ℂ), (1 : ℂ)⟫_ℂ • a = a := by simp
  exact ⟨isScalar.vector standard (standardSector S).firstBimodule (1 : ℂ) a, h,
    fun V _ => congrArg V ((one_smul ℂ _).trans h)⟩

/-- **A linear map from `ℂ` that sends `1` into the cone is completely positive.** -/
theorem sum_nonneg_of_mem_cone {L : Type} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    [CompleteSpace L] {M : VonNeumannAlgebra L} (T : StandardForm M)
    {f : standard.space →L[ℂ] T.space} (hf : f (show standard.space from (1 : ℂ)) ∈ T.cone)
    {P : Type} [Fintype P] (y : P → scalar.toStarSubalgebra) (z : P → M.toStarSubalgebra)
    {v : standard.space} (hv : v ∈ standard.cone) {w : T.space} (hw : w ∈ T.cone) :
    0 ≤ ∑ p, ∑ q, ⟪T.rep (z p) (T.J (T.rep (z q) w)),
      f (standard.rep (y p) (standard.J (standard.rep (y q) v)))⟫_ℂ := by
  let a : P → ℂ := fun p => (y p : ℂ →L[ℂ] ℂ) 1
  let Z : M.toStarSubalgebra := ∑ p, conj (a p) • z p
  have hf' : ∀ u : ℂ, f (show standard.space from u) = u • f (show standard.space from (1 : ℂ)) :=
    fun u => (congrArg f (mul_one (M := ℂ) u).symm).trans (map_smul f u _)
  have hv' : conj (show ℂ from v) = v := Complex.conj_eq_iff_im.2 (Complex.nonneg_iff.1 hv).2.symm
  have hy : ∀ p q, f (standard.rep (y p) (standard.J (standard.rep (y q) v))) =
      (a p * (conj (a q) * (show ℂ from v))) • f (show standard.space from (1 : ℂ)) := fun p q => by
    refine Eq.trans ?_ (hf' _)
    refine congrArg f ?_
    show a p * conj (a q * (show ℂ from v)) = _
    rw [map_mul, hv']
  have hZ : T.rep Z (T.J (T.rep Z w)) =
      ∑ p, ∑ q, (conj (a p) * a q) • T.rep (z p) (T.J (T.rep (z q) w)) := by
    have h : ∀ u, T.rep Z u = ∑ p, conj (a p) • T.rep (z p) u := fun u => by
      simp [Z, map_sum]
    refine (h _).trans (Finset.sum_congr rfl fun p _ => ?_)
    rw [h w]
    simp only [map_smulₛₗ, map_sum, Finset.smul_sum, RCLike.conj_conj, RingHom.id_apply, smul_smul]
  have hc := T.mul_right_mem_cone Z w hw
  rw [T.right_apply, star_star, T.J_of_mem_cone w hw, hZ, T.cone_eq] at hc
  have h := mul_nonneg (show (0 : ℂ) ≤ (show ℂ from v) from hv) (hc _ hf)
  refine h.trans_eq ?_
  rw [sum_inner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [sum_inner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  have h' : ∀ r s t i : ℂ, r * (s * t * i) = s * (t * r) * i := fun r s t i => by ring
  rw [hy, inner_smul_left, inner_smul_right]
  simp only [map_mul, RCLike.conj_conj]
  exact h' _ _ _ _

/-- A completely positive map of standard spaces keeps the cones. -/
theorem mem_cone_of_sum_nonneg {L L' : Type} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    [CompleteSpace L] [NormedAddCommGroup L'] [InnerProductSpace ℂ L'] [CompleteSpace L']
    {M : VonNeumannAlgebra L} {N : VonNeumannAlgebra L'} (S : StandardForm M) (T : StandardForm N)
    {f : S.space →L[ℂ] T.space}
    (hf : ∀ {P : Type} [Fintype P] (y : P → M.toStarSubalgebra) (z : P → N.toStarSubalgebra),
      ∀ v ∈ S.cone, ∀ w ∈ T.cone, 0 ≤ ∑ p, ∑ q,
        ⟪T.rep (z p) (T.J (T.rep (z q) w)), f (S.rep (y p) (S.J (S.rep (y q) v)))⟫_ℂ)
    {v : S.space} (hv : v ∈ S.cone) : f v ∈ T.cone := by
  rw [T.cone_eq]
  intro w hw
  have h := hf (fun _ : Unit => 1) (fun _ : Unit => 1) v hv w hw
  simp only [Finset.univ_unique, Finset.sum_singleton, map_one, one_apply_eq_self,
    S.J_of_mem_cone v hv, T.J_of_mem_cone w hw] at h
  rw [← inner_conj_symm]
  exact star_nonneg_iff.2 h

end FurtherNotions.ConformalNets.LineFusions

end
