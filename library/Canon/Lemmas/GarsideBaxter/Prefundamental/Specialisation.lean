import Canon.Lemmas.GarsideBaxter.Borel.HighestWeight
import Canon.Lemmas.GarsideBaxter.Prefundamental.Family
import Canon.Lemmas.GarsideBaxter.Prefundamental.HighestModule
import Canon.Lemmas.GarsideBaxter.QChar.LWeight
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Specialising a family of highest ℓ-weights

Let `ρ σ` be polynomials in `s` and let `L` be simple of highest ℓ-weight
`familyLWeight i (ρ s₀) (σ s₀)`.

* Given `d` independent vectors of `L` of one weight there is a nonzero polynomial outside whose
  zeros every module of highest ℓ-weight at `s` has `d` independent vectors of that weight.
* In particular a weight space of `L` of finite dimension is no bigger than that of the modules
  at all but finitely many `s`.

## Main statements

* `GarsideBaxter.Prefundamental.exists_linearIndependent_of_specialisation`
* `GarsideBaxter.Prefundamental.exists_finset_finrank_le_of_specialisation`
-/

open Module QuantumGroup QuantumGroup.QuantumAffine
open QuantumGroup.QuantumAffine.Borel (IsHighestLWeight IsSimpleOfLWeight)
open GarsideBaxter.Borel
open scoped ModuleCat

namespace GarsideBaxter.Prefundamental

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
variable (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q)
variable {i : I} {ρ σ : Polynomial ℂ}

include hC hind hq

/-- The highest vector of a module at a point of the family: its weight is trivial and it gives
the values of `topPoly`. -/
theorem exists_familyVector {M : Type*} [AddCommGroup M] [Module ℂ M] [Module (borel C q) M]
    [IsScalarTower ℂ (borel C q) M] [Nontrivial M] {s : ℂ}
    (hM : IsHighestLWeight C q M (familyLWeight i (ρ.eval s) (σ.eval s))) :
    ∃ v : M, v ≠ 0 ∧ v ∈ QuantumAffine.Borel.weightSpace C q M 1 ∧
      Submodule.span (borel C q) {v} = ⊤ ∧ (∀ j, xPlus C q M j 0 v = 0) ∧
      (∀ j, ∀ m : ℕ, ∃ c : ℂ, phiPlus C q M j m v = c • v) ∧
      (∀ u ∈ borel C q,
        act C q M u v - (topPoly C q i ρ σ u).eval s • v ∈ strictBelow C q M 1) ∧
      ∀ c : ℂ, c • v ∈ strictBelow C q M 1 → c = 0 := by
  obtain ⟨ω, v, hv0, hspan, hω, hv, hx, hφ, -⟩ := exists_highestVector hC hind hq hM
  obtain rfl : ω = 1 := funext fun j => Units.ext (by rw [hω j, constantCoeff_familyLWeight]; rfl)
  refine ⟨v, hv0, hv, hspan, fun j => hx j 0, fun j m => ⟨_, hφ j m⟩, fun u hu => ?_,
    fun c hc => ?_⟩
  · exact act_sub_topPoly_smul_mem hC hind hq i ρ σ s (fun j => hx j 0) hφ hu
  · exact (smul_eq_zero.1 (Submodule.disjoint_def.1 (disjoint_weightSpace_strictBelow hC hq 1)
      (c • v) (Submodule.smul_mem _ c hv) hc)).resolve_right hv0

variable {L : ModuleCat.{0} (borel C q)} {s₀ : ℂ}
  (hL : IsSimpleOfLWeight C q L (familyLWeight i (ρ.eval s₀) (σ.eval s₀)))
include hL

/-- **Semicontinuity.** Independent vectors of one weight of the simple module persist at all but
finitely many points of the family. -/
theorem exists_linearIndependent_of_specialisation (n : I → ℕ) {d : ℕ} {w : Fin d → L}
    (hw : LinearIndependent ℂ w)
    (hwn : ∀ l, w l ∈ QuantumAffine.Borel.weightSpace C q L
      (rootWeight C q (-fun j => (n j : ℤ)))) :
    ∃ P : Polynomial ℂ, P ≠ 0 ∧ ∀ s : ℂ, P.eval s ≠ 0 → ∀ M : ModuleCat.{0} (borel C q),
      IsSimpleOfLWeight C q M (familyLWeight i (ρ.eval s) (σ.eval s)) →
        ∃ u : Fin d → M, LinearIndependent ℂ u ∧ ∀ l, u l ∈
          QuantumAffine.Borel.weightSpace C q M (rootWeight C q (-fun j => (n j : ℤ))) := by
  classical
  have := GarsideBaxter.Borel.nontrivial_of_isSimpleOfLWeight hL
  obtain ⟨hsimple, hhigh⟩ := hL
  obtain ⟨v, hv0, hv, hspan, hx, heig, htop, -⟩ := exists_familyVector hC hind hq hhigh
  -- homogeneous preimages of the vectors
  choose y hy hyμ hyw using fun l => exists_act_eq_of_mem_weightSpace hC hind hq hspan hx heig hv
    n (w := w l) (by rw [one_mul]; exact hwn l)
  -- a functional that reads the component along `v`
  obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_notMem (K := ℂ) (v := v)
    (p := strictBelow C q L 1) fun h =>
      hv0 (Submodule.disjoint_def.1 (disjoint_weightSpace_strictBelow hC hq 1) v hv h)
  set θ : L →ₗ[ℂ] ℂ := (f v)⁻¹ • f
  have hθv : θ v = 1 := by simp [θ, hf]
  have hθS : ∀ z ∈ strictBelow C q L 1, θ z = 0 := fun z hz => by
    simp [θ, LinearMap.mem_ker.1 (hle hz)]
  -- the functionals `b ↦ θ (b w)` are jointly surjective
  set F : borel C q →ₗ[ℂ] (Fin d → ℂ) :=
    LinearMap.pi fun l => θ.comp (((Algebra.lsmul ℂ ℂ L).toLinearMap).flip (w l)) with hF
  have hFa : ∀ b l, F b l = θ (b • w l) := fun b l => rfl
  have hsurj : LinearMap.range F = ⊤ := by
    by_contra hne
    obtain ⟨g, hg0, hg⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    set a : Fin d → ℂ := fun l => g (Pi.single l 1)
    have hga : ∀ z : Fin d → ℂ, g z = ∑ l, z l * a l := fun z => by
      conv_lhs => rw [pi_eq_sum_univ' z]
      simp [a, map_sum]
    have hzero : ∑ l, a l • w l = 0 := by
      by_contra hz
      have hspan' : Submodule.span (borel C q) {∑ l, a l • w l} = ⊤ :=
        (eq_bot_or_eq_top _).resolve_left (by simpa [Submodule.span_singleton_eq_bot] using hz)
      obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1
        (hspan'.symm ▸ Submodule.mem_top : v ∈ Submodule.span (borel C q) {∑ l, a l • w l})
      have h1 : g (F b) = 0 := LinearMap.mem_ker.1 (hg ⟨b, rfl⟩)
      have h2 : θ (b • ∑ l, a l • w l) = g (F b) := by
        rw [hga, Finset.smul_sum, map_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [hFa, smul_comm, map_smul, smul_eq_mul, mul_comm]
      rw [hb, hθv, h1] at h2
      exact one_ne_zero h2
    refine hg0 (LinearMap.ext fun z => ?_)
    rw [hga, LinearMap.zero_apply]
    simp [Fintype.linearIndependent_iff.1 hw a hzero]
  choose b hb using fun p => LinearMap.range_eq_top.1 hsurj (Pi.single p 1)
  set A : Matrix (Fin d) (Fin d) (Polynomial ℂ) :=
    fun p l => topPoly C q i ρ σ ((b p : QuantumLoop C q) * y l) with hA
  have heval : ∀ s : ℂ, A.det.eval s = (A.map (Polynomial.eval s)).det := fun s => by
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det, RingHom.mapMatrix_apply]
  refine ⟨A.det, fun h0 => ?_, fun s hs M hM => ?_⟩
  · have hone : A.map (Polynomial.eval s₀) = 1 := by
      ext p l
      have h := hθS _ (htop _ (mul_mem (b p).2 (hy l)))
      rw [map_sub, map_smul, hθv, smul_eq_mul, mul_one, sub_eq_zero, act_mul (b p).2 (hy l),
        End.mul_apply, hyw, act_coe, Algebra.lsmul_apply, ← hFa, hb] at h
      rw [Matrix.map_apply, hA, ← h, Matrix.one_apply, Pi.single_apply]
      simp only [eq_comm]
    have h := heval s₀
    rw [h0, hone, Matrix.det_one, Polynomial.eval_zero] at h
    exact zero_ne_one h
  · have := GarsideBaxter.Borel.nontrivial_of_isSimpleOfLWeight hM
    obtain ⟨vM, hvM0, hvM, -, -, -, htopM, huniq⟩ := exists_familyVector hC hind hq hM.2
    refine ⟨fun l => act C q M (y l) vM, Fintype.linearIndependent_iff.2 fun a ha => ?_,
      fun l => ?_⟩
    · have hmv : (A.map (Polynomial.eval s)).mulVec a = 0 := by
        funext p
        refine huniq _ ?_
        have hsum : ∑ l, a l • act C q M ((b p : QuantumLoop C q) * y l) vM = 0 :=
          calc ∑ l, a l • act C q M ((b p : QuantumLoop C q) * y l) vM
              = act C q M (b p : QuantumLoop C q) (∑ l, a l • act C q M (y l) vM) := by
                simp only [act_mul (b p).2 (hy _), End.mul_apply, map_smul, map_sum]
            _ = 0 := by rw [show ∑ l, a l • act C q M (y l) vM = 0 from ha, map_zero]
        have hmem : (∑ l, a l • (act C q M ((b p : QuantumLoop C q) * y l) vM -
            (topPoly C q i ρ σ ((b p : QuantumLoop C q) * y l)).eval s • vM)) ∈
              strictBelow C q M 1 :=
          sum_mem fun l _ => Submodule.smul_mem _ (a l) (htopM _ (mul_mem (b p).2 (hy l)))
        simp only [smul_sub, Finset.sum_sub_distrib, hsum, zero_sub, smul_smul,
          ← Finset.sum_smul] at hmem
        have hmem' := neg_mem hmem
        rw [neg_neg] at hmem'
        change (∑ l, (topPoly C q i ρ σ ((b p : QuantumLoop C q) * y l)).eval s * a l) • vM ∈ _
        simpa only [mul_comm] using hmem'
      exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero (by rwa [← heval]) hmv)
    · rw [← one_mul (rootWeight C q _)]
      exact act_mem_weightSpace_of_mem_adWeight (hy l) (hyμ l) hvM

/-- A weight space of finite dimension does not drop at all but finitely many points. -/
theorem exists_finset_finrank_le_of_specialisation (n : I → ℕ)
    [Module.Finite ℂ (QuantumAffine.Borel.weightSpace C q L
      (rootWeight C q (-fun j => (n j : ℤ))))] :
    ∃ T : Finset ℂ, ∀ s, s ∉ T → ∀ M : ModuleCat.{0} (borel C q),
      IsSimpleOfLWeight C q M (familyLWeight i (ρ.eval s) (σ.eval s)) →
      Module.Finite ℂ (QuantumAffine.Borel.weightSpace C q M
        (rootWeight C q (-fun j => (n j : ℤ)))) →
      finrank ℂ (QuantumAffine.Borel.weightSpace C q L
          (rootWeight C q (-fun j => (n j : ℤ)))) ≤
        finrank ℂ (QuantumAffine.Borel.weightSpace C q M
          (rootWeight C q (-fun j => (n j : ℤ)))) := by
  set U := QuantumAffine.Borel.weightSpace C q L (rootWeight C q (-fun j => (n j : ℤ)))
  set B := Module.finBasis ℂ U
  obtain ⟨P, hP, h⟩ := exists_linearIndependent_of_specialisation hC hind hq hL n
    (B.linearIndependent.map' U.subtype U.ker_subtype) fun l => (B l).2
  refine ⟨(P.finite_setOfPred_isRoot hP).toFinset, fun s hs M hM hfin => ?_⟩
  obtain ⟨u, hu, hun⟩ := h s (by simpa using hs) M hM
  have hu' : LinearIndependent ℂ fun l => (⟨u l, hun l⟩ : QuantumAffine.Borel.weightSpace C q M
      (rootWeight C q (-fun j => (n j : ℤ)))) :=
    LinearIndependent.of_comp (Submodule.subtype _) hu
  simpa using hu'.fintype_card_le_finrank

end GarsideBaxter.Prefundamental
