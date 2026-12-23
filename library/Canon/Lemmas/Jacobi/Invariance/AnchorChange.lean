/-
A face read from another of its legs.
-/
import Canon.Lemmas.Jacobi.Invariance.FaceDensity
import Canon.Lemmas.Jacobi.Invariance.FaceSplit
import Mathlib.LinearAlgebra.Transvection.Basic
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# A face read from another of its legs

Two faces with the same vertices anchored at two legs differ by a change of variables that moves
the offsets and vectors of the screen by the offset of the second anchor.  It keeps the volume and
the form of the face.

## Main definitions

* `Jacobi.Invariance.reanchor`: the change of variables.

## Main results

* `Jacobi.Invariance.Face.density_reanchor`
* `Jacobi.Invariance.measurePreserving_reanchor`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter MeasureTheory
open scoped ContDiff Topology Classical

noncomputable section

namespace Jacobi.Invariance

open Convergence renaming Space → Vec
open Convergence (Config configBasis)

/-- A linear map that differs from the identity by one of square zero has determinant one. -/
theorem det_one_add_of_mul_self_eq_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {N : E →ₗ[ℝ] E} (hN : N * N = 0) : LinearMap.det (1 + N) = 1 := by
  have h := LinearMap.eval_charpoly N (-1)
  rw [(LinearMap.isNilpotent_iff_charpoly N).1 ⟨2, by rw [pow_two, hN]⟩,
    show algebraMap ℝ (Module.End ℝ E) (-1) - N = (-1 : ℝ) • (1 + N) by
      rw [map_neg, map_one, neg_one_smul, neg_add, sub_eq_add_neg],
    LinearMap.det_smul, Polynomial.eval_pow, Polynomial.eval_X] at h
  exact (mul_eq_left₀ (pow_ne_zero _ (by norm_num : (-1 : ℝ) ≠ 0))).1 h.symm

variable {t s : ℕ} (A : Finset (Fin t ⊕ Fin s)) (l₀ l₁ : Fin s)

/-- The parameters read from the leg `l₁` in place of the leg `l₀`. -/
def reanchorParams : (Fin s → ℝ) →ₗ[ℝ] Fin s → ℝ where
  toFun x l := if l = l₁ then x l₀ else if l = l₀ then -x l₁
    else if Sum.inr l ∈ A then x l - x l₁ else x l
  map_add' x y := funext fun l => by simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' r x := funext fun l => by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

variable {A l₀ l₁}

theorem det_reanchorParams (h : l₀ ≠ l₁) : LinearMap.det (reanchorParams A l₀ l₁) = 1 := by
  set p : Fin s → ℝ := fun l => if l = l₀ ∨ l = l₁ then 0 else if Sum.inr l ∈ A then -1 else 0
  set S := LinearMap.transvection (LinearMap.proj (R := ℝ) (φ := fun _ : Fin s => ℝ) l₁) p
  set a := LinearMap.transvection (LinearMap.proj (R := ℝ) (φ := fun _ : Fin s => ℝ) l₁)
    (-Pi.single l₀ 1)
  set b := LinearMap.transvection (LinearMap.proj (R := ℝ) (φ := fun _ : Fin s => ℝ) l₀)
    (Pi.single l₁ 1)
  have he : reanchorParams A l₀ l₁ = a.comp (b.comp (a.comp S)) := by
    refine LinearMap.ext fun x => funext fun l => ?_
    by_cases h1 : l = l₁
    · subst h1
      simp [reanchorParams, a, b, S, p, LinearMap.transvection.apply, h, h.symm]
    · by_cases h0 : l = l₀
      · subst h0
        simp [reanchorParams, a, b, S, p, LinearMap.transvection.apply, h, h.symm]
      · by_cases hA : Sum.inr l ∈ A <;>
          simp [reanchorParams, a, b, S, p, LinearMap.transvection.apply, h, h.symm, h0, h1, hA,
            sub_eq_add_neg]
  have ha : LinearMap.det a = 1 := by simp [a, LinearMap.transvection.det, h.symm]
  have hb : LinearMap.det b = 1 := by simp [b, LinearMap.transvection.det, h]
  have hS : LinearMap.det S = 1 := by simp [S, p, LinearMap.transvection.det]
  rw [he, LinearMap.det_comp, LinearMap.det_comp, LinearMap.det_comp, ha, hb, hS, mul_one, mul_one,
    mul_one]

variable (A l₀ l₁)

/-- The vectors of the screen move by the offset of the leg `l₁`. -/
def reanchorShift (γ : ℝ → Vec) (x : Fin s → ℝ) : Fin t → Vec :=
  fun i => if Sum.inl i ∈ A then -(x l₁ • deriv γ (x l₀)) else 0

/-- The configuration of a face anchored at `l₀` read from the leg `l₁`. -/
def reanchor (γ : ℝ → Vec) (c : Config t s) : Config t s :=
  (reanchorParams A l₀ l₁ c.1, c.2 + reanchorShift A l₀ l₁ γ c.1)

variable {A l₀ l₁}

theorem reanchor_reanchor (h : l₀ ≠ l₁) (γ : ℝ → Vec) (c : Config t s) :
    reanchor A l₁ l₀ γ (reanchor A l₀ l₁ γ c) = c := by
  refine Prod.ext (funext fun l => ?_) (funext fun i => ?_)
  · by_cases h0 : l = l₀
    · subst h0
      simp [reanchor, reanchorParams, h]
    · by_cases h1 : l = l₁
      · subst h1
        simp [reanchor, reanchorParams, h, h.symm]
      · by_cases hA : Sum.inr l ∈ A <;> simp [reanchor, reanchorParams, h, h0, h1, hA]
  · by_cases hA : Sum.inl i ∈ A <;> simp [reanchor, reanchorShift, reanchorParams, h, hA]

theorem measurable_reanchor (γ : ℝ → Vec) : Measurable (reanchor A l₀ l₁ γ) := by
  have hs : Measurable (reanchorShift A l₀ l₁ γ) := measurable_pi_lambda _ fun i => by
    by_cases hA : Sum.inl i ∈ A
    · simp only [reanchorShift, hA, if_true]
      exact ((measurable_pi_apply l₁).smul
        ((measurable_deriv γ).comp (measurable_pi_apply l₀))).neg
    · simp only [reanchorShift, hA, if_false]
      exact measurable_const
  exact ((reanchorParams A l₀ l₁).continuous_of_finiteDimensional.measurable.comp
    measurable_fst).prodMk (measurable_snd.add (hs.comp measurable_fst))

variable (A) in
/-- Reading from another leg is a measurable equivalence. -/
def reanchorEquiv (h : l₀ ≠ l₁) (γ : ℝ → Vec) : Config t s ≃ᵐ Config t s where
  toFun := reanchor A l₀ l₁ γ
  invFun := reanchor A l₁ l₀ γ
  left_inv := reanchor_reanchor h γ
  right_inv := reanchor_reanchor h.symm γ
  measurable_toFun := measurable_reanchor γ
  measurable_invFun := measurable_reanchor γ

/-- Reading from another leg keeps the volume. -/
theorem measurePreserving_reanchor (h : l₀ ≠ l₁) (γ : ℝ → Vec) :
    MeasurePreserving (reanchorEquiv A h γ) := by
  have hL : MeasurePreserving (reanchorParams A l₀ l₁) := by
    refine ⟨(reanchorParams A l₀ l₁).continuous_of_finiteDimensional.measurable, ?_⟩
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume
      (by rw [det_reanchorParams h]; exact one_ne_zero), det_reanchorParams h]
    simp
  rw [show (volume : Measure (Config t s)) = volume.prod volume from Measure.volume_eq_prod _ _]
  refine hL.skew_product (g := fun x v => v + reanchorShift A l₀ l₁ γ x)
    (measurable_snd.comp (measurable_reanchor γ)) (Eventually.of_forall fun x => ?_)
  exact map_add_right_eq_self volume _

variable {Γ : CurveFamily} {u₀ : ℝ}

variable (A l₀ l₁) in
theorem contDiff_reanchorShift :
    ContDiff ℝ ∞ (reanchorShift A l₀ l₁ (Γ.curve u₀)) := by
  refine contDiff_pi.2 fun i => ?_
  by_cases hA : Sum.inl i ∈ A
  · simp only [reanchorShift, hA, if_true]
    exact ((contDiff_apply ℝ ℝ l₁).smul
      ((contDiff_infty_iff_deriv.1 (Γ.contDiff_curve u₀)).2.comp (contDiff_apply ℝ ℝ l₀))).neg
  · simp only [reanchorShift, hA, if_false]
    exact contDiff_const

/-- The differential has determinant one. -/
theorem exists_hasFDerivAt_reanchor (h : l₀ ≠ l₁) (c : Config t s) :
    ∃ L : Config t s →L[ℝ] Config t s,
      HasFDerivAt (reanchor A l₀ l₁ (Γ.curve u₀)) L c ∧ LinearMap.det L.toLinearMap = 1 := by
  set ψ := fderiv ℝ (reanchorShift A l₀ l₁ (Γ.curve u₀)) c.1
  set P := LinearMap.toContinuousLinearMap (reanchorParams A l₀ l₁)
  refine ⟨(P.comp (.fst ℝ _ _)).prod (.snd ℝ _ _ + ψ.comp (.fst ℝ _ _)), ?_, ?_⟩
  · exact (P.hasFDerivAt.comp c hasFDerivAt_fst).prodMk (hasFDerivAt_snd.add
      ((((contDiff_reanchorShift A l₀ l₁).differentiable (by simp) c.1).hasFDerivAt).comp c
        hasFDerivAt_fst))
  · set N : Config t s →ₗ[ℝ] Config t s :=
      (LinearMap.inr ℝ _ _).comp (ψ.toLinearMap.comp (LinearMap.fst ℝ _ _))
    have he : ((P.comp (.fst ℝ _ _)).prod (.snd ℝ _ _ + ψ.comp (.fst ℝ _ _))).toLinearMap =
        ((reanchorParams A l₀ l₁).prodMap LinearMap.id).comp (1 + N) := by
      refine LinearMap.ext fun x => ?_
      simp [N, P]
    rw [he, LinearMap.det_comp, LinearMap.det_prodMap, LinearMap.det_id,
      det_reanchorParams h, det_one_add_of_mul_self_eq_zero (LinearMap.ext fun x => ?_)]
    · norm_num
    · simp [N, Module.End.mul_apply]

namespace Face

variable {F F' : Face t s}

section Coordinates

variable (hA : F'.A = F.A) (ha : F.a = Sum.inr l₀) (ha' : F'.a = Sum.inr l₁) (h : l₀ ≠ l₁)
  (γ : ℝ → Vec) (c : Config t s)

include hA ha ha' h

theorem screen_reanchor {v : Fin t ⊕ Fin s} (hv : v ∈ F.A) :
    F'.screen γ (reanchor F.A l₀ l₁ γ c) v = F.screen γ c v - F.screen γ c (Sum.inr l₁) := by
  have h₁ : Sum.inr l₁ ∈ F.A := hA ▸ ha' ▸ F'.a_mem
  have hb : F'.baseParam (reanchor F.A l₀ l₁ γ c) = F.baseParam c := by
    simp [baseParam, ha, ha', reanchor, reanchorParams]
  simp only [screen, hb, mem_moving, hA, ha, ha', hv, h₁, true_and]
  rcases v with i | l
  · simp [reanchor, reanchorShift, hv, h.symm, baseParam, ha, sub_eq_add_neg]
  · by_cases h1 : l = l₁
    · subst h1
      simp
    · by_cases h0 : l = l₀
      · subst h0
        simp [reanchor, reanchorParams, h, h.symm]
      · simp [reanchor, reanchorParams, h.symm, h0, h1, hv, sub_smul]

omit hA h in
theorem basePoint_reanchor : F'.basePoint γ (reanchor F.A l₀ l₁ γ c) = F.basePoint γ c := by
  simp [basePoint, Diagram.knotPosition, ha, ha', reanchor, reanchorParams]

omit h in
theorem collapsed_reanchor (v : Fin t ⊕ Fin s) :
    F'.collapsed γ (reanchor F.A l₀ l₁ γ c) v = F.collapsed γ c v := by
  by_cases hv : v ∈ F.A
  · rw [collapsed, collapsed, if_pos (hA.symm ▸ hv), if_pos hv, basePoint_reanchor ha ha']
  · rw [collapsed, collapsed, if_neg (hA.symm ▸ hv), if_neg hv]
    rcases v with i | l
    · simp [Diagram.knotPosition, reanchor, reanchorShift, hv]
    · have h0 : l ≠ l₀ := fun e => hv (e ▸ ha ▸ F.a_mem)
      have h1 : l ≠ l₁ := fun e => hv (e ▸ hA ▸ ha' ▸ F'.a_mem)
      simp [Diagram.knotPosition, reanchor, reanchorParams, hv, h0, h1]

/-- The points of the two faces correspond. -/
theorem reanchor_mem_domain : reanchor F.A l₀ l₁ γ c ∈ F'.domain γ ↔ c ∈ F.domain γ := by
  have hi : InjOn (F'.screen γ (reanchor F.A l₀ l₁ γ c)) F.A ↔ InjOn (F.screen γ c) F.A :=
    ⟨fun H v hv w hw e => H hv hw (by
        rw [screen_reanchor hA ha ha' h γ c hv, screen_reanchor hA ha ha' h γ c hw, e]),
      fun H v hv w hw e => H hv hw (sub_left_injective (by
        rwa [screen_reanchor hA ha ha' h γ c hv, screen_reanchor hA ha ha' h γ c hw] at e))⟩
  simp only [domain, mem_ofPred_eq, hA, hi, collapsed_reanchor hA ha ha']

/-- The windows correspond where the gauges do. -/
theorem reanchor_mem_window {ρ ρ' : Config t s → ℝ}
    (hρ : c ∈ F.domain γ → ρ' (reanchor F.A l₀ l₁ γ c) = ρ c) :
    reanchor F.A l₀ l₁ γ c ∈ F'.window γ ρ' ↔ c ∈ F.window γ ρ := by
  simp only [window, mem_ofPred_eq, reanchor_mem_domain hA ha ha' h]
  refine and_congr_right fun hc => ?_
  rw [hρ hc]
  refine and_congr ?_ Iff.rfl
  simp only [mem_moving, hA, ha, ha', not_and_or, not_not, Sum.inr.injEq]
  refine ⟨fun H l hl => ?_, fun H l hl => ?_⟩
  · rcases hl with hl | rfl
    · have h0 : l ≠ l₀ := fun e => hl (e ▸ ha ▸ F.a_mem)
      have h1 : l ≠ l₁ := fun e => hl (e ▸ hA ▸ ha' ▸ F'.a_mem)
      simpa [reanchor, reanchorParams, h0, h1, hl] using H l (Or.inl hl)
    · simpa [reanchor, reanchorParams] using H l₁ (Or.inr rfl)
  · rcases hl with hl | rfl
    · have h0 : l ≠ l₀ := fun e => hl (e ▸ ha ▸ F.a_mem)
      have h1 : l ≠ l₁ := fun e => hl (e ▸ hA ▸ ha' ▸ F'.a_mem)
      simpa [reanchor, reanchorParams, h0, h1, hl] using H l (Or.inl hl)
    · simpa [reanchor, reanchorParams] using H l₀ (Or.inr rfl)

end Coordinates

variable (V : Variation Γ u₀) {D : Diagram (Fin t) (Fin s)}
  {T : Finset (HalfEdge (Fin t) (Fin s))}

/-- The differences of the edges do not depend on the anchor. -/
theorem edgeDiff_reanchor (hA : F'.A = F.A) (ha : F.a = Sum.inr l₀) (ha' : F'.a = Sum.inr l₁)
    (h : l₀ ≠ l₁) (x : HalfEdge (Fin t) (Fin s)) (u : ℝ) (c : Config t s) :
    F'.edgeDiff V D x (u, reanchor F.A l₀ l₁ (Γ.curve u₀) c) = F.edgeDiff V D x (u, c) := by
  simp only [edgeDiff, hA, collapsed_reanchor hA ha ha', basePoint_reanchor ha ha']
  split_ifs with hin
  · rw [screen_reanchor hA ha ha' h _ c hin.1, screen_reanchor hA ha ha' h _ c hin.2,
      sub_sub_sub_cancel_right]
  · rfl

/-- **The form of a face does not depend on the anchor.** -/
theorem density_reanchor (hA : F'.A = F.A) (ha : F.a = Sum.inr l₀) (ha' : F'.a = Sum.inr l₁)
    (h : l₀ ≠ l₁) (hT : D.IsEdgeDirection T) {ρ ρ' : Config t s → ℝ} {c : Config t s}
    (hρ : ρ =ᶠ[𝓝 c] ρ' ∘ reanchor F.A l₀ l₁ (Γ.curve u₀))
    (hρ' : DifferentiableAt ℝ ρ' (reanchor F.A l₀ l₁ (Γ.curve u₀) c)) :
    F.density V D hT ρ c = F'.density V D hT ρ' (reanchor F.A l₀ l₁ (Γ.curve u₀) c) := by
  set Φ := reanchor F.A l₀ l₁ (Γ.curve u₀) with hΦ
  obtain ⟨L, hL, hdet⟩ := exists_hasFDerivAt_reanchor (A := F.A) (Γ := Γ) (u₀ := u₀) h c
  have hdρ : fderiv ℝ ρ c = (fderiv ℝ ρ' (Φ c)).comp L := by
    rw [hρ.fderiv_eq]
    exact (hρ'.hasFDerivAt.comp c hL).fderiv
  have hy : ∀ x, F'.edgeDiff V D x (u₀, Φ c) = F.edgeDiff V D x (u₀, c) :=
    fun x => edgeDiff_reanchor V hA ha ha' h x u₀ c
  have hd : ∀ x z, fderiv ℝ (F.edgeDiff V D x) (u₀, c) z =
      fderiv ℝ (F'.edgeDiff V D x) (u₀, Φ c) (z.1, L z.2) := fun x z => by
    have h1 : HasFDerivAt (fun q : ℝ × Config t s => (q.1, Φ q.2))
        ((ContinuousLinearMap.fst ℝ ℝ _).prod (L.comp (ContinuousLinearMap.snd ℝ ℝ _))) (u₀, c) :=
      hasFDerivAt_fst.prodMk (HasFDerivAt.comp (g := Φ) (f := Prod.snd) (u₀, c) hL hasFDerivAt_snd)
    have h2 := HasFDerivAt.comp (g := F'.edgeDiff V D x)
      (f := fun q : ℝ × Config t s => (q.1, Φ q.2)) (u₀, c)
      (((F'.contDiff_edgeDiff (V := V) (D := D) x).differentiable (by simp) _).hasFDerivAt) h1
    rw [show F.edgeDiff V D x = F'.edgeDiff V D x ∘ fun q : ℝ × Config t s => (q.1, Φ q.2) from
      funext fun q => (edgeDiff_reanchor V hA ha ha' h x q.1 q.2).symm, h2.fderiv]
    rfl
  set j : Config t s →ₗ[ℝ] ℝ × Config t s :=
    (fderiv ℝ ρ' (Φ c)).toLinearMap.prod LinearMap.id
  have hv : F.density V D hT ρ c = formValue D hT (fun x => F'.edgeDiff V D x (u₀, Φ c))
      (fun x => (fderiv ℝ (F'.edgeDiff V D x) (u₀, Φ c) : ℝ × Config t s →ₗ[ℝ] Vec))
      (fun b => j (L.toLinearMap (configBasis b))) := by
    rw [density, formValue, formValue]
    congr 1
    refine pairForm_congr_values _ _ (fun x => (hy x).symm) fun x b => ?_
    simp [hd, hdρ, j]
  rw [hv, formValue_comp_det, hdet, one_mul]
  rfl

end Face

end Jacobi.Invariance
