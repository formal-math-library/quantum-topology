/-
Elements of the cokernel of the deformation operator on a product of surfaces are holomorphic.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Number.SelfDualDerivative
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.ProductFrame

/-!
# Holomorphic fields on a product of surfaces

On the product of a flat surface `P` with fields `p 0`, `p 1` and a surface `R` let `w` be a
self-dual form without component along the Kähler form `n`.  If the formal adjoint of the
deformation operator of a connection vanishes on `w`, then the derivative of `w` along `p 0` is
minus the complex structure applied to its derivative along `p 1`.

## Main definition

* `FurtherProofs.PropertyP.IsNormalFree n w`: the form `w` has no component along `n`.

## Main results

* `FurtherProofs.PropertyP.IsNormalFree.formCovDeriv_zero_eq`: the equation of Cauchy and
  Riemann.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- The algebra of the equation of Cauchy and Riemann: if the contraction of the vectors `X k`
orthogonal to the unit vector `n` vanishes, then `X 0` is the product of `n` with the component of
`X` along `n`. -/
private theorem cross_eq_of_selfDualTwoForm {V : Type*} [AddCommGroup V] [Module ℝ V]
    {n : Fin 3 → ℝ} (hn : ∑ i, n i * n i = 1) {X : Fin 4 → Fin 3 → V}
    (hX : ∀ k, ∑ i, n i • X k i = 0) (h : ∀ m, ∑ k, selfDualTwoForm (X k) k m = 0) (i : Fin 3) :
    X 0 i = n (i + 1) • ∑ k : Fin 3, n k • X k.succ (i + 2) -
      n (i + 2) • ∑ k : Fin 3, n k • X k.succ (i + 1) := by
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have x0 := hX 0
  have x1 := hX 1
  have x2 := hX 2
  have x3 := hX 3
  simp only [Fin.sum_univ_four, Fin.sum_univ_three, selfDualTwoForm] at h1 h2 h3 hn x0 x1 x2 x3 ⊢
  simp only [Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_zero,
    Matrix.cons_val_fin_one, add_zero, Matrix.cons_val] at h1 h2 h3
  have a0 : X 0 0 = X 2 2 - X 3 1 := by linear_combination (norm := module) h1
  have a1 : X 0 1 = X 3 0 - X 1 2 := by linear_combination (norm := module) h2
  have a2 : X 0 2 = X 1 1 - X 2 0 := by linear_combination (norm := module) h3
  rw [a0, a1, a2] at x0
  fin_cases i
  · simp only [Fin.zero_eta, a0, zero_add, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      Fin.reduceSucc, smul_add]
    linear_combination (norm := module)
      n 0 • x0 + n 2 • x2 - n 1 • x3 + hn • (X 3 1 - X 2 2)
  · simp only [Fin.mk_one, a1, Fin.reduceAdd, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      Fin.reduceSucc, smul_add]
    linear_combination (norm := module)
      n 1 • x0 + n 0 • x3 - n 2 • x1 + hn • (X 1 2 - X 3 0)
  · simp only [Fin.reduceFinMk, a2, Fin.reduceAdd, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      Fin.reduceSucc, smul_add]
    linear_combination (norm := module)
      n 2 • x0 + n 1 • x1 - n 0 • x2 + hn • (X 2 0 - X 1 1)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {P : Type*} [TopologicalSpace P] [ChartedSpace H P]
  [IsManifold I ∞ P] [BoundarylessManifold I P]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {R : Type*} [TopologicalSpace R]
  [ChartedSpace H' R] [IsManifold J ∞ R] [BoundarylessManifold J R]
  {p : Fin 2 → (z : P) → TangentSpace I z} {n : Fin 3 → R → ℝ}
  {u : Fin 3 → (r : R) → TangentSpace J r}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {φ : P → V}
  (hφ : ContMDiff I 𝓘(ℝ, V) ∞ φ) (hφ' : ∀ z, Function.Injective (mfderiv I 𝓘(ℝ, V) φ z))
  {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V'] {ψ : R → V'}
  (hψ : ContMDiff J 𝓘(ℝ, V') ∞ ψ) (hψ' : ∀ r, Function.Injective (mfderiv J 𝓘(ℝ, V') ψ r))

include hφ hφ' hψ hψ' in
/-- The derivatives of the Kähler form. -/
theorem frameDeriv_stableFrame_normal (hp : IsLocalFrameOn I E ∞ p univ) (hn : IsStableFrame J n u)
    (x : P × R) (k : Fin 4) (i : Fin 3) :
    frameDeriv (stableFrame p n u) k (fun y => n i y.2) x =
      selfDual (fun j l => frameLeviCivitaCoeff (isLocalFrameOn_stableFrame hp hn) k j l x)
          (i + 2) * n (i + 1) x.2 -
        selfDual (fun j l => frameLeviCivitaCoeff (isLocalFrameOn_stableFrame hp hn) k j l x)
          (i + 1) * n (i + 2) x.2 := by
  have h := frameDeriv_add_selfDualConnection hp hn hφ hφ' hψ hψ' x k
  have h1 : ∀ i, frameDeriv (stableFrame p n u) k (fun y => n i y.2) x =
      (Fin.cons 0 fun j => frameDeriv u j (n i) x.2 : Fin 4 → ℝ) k := fun i =>
    frameDeriv_stableFrame_comp_snd ((hn.contMDiff_normal i _).mdifferentiableAt (by simp)) k
  have h2 : frameDeriv (stableFrame p n u) k (fun y => normalField n y.2) x =
      ⟨0, frameDeriv (stableFrame p n u) k (fun y => n 0 y.2) x,
        frameDeriv (stableFrame p n u) k (fun y => n 1 y.2) x,
        frameDeriv (stableFrame p n u) k (fun y => n 2 y.2) x⟩ := by
    rw [frameDeriv_stableFrame_comp_snd ((hn.contMDiff_normalField _).mdifferentiableAt (by simp)),
      h1, h1, h1]
    exact Fin.cases rfl (fun j => hn.frameDeriv_normalField j x.2) k
  have h3 : ∀ a b c : ℍ[ℝ], a + ⁅b, c⁆ = 0 → a.imI + 2 * (b.imJ * c.imK - b.imK * c.imJ) = 0 ∧
      a.imJ + 2 * (b.imK * c.imI - b.imI * c.imK) = 0 ∧
        a.imK + 2 * (b.imI * c.imJ - b.imJ * c.imI) = 0 := fun a b c h => by
    rw [Ring.lie_def] at h
    have e1 := congrArg (·.imI) h
    have e2 := congrArg (·.imJ) h
    have e3 := congrArg (·.imK) h
    simp only [Quaternion.imI_add, Quaternion.imI_sub, Quaternion.imI_mul, Quaternion.imI_zero,
      Quaternion.imJ_add, Quaternion.imJ_sub, Quaternion.imJ_mul, Quaternion.imJ_zero,
      Quaternion.imK_add, Quaternion.imK_sub, Quaternion.imK_mul, Quaternion.imK_zero] at e1 e2 e3
    exact ⟨by linarith, by linarith, by linarith⟩
  rw [h2] at h
  obtain ⟨e1, e2, e3⟩ := h3 _ _ _ h
  simp only [selfDualConnection, selfDual, Fin.succ_zero_eq_one, zero_add, Fin.succ_one_eq_two,
    Fin.reduceSucc, Fin.reduceAdd, normalField] at e1 e2 e3
  fin_cases i <;> simp [selfDual] <;> linarith

/-- The form `w` is self-dual and has no component along the Kähler form `n`. -/
structure IsNormalFree (n : Fin 3 → R → ℝ) (w : P × R → FormSpace) : Prop where
  apply_zero (x : P × R) : w x 0 = 0
  sum_smul (x : P × R) : ∑ i, n i x.2 • w x i.succ = 0

namespace IsNormalFree

variable {w : P × R → FormSpace} (h : IsNormalFree n w) {A : Fin 4 → P × R → ℍ[ℝ]}
  (hp : IsLocalFrameOn I E ∞ p univ) (hn : IsStableFrame J n u)

include h hφ hφ' hψ hψ' in
/-- The covariant derivatives have no component along the Kähler form. -/
theorem sum_smul_selfDualCovDeriv {x : P × R}
    (hw : MDifferentiableAt (I.prod J) 𝓘(ℝ, FormSpace) w x) (k : Fin 4) :
    ∑ i, n i x.2 • selfDualCovDeriv (isLocalFrameOn_stableFrame hp hn) A w k x i = 0 := by
  have hnd : ∀ i, MDifferentiableAt (I.prod J) 𝓘(ℝ) (fun y : P × R => n i y.2) x := fun i =>
    (((hn.contMDiff_normal i).comp contMDiff_snd) x).mdifferentiableAt (by simp)
  have hwd : ∀ i, MDifferentiableAt (I.prod J) 𝓘(ℝ, ℍ[ℝ]) (fun y => w y i) x := fun i =>
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) i).contMDiff.mdifferentiableAt
      (by simp : (∞ : WithTop ℕ∞) ≠ 0)).comp x hw
  have h1 : ∑ i : Fin 3, (n i x.2 • frameDeriv (stableFrame p n u) k (fun y => w y i.succ) x +
      frameDeriv (stableFrame p n u) k (fun y => n i y.2) x • w x i.succ) = 0 := by
    have h2 : frameDeriv (stableFrame p n u) k
        (fun y => ∑ i : Fin 3, n i y.2 • w y i.succ) x = 0 := by
      simp only [h.sum_smul, frameDeriv_fun_const]
    rw [frameDeriv_finsetSum (f := fun (i : Fin 3) (y : P × R) => n i y.2 • w y i.succ) _ k
      Finset.univ fun i _ => (hnd i).smul (hwd i.succ)] at h2
    rw [← h2]
    exact Finset.sum_congr rfl fun i _ => (frameDeriv_fun_smul _ k (hnd i) (hwd i.succ)).symm
  have h2 := congrArg (fun v => ⁅A k x, v⁆) (h.sum_smul x)
  simp only [frameDeriv_stableFrame_normal hφ hφ' hψ hψ' hp hn] at h1
  simp only [selfDualCovDeriv, formCovDeriv_apply hw, covDeriv]
  simp only [Fin.sum_univ_three, Ring.lie_def, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
    mul_zero, zero_mul, sub_zero] at h1 h2 ⊢
  simp only [Fin.reduceSucc, Fin.reduceAdd] at h1 h2 ⊢
  linear_combination (norm := module) h1 + h2

variable (hpf : ∀ k z, structureFunction hp 0 1 k z = 0)

omit h in
include hφ hφ' hψ hψ' hpf in
/-- The metric is flat in the directions of the first factor. -/
theorem selfDual_frameLeviCivitaCoeff_eq_zero (x : P × R) (i : Fin 3) :
    selfDual (fun j l => frameLeviCivitaCoeff (isLocalFrameOn_stableFrame hp hn) 0 j l x) i = 0 ∧
      ∑ k : Fin 3, n k x.2 * selfDual (fun j l =>
        frameLeviCivitaCoeff (isLocalFrameOn_stableFrame hp hn) k.succ j l x) i = 0 := by
  have h1 := frameLeviCivitaCoeff_stableFrame hp hn hφ hφ' hψ hψ' x
  refine ⟨?_, ?_⟩
  · rw [selfDual, (h1 0 i).1, (h1 (i + 1) (i + 2)).2.1, hpf]
    ring
  · have h2 : ∀ i j : Fin 3, ∑ k : Fin 3, n k x.2 *
        frameLeviCivitaCoeff (isLocalFrameOn_stableFrame hp hn) k.succ i.succ j.succ x = 0 :=
      fun i j => by
        have e1 := sum_mul_structureFunction_stableFrame hp hn hφ hφ' hψ hψ' x i j
        have e2 := (structureFunction_stableFrame_succ hp hn hφ hφ' x i j).2
        have e3 := sum_mul_structureFunction_stableFrame hp hn hφ hφ' hψ hψ' x j i
        have hc : ∀ i j k, structureFunction (isLocalFrameOn_stableFrame hp hn) i j k x =
            -structureFunction (isLocalFrameOn_stableFrame hp hn) j i k x := fun i j k =>
          structureFunction_neg _ j i k x
        simp only [frameLeviCivitaCoeff, hc j.succ]
        simp only [Fin.sum_univ_three] at e1 e2 e3 ⊢
        linarith
    simp only [selfDual, mul_add, Finset.sum_add_distrib, h2, add_zero]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [(h1 k i).2.2.1, hpf]
    ring

omit h in
include hφ hφ' hψ hψ' hpf in
/-- The covariant derivative along the second field of the first factor. -/
private theorem sum_smul_selfDualCovDeriv_succ (x : P × R) (j : Fin 3) : ∑ k : Fin 3, n k x.2 •
    selfDualCovDeriv (isLocalFrameOn_stableFrame hp hn) A w k.succ x j =
      ∑ k : Fin 3, n k x.2 • formCovDeriv (stableFrame p n u) A w k.succ x j.succ := by
  have h2 := fun j => selfDual_frameLeviCivitaCoeff_eq_zero hφ hφ' hψ hψ' hp hn hpf x j
  simp only [selfDualCovDeriv, smul_add, smul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← mul_smul, ← Finset.sum_smul, (h2 _).2, zero_smul, sub_zero, add_zero]

include h hφ hφ' hψ hψ' hpf in
/-- **The equation of Cauchy and Riemann** for elements of the cokernel. -/
theorem formCovDeriv_zero_eq {x : P × R} (hA : ∀ k, (A k x).re = 0)
    (hw : MDifferentiableAt (I.prod J) 𝓘(ℝ, FormSpace) w x)
    (h0 : deformationAdjointAt (isLocalFrameOn_stableFrame hp hn) A w x = 0) (i : Fin 3) :
    formCovDeriv (stableFrame p n u) A w 0 x i.succ =
      n (i + 1) x.2 • ∑ k : Fin 3,
          n k x.2 • formCovDeriv (stableFrame p n u) A w k.succ x (i + 2).succ -
        n (i + 2) x.2 • ∑ k : Fin 3,
          n k x.2 • formCovDeriv (stableFrame p n u) A w k.succ x (i + 1).succ := by
  have h1 := cross_eq_of_selfDualTwoForm (hn.sum_mul_self x.2)
    (X := fun k => selfDualCovDeriv (isLocalFrameOn_stableFrame hp hn) A w k x)
    (fun k => h.sum_smul_selfDualCovDeriv hφ hφ' hψ hψ' hp hn hw k) (fun m => by
      have h2 := deformationAdjointAt_eq_neg_sum (isLocalFrameOn_stableFrame hp hn) hA hw
        h.apply_zero m
      rw [h0] at h2
      exact neg_eq_zero.1 h2.symm) i
  have h2 := fun j => selfDual_frameLeviCivitaCoeff_eq_zero hφ hφ' hψ hψ' hp hn hpf x j
  have h3 := sum_smul_selfDualCovDeriv_succ (A := A) (w := w) hφ hφ' hψ hψ' hp hn hpf x
  simp only [h3] at h1
  rwa [selfDualCovDeriv, (h2 _).1, (h2 _).1, zero_smul, zero_smul, sub_zero, add_zero] at h1

include h hn hφ hφ' hψ hψ' hpf in
/-- The derivative along the second field has no component along the Kähler form. -/
theorem sum_smul_formCovDeriv {x : P × R}
    (hw : MDifferentiableAt (I.prod J) 𝓘(ℝ, FormSpace) w x) : ∑ i : Fin 3, n i x.2 •
      ∑ k : Fin 3, n k x.2 • formCovDeriv (stableFrame p n u) A w k.succ x i.succ = 0 := by
  have h1 := fun k => h.sum_smul_selfDualCovDeriv (A := A) hφ hφ' hψ hψ' hp hn hw k
  have h3 := sum_smul_selfDualCovDeriv_succ (A := A) (w := w) hφ hφ' hψ hψ' hp hn hpf x
  simp only [← h3, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [← smul_zero (n k x.2), ← h1 k.succ, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

end IsNormalFree

end FurtherProofs.PropertyP
