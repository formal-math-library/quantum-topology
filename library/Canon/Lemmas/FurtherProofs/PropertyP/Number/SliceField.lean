/-
Elements of the cokernel on a product of surfaces, on the slices of the product.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Number.HolomorphicField

/-!
# Slices of holomorphic fields

On the product of a flat surface `P` and a surface `R` let `w` be a self-dual form without component
along the Kähler form, in the kernel of the formal adjoint of the deformation operator of the
connection `A`.  By the equation of Cauchy and Riemann its restriction to a slice `{z} × R` is
almost harmonic if the connection is small there.

## Main results

* `FurtherProofs.PropertyP.deformationAdjointAt_comp_snd_eq`: the operator on functions of the
  second factor does not depend on the point of the first factor.
* `FurtherProofs.PropertyP.IsNormalFree.norm_deformationAdjointAt_slice_le`: the slices.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- The algebra of the equation of Cauchy and Riemann for the adjoint symbol. -/
private theorem adjoint_add_sum_eq_zero {n : Fin 3 → ℝ} {a b : FormSpace} (ha0 : a 0 = 0)
    (hb0 : b 0 = 0) (hb : ∑ i, n i • b i.succ = 0)
    (ha : ∀ i : Fin 3, a i.succ = n (i + 1) • b (i + 2).succ - n (i + 2) • b (i + 1).succ) :
    ContinuousLinearMap.adjoint (deformationSymbol 0) a +
      ∑ i : Fin 3, n i • ContinuousLinearMap.adjoint (deformationSymbol i.succ) b = 0 := by
  have a0 := ha 0
  have a1 := ha 1
  have a2 := ha 2
  ext m : 1
  simp only [PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
    adjoint_deformationSymbol_apply, ha0, hb0, ite_self, zero_add, PiLp.zero_apply]
  simp only [Fin.sum_univ_three, selfDualTwoForm, Fin.reduceAdd] at hb a0 a1 a2 ⊢
  fin_cases m <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceSucc,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Matrix.cons_val, Matrix.cons_val_zero,
    Matrix.cons_val_one, smul_zero, smul_neg] at a0 a1 a2 hb ⊢
  · linear_combination (norm := module) -hb
  · linear_combination (norm := module) a0
  · linear_combination (norm := module) a1
  · linear_combination (norm := module) a2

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
  (hp : IsLocalFrameOn I E ∞ p univ) (hn : IsStableFrame J n u)
  (hpf : ∀ k z, structureFunction hp 0 1 k z = 0)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ P] [BoundarylessManifold I P] [FiniteDimensional ℝ E']
  [IsManifold J ∞ R] [BoundarylessManifold J R] in
/-- The derivatives of a function on the product, in the directions of the two factors. -/
theorem frameDeriv_stableFrame_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {v : P × R → F} {x : P × R} (hv : MDifferentiableAt (I.prod J) 𝓘(ℝ, F) v x) :
    frameDeriv (stableFrame p n u) 0 (fun y => v (x.1, y.2)) x = 0 ∧ ∃ t : F, ∀ i : Fin 3,
      frameDeriv (stableFrame p n u) i.succ (fun y => v (x.1, y.2)) x =
        frameDeriv u i (fun r => v (x.1, r)) x.2 ∧
      frameDeriv (stableFrame p n u) i.succ v x =
        n i x.2 • t + frameDeriv u i (fun r => v (x.1, r)) x.2 := by
  let T : E × E' →L[ℝ] F := mfderiv (I.prod J) 𝓘(ℝ, F) v x
  have key : ∀ (a : ℝ) (y : E) (y' : E'), T (a • y, y') = a • T (y, 0) + T (0, y') :=
    fun a y y' => by
      rw [← map_smul, ← map_add]
      simp
  have h1 := hv.hasMFDerivAt.comp x.2
    ((hasMFDerivAt_const (I := J) (I' := I) x.1 x.2).prodMk (hasMFDerivAt_id (I := J) x.2))
  have h2 := fun k => frameDeriv_stableFrame_comp_snd (p := p) (n := n) (u := u) (w := x)
    (f := fun r => v (x.1, r)) h1.mdifferentiableAt k
  refine ⟨h2 0, T (p 1 x.1, 0), fun i => ⟨h2 i.succ, (key (n i x.2) (p 1 x.1) (u i x.2)).trans ?_⟩⟩
  exact congrArg (n i x.2 • T (p 1 x.1, 0) + ·)
    (congrArg (fun L : E' →L[ℝ] F => L (u i x.2)) h1.mfderiv).symm

include hφ hφ' hψ hψ' hpf in
/-- The structure functions of the product do not depend on the point of the flat factor. -/
theorem structureFunction_stableFrame_eq (z z' : P) (r : R) (i j k : Fin 4) :
    structureFunction (isLocalFrameOn_stableFrame hp hn) i j k (z, r) =
      structureFunction (isLocalFrameOn_stableFrame hp hn) i j k (z', r) := by
  set he := isLocalFrameOn_stableFrame hp hn
  have h0 : ∀ (z : P) (i : Fin 3) k, structureFunction he 0 i.succ k (z, r) = 0 := fun z i k => by
    rw [structureFunction_stableFrame_zero hp hn hφ hφ' hψ hψ']
    refine Fin.cases ?_ (fun j => ?_) k <;> simp [hpf]
  have hc := fun z i j k => structureFunction_neg he i j k (z, r)
  refine Fin.cases ?_ (fun i => ?_) i
  · refine Fin.cases ?_ (fun j => ?_) j
    · linarith [hc z 0 0 k, hc z' 0 0 k]
    · rw [h0, h0]
  · refine Fin.cases ?_ (fun j => ?_) j
    · linarith [hc z 0 i.succ k, hc z' 0 i.succ k, h0 z i k, h0 z' i k]
    · exact structureFunction_stableFrame_succ_eq hp hn hφ hφ' hψ hψ' z z' r i j k

include hφ hφ' hψ hψ' hpf in
/-- **The operator on functions of the second factor** does not depend on the point of the flat
factor. -/
theorem deformationAdjointAt_comp_snd_eq (z z' : P) {r : R} {v : R → FormSpace}
    (hv : MDifferentiableAt J 𝓘(ℝ, FormSpace) v r) :
    deformationAdjointAt (isLocalFrameOn_stableFrame hp hn) 0 (fun x : P × R => v x.2) (z, r) =
      deformationAdjointAt (isLocalFrameOn_stableFrame hp hn) 0 (fun x : P × R => v x.2)
        (z', r) := by
  set he := isLocalFrameOn_stableFrame hp hn
  have h1 := structureFunction_stableFrame_eq hφ hφ' hψ hψ' hp hn hpf z z' r
  have h2 : ∀ k, frameDivergence he k (z, r) = frameDivergence he k (z', r) := fun k => by
    simp only [frameDivergence, h1]
  have h3 : deformationPotential he 0 (z, r) = deformationPotential he 0 (z', r) := by
    ext a i : 2
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [deformationPotential_apply_zero, h2, Pi.zero_apply]
    · simp only [deformationPotential_apply_succ, h1, Pi.zero_apply]
  simp only [deformationAdjointAt, h2, h3, frameDeriv_stableFrame_comp_snd (w := (z, r)) hv,
    frameDeriv_stableFrame_comp_snd (w := (z', r)) hv]

/-- The bracket with a quaternion. -/
private theorem norm_bracketForm_le (b : ℍ[ℝ]) (a : FormSpace) :
    ‖mapForm (bracketWith b) a‖ ≤ 2 * ‖b‖ * ‖a‖ := by
  refine (norm_mapForm_apply_le _ a).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg a))
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [bracketWith_apply]
  refine (norm_sub_le _ _).trans (le_of_eq ?_)
  rw [norm_mul, norm_mul]
  ring

variable {w : P × R → FormSpace} (h : IsNormalFree n w) {A : Fin 4 → P × R → ℍ[ℝ]}

include h hφ hφ' hψ hψ' hpf in
/-- **The slices** of elements of the cokernel are almost harmonic where the connection is small. -/
theorem IsNormalFree.norm_deformationAdjointAt_slice_le {x : P × R} (hA : ∀ k, (A k x).re = 0)
    (hw : MDifferentiableAt (I.prod J) 𝓘(ℝ, FormSpace) w x)
    (h0 : deformationAdjointAt (isLocalFrameOn_stableFrame hp hn) A w x = 0) :
    ‖deformationAdjointAt (isLocalFrameOn_stableFrame hp hn) 0 (fun y => w (x.1, y.2)) x‖ ≤
      8 * (∑ k, ‖A k x‖) * ‖w x‖ := by
  set he := isLocalFrameOn_stableFrame hp hn
  set S : Fin 4 → FormSpace →L[ℝ] FormSpace := fun k =>
    ContinuousLinearMap.adjoint (deformationSymbol k)
  set B : Fin 4 → FormSpace := fun k => mapForm (bracketWith (A k x)) (w x)
  obtain ⟨h1, t, ht⟩ := frameDeriv_stableFrame_eq (p := p) (n := n) (u := u) hw
  have h2 : deformationAdjointAt he 0 (fun y => w (x.1, y.2)) x =
      deformationAdjointAt he 0 w x + (S 0 (frameDeriv (stableFrame p n u) 0 w x) +
        ∑ i : Fin 3, n i x.2 • S i.succ t) := by
    simp only [deformationAdjointAt, Fin.sum_univ_succ (n := 3), h1, (ht _).1, (ht _).2, map_add,
      map_smul, map_zero, neg_add, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    abel
  have h3 : S 0 (formCovDeriv (stableFrame p n u) A w 0 x) + ∑ i : Fin 3, n i x.2 • S i.succ
      (∑ k : Fin 3, n k x.2 • formCovDeriv (stableFrame p n u) A w k.succ x) = 0 := by
    have h4 : ∀ k, formCovDeriv (stableFrame p n u) A w k x 0 = 0 := fun k => by
      rw [formCovDeriv_apply hw]
      simp only [covDeriv, h.apply_zero, frameDeriv_fun_const, Ring.lie_def, mul_zero, zero_mul,
        sub_zero, add_zero]
    have h5 : ∀ i, (∑ k : Fin 3, n k x.2 • formCovDeriv (stableFrame p n u) A w k.succ x :
        FormSpace) i = ∑ k : Fin 3, n k x.2 • formCovDeriv (stableFrame p n u) A w k.succ x i :=
      fun i => by simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply]
    refine adjoint_add_sum_eq_zero (n := fun i => n i x.2) (h4 0) ?_ ?_ fun i => ?_
    · simp only [h5, h4, smul_zero, Finset.sum_const_zero]
    · simp only [h5]
      exact h.sum_smul_formCovDeriv hφ hφ' hψ hψ' hp hn hpf hw
    · rw [h5, h5]
      exact h.formCovDeriv_zero_eq hφ hφ' hψ hψ' hp hn hpf hA hw h0 i
  have h4 : ∑ k : Fin 3, n k x.2 • formCovDeriv (stableFrame p n u) A w k.succ x =
      t + ∑ k : Fin 3, n k x.2 • B k.succ := by
    have h5 := hn.sum_smul_frameDeriv (fun r => w (x.1, r)) x.2
    simp only [formCovDeriv, (ht _).2, smul_add, Finset.sum_add_distrib, h5, smul_smul,
      ← Finset.sum_smul, hn.sum_mul_self, one_smul, add_zero]
    rfl
  have h5 : deformationAdjointAt he 0 (fun y => w (x.1, y.2)) x =
      ∑ i : Fin 3, S i.succ (B i.succ - n i x.2 • ∑ k : Fin 3, n k x.2 • B k.succ) := by
    have h6 := h0.symm.trans (deformationAdjointAt_eq_sub he hA)
    rw [h4, formCovDeriv] at h3
    rw [h2, sub_eq_zero.1 h6.symm, Fin.sum_univ_succ]
    simp only [map_add, map_sub, map_smul, smul_add, Finset.sum_add_distrib,
      Finset.sum_sub_distrib] at h3 ⊢
    linear_combination (norm := module) h3
  have hB : ∀ k, ‖B k‖ ≤ 2 * ‖A k x‖ * ‖w x‖ := fun k => norm_bracketForm_le _ _
  have hn1 : ∀ i, |n i x.2| ≤ 1 := fun i => by
    have h6 := Finset.single_le_sum (f := fun i => n i x.2 * n i x.2)
      (fun i _ => mul_self_nonneg _) (Finset.mem_univ i)
    rw [hn.sum_mul_self] at h6
    exact abs_le_one_iff_mul_self_le_one.2 h6
  have hS : ∀ k a, ‖S k a‖ = ‖a‖ := fun k a => by
    have h6 := isDiracSymbol_deformationSymbol.adjoint.norm_map k a
    rwa [neg_apply, norm_neg] at h6
  have h6 : ‖∑ k : Fin 3, n k x.2 • B k.succ‖ ≤ ∑ k : Fin 3, ‖B k.succ‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (hn1 k))
  have h7 : ∑ k : Fin 3, ‖B k.succ‖ ≤ 2 * (∑ k, ‖A k x‖) * ‖w x‖ := by
    refine (Finset.sum_le_sum fun k _ => hB k.succ).trans ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum, Fin.sum_univ_succ (n := 3)]
    have h8 := norm_nonneg (A 0 x)
    gcongr
    linarith
  have h8 : ∀ i : Fin 3, ‖S i.succ (B i.succ - n i x.2 • ∑ k : Fin 3, n k x.2 • B k.succ)‖ ≤
      ‖B i.succ‖ + ∑ k : Fin 3, ‖B k.succ‖ := fun i => by
    rw [hS]
    refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hn1 i)).trans h6
  rw [h5]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => h8 i).trans ?_)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  linarith

end FurtherProofs.PropertyP
