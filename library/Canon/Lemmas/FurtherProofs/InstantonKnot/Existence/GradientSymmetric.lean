/-
The derivative of the gradient of a perturbation is symmetric.
-/
import Canon.Lemmas.GaugeAnalysis.CritFinite.TameBasic
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.FormFamily
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.SymmetricBound

/-!
# The derivative of the gradient of a perturbation

## Main definitions

* `FurtherProofs.InstantonKnot.gradientForm`: the gradient of a perturbation as a vector.
* `FurtherProofs.InstantonKnot.gradientOperator`: its derivative.

## Main results

* `FurtherProofs.InstantonKnot.exists_sum_isSmallForm`: every one-form is a sum of one-forms with
  small support.
* `FurtherProofs.InstantonKnot.isSymmetric_gradientOperator`: the derivative of the gradient is
  symmetric.
-/

open Filter Set InstantonWeb GaugeAnalysis GaugeAnalysis.Marking MeasureTheory
open scoped Manifold ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Coord 3) M] [IsManifold (𝓡 3) ∞ M]
  [CompactSpace M] [T2Space M]
  {A : BifoldAtlas 3 (𝓡 3) M (∅ : Set M)} {P : BifoldBundle A} {g : BifoldMetric A}

/-- The one-form is supported over a compact part of a section of a chart. -/
def IsSmallForm (b : FrameOneForm A) : Prop :=
  ∃ (σ : ChartSection A) (C : Set M), IsCompact C ∧ C ⊆ σ.baseSet ∧
    ∀ i, ∀ x ∈ A.domain i, A.chart i x ∉ C → b i x = 0

/-- **Every one-form is a sum of one-forms with small support.** -/
theorem exists_sum_isSmallForm (b : OneFormSpace g P) : ∃ (t : Finset M) (w : t → OneFormSpace g P),
    (∀ k, IsSmallForm (w k).form) ∧ b = ∑ k, w k := by
  choose σ hσ using fun p : M => exists_chartSection_mem A p
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun p => (σ p).baseSet)
    (fun p => (σ p).isOpen_baseSet) fun p _ => mem_iUnion.2 ⟨p, hσ p⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡 3) isClosed_univ
    (fun k : t => (σ k).baseSet) (fun k => (σ k).isOpen_baseSet) fun p hp => by
      obtain ⟨q, hq, hpq⟩ := mem_iUnion₂.1 (ht hp)
      exact mem_iUnion.2 ⟨⟨q, hq⟩, hpq⟩
  have hb := inr_mem_pairForms.2 b.isOneForm
  choose w hw using fun k : t => exists_smulPair (ρ k) ⟨_, hb⟩
  have hform : ∀ k i, ∀ x ∈ A.domain i, ∀ μ,
      (w k).1.2 i x μ = ρ k (A.chart i x) • b.form i x μ := fun k i x hx μ => by
    rw [(components_eq (w k).2 i x).2 μ, hw k i x hx]
    exact congrArg (ρ k (A.chart i x) • ·) ((components_eq hb i x).2 μ).symm
  let v : t → OneFormSpace g P := fun k => OneFormSpace.mk g (w k).1.2 (w k).2.2
  refine ⟨t, v, fun k => ⟨σ k, tsupport (ρ k), (isClosed_tsupport _).isCompact, hρ k,
    fun i x hx hxC => funext fun μ => ?_⟩, OneFormSpace.ext (funext fun i => funext fun x => ?_)⟩
  · exact (hform k i x hx μ).trans (by
      rw [image_eq_zero_of_notMem_tsupport hxC, zero_smul, Pi.zero_apply])
  · by_cases hx : x ∈ A.domain i
    · have h1 : ∑ k, ρ k (A.chart i x) = 1 := by
        rw [← finsum_eq_sum_of_fintype]
        exact ρ.sum_eq_one (mem_univ _)
      have h2 : (∑ k, v k).form = ∑ k, (w k).1.2 := map_sum (oneForms P).subtype v Finset.univ
      funext μ
      rw [h2, Finset.sum_apply, Finset.sum_apply, Finset.sum_apply,
        Finset.sum_congr rfl fun k _ => hform k i x hx μ, ← Finset.sum_smul, h1, one_smul]
    · rw [b.isOneForm.2.1 i x hx, (∑ k, v k).isOneForm.2.1 i x hx]

variable [MeasurableSpace M] [BorelSpace M] {U w : Set M} (π : Perturbation A U w)
  (L : SpinLift P (U \ (∅ ∪ w))) {B : FrameOneForm A}

variable (g) in
/-- The gradient of a perturbation as a vector. -/
def gradientForm (hB : P.IsConnection B) : OneFormSpace g P :=
  OneFormSpace.mk g (π.gradient g L B) (isOneForm_gradient π g L hB)

/-- Along a one-form with small support the function of a perturbation has as derivative the
product with the gradient. -/
theorem hasDerivAt_eval (hB : P.IsConnection B) {b : OneFormSpace g P} (hb : IsSmallForm b.form) :
    HasDerivAt (fun s : ℝ => π.eval L (B + s • b.form)) ⟪gradientForm g π L hB, b⟫ 0 := by
  obtain ⟨σ, C, hC, hCσ, h0⟩ := hb
  have hK : A.chart σ.index '' (σ.toFun '' C) = C := by
    rw [image_image]
    exact (image_congr fun p hp => σ.chart_toFun p (hCσ hp)).trans (image_id _)
  refine ((isGradient_gradient π g L hB).2 σ.index (σ.toFun '' C)
    (hC.image_of_continuousOn (σ.contMDiffOn_toFun.continuousOn.mono hCσ))
    (forall_mem_image.2 fun p hp => σ.isRegularPoint (hCσ hp)) ?_ b.form b.isOneForm
    fun j y hy hyC => h0 j y hy (hK ▸ hyC)).congr_deriv ?_
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ h
    rw [σ.chart_toFun p (hCσ hp), σ.chart_toFun q (hCσ hq)] at h
    rw [h]
  · refine Eq.trans ?_ (integral_pairProduct_eq (bifoldRiemannMetric g) g
      (inr_mem_pairForms.2 (isOneForm_gradient π g L hB)) (inr_mem_pairForms.2 b.isOneForm) σ hCσ
      fun i x hx hxC => ?_).symm
    · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      show _ = √(g.gram σ.index x).det * innerEnd 0 0 + _
      simp [innerEnd]
    · simp [pairDensity, Perturbation.innerDensity, h0 i x hx hxC, innerEnd]

/-- The gradient along a smooth family of connections has derivatives in the norm, which are
continuous. -/
theorem exists_hasDerivAt_gradientForm {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ Z] {Bf : Z → FrameOneForm A} (hBc : ∀ z, P.IsConnection (Bf z))
    (hBs : IsSmoothFormFamily Bf) (v : Z) : ∃ D : Z → OneFormSpace g P, Continuous D ∧
      (∀ z (r : ℝ), HasDerivAt (fun s : ℝ => gradientForm g π L (hBc (z + s • v)))
        (D (z + r • v)) r) ∧
      ∀ z c, (∀ s : ℝ, Bf (z + s • v) = Bf z + s • c) →
        (D z).form = π.gradientDeriv g L (Bf z) c := by
  obtain ⟨D, hD, h1, h2⟩ := exists_hasDerivAt_formSpace (b := fun z => gradientForm g π L (hBc z))
    (fun i μ => contDiffOn_gradient hBc hBs π g L i μ) v
  refine ⟨D, hD, h1, fun z c hc => funext fun i => funext fun x => funext fun μ => ?_⟩
  simp only [Perturbation.gradientDeriv, ← hc]
  by_cases hx : x ∈ A.domain i
  · have h := (h2 z i x hx μ 0).deriv
    rw [zero_smul, add_zero] at h
    exact h.symm
  · simp [fun s : ℝ => (isOneForm_gradient π g L (hBc (z + s • v))).2.1 i x hx,
      (D z).isOneForm.2.1 i x hx]

omit [MeasurableSpace M] [BorelSpace M] in
variable (g) in
/-- The derivative of the gradient in the direction of a one-form is a one-form. -/
theorem isOneForm_gradientDeriv (hB : P.IsConnection B) {b : FrameOneForm A}
    (hb : P.IsOneForm b) : P.IsOneForm (π.gradientDeriv g L B b) := by
  borelize M
  obtain ⟨D, -, -, h⟩ := exists_hasDerivAt_gradientForm (g := g) π L (isConnection_line hB hb)
    (isSmoothFormFamily_line hB hb) 1
  have h0 := h 0 b fun s => by simp
  rw [zero_smul, add_zero] at h0
  exact h0 ▸ (D 0).isOneForm

variable (g) in
/-- The derivative of the gradient of a perturbation as an operator. -/
def gradientOperator (hB : P.IsConnection B) : OneFormSpace g P →ₗ[ℝ] OneFormSpace g P :=
  have h : ∀ (b c : OneFormSpace g P) (r : ℝ), π.gradientDeriv g L B (b + r • c).form =
      π.gradientDeriv g L B b.form + r • π.gradientDeriv g L B c.form := fun b c r => by
    have hone := fun b : OneFormSpace g P => isOneForm_gradientDeriv g π L hB b.isOneForm
    funext i x
    by_cases hx : x ∈ A.domain i
    · exact funext fun μ => gradientDeriv_linear g π L hB b.isOneForm c.isOneForm r hx μ
    · simp only [Pi.add_apply, Pi.smul_apply, (hone _).2.1 i x hx, smul_zero, add_zero]
  { toFun := fun b => OneFormSpace.mk g (π.gradientDeriv g L B b.form)
      (isOneForm_gradientDeriv g π L hB b.isOneForm)
    map_add' := fun b c => OneFormSpace.ext (by simpa using h b c 1)
    map_smul' := fun r c => OneFormSpace.ext (by
      have h0 : π.gradientDeriv g L B 0 = 0 := by simpa using h 0 0 1
      simpa [h0] using h 0 c r) }

/-- **The derivative of the gradient is symmetric**: mixed derivatives of the function of the
perturbation agree. -/
theorem isSymmetric_gradientOperator (hB : P.IsConnection B) :
    (gradientOperator g π L hB).IsSymmetric := by
  have hshift : ∀ {F : ℝ → ℝ} {F' s : ℝ},
      HasDerivAt (fun r => F (s + r)) F' 0 → HasDerivAt F F' s := fun {F F' s} h => by
      simpa using HasDerivAt.comp_const_add (-s) s (f := fun r => F (s + r)) (f' := F')
        (by rwa [neg_add_cancel])
  have key : ∀ a b : OneFormSpace g P, IsSmallForm a.form → IsSmallForm b.form →
      ⟪gradientOperator g π L hB a, b⟫ = ⟪a, gradientOperator g π L hB b⟫ := fun a b ha hb => by
    set Bf : ℝ × ℝ → FrameOneForm A := fun z => B + z.1 • a.form + z.2 • b.form with hBf
    have hBc : ∀ z, P.IsConnection (Bf z) := fun z => isConnection_add (isConnection_add hB
      (isOneForm_smul z.1 a.isOneForm)) (isOneForm_smul z.2 b.isOneForm)
    have hBs : IsSmoothFormFamily Bf := fun j ν => by
      simp only [hBf, Pi.add_apply, Pi.smul_apply]
      exact (((hB.1 j ν).comp contDiffOn_snd fun p hp => hp.2).add (contDiff_fst.fst.contDiffOn.smul
        ((a.isOneForm.1 j ν).comp contDiffOn_snd fun p hp => hp.2))).add
          (contDiff_fst.snd.contDiffOn.smul
            ((b.isOneForm.1 j ν).comp contDiffOn_snd fun p hp => hp.2))
    have e1 : ∀ z (s : ℝ), Bf (z + s • (1, 0)) = Bf z + s • a.form := fun z s => by
      simp only [hBf, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        mul_one, mul_zero, add_zero, add_smul]
      abel
    have e2 : ∀ z (s : ℝ), Bf (z + s • (0, 1)) = Bf z + s • b.form := fun z s => by
      simp only [hBf, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        mul_one, mul_zero, add_zero, add_smul]
      abel
    obtain ⟨D₁, hD₁, h₁, g₁⟩ := exists_hasDerivAt_gradientForm (g := g) π L hBc hBs (1, 0)
    obtain ⟨D₂, hD₂, h₂, g₂⟩ := exists_hasDerivAt_gradientForm (g := g) π L hBc hBs (0, 1)
    have h := mixed_deriv_eq (f := fun s r => π.eval L (Bf (s, r)))
      (a := fun s r => ⟪gradientForm g π L (hBc (s, r)), a⟫)
      (b := fun s r => ⟪gradientForm g π L (hBc (s, r)), b⟫)
      (a' := fun s r => ⟪D₂ (s, r), a⟫) (b' := fun s r => ⟪D₁ (s, r), b⟫)
      (fun s r => hshift (by simpa [← e1] using hasDerivAt_eval π L (hBc (s, r)) ha))
      (fun s r => hshift (by simpa [← e2] using hasDerivAt_eval π L (hBc (s, r)) hb))
      (fun s r => by simpa using (h₂ (s, 0) r).inner ℝ (hasDerivAt_const r a))
      (fun s r => by simpa using (h₁ (0, r) s).inner ℝ (hasDerivAt_const s b))
      (hD₂.inner continuous_const).continuousAt (hD₁.inner continuous_const).continuousAt
    have hB0 : Bf (0, 0) = B := by simp [hBf]
    rw [← show D₁ (0, 0) = gradientOperator g π L hB a from
        OneFormSpace.ext ((g₁ (0, 0) _ (e1 _)).trans (by rw [hB0]; rfl)),
      ← show D₂ (0, 0) = gradientOperator g π L hB b from
        OneFormSpace.ext ((g₂ (0, 0) _ (e2 _)).trans (by rw [hB0]; rfl))]
    exact h.symm.trans (real_inner_comm _ _)
  intro a b
  obtain ⟨t, v, hv, rfl⟩ := exists_sum_isSmallForm a
  obtain ⟨t', v', hv', rfl⟩ := exists_sum_isSmallForm b
  simp only [map_sum, sum_inner, inner_sum]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => key _ _ (hv _) (hv' _)

end FurtherProofs.InstantonKnot
