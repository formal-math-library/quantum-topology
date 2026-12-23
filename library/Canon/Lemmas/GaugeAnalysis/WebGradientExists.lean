/-
Existence of gradients of holonomy perturbations, smooth along families of connections.
-/
import Canon.Lemmas.GaugeAnalysis.WebEvalDerivative
import Canon.Lemmas.GaugeAnalysis.WebGradientUnique
import Canon.Lemmas.GaugeAnalysis.WebTorusPushPairing

/-!
# Existence of the gradient

On a three-dimensional bifold every holonomy perturbation has exactly one gradient at every
connection: the derivative of each cylinder function is a sum of integrals over its solid tori,
and these are inner products with one-forms.  The gradient is smooth along smooth families of
connections.

## Main results

* `GaugeAnalysis.exists_isGradient`, `GaugeAnalysis.existsUnique_isGradient`,
  `GaugeAnalysis.isGradient_gradient`: existence.
* `GaugeAnalysis.contDiffOn_gradient`: smoothness along families.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb MeasureTheory

set_option maxSynthPendingDepth 3

noncomputable section

namespace GaugeAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {S U w : Set M} {A : BifoldAtlas 3 I M S} {P : BifoldBundle A}
  {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {Bf : Z → FrameOneForm A} (hBc : ∀ z, P.IsConnection (Bf z)) (hBs : IsSmoothFormFamily Bf)

omit [IsManifold I ∞ M] [T2Space M] in
/-- The density with a finite sum of one-forms integrates to the sum. -/
theorem setIntegral_innerDensity_sum {ι : Type*} (s : Finset ι) (g : BifoldMetric A)
    {ν : ι → FrameOneForm A} {b : FrameOneForm A} (hν : ∀ a ∈ s, P.IsOneForm (ν a))
    (hb : P.IsOneForm b) {i : A.Index} {K : Set (Coord 3)} (hK : IsCompact K)
    (hKd : K ⊆ A.domain i) :
    ∫ x in K, Perturbation.innerDensity g i (∑ a ∈ s, ν a) b x =
      ∑ a ∈ s, ∫ x in K, Perturbation.innerDensity g i (ν a) b x := by
  classical
  rw [← integral_finsetSum s fun a ha => integrableOn_innerDensity g (hν a ha) hb hK hKd]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  exact map_sum (AddMonoidHom.mk' (fun a => Perturbation.innerDensity g i a b x)
    fun a a' => innerDensity_add_left g a a' b i x) ν s

omit [IsManifold I ∞ M] [T2Space M] in
/-- A finite sum of one-forms is a one-form. -/
theorem isOneForm_finsetSum {ι : Type*} (s : Finset ι) {ν : ι → FrameOneForm A}
    (hν : ∀ a ∈ s, P.IsOneForm (ν a)) (h0 : P.IsOneForm 0) : P.IsOneForm (∑ a ∈ s, ν a) := by
  classical
  exact Finset.sum_induction _ (fun a => P.IsOneForm a) (fun _ _ => isOneForm_add) h0 hν

include hBc hBs in
/-- The gradient of a cylinder function along a family, near a parameter. -/
theorem exists_gradient_family_single (g : BifoldMetric A) (D : CylinderDatum A U w)
    (L : SpinLift P (U \ (S ∪ w))) (z₀ : Z) :
    ∃ (Z₀ : Set Z) (ν : Z → FrameOneForm A), IsOpen Z₀ ∧ z₀ ∈ Z₀ ∧
      (∀ i μ, ContDiffOn ℝ ∞ (fun r : Z × Coord 3 => ν r.1 i r.2 μ) (Z₀ ×ˢ A.domain i)) ∧
      ∀ z ∈ Z₀, P.IsOneForm (ν z) ∧ ∀ (i : A.Index) (K : Set (Coord 3)), IsCompact K →
        (∀ x ∈ K, A.IsRegularPoint i x) → InjOn (A.chart i) K → ∀ b, P.IsOneForm b →
          (∀ j y, y ∈ A.domain j → A.chart j y ∉ A.chart i '' K → b j y = 0) →
            HasDerivAt (fun s : ℝ => D.eval L (Bf z + s • b))
              (∫ x in K, Perturbation.innerDensity g i (ν z) b x) 0 := by
  obtain ⟨N, Z₀, O, ρ, Φ, hZ, hz₀, hO, hskew, hcov, hΦ, hder⟩ :=
    exists_eval_derivative hBc hBs D L z₀
  have hpush : ∀ a k, ∃ ν : Z → FrameOneForm A, (∀ z ∈ Z₀, P.IsOneForm (ν z)) ∧
      (∀ i μ, ContDiffOn ℝ ∞ (fun r : Z × Coord 3 => ν r.1 i r.2 μ) (Z₀ ×ˢ A.domain i)) ∧
      ∀ z ∈ Z₀, ∀ (i : A.Index) (K : Set (Coord 3)), IsCompact K →
        (∀ x ∈ K, A.IsRegularPoint i x) → InjOn (A.chart i) K → ∀ b, P.IsOneForm b →
          (∀ j y, y ∈ A.domain j → A.chart j y ∉ A.chart i '' K → b j y = 0) →
            ∫ x in K, Perturbation.innerDensity g i (ν z) b x =
              ∫ p, ρ a p * loopPairing (fun t => D.q k t p.2) (Φ a k z p) b p.1 := fun a k => by
    obtain ⟨hOo, hOd, hρ, hρc, hρO⟩ := hO a
    exact exists_loopPush g P (q := fun p => D.q k p.1 p.2) (D.contMDiff_q k) hOo
      (fun p hp => ⟨D.regular_q k p.1 p.2 (hOd p hp).le,
        D.immersion_q k p.1 p.2 (hOd p hp).le⟩)
      (fun z hz p hp => hcov a k z hz p hp) (fun z _ p _ i x _ _ => hskew a k z p i x)
      (fun i γ z hz p hp hγ hl => hΦ a k i (fun r => γ r.2) (z, p) hz hp
        (hγ.comp (z, p) contDiffAt_snd) ((continuous_snd.tendsto' (z, p) p rfl).eventually hl))
      hρ hρc hρO
  choose ν hν hνs hνi using hpush
  have h0 : ∀ z, P.IsOneForm (0 : FrameOneForm A) := fun z => by
    simpa using isOneForm_sub (hBc z) (hBc z)
  refine ⟨Z₀, fun z => ∑ c : Fin N × Fin D.l, ν c.1 c.2 z, hZ, hz₀, fun i μ => ?_,
    fun z hz => ⟨isOneForm_finsetSum _ (fun c _ => hν c.1 c.2 z hz) (h0 z),
      fun i K hK hreg hinj b hb hb0 => ?_⟩⟩
  · simp only [Finset.sum_apply]
    exact ContDiffOn.sum fun c _ => hνs c.1 c.2 i μ
  · refine (hder z hz b hb).congr_deriv ?_
    rw [setIntegral_innerDensity_sum _ g (fun c _ => hν c.1 c.2 z hz) hb hK
      fun x hx => (hreg x hx).1, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ =>
      (hνi a k z hz i K hK hreg hinj b hb hb0).symm

variable (π : Perturbation A U w) (g : BifoldMetric A) (L : SpinLift P (U \ (S ∪ w)))

include hBc hBs in
/-- **Gradients along a family, near a parameter.** -/
theorem exists_gradient_family (z₀ : Z) :
    ∃ (Z₀ : Set Z) (ν : Z → FrameOneForm A), IsOpen Z₀ ∧ z₀ ∈ Z₀ ∧
      (∀ i μ, ContDiffOn ℝ ∞ (fun r : Z × Coord 3 => ν r.1 i r.2 μ) (Z₀ ×ˢ A.domain i)) ∧
      ∀ z ∈ Z₀, π.IsGradient g L (Bf z) (ν z) := by
  induction π with
  | nil =>
    refine ⟨univ, fun _ => 0, isOpen_univ, trivial, fun i μ => contDiffOn_const,
      fun z _ => ⟨by simpa using isOneForm_sub (hBc z) (hBc z),
        fun i K _ _ _ b _ _ => ?_⟩⟩
    simp only [Perturbation.eval, List.map_nil, List.sum_nil]
    refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_deriv ?_
    simp [Perturbation.innerDensity, innerEnd]
  | cons t π ih =>
    obtain ⟨Z₁, ν₁, hZ₁, hz₁, hs₁, h₁⟩ := ih
    obtain ⟨Z₂, ν₂, hZ₂, hz₂, hs₂, h₂⟩ := exists_gradient_family_single hBc hBs g t.2 L z₀
    refine ⟨Z₁ ∩ Z₂, fun z => t.1 • ν₂ z + ν₁ z, hZ₁.inter hZ₂, ⟨hz₁, hz₂⟩, fun i μ => ?_,
      fun z hz => ⟨isOneForm_add (isOneForm_smul _ (h₂ z hz.2).1) (h₁ z hz.1).1,
        fun i K hK hreg hinj b hb hb0 => ?_⟩⟩
    · simp only [Pi.add_apply, Pi.smul_apply]
      exact (((hs₂ i μ).mono (prod_mono inter_subset_right subset_rfl)).const_smul t.1).add
        ((hs₁ i μ).mono (prod_mono inter_subset_left subset_rfl))
    · have hd := (((h₂ z hz.2).2 i K hK hreg hinj b hb hb0).const_mul t.1).add
        ((h₁ z hz.1).2 i K hK hreg hinj b hb hb0)
      simp only [Perturbation.eval, List.map_cons, List.sum_cons] at hd ⊢
      refine hd.congr_deriv ?_
      have hi := fun {c : FrameOneForm A} (hc : P.IsOneForm c) =>
        integrableOn_innerDensity g hc hb hK fun x hx => (hreg x hx).1
      simp only [innerDensity_add_left, innerDensity_smul_left]
      rw [integral_add ((hi (h₂ z hz.2).1).const_mul _) (hi (h₁ z hz.1).1), integral_const_mul]

variable {B : FrameOneForm A} (hB : P.IsConnection B)

include hB in
/-- **A perturbation has a gradient at every connection.** -/
theorem exists_isGradient : ∃ ν, π.IsGradient g L B ν := by
  obtain ⟨Z₀, ν, -, hz₀, -, hν⟩ := exists_gradient_family (Z := ℝ) (Bf := fun _ => B)
    (fun _ => hB) (fun i μ => (hB.1 i μ).comp contDiffOn_snd fun p hp => hp.2) π g L 0
  exact ⟨ν 0, hν 0 hz₀⟩

include hB in
/-- **A perturbation has exactly one gradient at every connection.** -/
theorem existsUnique_isGradient : ∃! ν, π.IsGradient g L B ν :=
  let ⟨ν, hν⟩ := exists_isGradient π g L hB
  ⟨ν, hν, fun _ h => isGradient_unique h hν⟩

include hB in
/-- The gradient has its defining property. -/
theorem isGradient_gradient : π.IsGradient g L B (π.gradient g L B) := by
  obtain ⟨ν, hν⟩ := exists_isGradient π g L hB
  rwa [gradient_eq_of_isGradient hν]

include hB in
/-- The gradient is a one-form. -/
theorem isOneForm_gradient : P.IsOneForm (π.gradient g L B) :=
  (isGradient_gradient π g L hB).1

include hBc hBs in
/-- **The gradient is smooth along smooth families of connections.** -/
theorem contDiffOn_gradient (i : A.Index) (μ : Fin 3) :
    ContDiffOn ℝ ∞ (fun r : Z × Coord 3 => π.gradient g L (Bf r.1) i r.2 μ)
      (univ ×ˢ A.domain i) := by
  rintro ⟨z₀, x⟩ ⟨-, hx⟩
  obtain ⟨Z₀, ν, hZ, hz₀, hs, hν⟩ := exists_gradient_family hBc hBs π g L z₀
  refine ContDiffAt.contDiffWithinAt (((hs i μ).contDiffAt
    ((hZ.prod (A.isOpen_domain i)).mem_nhds ⟨hz₀, hx⟩)).congr_of_eventuallyEq ?_)
  filter_upwards [(hZ.preimage continuous_fst).mem_nhds (show (z₀, x).1 ∈ Z₀ from hz₀)] with r hr
  rw [gradient_eq_of_isGradient (hν r.1 hr)]

end GaugeAnalysis

end
