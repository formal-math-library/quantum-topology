/-
Smooth families of one-forms are differentiable in the norm.
-/
import Canon.Lemmas.GaugeAnalysis.WebFloer.Velocity
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.FormNorm

/-!
# Smooth families of one-forms

## Main result

* `FurtherProofs.InstantonKnot.exists_hasDerivAt_formSpace`: smooth families of one-forms have
  continuous derivatives in the norm along each direction.
-/

open Filter Set InstantonWeb
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Coord 3) M]
  {A : BifoldAtlas 3 (𝓡 3) M (∅ : Set M)} {P : BifoldBundle A} {g : BifoldMetric A}

/-- The derivative of a path of one-forms is a one-form. -/
theorem isOneForm_of_hasDerivAt {b : ℝ → FrameOneForm A} {c : FrameOneForm A} {t : ℝ}
    (hb : ∀ s, P.IsOneForm (b s)) (hc : ∀ i, ∀ x ∈ A.domain i, ∀ μ,
      HasDerivAt (fun s => b s i x μ) (c i x μ) t) (h0 : ∀ i, ∀ x ∉ A.domain i, c i x = 0)
    (hs : ∀ i μ, ContDiffOn ℝ ∞ (fun x => c i x μ) (A.domain i)) : P.IsOneForm c := by
  refine ⟨hs, h0, fun i x μ => ?_, fun i j V ψ hV r hr hf μ => ?_⟩
  · by_cases hx : x ∈ A.domain i
    · exact ((hc i x hx μ).star.congr_of_eventuallyEq (Eventually.of_forall fun s =>
        ((hb s).2.2.1 i x μ).symm)).unique (hc i x hx μ).neg
    · simp [h0 i x hx]
  · have d1 := (HasDerivAt.fun_sum (u := Finset.univ) fun ν _ =>
      (hc j _ (hV.2.2.1 hr) ν).const_smul (jacobian ψ r ν μ)).mul_const (P.transition i j r (ψ r))
    exact (d1.congr_of_eventuallyEq (Eventually.of_forall fun s =>
      ((hb s).2.2.2 i j V ψ hV r hr hf μ).symm)).unique
        ((hc i r (hV.2.1 hr) μ).const_mul (P.transition i j r (ψ r)))

variable [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]

/-- **Smooth families of one-forms have derivatives in the norm**, which are continuous. -/
theorem exists_hasDerivAt_formSpace {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {b : Z → OneFormSpace g P} (hb : ∀ i μ, ContDiffOn ℝ ∞
      (fun q : Z × Coord 3 => (b q.1).form i q.2 μ) (univ ×ˢ A.domain i)) (v : Z) :
    ∃ b' : Z → OneFormSpace g P, Continuous b' ∧
      (∀ z (r : ℝ), HasDerivAt (fun s : ℝ => b (z + s • v)) (b' (z + r • v)) r) ∧
      ∀ z i, ∀ x ∈ A.domain i, ∀ μ (r : ℝ),
        HasDerivAt (fun s : ℝ => (b (z + s • v)).form i x μ) ((b' (z + r • v)).form i x μ) r := by
  classical
  set c : Z → FrameOneForm A := fun z i x μ => if x ∈ A.domain i then
    fderiv ℝ (fun q : Z × Coord 3 => (b q.1).form i q.2 μ) (z, x) (v, 0) else 0 with hc
  have ho : ∀ i, IsOpen ((univ : Set Z) ×ˢ A.domain i) := fun i =>
    isOpen_univ.prod (A.isOpen_domain i)
  have hcs : ∀ i μ, ContDiffOn ℝ ∞ (fun q : Z × Coord 3 => c q.1 i q.2 μ)
      (univ ×ˢ A.domain i) := fun i μ =>
    (((hb i μ).fderiv_of_isOpen (ho i) le_rfl).clm_apply
      (contDiffOn_const (c := ((v, 0) : Z × Coord 3)))).congr fun q hq => by simp [hc, hq.2]
  have hd : ∀ z i, ∀ x ∈ A.domain i, ∀ μ (r : ℝ),
      HasDerivAt (fun s : ℝ => (b (z + s • v)).form i x μ) (c (z + r • v) i x μ) r :=
    fun z i x hx μ r => by
      have h1 : HasDerivAt (fun s : ℝ => (z + s • v, x)) (v, 0) r := by
        simpa using (((hasDerivAt_id r).smul_const v).const_add z).prodMk (hasDerivAt_const r x)
      have h2 := (((hb i μ).contDiffAt ((ho i).mem_nhds (⟨mem_univ (z + r • v), hx⟩ :
        (z + r • v, x) ∈ univ ×ˢ A.domain i))).differentiableAt (by simp)).hasFDerivAt
      exact (h2.comp_hasDerivAt (f := fun s : ℝ => (z + s • v, x)) r h1).congr_deriv
        (by simp [hc, hx])
  have hone : ∀ z, P.IsOneForm (c z) := fun z => by
    refine isOneForm_of_hasDerivAt (t := 0) (b := fun s => (b (z + s • v)).form)
      (fun s => (b _).isOneForm) (fun i x hx μ => by simpa using hd z i x hx μ 0)
      (fun i x hx => funext fun μ => by simp [hc, hx]) fun i μ => ?_
    exact (hcs i μ).comp (contDiffOn_const.prodMk contDiffOn_id) fun y hy => ⟨mem_univ z, hy⟩
  exact ⟨fun z => OneFormSpace.mk g (c z) (hone z),
    continuous_formSpace fun i μ => (hcs i μ).continuousOn, fun z => hasDerivAt_formSpace (hd z)
      fun i μ => (hcs i μ).continuousOn.comp (f := fun q : ℝ × Coord 3 => (z + q.1 • v, q.2))
        (by fun_prop) fun q hq => ⟨mem_univ _, hq.2⟩, hd⟩

end FurtherProofs.InstantonKnot
