/-
The gradient of a perturbation along smooth paths of connections.
-/
import Canon.Lemmas.GaugeAnalysis.WebFloer.Velocity
import Canon.Lemmas.GaugeAnalysis.WebGradientExists
import Canon.Lemmas.TangleGeneral.ContractPath

/-!
# The chain rule for the gradient of a perturbation

Near the time `t` a smooth path of connections is `B t + s c s` with a smooth path `c` of one-forms
that starts at the velocity.  So the gradient of a perturbation has along the path the derivative
that it has along the tangent line.

## Main results

* `FurtherProofs.InstantonKnot.exists_eq_add_smul`: division by the time.
* `FurtherProofs.InstantonKnot.hasDerivAt_gradient`: the chain rule.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb GaugeAnalysis

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S U w : Set M} {A : BifoldAtlas 3 I M S} {P : BifoldBundle A} {B : ℝ → FrameOneForm A}

/-- A path of one-forms, smooth in the charts, that is known at all times but one consists of
one-forms. -/
theorem isOneForm_of_ne {c : ℝ → FrameOneForm A} {t : ℝ} (h : ∀ s ≠ t, P.IsOneForm (c s))
    (h0 : ∀ i, ∀ x ∉ A.domain i, c t i x = 0)
    (hs : ∀ i μ, ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => c p.1 i p.2 μ) (univ ×ˢ A.domain i)) :
    P.IsOneForm (c t) := by
  have hc : ∀ i, ∀ x ∈ A.domain i, ∀ μ, Continuous fun s => c s i x μ := fun i x hx μ =>
    continuous_iff_continuousAt.2 fun s => (hasDerivAt_path (hs i μ) hx).continuousAt
  have ext : ∀ {f f' : ℝ → End3}, Continuous f → Continuous f' → (∀ s ≠ t, f s = f' s) →
      f t = f' t := fun hf hf' he => congrFun (hf.ext_on (dense_compl_singleton t) hf' he) t
  refine ⟨fun i μ => (hs i μ).comp (contDiffOn_const.prodMk contDiffOn_id) fun x hx =>
    ⟨mem_univ _, hx⟩, h0, fun i x μ => ?_, fun i j V ψ hψ r hr hf μ => ?_⟩
  · by_cases hx : x ∈ A.domain i
    · exact ext (hc i x hx μ).star (hc i x hx μ).neg fun s hs => (h s hs).2.2.1 i x μ
    · rw [h0 i x hx]
      exact FlatModel.star_zero_end.trans neg_zero.symm
  · refine ext (f := fun s => (∑ ν, jacobian ψ r ν μ • c s j (ψ r) ν) * P.transition i j r (ψ r))
      (f' := fun s => P.transition i j r (ψ r) * c s i r μ) ?_ ?_
      fun s hs => (h s hs).2.2.2 i j V ψ hψ r hr hf μ
    · exact Continuous.mul (continuous_finsetSum _ fun ν _ =>
        (hc j _ (hψ.2.2.1 hr) ν).const_smul (jacobian ψ r ν μ)) continuous_const
    · exact continuous_const.mul (hc i r (hψ.2.1 hr) μ)

/-- **Division by the time.**  Near a time a smooth path of connections is the connection there
plus the time times a smooth path of one-forms that starts at the velocity. -/
theorem exists_eq_add_smul (hB : ∀ t, P.IsConnection (B t))
    (hs : ∀ i μ, ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => B p.1 i p.2 μ) (univ ×ˢ A.domain i))
    (t : ℝ) :
    ∃ c : ℝ → FrameOneForm A, (∀ s, P.IsOneForm (c s)) ∧
      (∀ i μ, ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => c p.1 i p.2 μ) (univ ×ˢ A.domain i)) ∧
      (∀ s, B (t + s) = B t + s • c s) ∧ c 0 = (velocity B t).2 := by
  classical
  set c : ℝ → FrameOneForm A := fun s =>
    if s = 0 then (velocity B t).2 else s⁻¹ • (B (t + s) - B t) with hc
  have hc0 : c 0 = (velocity B t).2 := if_pos rfl
  have hcs : ∀ s ≠ 0, c s = s⁻¹ • (B (t + s) - B t) := fun s hs => if_neg hs
  have hne : ∀ s ≠ 0, P.IsOneForm (c s) := fun s hs => by
    rw [hcs s hs]
    exact isOneForm_smul _ (isOneForm_sub (hB _) (hB _))
  have hsm : ∀ i μ, ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => c p.1 i p.2 μ)
      (univ ×ˢ A.domain i) := fun i μ => by
    set f : ℝ × Coord 3 → End3 := fun p => B (t + p.1) i p.2 μ
    have hO : IsOpen ((univ : Set ℝ) ×ˢ A.domain i) := isOpen_univ.prod (A.isOpen_domain i)
    have hf : ContDiffOn ℝ ∞ f (univ ×ˢ A.domain i) :=
      (hs i μ).comp ((contDiff_const.add contDiff_fst).prodMk contDiff_snd).contDiffOn
        fun p hp => ⟨mem_univ _, hp.2⟩
    have hst : ∀ q ∈ (univ : Set ℝ) ×ˢ A.domain i, ∀ a ∈ Icc (0 : ℝ) 1,
        (a * q.1, q.2) ∈ (univ : Set ℝ) ×ˢ A.domain i := fun q hq a _ => ⟨mem_univ _, hq.2⟩
    refine (TangleGeneral.contDiffOn_meanVelocity hO hst hf).congr fun p hp => ?_
    obtain ⟨s, x⟩ := p
    by_cases h : s = 0
    · subst h
      rw [TangleGeneral.meanVelocity_zero,
        ← (hasDerivAt_path (B := fun s => B (t + s)) hf (t := 0) hp.2).deriv]
      simp only [hc0, velocity]
      rw [deriv_comp_const_add (fun s => B s i x μ), add_zero]
    · have h1 := TangleGeneral.smul_meanVelocity hO hst hf hp
      simp only [hcs s h, Pi.smul_apply, Pi.sub_apply]
      rw [inv_smul_eq_iff₀ h]
      simpa [f] using h1.symm
  refine ⟨c, fun s => ?_, hsm, fun s => ?_, hc0⟩
  · by_cases h : s = 0
    · subst h
      refine isOneForm_of_ne hne (fun i x hx => ?_) hsm
      rw [hc0]
      funext μ
      simp [velocity, fun s => congrFun ((hB s).2.1 i x hx) μ]
    · exact hne s h
  · by_cases h : s = 0
    · simp [h]
    · rw [hcs s h, smul_inv_smul₀ h, add_sub_cancel]

/-- The derivative on the diagonal of a map of two parameters that is constant on the first
axis. -/
theorem hasDerivAt_diagonal_of_const {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ × ℝ → V} (hf : DifferentiableAt ℝ f 0) (h0 : ∀ s, f (s, 0) = f 0) :
    HasDerivAt (fun s => f (s, s)) (deriv (fun s => f (0, s)) 0) 0 := by
  have hc : ∀ v : ℝ × ℝ, HasDerivAt (fun s : ℝ => f (s • v)) (fderiv ℝ f 0 v) 0 := fun v => by
    have h1 : HasDerivAt (fun s : ℝ => s • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
    have h2 : HasFDerivAt f (fderiv ℝ f 0) ((fun s : ℝ => s • v) 0) := by
      simpa using hf.hasFDerivAt
    exact h2.comp_hasDerivAt 0 h1
  have h1 := hc (1, 1)
  have h2 := hc (0, 1)
  have h3 := hc (1, 0)
  simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, h0] at h1 h2 h3
  have h4 : fderiv ℝ f 0 (1, 1) = fderiv ℝ f 0 (0, 1) := by
    rw [show ((1, 1) : ℝ × ℝ) = (1, 0) + (0, 1) by simp, map_add,
      h3.unique (hasDerivAt_const 0 (f 0)), zero_add]
  rwa [h2.deriv, ← h4]

/-- **The chain rule.**  Along a smooth path of connections the gradient of a perturbation has the
derivative that it has along the velocity. -/
theorem hasDerivAt_gradient [IsManifold I ∞ M] [T2Space M] (π : Perturbation A U w)
    (g : BifoldMetric A) (L : SpinLift P (U \ (S ∪ w))) (hB : ∀ t, P.IsConnection (B t))
    (hs : ∀ i μ, ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => B p.1 i p.2 μ) (univ ×ˢ A.domain i))
    (t : ℝ) {i : A.Index} {x : Coord 3} (hx : x ∈ A.domain i) (μ : Fin 3) :
    HasDerivAt (fun s => π.gradient g L (B s) i x μ)
      (π.gradientDeriv g L (B t) (velocity B t).2 i x μ) t := by
  obtain ⟨c, hc, hcs, hBc, hc0⟩ := exists_eq_add_smul hB hs t
  set Bf : ℝ × ℝ → FrameOneForm A := fun z => B t + z.2 • c z.1
  have hBfc : ∀ z, P.IsConnection (Bf z) := fun z => isConnection_line (hB t) (hc z.1) z.2
  have hBfs : IsSmoothFormFamily Bf := fun i μ => by
    refine (((hB t).1 i μ).comp contDiffOn_snd fun r hr => hr.2).add
      (contDiff_fst.snd.contDiffOn.smul ((hcs i μ).comp
        (contDiff_fst.fst.prodMk contDiff_snd).contDiffOn fun r hr => ⟨mem_univ _, hr.2⟩))
  set f : ℝ × ℝ → End3 := fun z => π.gradient g L (Bf z) i x μ
  have hf : ContDiff ℝ ∞ f := contDiff_iff_contDiffAt.2 fun z =>
    ((contDiffOn_gradient hBfc hBfs π g L i μ).contDiffAt
      ((isOpen_univ.prod (A.isOpen_domain i)).mem_nhds
        (show (z, x) ∈ univ ×ˢ A.domain i from ⟨mem_univ _, hx⟩))).comp z
      (contDiffAt_id.prodMk contDiffAt_const)
  have h0 : ∀ s, f (s, 0) = f 0 := fun s => by
    simp only [f, Bf, zero_smul, Prod.snd_zero]
  have h := hasDerivAt_diagonal_of_const (hf.differentiable (by simp) 0) h0
  have h1 : ∀ s, f (s, s) = π.gradient g L (B (t + s)) i x μ := fun s => by rw [hBc s]
  have h2 : (fun s => f (0, s)) =
      fun s => π.gradient g L (B t + s • (velocity B t).2) i x μ := funext fun s => by rw [← hc0]
  rw [h2, funext h1, ← sub_self t] at h
  have h3 := h.comp_sub_const t t
  simp only [add_sub_cancel, sub_self] at h3
  exact h3

end FurtherProofs.InstantonKnot

end
