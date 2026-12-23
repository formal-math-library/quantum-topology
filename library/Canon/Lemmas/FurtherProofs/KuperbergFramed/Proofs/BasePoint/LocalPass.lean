/-
A base point of a lower circle of a framed Heegaard diagram moves near any point of the circle.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.BasePoint.ArcNeighbourhood
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.BasePoint.LocalMove

/-!
# Moves of a base point near any point of the circle

The base point of a lower circle of a framed Heegaard diagram can be anywhere near a given point of
this circle, off the upper circles: the scalar is the same, for a homotopic framing.

## Main results

* `IsLooseElement.exists_forall_pass`: the base point passes a given crossing.
* `IsLooseElement.exists_forall_move`: it moves near a given point which is no crossing.
-/

open CategoryTheory MonoidalCategory Set Filter Metric Kuperberg Manifold
open scoped Manifold ContDiff Topology Real

universe v u

namespace FurtherProofs.KuperbergFramed

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {h : M → ℝ} {g : ℕ}
  {α β : Fin g → Circle → M} {χ : EuclideanSpace ℝ (Fin 3) → M} {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [SymmetricCategory C] [Preadditive C] {H L : C} [HopfObj H]
  {P : TypedIntegrals H L} {z : End (𝟙_ C)} {i₀ j₀ : Fin g} {γ : Circle → M}

/-- **The base point of a lower circle passes a crossing** in the direction of a parametrisation. -/
theorem IsLooseElement.exists_forall_pass (hz : IsLooseElement P o F h α β χ z)
    (hγ : ∀ u : Circle, IsBasedCircle (𝓡 3) fun w => γ (u * w)) (hr : range γ = range (α i₀))
    {u₀ : ℝ} (hu₀ : u₀ ∈ Ioo 0 (2 * π)) (he : γ 1 = β j₀ (Circle.exp u₀))
    {V W : EuclideanSpace ℝ (Fin 3)}
    (hV : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t : ℝ => γ (Circle.exp t)) 0 (1 : ℝ) = V)
    (hW : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t : ℝ => β j₀ (Circle.exp t)) u₀ (1 : ℝ) = W)
    (hVW : LinearIndependent ℝ ![V, W]) :
    ∃ r > 0, ∀ s ∈ Ioo (-r) 0, ∀ s' ∈ Ioo 0 r,
      HasScalarAt P o F h α β χ z i₀ (γ (Circle.exp s)) →
        HasScalarAt P o F h α β χ z i₀ (γ (Circle.exp s')) := by
  have hβ := hz.isBasedCircle.2
  obtain ⟨hp, _, _, _, _, _, _, hC, -⟩ := id hz
  have hD := hC.isHeegaardDiagram
  have hγ1 : IsBasedCircle (𝓡 3) γ := by simpa only [one_mul] using hγ 1
  have hA0 : ∀ w, h (γ w) = 0 := fun w =>
    le_antisymm_iff.2 (hD.lower_subset i₀ (hr ▸ mem_range_self w))
  have hB0 : ∀ w, h (β j₀ w) = 0 := fun w =>
    le_antisymm_iff.2 (hD.upper_subset j₀ (mem_range_self w))
  have hreg : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (γ 1) ≠ 0 := fun h0 => by
    obtain ⟨i, hi⟩ := hC.regular _ (hA0 1)
    rw [frameGradient, h0] at hi
    exact hi rfl
  have hB : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun t : ℝ => β j₀ (Circle.exp (u₀ + 1 * t)) :=
    (hβ j₀).contMDiff.comp (contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff
  obtain ⟨R, hR, hchart⟩ := exists_curveChart (p := γ 1) o hC.contMDiff hreg hγ1.contMDiff hB
    (by rw [Circle.exp_zero]) (by rw [mul_zero, add_zero, he]) (fun _ => hA0 _) (fun _ => hB0 _) hV
    ((mfderiv_comp_affine (by ring) ((hβ j₀).contMDiff.mdifferentiableAt (by simp)) hW).trans
      (one_smul ℝ W)) hVW
  have hU₁ := eventually_mem_arc hD.lower_isEmbedding hD.lower_disjoint hγ1.isEmbedding hr hR
  have hU₂ := eventually_mem_arc hD.upper_isEmbedding hD.upper_disjoint (i₀ := j₀)
    (γ := fun w => β j₀ (Circle.exp u₀ * w))
    ((hD.upper_isEmbedding j₀).comp (Homeomorph.mulLeft _).isEmbedding)
    ((Equiv.mulLeft (Circle.exp u₀)).surjective.range_comp (β j₀)) hR
  rw [mul_one, ← he] at hU₂
  have hU₃ : ∀ᶠ x in 𝓝 (γ 1), x ∉ χ '' closedBall 0 1 := by
    refine ((isCompact_closedBall 0 1).image
      hp.chart.1.continuous).isClosed.isOpen_compl.mem_nhds ?_
    rintro ⟨v, hv, e⟩
    exact (hp.off v (mem_closedBall_zero_iff.1 hv) j₀ _).2 (e.trans he)
  have hδ : 0 < min (min u₀ (2 * π - u₀)) π :=
    lt_min (lt_min hu₀.1 (sub_pos.2 hu₀.2)) Real.pi_pos
  obtain ⟨r, s, a, ψ, hr0, hrδ, hs, hψ, hψU, ha, ha', har, hψa, hψA, hψB⟩ :=
    hchart _ hδ _ (hU₁.and (hU₂.and hU₃))
  have hmono := strictMono_of_deriv_pos ha'
  have hax : ∀ x, |a x| < r := fun x =>
    abs_lt.2 (show a x ∈ Ioo (-r) r from har ▸ mem_range_self x)
  have hrπ := hrδ.trans (min_le_right _ _)
  have hru := hrδ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hru' := hrδ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have ha0 : a 0 = 0 := by
    obtain ⟨x, hx⟩ : (0 : ℝ) ∈ range a := har ▸ ⟨neg_lt_zero.2 hr0, hr0⟩
    have h1 : ψ (planePoint x) = ψ (planePoint ⟨0, x⟩) := by
      rw [(hψa x).1, (hψa x).2, hx, mul_zero, mul_zero, add_zero, Circle.exp_zero, he]
    have h2 : x = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) (hψ.2.1 h1)
    rwa [h2] at hx
  -- the upper circle in the direction of the second axis
  obtain ⟨δ, c, hδ, hrδ', hδ1, hδc, hc, hc', hcI⟩ : ∃ (δ : Circle → M) (c : ℝ → ℝ),
      IsBasedCircle (𝓡 3) δ ∧ range δ = range (β j₀) ∧ δ 1 = β j₀ 1 ∧
      (∀ y : ℝ, ψ (planePoint ⟨0, y⟩) = δ (Circle.exp (c y))) ∧ Differentiable ℝ c ∧
      (∀ y, 0 < deriv c y) ∧ ∀ y, c y ∈ Ioo 0 (2 * π) := by
    have ha1 := ha.differentiable (by simp)
    rcases hs with rfl | rfl
    · refine ⟨β j₀, fun y => u₀ + a y, hβ j₀, rfl, rfl, fun y => ?_, ha1.const_add u₀, fun y => ?_,
        fun y => ?_⟩
      · rw [(hψa y).2, one_mul, one_mul]
      · rw [deriv_const_add]
        exact ha' y
      · have := abs_lt.1 (hax y)
        exact ⟨by linarith, by linarith⟩
    · refine ⟨fun w => β j₀ w⁻¹, fun y => 2 * π - u₀ + a y, (hβ j₀).inv,
        (Equiv.inv Circle).surjective.range_comp (β j₀), congrArg (β j₀) inv_one, fun y => ?_,
        ha1.const_add _, fun y => ?_, fun y => ?_⟩
      · rw [(hψa y).2]
        refine congrArg (β j₀) (?_ : _ = (Circle.exp (2 * π - u₀ + a y))⁻¹)
        rw [← Circle.exp_neg, ← Circle.periodic_exp (-(2 * π - u₀ + a y))]
        ring_nf
      · rw [deriv_const_add]
        exact ha' y
      · have := abs_lt.1 (hax y)
        exact ⟨by linarith, by linarith⟩
  refine ⟨r, hr0, fun s₁ hs₁ s₂ hs₂ h1 => ?_⟩
  obtain ⟨b, rfl⟩ : s₁ ∈ range a := har ▸ ⟨hs₁.1, hs₁.2.trans hr0⟩
  obtain ⟨b', rfl⟩ : s₂ ∈ range a := har ▸ ⟨(neg_lt_zero.2 hr0).trans hs₂.1, hs₂.2⟩
  rw [← (hψa b).1] at h1
  rw [← (hψa b').1]
  exact h1.pass hγ hδ hr hrδ' hδ1 hψ
    (fun v hv h2 => (hψU h2).2.2 (mem_image_of_mem χ (mem_closedBall_zero_iff.2 hv)))
    (fun x => (hψa x).1) hδc (fun i w v e => by
      obtain ⟨hi, t, ht, ht'⟩ := (hψU (mem_range_self v)).1 i w e
      exact ⟨hi, hψA t v ht ht'⟩) (fun j w v e => by
      obtain ⟨hj, t, ht, ht'⟩ := (hψU (mem_range_self v)).2.1 j w e
      refine ⟨hj, hψB t v ht ?_⟩
      rw [one_mul, Circle.exp_add, ht']) ha ha' (fun x => (hax x).trans_le hrπ) hc hc' hcI
    (hmono.lt_iff_lt.1 (hs₁.2.trans_eq ha0.symm)) (hmono.lt_iff_lt.1 (ha0.trans_lt hs₂.1))

/-- **The base point of a lower circle moves** near a point which is no crossing. -/
theorem IsLooseElement.exists_forall_move (hz : IsLooseElement P o F h α β χ z)
    (hγ : ∀ u : Circle, IsBasedCircle (𝓡 3) fun w => γ (u * w)) (hr : range γ = range (α i₀))
    (hβγ : ∀ j w, β j w ≠ γ 1) {V : EuclideanSpace ℝ (Fin 3)}
    (hV : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t : ℝ => γ (Circle.exp t)) 0 (1 : ℝ) = V) (hV0 : V ≠ 0) :
    ∃ r > 0, ∀ s ∈ Ioo (-r) r, ∀ s' ∈ Ioo (-r) r,
      HasScalarAt P o F h α β χ z i₀ (γ (Circle.exp s)) →
        HasScalarAt P o F h α β χ z i₀ (γ (Circle.exp s')) := by
  obtain ⟨hp, _, _, _, _, _, _, hC, -⟩ := id hz
  have hD := hC.isHeegaardDiagram
  have hγ1 : IsBasedCircle (𝓡 3) γ := by simpa only [one_mul] using hγ 1
  have hA0 : ∀ w, h (γ w) = 0 := fun w =>
    le_antisymm_iff.2 (hD.lower_subset i₀ (hr ▸ mem_range_self w))
  have hreg : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (γ 1) ≠ 0 := fun h0 => by
    obtain ⟨i, hi⟩ := hC.regular _ (hA0 1)
    rw [frameGradient, h0] at hi
    exact hi rfl
  obtain ⟨B, W, hB, hB1, hhB, hW, hVW⟩ :=
    exists_transverseCurve o hC.contMDiff (hA0 1) hreg hV0
  obtain ⟨R, hR, hchart⟩ := exists_curveChart (p := γ 1) o hC.contMDiff hreg hγ1.contMDiff hB
    (by rw [Circle.exp_zero]) hB1 (fun _ => hA0 _) hhB hV hW hVW
  have hU₁ := eventually_mem_arc hD.lower_isEmbedding hD.lower_disjoint hγ1.isEmbedding hr hR
  have hU₂ : ∀ᶠ x in 𝓝 (γ 1), ∀ j, x ∉ range (β j) := eventually_all.2 fun j =>
    (isCompact_range (hD.upper_isEmbedding j).continuous).isClosed.isOpen_compl.mem_nhds
      fun ⟨w, hw⟩ => hβγ j w hw
  obtain ⟨w, hw⟩ : γ 1 ∈ range (α i₀) := hr ▸ mem_range_self 1
  have hU₃ : ∀ᶠ x in 𝓝 (γ 1), x ∉ χ '' closedBall 0 1 := by
    refine ((isCompact_closedBall 0 1).image
      hp.chart.1.continuous).isClosed.isOpen_compl.mem_nhds ?_
    rintro ⟨v, hv, e⟩
    exact (hp.off v (mem_closedBall_zero_iff.1 hv) i₀ _).1 (e.trans hw.symm)
  obtain ⟨r, s, a, ψ, hr0, -, -, hψ, hψU, -, -, har, hψa, hψA, -⟩ :=
    hchart 1 one_pos _ (hU₁.and (hU₂.and hU₃))
  refine ⟨r, hr0, fun s₁ hs₁ s₂ hs₂ h1 => ?_⟩
  obtain ⟨b, rfl⟩ : s₁ ∈ range a := har ▸ hs₁
  obtain ⟨b', rfl⟩ : s₂ ∈ range a := har ▸ hs₂
  rw [← (hψa b).1] at h1
  rw [← (hψa b').1]
  exact h1.move hγ hr hψ
    (fun v hv h2 => (hψU h2).2.2 (mem_image_of_mem χ (mem_closedBall_zero_iff.2 hv)))
    (fun x => ⟨_, (hψa x).1.symm⟩) (fun i w v e => by
      obtain ⟨hi, t, ht, ht'⟩ := (hψU (mem_range_self v)).1 i w e
      exact ⟨hi, hψA t v ht ht'⟩) (fun j w h2 => (hψU h2).2.1 j (mem_range_self w)) b'

end FurtherProofs.KuperbergFramed
