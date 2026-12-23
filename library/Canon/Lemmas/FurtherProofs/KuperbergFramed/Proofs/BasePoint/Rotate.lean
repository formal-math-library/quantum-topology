/-
The base point of a lower circle of a framed Heegaard diagram moves along the circle.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.CarriedDiagram
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.BasePoint.AxisShift
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.BasePoint.HalfDisc
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.BasePoint.Push
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.SameScalar

/-!
# Base points of lower circles move

The base point of a lower circle of a framed Heegaard diagram moves along the circle, over at most
one crossing. The new diagram presents a homotopic framing with the same scalar.

## Main results

* `IsLooseElement.exists_move`: the base point moves along an arc without crossings.
* `IsLooseElement.exists_pass`: the base point moves forward over a positive crossing.
-/

open CategoryTheory MonoidalCategory Set Filter Metric Kuperberg Manifold
open scoped Manifold ContDiff Topology Real

universe v u

namespace FurtherProofs.KuperbergFramed

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {h : M → ℝ} {g : ℕ}
  {α β β' : Fin g → Circle → M} {χ ψ : EuclideanSpace ℝ (Fin 3) → M} {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [SymmetricCategory C] [Preadditive C] {H L : C} [HopfObj H]
  {P : TypedIntegrals H L} {z : End (𝟙_ C)} {i₀ j₀ : Fin g} {a c : ℝ → ℝ} {b b' : ℝ} {u : Circle}

/-- The circles of a diagram with a scalar have a velocity off their base points. -/
theorem IsLooseElement.isBasedCircle (hz : IsLooseElement P o F h α β χ z) :
    (∀ i, IsBasedCircle (𝓡 3) (α i)) ∧ ∀ j, IsBasedCircle (𝓡 3) (β j) := by
  obtain ⟨-, θl, ϑl, ψl, θu, ϑu, ψu, hC, -⟩ := hz
  refine ⟨fun i => ?_, fun j => ?_⟩
  · obtain ⟨_, -, hl⟩ := hC.lower i
    exact isBasedCircle_of_isCircleRotation (hC.isHeegaardDiagram.lower_isEmbedding i) hl.1
  · obtain ⟨_, -, hu⟩ := hC.upper j
    exact isBasedCircle_of_isCircleRotation (hC.isHeegaardDiagram.upper_isEmbedding j) hu.1

/-- **An isotopy turns a lower circle.** It keeps the image of one lower circle and moves its base
point. -/
theorem IsLooseElement.exists_rotate (hz : IsLooseElement P o F h α β χ z)
    {Ψ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
    (hΨ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => Ψ p.1 p.2) (h0 : ∀ x, Ψ 0 x = x)
    (hsign : ∀ p, SignType.sign (h (Ψ 1 p)) = SignType.sign (h p))
    (hfix : ∀ᶠ v in 𝓝ˢ (closedBall 0 1), Ψ 1 (χ v) = χ v) (hβ : ∀ j w, Ψ 1 (β j w) = β' j w)
    (hα : ∀ i ≠ i₀, ∀ w, Ψ 1 (α i w) = α i w)
    (hr : range (fun w => Ψ 1 (α i₀ w)) = range (α i₀)) (hu : Ψ 1 (α i₀ 1) = α i₀ u)
    (hb : IsBasedCircle (𝓡 3) fun w => α i₀ (u * w)) :
    ∃ F', FramingHomotopic o F F' ∧
      IsLooseElement P o F' h (Function.update α i₀ fun w => α i₀ (u * w)) β' χ z := by
  classical
  obtain ⟨G, hFG, hG⟩ := hz.exists_carried hΨ h0 hsign hfix
  simp only [hβ] at hG
  have key : ∀ i, IsBasedCircle (𝓡 3) (Function.update α i₀ (fun w => α i₀ (u * w)) i) ∧
      range (Function.update α i₀ (fun w => α i₀ (u * w)) i) = range (fun w => Ψ 1 (α i w)) ∧
        Function.update α i₀ (fun w => α i₀ (u * w)) i 1 = Ψ 1 (α i 1) := fun i => by
    by_cases hi : i = i₀
    · subst hi
      simp only [Function.update_self]
      refine ⟨hb, ?_, by rw [hu, mul_one]⟩
      rw [hr]
      exact (Equiv.mulLeft u).surjective.range_comp (α i)
    · simp only [Function.update_of_ne hi]
      exact ⟨hz.isBasedCircle.1 i, by rw [funext (hα i hi)], (hα i hi 1).symm⟩
  obtain ⟨F', hGF', hF'⟩ := hG.exists_of_range_eq (Equiv.refl _) (Equiv.refl _)
    (fun i => (key i).1) hG.isBasedCircle.2 (fun i => (key i).2.1) (fun _ => rfl)
    (fun i => (key i).2.2) fun _ => rfl
  exact ⟨F', hFG.trans hGF', hF'⟩

omit [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] in
/-- An isotopy which moves a circle along an axis of a chart keeps its image. -/
theorem range_comp_eq_of_axis {γ : Circle → M} {Ψ Ψ' : M → M} (hΨ : ∀ x, Ψ (Ψ' x) = x)
    (hfix : ∀ x ∉ range ψ, Ψ x = x ∧ Ψ' x = x)
    (hγ : ∀ w v, γ w = ψ v → ∃ x : ℝ, v = planePoint x)
    (hax : ∀ x : ℝ, ψ (planePoint x) ∈ range γ)
    (hΨψ : ∀ x : ℝ, (∃ x' : ℝ, Ψ (ψ (planePoint x)) = ψ (planePoint x')) ∧
      ∃ x' : ℝ, Ψ' (ψ (planePoint x)) = ψ (planePoint x')) :
    range (fun w => Ψ (γ w)) = range γ := by
  have key : ∀ {Θ : M → M}, (∀ x ∉ range ψ, Θ x = x) →
      (∀ x : ℝ, ∃ x' : ℝ, Θ (ψ (planePoint x)) = ψ (planePoint x')) → ∀ w, Θ (γ w) ∈ range γ :=
    fun {Θ} h1 h2 w => by
      by_cases hw : γ w ∈ range ψ
      · obtain ⟨v, hv⟩ := hw
        obtain ⟨x, rfl⟩ := hγ w v hv.symm
        obtain ⟨x', hx'⟩ := h2 x
        rw [← hv, hx']
        exact hax x'
      · exact ⟨w, (h1 _ hw).symm⟩
  refine subset_antisymm (range_subset_iff.2 (key (fun x hx => (hfix x hx).1)
    fun x => (hΨψ x).1)) ?_
  rintro _ ⟨w, rfl⟩
  obtain ⟨w', hw'⟩ := key (fun x hx => (hfix x hx).2) (fun x => (hΨψ x).2) w
  exact ⟨w', (congrArg Ψ hw').trans (hΨ _)⟩

/-- **The base point of a lower circle moves forward over a positive crossing.** -/
theorem IsLooseElement.exists_pass (hz : IsLooseElement P o F h α β χ z)
    (hψ : IsCrossingChart o h α β χ i₀ j₀ a c ψ) (ha : ContDiff ℝ ∞ a) (ha' : ∀ x, 0 < deriv a x)
    (haπ : ∀ x, |a x| < 2 * π) (hb : a b = 0) (hb0 : b < 0) (hc : Differentiable ℝ c)
    (hc' : ∀ y, 0 < deriv c y) (hcI : ∀ y, c y ∈ Ioo 0 (2 * π)) (hb' : 0 < b')
    (hα : IsBasedCircle (𝓡 3) fun w => α i₀ (Circle.exp (a b') * w)) :
    ∃ F', FramingHomotopic o F F' ∧ IsLooseElement P o F' h
      (Function.update α i₀ fun w => α i₀ (Circle.exp (a b') * w)) β χ z := by
  have hF := hz.1
  obtain ⟨_, _, _, _, _, _, hC, -⟩ := hz.2
  obtain ⟨Ψ, X, R, hR, hΨ, h0, hadd, hfix, hsign, hline, hbb, hX, hΨX, hXR, hX0⟩ :=
    exists_axisShift (b := b) hψ.chart hb'
  have hα1 : α i₀ 1 = ψ (planePoint b) := by rw [hψ.lower, hb, Circle.exp_zero]
  have hS := hF.lower.exists_halfDisc (.inr rfl) hC.contMDiff hF.chart.1.continuous
    (fun v hv => (hF.off v hv i₀ 1).1) hψ.chart ha (ha' b) hb hψ.lower
  have hz' := hz.push hψ (ha.differentiable (by simp)) ha' haπ hb hb0 hc hc' hcI hS hR hΨ h0 hfix
    hsign hX hΨX hXR hX0
  have hout : ∀ t, ∀ x ∉ range ψ, Ψ t x = x := fun t x hx => hfix t x fun h =>
    hx (image_subset_range _ _ h)
  have hinv : ∀ x, Ψ 1 (Ψ (-1) x) = x := fun x => by rw [← hadd, add_neg_cancel, h0]
  refine hz'.exists_rotate hΨ h0 (hsign 1) ?_ (fun j w => hinv _) (fun i hi w => ?_) ?_ ?_ hα
  · have hK : IsOpen (ψ '' closedBall 0 R)ᶜ :=
      ((isCompact_closedBall 0 R).image hψ.chart.1.continuous).isClosed.isOpen_compl
    have hU : closedBall 0 1 ⊆ χ ⁻¹' (ψ '' closedBall 0 R)ᶜ := fun v hv h1 =>
      hψ.off v (mem_closedBall_zero_iff.1 hv) (image_subset_range _ _ h1)
    filter_upwards [(hK.preimage hF.chart.1.continuous).mem_nhdsSet.2 hU] with v hv
      using hfix 1 _ hv
  · exact hout 1 _ fun ⟨v, hv⟩ => hi (hψ.lower_mem i w v hv.symm).1
  · exact range_comp_eq_of_axis hinv (fun x hx => ⟨hout _ x hx, hout _ x hx⟩)
      (fun w v e => (hψ.lower_mem i₀ w v e).2) (fun x => ⟨_, (hψ.lower x).symm⟩)
      fun x => ⟨hline 1 x, hline (-1) x⟩
  · rw [hα1, hbb, hψ.lower]

/-- **The base point of a lower circle moves along an arc without crossings.** -/
theorem IsLooseElement.exists_move (hz : IsLooseElement P o F h α β χ z) (hψ : IsSurfaceChart o h ψ)
    (hχ : ∀ v, ‖v‖ ≤ 1 → χ v ∉ range ψ) (hβ : ∀ j w, β j w ∉ range ψ)
    (hα : ∀ i w v, α i w = ψ v → i = i₀ ∧ ∃ x : ℝ, v = planePoint x)
    (hax : ∀ x : ℝ, ψ (planePoint x) ∈ range (α i₀)) (hb : α i₀ 1 = ψ (planePoint b))
    (hu : α i₀ u = ψ (planePoint b')) (hb' : IsBasedCircle (𝓡 3) fun w => α i₀ (u * w)) :
    ∃ F', FramingHomotopic o F F' ∧
      IsLooseElement P o F' h (Function.update α i₀ fun w => α i₀ (u * w)) β χ z := by
  obtain ⟨Ψ, X, R, -, hΨ, h0, hadd, hfix, hsign, -, hΨX, -, hbb⟩ := exists_lineShift hψ b b'
  have hline : ∀ t x : ℝ, ∃ x' : ℝ, Ψ t (ψ (planePoint x)) = ψ (planePoint x') :=
    fun t x => ⟨X (t, x), hΨX t x⟩
  have hout : ∀ t, ∀ x ∉ range ψ, Ψ t x = x := fun t x hx => hfix t x fun h =>
    hx (image_subset_range _ _ h)
  have hinv : ∀ x, Ψ 1 (Ψ (-1) x) = x := fun x => by rw [← hadd, add_neg_cancel, h0]
  refine hz.exists_rotate hΨ h0 (hsign 1) ?_ (fun j w => hout 1 _ (hβ j w)) (fun i hi w => ?_) ?_
    ?_ hb'
  · have hK : IsOpen (ψ '' closedBall 0 R)ᶜ :=
      ((isCompact_closedBall 0 R).image hψ.1.continuous).isClosed.isOpen_compl
    have hU : closedBall 0 1 ⊆ χ ⁻¹' (ψ '' closedBall 0 R)ᶜ := fun v hv h1 =>
      hχ v (mem_closedBall_zero_iff.1 hv) (image_subset_range _ _ h1)
    filter_upwards [(hK.preimage hz.1.chart.1.continuous).mem_nhdsSet.2 hU] with v hv
      using hfix 1 _ hv
  · exact hout 1 _ fun ⟨v, hv⟩ => hi (hα i w v hv.symm).1
  · exact range_comp_eq_of_axis hinv (fun x hx => ⟨hout _ x hx, hout _ x hx⟩)
      (fun w v e => (hα i₀ w v e).2) hax fun x => ⟨hline 1 x, hline (-1) x⟩
  · rw [hb, hbb, hu]

end FurtherProofs.KuperbergFramed
