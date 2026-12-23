/-
The place of a spiral at the base point of an upper circle.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Spiral.LooseFan

/-!
# The place of a spiral

At the base point of an upper circle of a framed Heegaard diagram there is room for a spiral of the
framing, off the lower circles, the other upper circles and the ball around the singular point of
the combing.  The framed diagram stays one, and the rotation and the twist along the circle change
by one after the base point.

## Main results

* `FurtherProofs.KuperbergFramed.IsSpiralPlace`: the place of the spiral.
* `FurtherProofs.KuperbergFramed.eventually_isSpiralPlace`: small places exist.
* `FurtherProofs.KuperbergFramed.IsSpiralPlace.isCombed`: the diagram framed by the spiral.
-/

open Set Filter Module Topology Kuperberg Manifold Manifold3.KKT TranslationFilling
open scoped Manifold ContDiff Topology Quaternion Real

noncomputable section

namespace FurtherProofs.KuperbergFramed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- In the chart `χ` at the base point of the upper circle `β j₀` there is room for a spiral of
size `r`, off the other circles and the unit ball of the chart `χ'`. -/
structure IsSpiralPlace (o : Manifold.Orientation (𝓡 3) M)
    (F : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p) (h : M → ℝ) {g : ℕ}
    (α β : Fin g → Circle → M) (χ' : VecThree → M) (j₀ : Fin g) (χ : VecThree → M) (r : ℝ) :
    Prop where
  chart : IsSurfaceChart o h χ
  base : χ 0 = β j₀ 1
  field : IsNormalField (fun y => unitNormal F h (χ y)) r
  winding : HasWinding (fun z => lastTwo (unitNormal F h (χ (planePoint (r * z))))) (-1)
  lower : ∀ i z, α i z ∉ χ '' Metric.closedBall 0 (12 * r)
  upper : ∀ j ≠ j₀, ∀ z, β j z ∉ χ '' Metric.closedBall 0 (12 * r)
  ball : ∀ v, ‖v‖ ≤ 1 → χ' v ∉ χ '' Metric.closedBall 0 (12 * r)

variable {o : Manifold.Orientation (𝓡 3) M} {F : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {h : M → ℝ} {g : ℕ} {α β : Fin g → Circle → M} {χ χ' : VecThree → M} {j₀ : Fin g} {r δ : ℝ}
  {σ : ℤ}

/-- The winding of the unit normal near a base point. -/
theorem eventually_hasWinding_unitNormal {w : ℤ} (hF : Manifold.IsFraming o F)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hχ : IsZeroChart o F h χ w)
    (hz : IsCombingZero F h (χ 0)) (h0 : 0 < frameGradient F h (χ 0) 0) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      HasWinding (fun z => lastTwo (unitNormal F h (χ (planePoint (r * z))))) w := by
  filter_upwards [eventually_hasWinding_frameGradient hF hh hχ hz h0] with r hr
  refine (hr.pos_mul (c := fun z => ‖gradVec F h (χ (planePoint (r * z)))‖⁻¹)
    fun z _ => inv_nonneg.2 (norm_nonneg _)).congr fun z _ => ?_
  apply Complex.ext <;> simp [lastTwo, unitNormal, gradVec_apply]

variable [T2Space M] {H₁ H₂ : Set M} {θl : Fin g → ℝ} {ϑl ψl : Fin g → ℝ → ℝ} {θu : Fin g → ℝ}
  {ϑu ψu : Fin g → ℝ → ℝ}

/-- The base point of an upper circle is not on a lower one. -/
theorem IsCombed.upper_base_ne (hC : IsCombed o F H₁ H₂ α β h θl ϑl ψl θu ϑu ψu) (j : Fin g)
    (i : Fin g) (z : Circle) : α i z ≠ β j 1 := fun hz => by
  obtain ⟨-, -, ⟨-, -, -, -, -, -, -, -, -, hg1, hg2, hg0⟩, -⟩ := hC.upper j
  obtain ⟨-, -, ⟨-, -, -, hang, -, -, -, -, -, -, -, hl0⟩, -⟩ := hC.lower i
  rw [← hz] at hg1 hg2 hg0
  obtain ⟨s, rfl⟩ := Circle.exp_surjective z
  obtain ⟨τ, hτ, hτs⟩ := Circle.periodic_exp.exists_mem_Ico₀ Real.two_pi_pos s
  rw [hτs] at hg1 hg2 hg0
  rcases hτ.1.eq_or_lt with rfl | h0
  · rw [Circle.exp_zero] at hg0
    linarith
  · exact (hang τ ⟨h0, hτ.2⟩).2.ne_zero (Prod.ext hg1 hg2)

/-- **There is room for small spirals** at the base point of an upper circle. -/
theorem eventually_isSpiralPlace (hC : IsCombed o F H₁ H₂ α β h θl ϑl ψl θu ϑu ψu)
    (hχ' : Continuous χ') (hoff : ∀ v, ‖v‖ ≤ 1 → ∀ (j : Fin g) (z : Circle), χ' v ≠ β j z)
    (j₀ : Fin g) : ∃ χ, ∀ᶠ r in 𝓝[>] 0, IsSpiralPlace o F h α β χ' j₀ χ r := by
  obtain ⟨-, -, ⟨-, -, -, -, -, -, -, -, -, hg1, hg2, hg0⟩, -, χ, hχ, hχ0⟩ := hC.upper j₀
  rw [one_mul] at hg0
  rw [← hχ0] at hg1 hg2 hg0
  have hα : ∀ i, ∀ᶠ p in 𝓝 (χ 0), p ∉ range (α i) := fun i => by
    have h1 := isCompact_range (hC.isHeegaardDiagram.lower_isEmbedding i).continuous
    refine h1.isClosed.isOpen_compl.eventually_mem ?_
    rintro ⟨z, hz⟩
    exact hC.upper_base_ne j₀ i z (hz.trans hχ0)
  have hβ : ∀ j, ∀ᶠ p in 𝓝 (χ 0), j ≠ j₀ → p ∉ range (β j) := fun j => by
    have h1 := isCompact_range (hC.isHeegaardDiagram.upper_isEmbedding j).continuous
    by_cases hj : j = j₀
    · exact Eventually.of_forall fun _ h => absurd hj h
    refine (h1.isClosed.isOpen_compl.eventually_mem fun h2 => ?_).mono fun _ hp _ => hp
    rw [hχ0] at h2
    exact disjoint_left.1 (hC.isHeegaardDiagram.upper_disjoint hj) h2 ⟨1, rfl⟩
  have hball : ∀ᶠ p in 𝓝 (χ 0), p ∉ χ' '' Metric.closedBall 0 1 := by
    refine ((isCompact_closedBall _ _).image hχ').isClosed.isOpen_compl.eventually_mem ?_
    rintro ⟨v, hv, hv0⟩
    exact hoff v (mem_closedBall_zero_iff.1 hv) j₀ 1 (hv0.trans hχ0)
  refine ⟨χ, ?_⟩
  filter_upwards [eventually_isNormalField hC.isFraming hC.contMDiff hχ hg0,
    eventually_hasWinding_unitNormal hC.isFraming hC.contMDiff hχ ⟨hg1, hg2⟩ hg0,
    eventually_image_closedBall_subset hχ.1.1.continuous ((eventually_all.2 hα).and
      ((eventually_all.2 hβ).and hball))] with r h1 h2 h3
  exact ⟨hχ.1, hχ0, h1, h2, fun i z hz => (h3 hz).1 i ⟨z, rfl⟩,
    fun j hj z hz => (h3 hz).2.1 j hj ⟨z, rfl⟩,
    fun v hv hz => (h3 hz).2.2 ⟨v, mem_closedBall_zero_iff.2 hv, rfl⟩⟩

namespace IsSpiralPlace

omit [T2Space M] in
/-- Away from the base point the framing does not change. -/
theorem spiralFrame_eq (hP : IsSpiralPlace o F h α β χ' j₀ χ r) (hδ : 0 < δ) (hδ1 : δ ≤ 1) {p : M}
    (hp : p ∉ χ '' Metric.closedBall 0 (12 * r)) : spiralFrame F h χ r δ σ p = F p :=
  spiralFrame_eq_self hP.chart hP.field hδ fun h1 => hp (spiralShell_subset hP.field.pos hδ1 h1)

/-- Away from the base point nothing is turned. -/
theorem spiralAmount_eq (hP : IsSpiralPlace o F h α β χ' j₀ χ r) {p : M}
    (hp : p ∉ χ '' Metric.closedBall 0 (12 * r)) : spiralAmount χ r p = 0 :=
  image_eq_zero_of_notMem_tsupport fun h1 => hp (image_mono
    (Metric.closedBall_subset_closedBall (by linarith [hP.field.pos]))
    (tsupport_spiralAmount_subset hP.chart hP.field.pos h1))

/-- **The number of the framing with a spiral.** -/
theorem hasFramingNumber [CompactSpace M] (hP : IsSpiralPlace o F h α β χ' j₀ χ r) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hσ : σ = 1 ∨ σ = -1) {p : ℝ} (hp : HasFramingNumber o F p) :
    HasFramingNumber o (spiralFrame F h χ r δ σ) (p - 4 * σ) := by
  have h1 := hp.spiral hP.chart hP.field hδ hδ1 hσ hP.winding
  have h2 : p - 4 * σ = p + 4 * (σ * (-1 : ℤ)) := by
    push_cast
    ring
  rw [h2]
  exact h1

/-- **The diagram framed by the spiral.** After the base point of the circle of the spiral the
rotation and the twist along this circle change by one. -/
theorem isCombed (hP : IsSpiralPlace o F h α β χ' j₀ χ r) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hC : IsCombed o F H₁ H₂ α β h θl ϑl ψl θu ϑu ψu) :
    IsCombed o (spiralFrame F h χ r δ σ) H₁ H₂ α β h θl ϑl ψl θu
      (fun j s => ϑu j s - σ * spiralAmount χ r (β j (Circle.exp s)) +
        (Pi.single j₀ σ : Fin g → ℤ) j)
      (fun j s => ψu j s - σ * spiralAmount χ r (β j (Circle.exp s)) +
        (Pi.single j₀ σ : Fin g → ℤ) j) := by
  have h1 := hC.of_screw (a := fun p => σ * spiralAmount χ r p) (k := 0) (l := Pi.single j₀ σ)
    (isFraming_spiralFrame (σ := σ) hP.chart hP.field hδ hC.isFraming hδ1)
    (continuous_const.mul (continuous_spiralAmount hP.chart hP.field.pos))
    (fun p hp w => by rw [spiralFrame_apply hP.chart hP.field hδ, spiralQuat_eq_screw hP.chart
      hP.field hδ hp.le]) (fun i => by simp [hP.spiralAmount_eq (hP.lower i 1)]) fun j => ?_
  · simpa [hP.spiralAmount_eq (hP.lower _ _)] using h1
  · by_cases hj : j = j₀
    · subst hj
      simp [← hP.base, spiralAmount_zero hP.chart]
    · simp [hP.spiralAmount_eq (hP.upper j hj 1), hj]

end IsSpiralPlace

end FurtherProofs.KuperbergFramed

end
