/-
The orientations of the connections of tame auxiliary data.
-/
import Canon.Lemmas.InstantonFloer.SobolevSections.Orientations
import Canon.Lemmas.FurtherNotions.InstantonSigns.SphereDatum
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.WeightedLabels
import Canon.Lemmas.FurtherProofs.SingularForms.UnitField
import Canon.Lemmas.FurtherProofs.SingularSigns.LineFramings
import Canon.Lemmas.FurtherProofs.SingularSigns.Spaces
import Canon.Lemmas.FurtherProofs.SingularSigns.TransitionLines

/-!
# The two orientations of a connection

For tame auxiliary data of a link with an arc the operators that orient a connection have framings,
and two framings have one and the same relative sign for all small weights.  So a connection has
exactly two orientations.

## Main results

* `FurtherProofs.Orbifold.WeightedSpaces.IsLine.hasSigns`: operators over the cylinder on an
  orbifold.
* `SingularInstanton.AuxData.hasSigns_endOperator`: the operators that orient a connection.
* `SingularInstanton.AuxData.ncard_endOrientations`: **two orientations**.
-/

open scoped Manifold Quaternion RealInnerProductSpace BoundedContinuousFunction Topology
open Filter SingularInstanton

/-- Paths of bounded functions between two points of a normed space. -/
private theorem exists_pathBetween {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (x y : X)
    {s : ℝ → ℝ} (hs : Continuous s) (hs' : ∀ t, s t ∈ Set.Icc 0 1) {s₀ s₁ : ℝ}
    (h₀ : Tendsto s atBot (𝓝 s₀)) (h₁ : Tendsto s atTop (𝓝 s₁)) :
    ∃ c : ℝ →ᵇ X, (∀ t, c t = (1 - s t) • x + s t • y) ∧
      Tendsto c atBot (𝓝 ((1 - s₀) • x + s₀ • y)) ∧
        Tendsto c atTop (𝓝 ((1 - s₁) • x + s₁ • y)) := by
  have hl : Continuous fun r : ℝ => (1 - r) • x + r • y := by fun_prop
  exact ⟨(BoundedContinuousFunction.mkOfCompact ⟨fun r : Set.Icc (0 : ℝ) 1 =>
      (1 - (r : ℝ)) • x + (r : ℝ) • y, hl.comp continuous_subtype_val⟩).compContinuous
        ⟨fun t => ⟨s t, hs' t⟩, hs.subtype_mk hs'⟩, fun _ => rfl, (hl.tendsto s₀).comp h₀,
    (hl.tendsto s₁).comp h₁⟩

/-- Symmetric operators between two symmetric operators. -/
private theorem inner_between {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {A B : X →L[ℝ] X} (hA : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) (hB : ∀ x y, ⟪B x, y⟫ = ⟪x, B y⟫) (r : ℝ)
    (x y : X) : ⟪((1 - r) • A + r • B) x, y⟫ = ⟪x, ((1 - r) • A + r • B) y⟫ := by
  simp [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hA, hB]

namespace FurtherProofs.Orbifold.WeightedSpaces.IsLine

set_option maxSynthPendingDepth 3

/-- **Framings have relative signs.** -/
theorem hasSigns {N : SliceDatum (𝓡 3)} {V : Set ℍ[ℝ]} {G : Gram} {𝒮 : WeightedSpaces N V G}
    {D : PairPath → PairPath} {c : ℝ →ᵇ N.ZeroTerm} {c₀ c₁ : N.ZeroTerm} (hD : 𝒮.IsLine D c)
    (h₀ : Tendsto c atBot (𝓝 c₀)) (h₁ : Tendsto c atTop (𝓝 c₁))
    (hc₀ : ∀ x y, ⟪c₀ x, y⟫ = ⟪x, c₀ y⟫) (hc₁ : ∀ x y, ⟪c₁ x, y⟫ = ⟪x, c₁ y⟫) :
    (cylinderData V G).HasSigns D ∧ ∃ b, (cylinderData V G).IsFraming D b := by
  obtain ⟨σ, hσ⟩ := SliceDatum.exists_areSmallSigns hc₀ hc₁
  refine ⟨⟨.of_forall fun ε => ⟨⟨_, (hD.domain_eq ε).symm, (hD.realises ε).isLinearMap⟩,
    _, 𝒮.coe_values ε⟩, fun hb hb' => ?_⟩, hD.exists_isFraming hσ h₀ h₁⟩
  obtain ⟨s, -, hs⟩ := hD.exists_hasSign hσ h₀ h₁ hb
  obtain ⟨s', -, hs'⟩ := hD.exists_hasSign hσ h₀ h₁ hb'
  exact ⟨_, hD.hasRelSign hσ h₀ h₁ hb.1 hb'.1 hs hs'⟩

end FurtherProofs.Orbifold.WeightedSpaces.IsLine

namespace SingularInstanton

open FurtherProofs.Orbifold

variable {n : ℕ} {Γ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {M B : Form}

set_option maxSynthPendingDepth 3 in
/-- The operators `d/dt + K^{s(t)}_B` have framings with relative signs, if the function `s` has
limits at both ends. -/
theorem IsTame.hasSigns_transitionOperator {G : Gram} {f : Form → ℝ}
    (hf : IsTame Γ.complement G M f) (hG : IsOrbifoldMetric Γ G) (hM : IsSingularModel Γ M)
    (J : TangentField Γ.link) (hB : B ∈ configurationSpace Γ.complement G M) {s : ℝ → ℝ}
    (hs : Continuous s) (hs' : ∀ t, s t ∈ Set.Icc 0 1) {s₀ s₁ : ℝ} (h₀ : Tendsto s atBot (𝓝 s₀))
    (h₁ : Tendsto s atTop (𝓝 s₁)) :
    let D := transitionOperator Γ.complement G f (unitField G J.toFun) (fun _ => B) s
    (cylinderData Γ.complement G).HasSigns D ∧
      ∃ b, (cylinderData Γ.complement G).IsFraming D b := by
  obtain ⟨N, R, r, v, -, _, h, hT, -, hv⟩ := hf.exists_sliceDatum hG hM J
  obtain ⟨𝒮, h𝒮⟩ := h.exists_weightedSpaces
  have hc := h.isConnection_toForm hB
  have hi := N.term.inner_limitTerm hc
  obtain ⟨c, hc', hc₀, hc₁⟩ :=
    exists_pathBetween (N.term.limitTerm hc) (v.complexPart (N.term.limitTerm hc)) hs hs' h₀ h₁
  exact (h𝒮.isLine_transitionOperator h hT (h.isReading.smoothOn_unitField (fun x hx =>
    mem_sphere_zero_iff_norm.2 hx.1) J) hv (fun _ => hB) hc.path hs hc').hasSigns hc₀ hc₁
      (inner_between hi (v.inner_complexPart hi) s₀) (inner_between hi (v.inner_complexPart hi) s₁)

/-- **The operators that orient a connection** have framings with relative signs. -/
theorem AuxData.hasSigns_endOperator (a : AuxData Γ M)
    (ha : IsTame Γ.complement a.metric M a.perturbation) (J : TangentField Γ.link)
    (hB : B ∈ configurationSpace Γ.complement a.metric M) :
    let D := endOperator Γ.complement a.metric a.perturbation (unitField a.metric J.toFun) B
    (cylinderData Γ.complement a.metric).HasSigns D ∧
      ∃ b, (cylinderData Γ.complement a.metric).IsFraming D b :=
  ha.hasSigns_transitionOperator a.isAdmissible.2.2.1 a.isSingularModel J hB
    (Real.smoothTransition.continuous.comp continuous_neg)
    (fun _ => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩)
    (tendsto_const_nhds.congr' <| (eventually_le_atBot (-1)).mono fun _ ht =>
      (Real.smoothTransition.one_of_one_le (le_neg_of_le_neg ht)).symm)
    (tendsto_const_nhds.congr' <| (eventually_ge_atTop 0).mono fun _ ht =>
      (Real.smoothTransition.zero_of_nonpos (neg_nonpos.2 ht)).symm)

/-- **A critical point and the base point have exactly two orientations.** -/
theorem AuxData.ncard_endOrientations (a : AuxData Γ M)
    (ha : IsTame Γ.complement a.metric M a.perturbation) (J : TangentField Γ.link)
    (hB : B ∈ configurationSpace Γ.complement a.metric M)
    (h : B ∈ criticalSet Γ.complement a.metric M a.perturbation ∨
      ∀ i, Set.EqOn (B i) (a.basepoint i) Γ.complement) : (endOrientations a J B).ncard = 2 := by
  obtain ⟨hs, b, hb⟩ := a.hasSigns_endOperator ha J hB
  rw [endOrientations, Set.sep_eq_self_iff_mem_true.2 fun _ _ => h]
  exact hs.ncard_orientations hb

end SingularInstanton
