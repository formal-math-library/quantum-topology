/-
The I-orientations of a cobordism of links with an arc are the orientations of a determinant line.
-/
import Canon.Lemmas.InstantonFloer.SobolevSections.DeterminantRays
import Canon.Lemmas.InstantonFloer.TangentFieldExists
import Canon.Lemmas.FurtherNotions.JoinedSigns.TameCobordisms
import Canon.Lemmas.FurtherProofs.SingularCobordism.SobolevDomain

/-!
# I-orientations and determinant lines

The I-orientations of a cobordism of links with an arc are the classes of framings of the linearised
operator of a connection between the base points.  For each small weight they are the orientations
of the determinant line of this operator between weighted Sobolev spaces.

## Main results

* `FurtherProofs.Orbifold.BordismSpaces.IsOperator.hasUniformSigns`: the relative signs of
  framings over a cobordism do not depend on the small weight.
* `SingularInstanton.CobordismData.existsUnique_orientations_equiv_ray`: **I-orientations** are
  orientations of the determinant line.
-/

open scoped Manifold Quaternion Topology TensorProduct
open Set SingularInstanton MeasureTheory Filter Module
open Metric (sphere)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold

open InstantonKnot (ImaginaryForm)

section Operators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X]
  [BorelSpace X] {T : MetricFrame I X 4} {F : QuaternionBundle T} {V : ℝ → Set ℍ[ℝ]} {G R : Gram4}
  {A₀ : PairPath} {r : X → ℝ × ℍ[ℝ]} {𝒮 : BordismSpaces F V G R r} [T2Space X]
  {N₁ N₀ : SliceDatum (𝓡 3)} {W : F.Cobordism (fun _ : Fin 1 => N₁) fun _ : Fin 1 => N₀}
  {c : Fin 1 ⊕ Fin 1 → ℝ} {D : PairPath → PairPath}
  {L : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume} {β₁ : N₁.ZeroTerm}
  {β₀ : N₀.ZeroTerm} {δ : F.WeightSigns}

/-- **The relative signs of framings** over a cobordism do not depend on the small weight. -/
theorem BordismSpaces.IsOperator.hasUniformSigns
    (hr : QuaternionBundle.Ends.IsClock W (fun x => (r x).1) c)
    (hD : 𝒮.IsOperator hr.isExponent D L) (h : IsCobordism V G A₀ R F r)
    (hL : F.IsDiracOver (fun x => (r x).1) L) (hLW : L ∈ W.operators β₁ β₀)
    (hδ : W.AreWeightSigns β₁ β₀ δ) : (cobordismSpaces V G).HasUniformSigns D := by
  obtain ⟨ε₁, hε₁, hi⟩ := exists_forall_mem_Ioc hδ.eventually_isInvertible
  obtain ⟨ε₂, hε₂, h2⟩ := hδ.exists_orientsMoving
  obtain ⟨K, h2⟩ := exists_orientsMoving_mono
    (𝒟 := fun ε => W.operators (N₁.weightedTerm β₁ ε) (N₀.weightedTerm β₀ ε))
    (Ioc_subset_Ioc_right (min_le_right ε₁ ε₂)) h2
  refine SobolevData.hasUniformSigns_of_signs (lt_min hε₁ hε₂) (R := fun ε b s =>
    (𝒮.realisation ε).HasSign (F.withWeight (hr.isExponent.const_mul ε) L) (δ ε) (classBorder b) s)
    (fun {b ε} hb hε hf => ?_) fun {b b' s s' ε} hb hb' hε hs hs' => ?_
  · rw [hD.domain_eq, ← 𝒮.coe_values] at hf
    have h4 (ε') (hε' : ε' ∈ Ioc 0 (min ε₁ ε₂)) :=
      QuaternionBundle.Cobordism.isFraming_of_isFraming hr hLW ordConnected_Ioc hL
        (fun ε hε => hi ε ⟨hε.1, hε.2.trans (min_le_left _ _)⟩) (fun ε _ => hD.realises ε)
          (BordismSpaces.isBoundedBorder h hb) hε hε' hf
    obtain ⟨s, -, hs⟩ := exists_hasSign_of_isFraming (hD.realises ε) (h2.isOperatorClass ⟨ε, hε⟩)
      (h2.orients ⟨ε, hε⟩) (QuaternionBundle.Cobordism.withWeight_mem hr hLW ε) hf
    refine ⟨s, fun ε' hε' => ⟨QuaternionBundle.Cobordism.hasSign_of_hasSign hr hLW ordConnected_Ioc
      ⟨K, h2⟩ (fun ε _ => hD.realises ε) (fun ε _ => 𝒮.surjective_emb ε)
        (BordismSpaces.isBoundedBorder h hb) h4 hε hε' hs, ?_⟩⟩
    rw [hD.domain_eq, ← 𝒮.coe_values]
    exact h4 ε' hε'
  · rw [hD.domain_eq, ← 𝒮.coe_values]
    exact hs.relSign_eq hs' (hD.realises ε) (h2.orients ⟨ε, hε⟩)
      (QuaternionBundle.Cobordism.withWeight_mem hr hLW ε)
      (BordismSpaces.isBoundedBorder (𝒮 := 𝒮) h hb).form_mem
      (BordismSpaces.isBoundedBorder (𝒮 := 𝒮) h hb').form_mem

omit [T2Space X] in
/-- **The domain** of an operator over a cobordism is the Sobolev space `exp(-ε t) L²₁`. -/
theorem IsCobordism.domain_eq (h : IsCobordism V G A₀ R F r)
    (hr : QuaternionBundle.Ends.IsClock W (fun x => (r x).1) c)
    (hL : F.IsDiracOver (fun x => (r x).1) L) (hD : IsReadAs F V G R r D L) (ε : ℝ) :
    (cobordismSpaces V G).domain D ε = (cobordismSpaces V G).sobolevSpace G A₀ ε := by
  obtain ⟨B, hB, rfl⟩ := hL
  obtain ⟨K, hK⟩ := W.isEndSystem.exists_isCurvatureBound fun k =>
    (W.toEnd k).isSliceBundle_imaginaryForms
  obtain ⟨A, hA⟩ := h.exists_formSpace ε
  obtain ⟨A', hA'⟩ := h.exists_valueSpace ε
  exact h.domain_eq_sobolevSpace hr.isExponent hA (h.isClosure hr.isExponent hK hA hA' hB hD)

end Operators

end FurtherProofs.Orbifold

namespace SingularInstanton.CobordismData

open FurtherProofs.Orbifold
open OrbifoldSpace (Cover)

variable {n₁ n₀ : ℕ} {Γ₁ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
  {Γ₀ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {M₁ M₀ : Form} {a₁ : AuxData Γ₁ M₁}
  {a₀ : AuxData Γ₀ M₀} {S : Set (ℝ × ℍ[ℝ])}

/-- Framings of the operator of the connection between the base points. -/
private theorem IsReadOver.framings_baseConnection {J₁ : TangentField Γ₁.link}
    {J₀ : TangentField Γ₀.link}
    {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {T : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4} {F : QuaternionBundle T}
    [MeasurableSpace (ConeManifold D)] [BorelSpace (ConeManifold D)] {N₁ N₀ : SliceDatum (𝓡 3)}
    [CompactSpace (Cover (𝓡 3) N₁.Slice)] [CompactSpace (Cover (𝓡 3) N₀.Slice)]
    {W : F.Cobordism (fun _ : Fin 1 => N₁) fun _ : Fin 1 => N₀} {R : Gram4} {R₁ R₀ : Gram}
    {r₁ : N₁.Slice → ℍ[ℝ]} {r₀ : N₀.Slice → ℍ[ℝ]} {v₁ : N₁.UnitForm} {v₀ : N₀.UnitForm}
    {𝒮₁ : WeightedSpaces N₁ Γ₁.complement a₁.metric}
    {𝒮₀ : WeightedSpaces N₀ Γ₀.complement a₀.metric} {Q : Family F Unit} {c : CobordismData S a₁ a₀}
    (h : c.IsReadOver J₁ J₀ W R R₁ R₀ r₁ r₀ v₁ v₀ 𝒮₁ 𝒮₀ Q) :
    let S := cobordismSpaces c.complement c.metric
    let D := cobordismOperator c.complement c.metric c.perturbation c.baseConnection
    S.HasUniformSigns D ∧ S.HasSigns D ∧ (∃ b, S.IsFraming D b) ∧
      ∀ ε, S.domain D ε = S.sobolevSpace c.metric c.model ε := by
  intro S D
  have hr := h.isCobordism.isClock h.isReadAt_incoming h.isReadAt_outgoing
  obtain ⟨a, ha, hAa, hl⟩ := h.exists_isField_baseConnection
  obtain ⟨𝒮⟩ := h.isCobordism.nonempty_bordismSpaces
  have hL := h.isDiracOver_operator ha
  have hD := h.isReadAs_operator ha hAa
  have hop : 𝒮.IsOperator hr.isExponent D (Q.operator () a) := by
    obtain ⟨B, hB, e⟩ := hL
    have h1 := hD
    rw [e] at h1 ⊢
    exact 𝒮.isOperator h.isCobordism hr hB h1
  have h₁ := h.incoming.isSphere.isConnection_toForm a₁.isAdmissible.2.2.2.2.2.2
  have h₀ := h.outgoing.isSphere.isConnection_toForm a₀.isAdmissible.2.2.2.2.2.2
  obtain ⟨σ₁, hσ₁⟩ :=
    SliceDatum.exists_areSmallSigns (N₁.term.inner_limitTerm h₁) (N₁.term.inner_limitTerm h₁)
  obtain ⟨σ₀, hσ₀⟩ :=
    SliceDatum.exists_areSmallSigns (N₀.term.inner_limitTerm h₀) (N₀.term.inner_limitTerm h₀)
  obtain ⟨δ, -, hδ, -⟩ := QuaternionBundle.Cobordism.exists_areJoinedSigns W hσ₁ hσ₀
  have hLW := operator_mem_of_hasLimits h.isCylindrical h.metric_eq h₁ h₀ ha hl
  have hS := hop.areSigns hr h.isCobordism hL hLW hδ
  exact ⟨hop.hasUniformSigns hr h.isCobordism hL hLW hδ, hS.hasSigns,
    (hS.exists_isFraming isUnit_one).imp fun _ hb => hb.1, h.isCobordism.domain_eq hr hL hD⟩

/-- Framings over a cobordism of links with tame auxiliary data. -/
private theorem framings_of_isTame (c : CobordismData S a₁ a₀)
    (hs₁ : IsTame Γ₁.complement a₁.metric M₁ c.secondary₁)
    (hs₀ : IsTame Γ₀.complement a₀.metric M₀ c.secondary₀)
    (ha₁ : IsTame Γ₁.complement a₁.metric M₁ a₁.perturbation)
    (ha₀ : IsTame Γ₀.complement a₀.metric M₀ a₀.perturbation) :
    let S := cobordismSpaces c.complement c.metric
    let D := cobordismOperator c.complement c.metric c.perturbation c.baseConnection
    S.HasUniformSigns D ∧ S.HasSigns D ∧ (∃ b, S.IsFraming D b) ∧
      ∀ ε, S.domain D ε = S.sobolevSpace c.metric c.model ε := by
  obtain ⟨J₁⟩ := nonempty_tangentField Γ₁.link
  obtain ⟨J₀⟩ := nonempty_tangentField Γ₀.link
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ :=
    c.exists_isReadOver hs₁ hs₀ ha₁ ha₀ J₁ J₀
  exact h.framings_baseConnection

/-- **The I-orientations of a cobordism are the orientations of the determinant line**
`det (ker L) ⊗ (det (coker L))^*`, where `L : exp(-ε t) L²₁ → exp(-ε t) L²` is the linearised
operator of a connection between the base points, for a small weight `ε`.  There is only one such
bijection for which a framing in `o` gives `k₁ ∧ ⋯ ∧ kₚ ⊗ (c₁ ∧ ⋯ ∧ c_q)^*` when its equations are
on the kernel the coordinates for the basis `k` and its vectors represent the basis `c` of the
cokernel. -/
theorem existsUnique_orientations_equiv_ray (c : CobordismData S a₁ a₀)
    (hs₁ : IsTame Γ₁.complement a₁.metric M₁ c.secondary₁)
    (hs₀ : IsTame Γ₀.complement a₀.metric M₀ c.secondary₀)
    (ha₁ : IsTame Γ₁.complement a₁.metric M₁ a₁.perturbation)
    (ha₀ : IsTame Γ₀.complement a₀.metric M₀ a₀.perturbation) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ (E F : Submodule ℝ SectionClass) (L : E →ₗ[ℝ] F),
      (E : Set SectionClass) = (cobordismSpaces c.complement c.metric).sobolevSpace c.metric
        c.model ε ∧
      (F : Set SectionClass) = (cobordismSpaces c.complement c.metric).values ε ∧
      (∀ u, (L u : SectionClass) = (cobordismSpaces c.complement c.metric).extend
        (cobordismOperator c.complement c.metric c.perturbation c.baseConnection) ε u) ∧
      ∃! e : c.orientations ≃ Ray ℝ (detLine ℝ L.ker ⊗[ℝ] Dual ℝ (detLine ℝ (F ⧸ L.range))),
        ∀ o (k : Basis (Fin (finrank ℝ L.ker)) ℝ L.ker)
          (c : Basis (Fin (finrank ℝ (F ⧸ L.range))) ℝ (F ⧸ L.range)) ψ Q N,
          (⟨_, _, ψ, Q, N⟩ : Border PairPath PairPath) ∈ o.1 →
          (∀ i, Q (ofClass (k i : E)) = Pi.single i 1) →
          (∀ j, ∃ h, Submodule.Quotient.mk ⟨toClass (ψ j), h⟩ = c j) →
          ∀ (x : detLine ℝ L.ker) (φ : Dual ℝ (detLine ℝ (F ⧸ L.range))),
            x = exteriorPower.ιMulti ℝ _ k → φ (exteriorPower.ιMulti ℝ _ c) = 1 →
              ∃ h, e o = rayOfNeZero ℝ (x ⊗ₜ φ) h := by
  have h := framings_of_isTame c hs₁ hs₀ ha₁ ha₀
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine (h1.existsUnique_classes_equiv_ray h2 h3 rfl).mono fun ε => ?_
  rintro ⟨E, F, L, hE, he⟩
  exact ⟨E, F, L, hE.trans (h4 ε), he⟩

end SingularInstanton.CobordismData
