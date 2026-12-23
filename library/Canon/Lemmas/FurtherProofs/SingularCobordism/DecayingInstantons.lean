/-
Instantons over a cobordism of links are of class `L²_k`, after a gauge transformation.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.DecayingOperator
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.ExactLimits
import Canon.Lemmas.FurtherProofs.SingularCobordism.DecayingSolutions
import Canon.Lemmas.FurtherProofs.SingularCobordism.Gauge
import Canon.Lemmas.FurtherProofs.SingularCobordism.Instantons
import Canon.Lemmas.FurtherProofs.SingularCobordism.SmoothForms
import Canon.Lemmas.FurtherProofs.SingularCobordism.SobolevSolutions

/-!
# Instantons over a cobordism are of class `L²_k`

A gauge transformation carries a smooth instanton over a cobordism of links to one which converges
exponentially to its limits, with all derivatives.  This is a solution of class `L²_k` for all
`k ≥ 3`.

## Main results

* `SingularInstanton.CobordismData.IsOverOrbifold.exists_mem_sobolevSolutions`: data over an
  orbifold.
* `SingularInstanton.CobordismData.IsInstanton.exists_mem_sobolevSolutions`: **tame data.**
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set SingularInstanton MeasureTheory Filter
open Metric (sphere)
open FurtherProofs.InstantonKnot (IsSmoothOver component readPath)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {Z : Set (ℝ × ℍ[ℝ])}
  {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {T : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4} {F : QuaternionBundle T}
  {N₁ N₀ : SliceDatum (𝓡 3)} {W : F.Cobordism (fun _ : Fin 1 => N₁) fun _ : Fin 1 => N₀}
  {R : Gram4} {R₁ R₀ : Gram} {M₁ M₀ β₁ β₀ : Form} {r₁ : N₁.Slice → ℍ[ℝ]} {r₀ : N₀.Slice → ℍ[ℝ]}
  {n₁ n₀ : ℕ}
  {Γ₁ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
  {Γ₀ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {a₁ : AuxData Γ₁ M₁}
  {a₀ : AuxData Γ₀ M₀} {c : CobordismData Z a₁ a₀} {S₁ : SliceTerm N₁.bundle}
  {S₀ : SliceTerm N₀.bundle} {A : PairPath}

/-- The one-forms over the complement of smooth forms with compact support over the orbifold. -/
private theorem ofPath_mem_smoothForms (h : c.IsOverOrbifold W R R₁ R₀ r₁ r₀ S₁ S₀)
    {b : ConeManifold D → FormSpace} (hb : F.IsConnection b) (hbc : HasCompactSupport b) :
    ofPath c.complement R (fun q : ConeManifold D => (q.1, toQuaternion q.2)) b ∈
      c.smoothForms := by
  refine ⟨h.isStructureOf.isOrbifoldForm h.isCobordism (fun t x hx => hx.2.1) hb fun q hq =>
    (h.isCobordism.readPath_ofPath hq).symm, h.isCobordism.isSmoothSection_ofPath hb, ?_⟩
  obtain ⟨L, hL⟩ := (hbc.isCompact.image (continuous_fst (X := ℝ)
    (Y := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))).isBounded.exists_norm_le
  refine ⟨L, fun t ht => ?_⟩
  have h1 (x : ℍ[ℝ]) (hx : x ∈ c.complement t) (ν : Fin 4) : component (ofPath c.complement R
      (fun q : ConeManifold D => (q.1, toQuaternion q.2)) b) ν t x = 0 := by
    obtain ⟨q, hq⟩ := h.isCobordism.mem_range hx
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hq
    refine (h.isCobordism.component_ofPath (a := b) (x := q) hx ν).trans ?_
    have h2 : b q = 0 := image_eq_zero_of_notMem_tsupport fun h2 =>
      absurd (hL _ ⟨q, h2, rfl⟩) (not_le.2 ht)
    simp [h2]
  refine Prod.ext (funext fun x => ?_) (funext fun k => funext fun x => ?_)
  · by_cases hx : x ∈ c.complement t
    · exact h1 x hx 0
    · exact indicator_of_notMem hx _
  · by_cases hx : x ∈ c.complement t
    · exact h1 x hx k.succ
    · exact indicator_of_notMem hx _

variable [MeasurableSpace (ConeManifold D)] [BorelSpace (ConeManifold D)] [ConnectedSpace N₁.Slice]
  [ConnectedSpace N₀.Slice] [CompactSpace (OrbifoldSpace.Cover (𝓡 3) N₁.Slice)]
  [CompactSpace (OrbifoldSpace.Cover (𝓡 3) N₀.Slice)]

/-- **Instantons over a cobordism of links** are of class `L²_k` for all `k ≥ 3`, after a gauge
transformation. -/
theorem _root_.SingularInstanton.CobordismData.IsOverOrbifold.exists_mem_sobolevSolutions
    (h : c.IsOverOrbifold W R R₁ R₀ r₁ r₀ S₁ S₀)
    (hβ₁ : β₁ ∈ criticalSet Γ₁.complement a₁.metric M₁ a₁.perturbation)
    (hβ₀ : β₀ ∈ criticalSet Γ₀.complement a₀.metric M₀ a₀.perturbation)
    (hA : c.IsInstanton β₁ β₀ A) :
    ∃ A' ∈ cobordismGaugeOrbit c.complement A, ∀ k, 3 ≤ k → A' ∈ c.sobolevSolutions β₁ β₀ k := by
  have hc (e : Fin 1 ⊕ Fin 1) :
      ConnectedSpace (Sum.elim (fun _ : Fin 1 => N₁) (fun _ : Fin 1 => N₀) e).Slice := by
    rcases e with e | e <;> assumption
  have hcc (e : Fin 1 ⊕ Fin 1) : CompactSpace (OrbifoldSpace.Cover (𝓡 3)
      (Sum.elim (fun _ : Fin 1 => N₁) (fun _ : Fin 1 => N₀) e).Slice) := by
    rcases e with e | e <;> assumption
  have hN (e : Fin 1 ⊕ Fin 1) :
      (Sum.elim (fun _ : Fin 1 => N₁) (fun _ : Fin 1 => N₀) e).term.IsRegular := by
    rcases e with e | e
    · exact h.isSphere₁.isRegular h.isTermOf₁ fun β hβ => (a₁.isAdmissible.1 β hβ).1
    · exact h.isSphere₀.isRegular h.isTermOf₀ fun β hβ => (a₀.isAdmissible.1 β hβ).1
  obtain ⟨Q, hQ, hQW⟩ := h.isCobordism.exists_preservesDecay h.isSphere₁ h.isSphere₀ h.isReadAt₁
    h.isReadAt₀ (fun t ht x hx => (c.model_ends.1 t ht.le x hx).2)
    (fun t ht x hx => (c.model_ends.2 t (le_of_lt ht) x hx).2) h.isTermOf₁ h.isTermOf₀
    h.isTermOf_secondary₁ h.isTermOf_secondary₀
  obtain ⟨b, hb, hbB, e₁, e₀⟩ := h.isCobordism.exists_isConnection_reference h.isSphere₁
    h.isSphere₀ h.isReadAt₁ h.isReadAt₀ hβ₁.1 hβ₀.1
  obtain ⟨a, ha, haA, hs, X₁, X₀, hX₁, hX₀, hn⟩ := hA.exists_isSolution h.isStructureOf
    h.isCobordism h.isSphere₁ h.isSphere₀ h.isReadAt₁ h.isReadAt₀ h.isTermOf₁ h.isTermOf₀ hβ₁ hβ₀
  have hs := hs Q.toFun hQ (Q.isSmooth ha.1)
  obtain ⟨g, hg, A₁, hA₁, hA₁B, δ, hδ, hd⟩ := W.exists_orderSize_sub_le_exp_of_mem_near hN
    hs.isConnection hn fun e => (hQW.exists_isSliceTermAfter e).imp fun R hR =>
      hR.isSolutionAfter hs
  have hgs := Perturbation.isSolution_gaugeTransform hs hg
  refine ⟨_, (h.isCobordism.isGaugeEquivalent_iff ha.1 hgs.isConnection haA
    (h.isCobordism.eq_readPath_ofPath _)).1 ⟨g, hg, rfl⟩, fun k hk => ?_⟩
  refine h.isCobordism.mem_sobolevSolutions W hQ hb.1 hbB ⟨1, fun e y s t hs ht => ?_⟩ hgs
    (h.isCobordism.eq_readPath_ofPath _) ⟨hgs.isConnection.sub hb.1, δ, hδ, fun m => ?_⟩
    (fun w hw hwc => ofPath_mem_smoothForms h hw hwc) (fun u hu => ?_) hk
  · rcases e with e | e <;> obtain rfl := Subsingleton.elim e 0
    · have hs' : 1 < -1 * s := hs
      have ht' : 1 < -1 * t := ht
      exact (e₁ s (by linarith) y).trans (e₁ t (by linarith) y).symm
    · have hs' : 1 < 1 * s := hs
      have ht' : 1 < 1 * t := ht
      exact (e₀ s (by linarith) y).trans (e₀ t (by linarith) y).symm
  · obtain ⟨C, hC⟩ := hd m
    exact h.isCobordism.exists_orderSize_sub_le h.isReadAt₁ h.isReadAt₀ hgs.isConnection hA₁
      (fun t y ht => (hA₁B (.inl 0) t y ht).trans (congrArg (fun B => liftForm (B y)) hX₁))
      (fun t y ht => (hA₁B (.inr 0) t y ht).trans (congrArg (fun B => liftForm (B y)) hX₀)) hδ hb.1
      hbB (fun t ht => by
        simp [reference, Real.smoothTransition.one_of_one_le (show 1 ≤ -t by linarith),
          Real.smoothTransition.zero_of_nonpos (show t - 1 ≤ 0 by linarith)])
      (fun t ht => by
        simp [reference, Real.smoothTransition.one_of_one_le (show 1 ≤ t - 1 by linarith),
          Real.smoothTransition.zero_of_nonpos (show -t ≤ 0 by linarith)]) hC
  · have hs' (μ : Fin 4) : IsSmoothOver c.complement (component u μ) :=
      μ.cases hu.2.1.1 hu.2.1.2.1
    obtain ⟨w, hw, hwu⟩ := h.isStructureOf.exists_isConnection h.isCobordism
      (fun t x hx => hx.2.1) hu.1 hs'
    exact ⟨w, hw, hasCompactSupport_of_eq_zero h.isCobordism hu.2.2 hw hwu, hwu⟩

end FurtherProofs.Orbifold

namespace SingularInstanton.CobordismData

open FurtherProofs.Orbifold

/-- **Instantons over a cobordism of links** with tame data are of class `L²_k` for `k ≥ 3`, after a
gauge transformation. -/
theorem IsInstanton.exists_mem_sobolevSolutions {n₁ n₀ : ℕ}
    {Γ₁ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
    {Γ₀ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {M₁ M₀ β₁ β₀ : Form}
    {a₁ : AuxData Γ₁ M₁} {a₀ : AuxData Γ₀ M₀} {S : Set (ℝ × ℍ[ℝ])} {A : PairPath}
    {c : CobordismData S a₁ a₀} (hA : c.IsInstanton β₁ β₀ A)
    (hs₁ : IsTame Γ₁.complement a₁.metric M₁ c.secondary₁)
    (hs₀ : IsTame Γ₀.complement a₀.metric M₀ c.secondary₀)
    (ha₁ : IsTame Γ₁.complement a₁.metric M₁ a₁.perturbation)
    (ha₀ : IsTame Γ₀.complement a₀.metric M₀ a₀.perturbation)
    (hβ₁ : β₁ ∈ criticalSet Γ₁.complement a₁.metric M₁ a₁.perturbation)
    (hβ₀ : β₀ ∈ criticalSet Γ₀.complement a₀.metric M₀ a₀.perturbation) :
    ∃ A' ∈ cobordismGaugeOrbit c.complement A, ∀ k, 3 ≤ k → A' ∈ c.sobolevSolutions β₁ β₀ k := by
  obtain ⟨D, T, F, N₁, N₀, _, _, _, _, W, R, R₁, R₀, r₁, r₀, S₁, S₀, h⟩ :=
    c.exists_isOverOrbifold hs₁ hs₀ ha₁ ha₀
  borelize (ConeManifold D)
  exact h.exists_mem_sobolevSolutions hβ₁ hβ₀ hA

end SingularInstanton.CobordismData
