/-
Equations with insertions on unions of two halves along long necks are in general position.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Count.GeneralPosition
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.NearGlued
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.UnionPosition
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.NearRegular
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.RegularGauge

/-!
# General position on unions

Let the data on both halves of twisted spaces with long necks be in general position.  Then so are
the data on the whole spaces, since the solutions of the smallest index are near glued ones.

## Main definition

* `FurtherProofs.PropertyP.TwistedHalf.HasUnionIndex`: the index on the unions of two halves.

## Main result

* `FurtherProofs.PropertyP.TwistedHalf.IsGluingFamily.exists_forall_isInGeneralPosition`
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP.TwistedHalf

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [MeasurableSpace N]
  [BorelSpace N] [T2Space N] [CompactSpace N] [MulAction (Fin 2 → ℤˣ) N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}

/-- **The index on the unions** of the halves `L` and `R` along long necks: at connections of finite
energy without self-dual curvature far out it is twice the charge, less `a₁` and `a₂`. -/
def HasUnionIndex {f' : Fin 3 → (y : N) → TangentSpace J y} {A' : N → Matrix (Fin 4) (Fin 4) ℝ}
    (L : TwistedHalf f A c) (R : TwistedHalf f' A' c) (a₁ a₂ : ℝ) : Prop :=
  ∃ T₀, ∀ (X : TwistedSpace) (i : OpenPartialHomeomorph L.toPiece X)
    (k : OpenPartialHomeomorph R.toPiece X) (T : ℝ), T₀ ≤ T → L.IsUnion R X i k T → 0 < X.card →
    ∀ {P : Perturbation (I := 𝓡 4) X.frame pairTwist} {B : Fin 4 → X → ℍ[ℝ]}
      {D : TwistedJets (twistForm pairTwist) imaginaryForms X.isLocalFrameOn →L[ℝ]
        TwistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume X.frame)},
      P.HasCompactDomain → IsConnection (𝓡 4) pairTwist B → (∃ K, ∀ i x, ‖B i x‖ ≤ K) →
      Integrable (energyDensity X.isLocalFrameOn B) (frameVolume X.frame) →
      (∃ r, ∀ x, r ≤ X.time x → ∀ i, selfDualCurvature X.isLocalFrameOn B i x = 0) →
      IsLinearization X.isLocalFrameOn P B D →
        (D.toLinearMap.index : ℝ) = 2 * charge X.isLocalFrameOn B - a₁ - a₂

variable {hf : IsLocalFrameOn J E' ∞ f univ} {hf' : IsLocalFrameOn J E' ∞ (fun i y => -f i y) univ}
  {L : TwistedHalf f A c} {R : TwistedHalf (fun i y => -f i y) (fun y => -A y) c}
  [MeasurableSpace L.toPiece] [BorelSpace L.toPiece] [MeasurableSpace R.toPiece]
  [BorelSpace R.toPiece] {κ : Type*} {x : κ → Fin 3 → N → ℍ[ℝ]} {m : κ → ℝ} {V : Set N}
  {S : SliceTerm hf pairTwist} {ϑ : Type} [Fintype ϑ]
  {P₁ : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist}
  {P₂ : Perturbation (I := 𝓡 4) R.toPiece.frame pairTwist}
  {l : List (Place L.toPiece)} {l' : List (Place R.toPiece)} {a₁ a₂ : ℝ}
  {C₁ : Insertions L.toPiece.frame (Fin 2 → ℤˣ) (Fin l.length) ϑ ℂ}
  {C₂ : Insertions R.toPiece.frame (Fin 2 → ℤˣ) (Fin l'.length) ϑ ℂ}

/-- **General position on unions** along long necks. -/
theorem IsGluingFamily.exists_forall_isInGeneralPosition [Finite κ] {α : Type*} [Finite α]
    {ξ a : α → Fin 4 → L.toPiece → ℍ[ℝ]} {p : α → Fin l.length → L.toPiece}
    {η b : α → Fin 4 → R.toPiece → ℍ[ℝ]} {p' : α → Fin l'.length → R.toPiece}
    (h : L.IsGluingFamily R hf hf' x m a₁ a₂ P₁ P₂ C₁ C₂ ξ a p η b p') (hS : S.IsNeckSystem V x m)
    (hL : L.IsRegularData S V x m a₁ l P₁ C₁)
    (hR : R.IsRegularData (S.reverse hf') V (fun k => -x k) (fun k => -m k) a₂ l' P₂ C₂)
    (hqL : IsQuietHalf L.toPiece.isLocalFrameOn P₁ L.time L.neckTime L.endTime S x A L.neck)
    (hqR : IsQuietHalf R.toPiece.isLocalFrameOn P₂ R.time R.neckTime R.endTime (S.reverse hf')
      (fun k => -x k) (fun y => -A y) R.neck) (hi : L.HasUnionIndex R a₁ a₂) :
    ∃ T₀, ∀ (X : TwistedSpace) i k σ T P
      (C : Insertions X.frame (Fin 2 → ℤˣ) (Fin l.length ⊕ Fin l'.length) ϑ ℂ), T₀ ≤ T →
      L.IsUnion R X i k T → L.IsDataUnion R X i k σ T P₁ P₂ P C₁ C₂ C → 0 < X.card →
      (∃ r, ∀ x ∈ P.support, X.time x ≤ r) → IsInGeneralPosition X.isLocalFrameOn P C := by
  obtain ⟨K₀, K, c₀, δ, hδ, happ⟩ := hL.isCountData.exists_forall_isApproximateInsertion
    hR.isCountData h.isRegularToward_left h.isRegularToward_right h.apply_neck
  have hr := insertionRadius_pos (K₀ := K₀) (K := K) (c := c₀) hδ
  obtain ⟨T₁, happ⟩ := happ _ hr
  obtain ⟨T₂, hclose⟩ := h.exists_forall_isClose hS hL hR hqL hqR hr
  obtain ⟨T₃, hlt⟩ := IsRegularData.exists_forall_lt_charge hS hL hR hqL hqR
  obtain ⟨T₄, hi⟩ := hi
  refine ⟨max (max T₁ T₂) (max (max T₃ T₄) 4), fun X i k σ T P C hT hU hD hX hP => ?_⟩
  simp only [max_le_iff] at hT
  obtain ⟨⟨hT₁, hT₂⟩, ⟨hT₃, hT₄⟩, hT5⟩ := hT
  obtain ⟨r, hr'⟩ := hP
  have hind {B D} (hB : IsSolution X.isLocalFrameOn P B) (hb : ∃ K, ∀ i x, ‖B i x‖ ≤ K)
      (hD' : IsLinearization X.isLocalFrameOn P B D) :
      (D.toLinearMap.index : ℝ) = 2 * charge X.isLocalFrameOn B - a₁ - a₂ :=
    hi X i k T hT₄ hU hX hD.hasCompactDomain hB.isConnection hb hB.integrable
      ⟨r + 1, fun x hx i => by
        have h1 := hB.selfDualCurvature_add i x
        rwa [P.eq_zero i fun h => (lt_add_one r).not_ge (hx.trans (hr' x h)), add_zero] at h1⟩ hD'
  constructor
  · intro B y J D hB hb hD' hJ
    have h1 := hlt X i k σ T P C hT₃ hD B hB J y hJ
    rw [← hind hB hb hD'] at h1
    have h2 : 2 * (J.card : ℤ) - 1 < D.toLinearMap.index := by exact_mod_cast h1
    omega
  · intro B y D hB hb hD' hy hv hidx
    have h1 := hind hB hb hD'
    rw [hidx, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at h1
    push_cast at h1
    obtain ⟨j, B', v, K', hBB', rfl, hvr, hcl⟩ :=
      hclose X i k σ T P C hT₂ hD B hB (by linarith) y hy hv
    obtain ⟨hK₀, hPK, q, hq⟩ := happ X i k σ T P C hT₁ hD
    obtain ⟨t, ht⟩ := hD.exists_forall_gluedForm hL.isCountData hR.isCountData (r := T / 4)
      (by linarith) (by linarith)
    obtain ⟨-, hGb, -, hG0⟩ :=
      ht (h.isRegularToward_left j) (h.isRegularToward_right j) (h.apply_neck j) _ rfl
    have hGc := (hq j).isConnection
    obtain ⟨N₀, hN₀⟩ := X.exists_structureFunction_le
    obtain ⟨g, hg, hgB⟩ := hBB'.symm
    obtain ⟨u, hu, rfl⟩ := hBB'
    have hB' := hB.gaugeTransform hu X.isTwist
    have hb' : ∃ K, ∀ i x, ‖gaugeTransform X.frame u B i x‖ ≤ K := by
      obtain ⟨K₁, h2⟩ := hGb
      obtain ⟨K₂, h3⟩ := hcl.exists_norm_le
      exact ⟨K₂ + K₁, fun i x => (norm_le_norm_sub_add _ _).trans (add_le_add
        ((PiLp.norm_apply_le (toForm (gaugeTransform X.frame u B - _) x) i).trans (h3 x))
        (h2 i x))⟩
    have hv' : C.value pairTwist (gaugeTransform X.frame u B)
        (gluedPoints i k L.toPiece.frame R.toPiece.frame (p j) (p' j) v) = 0 := by
      rw [hD.isAdmissible.value_gaugeTransform X.isTwist X.isLocalFrameOn hB.isConnection hu, hv,
        map_zero]
    have h2 := (X.isEndSystem.isRegularInsertion_of_near (by simp) X.isTwist X.isComplexField hK₀
      hD.hasCompactDomain hPK hD.isAdmissible hδ (hq j) le_rfl (fun i x => hG0 i x) hGb hB' hb' hvr
      hv' (hcl.eLpNorm_le 2 (by simp)) (hcl.eLpNorm_le 4 (by simp)) (isLinearization_sliceDeriv
        X.isTwist hGc ((hq j).isSliceBound.memLp_deformationPotential hGc) hK₀
          X.denseRange_smoothJet)).1
    rw [← hgB]
    exact h2.gaugeTransform X.isTwist hK₀ X.denseRange_smoothJet hN₀ hD.isAdmissible
      hB'.isConnection hb' hg (hgB.symm ▸ hb) hv'

end FurtherProofs.PropertyP.TwistedHalf
