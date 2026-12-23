/-
The official signs of monopole trajectories from signs in normal form.
-/
import Canon.Lemmas.Supplements.Monopole.OrientedTrajectories
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.BorderExistence
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.MovedTrajectories
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.NormalTrajectories
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.OfficialSigns
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SliceSigns
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.TurnedDegrees
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.VelocityCondition

/-!
# Official signs of trajectories

The complex of monopole Floer homology counts classes of trajectories with signs.  The sign of a
class belongs to a member which starts at the chosen representative of its limit, and to borders
which orient this member.  If conditions at one time orient all members, and if the linearised
equations with these conditions have one sign, this is the sign of the class.

## Main definition

* `FurtherProofs.MonopoleKnot.SliceDatum.IsOfficialLine D d σ`: signs in normal form which are
  the official signs of trajectories.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_isOfficialLine`: **they exist**.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsOfficialLine.isSignOf_iff`: the sign of a class.
* `FurtherProofs.MonopoleKnot.SliceDatum.sign_velocityOperator_gaugeField`: gauge transforms are
  oriented in the same way.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsOfficialLine.isSignOf_iff_velocityOperator`: the sign
  of a trajectory of index one.
-/

open scoped Manifold ContDiff
open Set Filter Topology Manifold MeasureTheory UniformSpace MonopoleFloer
open FarTopology.InstantonClosed (FrameFields)
open Supplements (IsGluingSign orientsTrajectory)
open AdditionalLemmas (hasFewestUnknowns_of_m_eq_zero)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

section Limits

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}

/-- Points of the blow-up have one limit. -/
private theorem tendsToPoint_unique {l : Filter ℝ} [l.NeBot] {γ : ℝ → BlownUp Y} {c c' : BlownUp Y}
    (h : TendsToPoint e l γ c) (h' : TendsToPoint e l γ c') : c = c' :=
  BlownUp.ext
    (funext fun y => tendsto_nhds_unique (tendsto_of_tendsSmoothly h.1 y)
      (tendsto_of_tendsSmoothly h'.1 y)) (tendsto_nhds_unique h.2.1 h'.2.1)
    (funext fun y => tendsto_nhds_unique (tendsto_of_tendsSmoothly h.2.2 y)
      (tendsto_of_tendsSmoothly h'.2.2 y))

variable [IsManifold (𝓡 3) ∞ Y] {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}

private theorem gauge_one_eq (c : BlownUp Y) : c.gauge (e := e) he u (fun _ => 1) = c :=
  have h1 := gaugeField_one (he := he) (u := u) (c.form, c.spinor)
  BlownUp.ext (congrArg Prod.fst h1) rfl (congrArg Prod.snd h1)

private theorem gaugePath_one (v : ExtendedPath Y) : gaugePath (e := e) he u (fun _ => 1) v = v :=
  funext fun t => by simp [gaugePath, SeibergWitten.spinorSMul]

/-- The trivial gauge transformation keeps borders. -/
theorem transport_gaugePath_one (b : SingularInstanton.Border (ExtendedPath Y)
    (ExtendedPath Y)) : b.transport (gaugePath (e := e) he u fun _ => 1)
      (gaugePath (e := e) he u fun _ => (1 : ℂ)⁻¹) = b := by
  rw [inv_one, funext gaugePath_one]
  rfl

end Limits

namespace SliceDatum

attribute [local instance] normedSections innerSections

variable {D : SliceDatum}

/-- The signs `σ` are in normal form, and they are the official signs of the trajectories which are
oriented by conditions at one time. -/
structure IsOfficialLine (D : SliceDatum) (d : D.OrientationData) (σ : D.Label → D.Label →
    BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)) : Prop where
  isNormalLine : IsNormalLine atTop (fun a : Ioi (0 : ℝ) => D.cuts (-1) (by norm_num) a)
    (fun s t : D.Label => D.lines (-1) (by norm_num) s.term t.term) D.jetTurns D.lpTurns
    (range .inr) (fun _ _ => complexSigns D.jetsI D.lpI) σ
  isGluingSign_iff {x y : D.Monopole} {z : ℝ → MonopoleFloer.Field D.Slice}
      {g g' : D.Slice → ℂ} :
    IsFlowLine D.isLocalFrameOn D.field D.perturbation x.1 y.1 z →
    g ∈ gaugeGroup D.Slice → g' ∈ gaugeGroup D.Slice →
    blowUp D.frame x.1 = (d.representative x.toClass).gauge (e := D.frame) D.isLocalFrameOn
      D.field g →
    blowUp D.frame y.1 = (d.representative y.toClass).gauge (e := D.frame) D.isLocalFrameOn
      D.field g' →
    ∀ {k : ℕ} {t₀ : ℝ} {Λ : Completion (SmoothSection D.pairs) →L[ℝ] Fin k → ℝ} {S b},
      SeparatesVariations D.isLocalFrameOn D.field D.perturbation x.1 y.1 z t₀
        (fun v => Λ (D.sectionEquiv v : Completion (SmoothSection D.pairs))) →
      D.IsGivenAt z t₀ Λ S b → ∀ s, IsGluingSign D.isLocalFrameOn D.field D.perturbation
        (fun t => blowUp D.frame (z t)) b
          ((d.framing x.toClass).transport (gaugePath (e := D.frame) D.isLocalFrameOn D.field g)
            (gaugePath (e := D.frame) D.isLocalFrameOn D.field fun y => (g y)⁻¹))
          ((d.framing y.toClass).transport (gaugePath (e := D.frame) D.isLocalFrameOn D.field g')
            (gaugePath (e := D.frame) D.isLocalFrameOn D.field fun y => (g' y)⁻¹)) s ↔
        s = σ (.inl y) (.inl x) S

/-- **Official signs** in normal form exist. -/
theorem exists_isOfficialLine (hD : D.HasRegularLines) (d : D.OrientationData) :
    ∃ σ, D.IsOfficialLine d σ :=
  (exists_isGluingSign_iff hD d).imp fun _ h => ⟨h.1, h.2⟩

private theorem exists_coe_eq {g : D.Slice → ℂ} (hg : g ∈ gaugeGroup D.Slice) :
    ∃ g' : D.turns, (fun y => (g'.1 y : ℂ)) = g :=
  ⟨⟨fun y => ⟨g y, mem_sphere_zero_iff_norm.2 (hg.2 y)⟩, hg.1⟩, rfl⟩

/-- The representative of the class of a monopole is a gauge transform of the monopole. -/
private theorem exists_representative_eq (d : D.OrientationData) (x : D.Monopole) :
    ∃ g : D.turns, d.representative x.toClass = blowUp D.frame (g • x).1 := by
  have ha := (d.isOrientation x.toClass).1
  obtain ⟨g, hg, h1⟩ := x.isRepresentedBy.iff.1 (x.toClass.isRepresentedBy_blowDown ha)
  obtain ⟨g, rfl⟩ := exists_coe_eq hg
  exact ⟨g, (blowUp_blowDown ha.choose.1 (x.toClass.radius_ne_zero ha)).symm.trans
    (congrArg _ h1)⟩

/-- Monopoles are gauge transforms of the representatives of their classes. -/
private theorem exists_gauge_representative (d : D.OrientationData) (x : D.Monopole) :
    ∃ g ∈ gaugeGroup D.Slice, blowUp D.frame x.1 =
      (d.representative x.toClass).gauge (e := D.frame) D.isLocalFrameOn D.field g := by
  obtain ⟨k, hk⟩ := exists_representative_eq d x
  refine ⟨_, coe_mem_gaugeGroup k⁻¹, ?_⟩
  rw [hk, ← blowUp_gaugeField D.field_ne_zero (coe_mem_gaugeGroup k⁻¹)]
  exact congrArg (fun x : D.Monopole => blowUp D.frame x.1) (inv_smul_smul k x).symm

/-- Gauge transforms of a path in terms of pairs. -/
theorem exists_of_mem_gaugeOrbit {z : ℝ → MonopoleFloer.Field D.Slice} {γ : ℝ → BlownUp D.Slice}
    (hγ : γ ∈ gaugeOrbit (e := D.frame) D.isLocalFrameOn D.field fun t => blowUp D.frame (z t)) :
    ∃ g : D.turns, (fun t => blowUp D.frame
      (gaugeField D.isLocalFrameOn D.field (fun y => (g.1 y : ℂ)) (z t))) = γ := by
  obtain ⟨g, hg, rfl⟩ := hγ
  obtain ⟨g, rfl⟩ := exists_coe_eq hg
  exact ⟨g, funext fun t => blowUp_gaugeField D.field_ne_zero (coe_mem_gaugeGroup g) (z t)⟩

section Official

variable {d : D.OrientationData} {σ : D.Label → D.Label →
    BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
  (h : D.IsOfficialLine d σ)

include h

/-- The signs of trajectories which start at a representative. -/
private theorem isGluingSign_iff_eq {x y : D.Monopole} {s t : D.CriticalClass}
    (hs : x.toClass = s) (ht : y.toClass = t) {z : ℝ → MonopoleFloer.Field D.Slice}
    {g : D.Slice → ℂ} (hz : IsFlowLine D.isLocalFrameOn D.field D.perturbation x.1 y.1 z)
    (hg : g ∈ gaugeGroup D.Slice) (hx : blowUp D.frame x.1 = d.representative s)
    (hy : blowUp D.frame y.1 =
      (d.representative t).gauge (e := D.frame) D.isLocalFrameOn D.field g) {k : ℕ} {t₀ : ℝ}
    {Λ : Completion (SmoothSection D.pairs) →L[ℝ] Fin k → ℝ}
    {S : D.spinc.pairs.jets × (Fin 0 → ℝ) →L[ℝ]
      Lp PairSpace 2 D.metric.cylinder.volume × (Fin k → ℝ)}
    {b : SingularInstanton.Border (ExtendedPath D.Slice) (ExtendedPath D.Slice)}
    (hΛ : SeparatesVariations D.isLocalFrameOn D.field D.perturbation x.1 y.1 z t₀
      fun v => Λ (D.sectionEquiv v : Completion (SmoothSection D.pairs)))
    (hb : D.IsGivenAt z t₀ Λ S b) (σ' : ℤ) :
    IsGluingSign D.isLocalFrameOn D.field D.perturbation (fun t => blowUp D.frame (z t)) b
      (d.framing s) ((d.framing t).transport (gaugePath (e := D.frame)
        D.isLocalFrameOn D.field g) (gaugePath (e := D.frame) D.isLocalFrameOn D.field
          fun y => (g y)⁻¹)) σ' ↔ σ' = σ (.inl y) (.inl x) S := by
  subst hs ht
  have h1 := h.isGluingSign_iff hz (const_mem_gaugeGroup norm_one) hg
    (hx.trans (gauge_one_eq _).symm) hy hΛ hb σ'
  rwa [transport_gaugePath_one (d.framing x.toClass)] at h1

/-- **The sign of a class of trajectories**, if conditions orient all of its members, and the signs
of these operators are equal. -/
theorem IsOfficialLine.isSignOf_iff {x y : D.Monopole}
    {z : ℝ → MonopoleFloer.Field D.Slice}
    (hz : IsFlowLine D.isLocalFrameOn D.field D.perturbation x.1 y.1 z)
    {P : Set (ℝ → BlownUp D.Slice)} {B : (ℝ → BlownUp D.Slice) →
      SingularInstanton.Border (ExtendedPath D.Slice) (ExtendedPath D.Slice) → Prop} {σ₀ : ℤ}
    (h0 : gaugeOrbit (e := D.frame) D.isLocalFrameOn D.field (fun t => blowUp D.frame (z t)) ⊆ P)
    (hP : ∀ γ ∈ P, ∃ (g : D.turns) (w : ℝ → MonopoleFloer.Field D.Slice),
      (fun t => blowUp D.frame (w t)) = γ ∧
        IsFlowLine D.isLocalFrameOn D.field D.perturbation (g • x).1 (g • y).1 w ∧
          ∃ (k : ℕ) (t₀ : ℝ) (Λ : Completion (SmoothSection D.pairs) →L[ℝ] Fin k → ℝ)
            (S : D.spinc.pairs.jets × (Fin 0 → ℝ) →L[ℝ]
              Lp PairSpace 2 D.metric.cylinder.volume × (Fin k → ℝ)),
            SeparatesVariations D.isLocalFrameOn D.field D.perturbation (g • x).1 (g • y).1 w t₀
              (fun v => Λ (D.sectionEquiv v : Completion (SmoothSection D.pairs))) ∧
            (∃ b, D.IsGivenAt w t₀ Λ S b) ∧ (∀ b, D.IsGivenAt w t₀ Λ S b ↔ B γ b) ∧
              σ (.inl (g • y)) (.inl (g • x)) S = σ₀) (σ' : ℤ) :
    d.IsSignOf B x.toClass y.toClass P σ' ↔ σ' = σ₀ := by
  have h1 {x y : D.Monopole} {z : ℝ → MonopoleFloer.Field D.Slice}
      (hz : IsFlowLine D.isLocalFrameOn D.field D.perturbation x.1 y.1 z) :
      TendsToPoint D.frame atBot (fun t => blowUp D.frame (z t)) (blowUp D.frame x.1) ∧
        TendsToPoint D.frame atTop (fun t => blowUp D.frame (z t)) (blowUp D.frame y.1) :=
    have hs := isSmoothField_slice hz.smooth
    ⟨tendsToPoint_blowUp D.isLocalFrameOn hs x.2.smooth x.2.spinor_ne_zero hz.tendsto_atBot,
      tendsToPoint_blowUp D.isLocalFrameOn hs y.2.smooth y.2.spinor_ne_zero hz.tendsto_atTop⟩
  constructor
  · rintro ⟨γ, hγ, g, hg, h2, h3, b, hb, hs⟩
    obtain ⟨k, w, rfl, hw, m, t₀, Λ, S, hΛ, -, hB, rfl⟩ := hP γ hγ
    have h4 := tendsToPoint_unique (h1 hw).1 h2
    have h5 := tendsToPoint_unique (h1 hw).2 h3
    have hb := (hB b).2 hb
    exact (isGluingSign_iff_eq h (Monopole.toClass_smul k x) (Monopole.toClass_smul k y) hw hg
      h4 h5 hΛ hb σ').1 ((hs.1.isTrajectorySign_iff
        (hasFewestUnknowns_of_m_eq_zero hb.isFraming hb.m_eq)).1 hs)
  · rintro rfl
    obtain ⟨γ, hγ, h2⟩ : ∃ γ ∈ P, TendsToPoint D.frame atBot γ (d.representative x.toClass) := by
      obtain ⟨k, hk⟩ := exists_representative_eq d x
      refine ⟨_, h0 ⟨_, coe_mem_gaugeGroup k, funext fun t => blowUp_gaugeField D.field_ne_zero
        (coe_mem_gaugeGroup k) (z t)⟩, ?_⟩
      rw [hk]
      exact (h1 (x := k • x) (y := k • y) (hz.gaugeField D.contMDiff_field D.field_ne_zero D.isTame
        x.2.smooth y.2.smooth (coe_mem_gaugeGroup k))).1
    obtain ⟨k, w, rfl, hw, m, t₀, Λ, S, hΛ, ⟨b, hb⟩, hB, rfl⟩ := hP γ hγ
    obtain ⟨g, hg, h3⟩ := exists_gauge_representative d (k • y)
    have h4 := tendsToPoint_unique (h1 hw).1 h2
    have h5 := h3.trans (congrArg (fun t : D.CriticalClass => (d.representative t).gauge
      (e := D.frame) D.isLocalFrameOn D.field g) (Monopole.toClass_smul k y))
    have h6 := (congrArg (TendsToPoint D.frame atTop _) h5).mp (h1 hw).2
    have h7 := isTrajectory_blowUp D.contMDiff_field D.field_ne_zero D.isTame hw (k • x).2.1
      (k • y).2.1 (k • x).isRepresentedBy (k • y).isRepresentedBy
    exact ⟨_, hγ, g, hg, h2, h6, b, (hB b).1 hb,
      ((orientsTrajectory D.isTame d h7 h2 hg h6 hb.isFraming).isTrajectorySign_iff
        (hasFewestUnknowns_of_m_eq_zero hb.isFraming hb.m_eq)).2
          ((isGluingSign_iff_eq h (Monopole.toClass_smul k x) (Monopole.toClass_smul k y) hw hg h4
            h5 hΛ hb _).2 rfl)⟩

end Official

section Velocity

variable {z : ℝ → MonopoleFloer.Field D.Slice} {t : ℝ}

/-- The velocity of a translate. -/
private theorem isJet_moveJets {K : D.spinc.pairs.jets}
    (hK : D.spinc.pairs.IsJet K.1 (D.pathEquiv (0, timeDeriv 1 z))) (c : ℝ) :
    D.spinc.pairs.IsJet (D.moveJets c K).1 (D.pathEquiv (0, timeDeriv 1 fun t => z (t + c))) :=
  (congrArg (fun κ => D.spinc.pairs.IsJet _ (D.pathEquiv (0, κ)))
    (funext (timeDeriv_shift z c))).mpr ((D.isIdentification_pairs c).isJet_jetEquiv rfl rfl hK)

/-- The velocity of a gauge transform. -/
private theorem isJet_jetTurns_timeDeriv {K : D.spinc.pairs.jets} (hz : IsSmoothFamily z)
    (hK : D.spinc.pairs.IsJet K.1 (D.pathEquiv (0, timeDeriv 1 z))) (g : D.turns) :
    D.spinc.pairs.IsJet (D.jetTurns g K).1 (D.pathEquiv (0, timeDeriv 1 fun t =>
      gaugeField D.isLocalFrameOn D.field (fun y => (g.1 y : ℂ)) (z t))) := by
  have h1 (p : ℝ × D.Slice) : turnPair (g.1 p.2) (D.pathEquiv (0, timeDeriv 1 z) p) =
      D.pathEquiv (0, fun t => turnField D.isLocalFrameOn D.field (fun y => (g.1 y : ℂ))
        (timeDeriv 1 z t)) p :=
    slicePair.injective ((turnTriple_slicePair _ _).symm.trans
      (toSection_turnField (fun y => (g.1 y : ℂ)) (0, timeDeriv 1 z p.1) p.2).symm)
  have h2 := timeDeriv_gaugeField D.isLocalFrameOn (u := D.field) (fun y => (g.1 y : ℂ)) hz
  exact (congrArg (D.spinc.pairs.IsJet _) ((funext h1).trans
    (congrArg (fun κ => D.pathEquiv (0, κ)) (funext h2).symm))).mp (isJet_jetTurns g K _ hK)

private theorem timeDeriv_gaugeField_ne_zero (g : D.turns) (hz : IsSmoothFamily z)
    (ht : timeDeriv 1 z t ≠ 0) : timeDeriv 1 (fun t =>
      gaugeField D.isLocalFrameOn D.field (fun y => (g.1 y : ℂ)) (z t)) t ≠ 0 := by
  rw [timeDeriv_gaugeField D.isLocalFrameOn _ hz]
  intro h
  have h1 := turnField_inv (he := D.isLocalFrameOn) D.field_ne_zero
    (inv_mem_gaugeGroup (coe_mem_gaugeGroup g)) (timeDeriv 1 z t)
  simp only [inv_inv, h] at h1
  refine ht (h1.symm.trans (Prod.ext rfl (funext fun y => ?_)))
  simp [turnField, SeibergWitten.spinorSMul]

variable {σ τ : D.Label → D.Label →
    BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)} {C : Set D.Label}
  (hσ : IsNormalLine atTop (fun a : Ioi (0 : ℝ) => D.cuts (-1) (by norm_num) a)
    (fun s t : D.Label => D.lines (-1) (by norm_num) s.term t.term) D.jetTurns D.lpTurns C τ σ)
  (hD : D.HasRegularLines) {x y : D.Monopole}
  (hz : IsFlowLine D.isLocalFrameOn D.field D.perturbation x.1 y.1 z) (h1 : D.flow x.1 y.1 = 1)

include hσ hD h1

/-- Translates of trajectories are oriented in the same way. -/
private theorem sign_velocityOperator_shift (c : ℝ)
    (hz' : IsFlowLine D.isLocalFrameOn D.field D.perturbation x.1 y.1 fun t => z (t + c))
    (ht : timeDeriv 1 z (t + c) ≠ 0) : σ (.inl y) (.inl x) (D.velocityOperator hz'.smooth t) =
      σ (.inl y) (.inl x) (D.velocityOperator hz.smooth (t + c)) := by
  have hN (x : D.Monopole) := hD.isNondegenerate x.2.toIsMonopole
  obtain ⟨K, hK⟩ := exists_isJet_timeDeriv hz (hN x) (hN y)
  have hK' := isJet_moveJets hK c
  have ht' : timeDeriv 1 (fun t => z (t + c)) t ≠ 0 := (timeDeriv_shift z c t).trans_ne ht
  refine sign_shift hσ hD hz c rfl (isInvertible_velocityOperator hz hD x.2 y.2 h1 ht) rfl
    (isInvertible_velocityOperator hz' hD x.2 y.2 h1 ht') (J := fun _ => K)
      (fun _ => operator_timeDeriv hz (hN x) (hN y) hK) ?_ ?_ <;>
    rw [Matrix.det_fin_one]
  · exact velocityForm_atTime_pos hz.smooth ht hK 0
  · exact velocityForm_atTime_pos hz'.smooth ht' hK' 0

/-- Gauge transforms of trajectories are oriented in the same way. -/
theorem sign_velocityOperator_gaugeField (g : D.turns)
    (hz' : IsFlowLine D.isLocalFrameOn D.field D.perturbation (g • x).1 (g • y).1 fun t =>
      gaugeField D.isLocalFrameOn D.field (fun y => (g.1 y : ℂ)) (z t))
    (h1' : D.flow (g • x).1 (g • y).1 = 1) (ht : timeDeriv 1 z t ≠ 0) (ht' : timeDeriv 1 (fun t =>
      gaugeField D.isLocalFrameOn D.field (fun y => (g.1 y : ℂ)) (z t)) t ≠ 0) :
    σ (.inl (g • y)) (.inl (g • x)) (D.velocityOperator hz'.smooth t) =
      σ (.inl y) (.inl x) (D.velocityOperator hz.smooth t) := by
  have hN (x : D.Monopole) := hD.isNondegenerate x.2.toIsMonopole
  obtain ⟨K, hK⟩ := exists_isJet_timeDeriv hz (hN x) (hN y)
  have hK' := isJet_jetTurns_timeDeriv hz.smooth hK g
  refine sign_gaugeField hσ hD hz g rfl (isInvertible_velocityOperator hz hD x.2 y.2 h1 ht)
    rfl (isInvertible_velocityOperator hz' hD (g • x).2 (g • y).2 h1' ht') (J := fun _ => K)
      (fun _ => operator_timeDeriv hz (hN x) (hN y) hK) ?_ ?_ <;>
    rw [Matrix.det_fin_one]
  · exact velocityForm_atTime_pos hz.smooth ht hK 0
  · exact velocityForm_atTime_pos hz'.smooth ht' hK' 0

/-- Trajectories which are moved in time and by a gauge transformation are oriented in the same
way. -/
private theorem sign_velocityOperator_moved (g : D.turns) (c : ℝ)
    (hz' : IsFlowLine D.isLocalFrameOn D.field D.perturbation (g • x).1 (g • y).1 fun t =>
      gaugeField D.isLocalFrameOn D.field (fun y => (g.1 y : ℂ)) (z (t + c)))
    (ht : timeDeriv 1 z (t + c) ≠ 0) :
    σ (.inl (g • y)) (.inl (g • x)) (D.velocityOperator hz'.smooth t) =
      σ (.inl y) (.inl x) (D.velocityOperator hz.smooth (t + c)) := by
  have hc := isFlowLine_shift hz c
  have h2 : timeDeriv 1 (fun t => z (t + c)) t ≠ 0 := (timeDeriv_shift z c t).trans_ne ht
  exact (sign_velocityOperator_gaugeField hσ hD hc h1 g hz' ((flow_gaugeField_gaugeField
    (coe_mem_gaugeGroup g) x.2.smooth y.2.smooth).trans h1) h2
      (timeDeriv_gaugeField_ne_zero g hc.smooth h2)).trans
        (sign_velocityOperator_shift hσ hD hz h1 c hc ht)

end Velocity

variable {d : D.OrientationData} {σ : D.Label → D.Label →
    BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
  (hD : D.HasRegularLines) {x y : D.Monopole}
  {z : ℝ → MonopoleFloer.Field D.Slice}
  (hz : IsFlowLine D.isLocalFrameOn D.field D.perturbation x.1 y.1 z) (h1 : D.flow x.1 y.1 = 1)
  {t : ℝ} (ht : timeDeriv 1 z t ≠ 0)

include hD h1 ht

/-- The velocity orients trajectories of index one. -/
private theorem exists_velocityForm {σ₀ : ℤ}
    (h0 : σ (.inl y) (.inl x) (D.velocityOperator hz.smooth t) = σ₀) :
    ∃ (k : ℕ) (t₀ : ℝ) (Λ : Completion (SmoothSection D.pairs) →L[ℝ] Fin k → ℝ)
      (S : D.spinc.pairs.jets × (Fin 0 → ℝ) →L[ℝ]
        Lp PairSpace 2 D.metric.cylinder.volume × (Fin k → ℝ)),
      SeparatesVariations D.isLocalFrameOn D.field D.perturbation x.1 y.1 z t₀
        (fun v => Λ (D.sectionEquiv v : Completion (SmoothSection D.pairs))) ∧
      (∃ b, D.IsGivenAt z t₀ Λ S b) ∧ (∀ b, D.IsGivenAt z t₀ Λ S b ↔
        IsRigidBorder D.isLocalFrameOn D.field D.perturbation (fun t => blowUp D.frame (z t)) b ∧
          b.m = 0) ∧ σ (.inl y) (.inl x) S = σ₀ := by
  have hN (x : D.Monopole) := hD.isNondegenerate x.2.toIsMonopole
  have h2 := separatesVariations_velocityForm hz hD x.2 y.2 h1 ht
  exact ⟨1, t, velocityForm hz.smooth t, D.velocityOperator hz.smooth t, h2,
    exists_isGivenAt (hN x) (hN y) hz h2 rfl (fun J => rfl)
      (isInvertible_velocityOperator hz hD x.2 y.2 h1 ht),
    fun b => isGivenAt_velocityForm_iff hz hD x.2 y.2 h1 ht, h0⟩

/-- **The official sign** of a trajectory of index one is that of the linearised equations with the
velocity as a condition. -/
theorem IsOfficialLine.isSignOf_iff_velocityOperator (h : D.IsOfficialLine d σ) (σ' : ℤ) :
    d.IsSignOf (fun γ β => IsRigidBorder D.isLocalFrameOn D.field D.perturbation γ β ∧ β.m = 0)
      x.toClass y.toClass (unparametrisedOrbit (e := D.frame) D.isLocalFrameOn D.field
        fun τ => blowUp D.frame (z τ)) σ' ↔
      σ' = σ (.inl y) (.inl x) (D.velocityOperator hz.smooth t) := by
  have h2 {γ : ℝ → BlownUp D.Slice} (hγ : γ ∈ gaugeOrbit (e := D.frame) D.isLocalFrameOn D.field
      fun t => blowUp D.frame (z t)) : γ ∈ unparametrisedOrbit (e := D.frame) D.isLocalFrameOn
        D.field fun t => blowUp D.frame (z t) := by
    refine ⟨0, ?_⟩
    simpa only [add_zero] using hγ
  refine h.isSignOf_iff hz (fun _ => h2) (fun γ hγ => ?_) σ'
  obtain ⟨c, hγ⟩ := hγ
  have hγ := exists_of_mem_gaugeOrbit hγ
  obtain ⟨g, rfl⟩ := hγ
  have hgc : IsFlowLine D.isLocalFrameOn D.field D.perturbation (g • x).1 (g • y).1 fun t =>
      gaugeField D.isLocalFrameOn D.field (fun y => (g.1 y : ℂ)) (z (t + c)) :=
    (isFlowLine_shift hz c).gaugeField D.contMDiff_field D.field_ne_zero D.isTame x.2.smooth
      y.2.smooth (coe_mem_gaugeGroup g)
  have h3 : timeDeriv 1 z (t - c + c) ≠ 0 :=
    (congrArg (timeDeriv 1 z) (sub_add_cancel t c)).trans_ne ht
  have h4 := timeDeriv_gaugeField_ne_zero g (isFlowLine_shift hz c).smooth
    ((timeDeriv_shift z c _).trans_ne h3)
  refine ⟨g, _, rfl, hgc, exists_velocityForm hD hgc ((flow_gaugeField_gaugeField
    (coe_mem_gaugeGroup g) x.2.smooth y.2.smooth).trans h1) h4
      ((sign_velocityOperator_moved h.isNormalLine hD hz h1 g c hgc h3).trans ?_)⟩
  rw [sub_add_cancel]

end SliceDatum

end FurtherProofs.MonopoleKnot
