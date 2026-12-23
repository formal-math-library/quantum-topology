/-
Regular perturbations of the Chern-Simons-Dirac functional exist.
-/
import Canon.Lemmas.InstantonFloer.PerturbationBanach
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.Morse
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.System
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.BlowDownZero
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.ExactSuitable
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.GenericFamily
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.Obstruction
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.SmallPerturbation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.Suitable
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.Wall
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.FlatConnection
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.SeparatingFamily
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.Regular
import Canon.MonopoleFloer.SuturedHomology
import Canon.MonopoleFloer.Homology

/-!
# Regular perturbations

Let the first Chern class of a spin-c structure not be torsion.  An exact perturbation makes all
critical points irreducible and non-degenerate.  A small generic member of a family of tame
perturbations, which vanishes at these points and separates the paths elsewhere, keeps them and
makes all trajectories regular.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_isAdmissiblePerturbation_of_forall`: regular
  perturbations with the critical points of a given exact one.
* `FurtherProofs.MonopoleKnot.SliceDatum.exists_isAdmissiblePerturbation`: they exist.
* `FurtherProofs.MonopoleKnot.exists_isFloerDatum`: data for the monopole groups.
-/

open scoped Manifold ContDiff
open Manifold MonopoleFloer Set
open SeibergWitten (contMDiff_direction)

noncomputable section

namespace FurtherProofs.MonopoleKnot

namespace SliceDatum

variable (D : SliceDatum)

/-- **Regular perturbations near exact ones.**  If the critical points of an exact perturbation are
irreducible and non-degenerate, then they are the critical points of a regular perturbation. -/
theorem exists_isAdmissiblePerturbation_of_forall
    (h : ¬ HasFlatConnection D.isLocalFrameOn D.field) {ξ : D.Slice → Fin 3 → ℝ}
    (hξ : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ ξ)
    (hc : ∀ c, IsCriticalPoint D.isLocalFrameOn D.field (exactPerturbation D.isLocalFrameOn ξ) c →
      c.radius ≠ 0 ∧ MonopoleFloer.IsNondegenerate D.isLocalFrameOn D.field
        (exactPerturbation D.isLocalFrameOn ξ) c) :
    ∃ q, IsTame D.isLocalFrameOn D.field q ∧
      IsAdmissiblePerturbation D.isLocalFrameOn D.field q ∧
      ∀ c, IsCriticalPoint D.isLocalFrameOn D.field q c ↔
        IsCriticalPoint D.isLocalFrameOn D.field (exactPerturbation D.isLocalFrameOn ξ) c := by
  have hu := And.intro D.contMDiff_field D.field_ne_zero
  have hn := contMDiff_direction D.isLocalFrameOn D.field hu.1 hu.2
  have hq : IsTame D.isLocalFrameOn D.field (exactPerturbation D.isLocalFrameOn ξ) :=
    isTame_exactPerturbation hξ
  set q := exactPerturbation D.isLocalFrameOn ξ
  set C := {x | IsMonopole D.isLocalFrameOn D.field q x}
  have hN (x) (hx : x ∈ C) :
      MonopoleFloer.IsNondegenerate D.isLocalFrameOn D.field q (blowUp D.frame x) :=
    (hc _ hx.isCriticalPoint).2
  have hCg (x) (hx : x ∈ C) (g) (hg : g ∈ gaugeGroup D.Slice) :
      gaugeField D.isLocalFrameOn D.field g x ∈ C := IsMonopole.gaugeField hq hu.2 hn hg hx
  -- representatives of the monopoles
  have hirr : IsIrreducible D.isLocalFrameOn D.field q := fun c h => (hc c h).1
  obtain ⟨S, hS⟩ := (isMorse_of_isIrreducible hu.1 hu.2 hq hirr
    fun c h => (hc c h).2).exists_isStationarySystem hu.1 hu.2 hq
  obtain ⟨R, rfl⟩ := hS.finite.exists_finset_coe
  have hRC (x) (hx : x ∈ C) : ∃ r ∈ R, ∃ g ∈ gaugeGroup D.Slice,
      x = gaugeField D.isLocalFrameOn D.field g r := by
    obtain ⟨r, ⟨hr, g, hg, rfl⟩, -⟩ :=
      hS.existsUnique x (mem_univ x) (IsMonopole.toIsStationary hx)
    exact ⟨_, hr, _, inv_mem_gaugeGroup hg, (gaugeField_inv_gaugeField hu.2 hg x).symm⟩
  -- a family that keeps the critical points
  obtain ⟨Q, hQC, hQ⟩ := exists_separating_tameFamily D.isLocalFrameOn hu (R := R) (C := C)
    (fun x hx => ⟨hx.smooth, hRC x hx⟩)
    fun r hr => ⟨(hS.isStationary r hr).smooth, hCg r
      ((hS.isStationary r hr).isMonopole hu.1 hu.2 hq hirr)⟩
  have := InstantonFloer.Closed.separableSpace_lp_one
  have := UniformSpace.secondCountable_of_separable (lp (fun _ : ℕ => ℝ) 1)
  obtain ⟨G, -, hG, hGQ⟩ := exists_isGδ_forall_isObstruction hq (fun x hx => ⟨hx, hN x hx⟩) hQC hCg
    hRC
  obtain ⟨r, hr, hrQ⟩ := exists_forall_gradient_eq_zero hu.1 hu.2 Q hξ h hN hQC
  obtain ⟨ε, hεG, hε⟩ := hG.exists_mem_open (Metric.isOpen_ball (x := 0) (ε := r)) ⟨0, by simpa⟩
  have hq' : IsTame D.isLocalFrameOn D.field (q + Q.map ε) := isTame_add hu.1 hu.2 hq (Q.isTame ε)
  have hC := hQC.isMonopole_add hq (fun x hx => ⟨hx, hN x hx⟩) ε
  have hmem (x) (hx : IsSmoothField x)
      (h0 : MonopoleFloer.gradient D.isLocalFrameOn D.field (q + Q.map ε) x = 0) : x ∈ C :=
    hrQ ε (by simpa using hε) x hx h0
  have hcrit (c) (hc : IsCriticalPoint D.isLocalFrameOn D.field (q + Q.map ε) c) :
      c.blowDown ∈ C :=
    hmem _ ⟨hc.1.1.1, (c.radius • ContinuousLinearMap.id ℝ _).contMDiff.comp hc.1.1.2⟩
      (gradient_blowDown_eq_zero_of_isTame hq' hu.2 hn hc)
  have hirr : IsIrreducible D.isLocalFrameOn D.field (q + Q.map ε) := fun c hc hr =>
    (hcrit c hc).spinor_ne_zero (by simp [BlownUp.blowDown, hr])
  refine ⟨q + Q.map ε, hq', ⟨fun c hc => ?_, fun a b γ hγ => ⟨fun h' => ?_, fun _ => ?_⟩,
    fun _ => hirr⟩, fun c => ⟨fun h => (isCriticalPoint_iff h.1 (hirr c h)).2 (hcrit c h), fun h =>
      (isCriticalPoint_iff h.1 (hc c h).1).2 (hC _ ((isCriticalPoint_iff h.1 (hc c h).1).1 h)).1⟩⟩
  · have h1 := (hC _ (hcrit c hc)).2
    rwa [blowUp_blowDown hc.1 (hirr c hc)] at h1
  · simp [stableClasses_eq_empty hirr] at h'
  obtain ⟨x, y, z, hx, hy, -, -, hz, rfl⟩ := (MonopoleKnot.isTrajectory_iff hu.1 hu.2 hq'
    (irreducibleClasses_eq_univ hirr ▸ mem_univ a)
    (irreducibleClasses_eq_univ hirr ▸ mem_univ b)).1 hγ
  have hxC := hmem x hx.smooth hx.gradient_eq_zero
  have hyC := hmem y hy.smooth hy.gradient_eq_zero
  refine (isRegularWithin_univ_iff hu.1 hu.2 hq' hz hx hy).2
    (isRegularLine_of_forall_isObstruction hu.1 hu.2 hq' (hC x hxC) (hC y hyC) hz fun k hk => ?_)
  by_cases h0 : z 0 = x
  · obtain rfl : z = fun _ => x := funext fun t =>
      hz.eq_of_gradient_eq_zero hu.1 hu.2 hq' (t₀ := 0) (by rw [h0, hx.gradient_eq_zero]) t
    exact hk.eq_zero_of_const hu.1 hu.2 hq' hx.smooth
  · exact hGQ ε hεG x hxC y hyC z hz (hQ.detects hu.1 hu.2 hq'
      (fun x => ⟨fun hx => hmem x hx.smooth hx.gradient_eq_zero, fun hx => (hC x hx).1⟩)
      hxC hyC hz h0) k hk

/-- **Regular perturbations exist** when the first Chern class is not torsion. -/
theorem exists_isAdmissiblePerturbation (h : ¬ HasFlatConnection D.isLocalFrameOn D.field) :
    ∃ q, IsTame D.isLocalFrameOn D.field q ∧
      IsAdmissiblePerturbation D.isLocalFrameOn D.field q := by
  have hu := And.intro D.contMDiff_field D.field_ne_zero
  obtain ⟨ξ, hξ, hs⟩ := exists_exact_isSuitable hu (zero_mem_restrictedPerturbations hu h)
  obtain ⟨q, hq, hq', -⟩ := D.exists_isAdmissiblePerturbation_of_forall h hξ
    (isNondegenerate_of_isSuitable hu hξ (hs 0)).1
  exact ⟨q, hq, hq'⟩

end SliceDatum

/-- **Data for the monopole groups exist** if the first Chern class does not vanish on a surface. -/
theorem exists_isFloerDatum {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
    [ConnectedSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
    {θ : Y → ℂ} {k : ℤ} (hk : k ≠ 0) (h : HasChernValue o s θ k) :
    letI : MeasurableSpace Y := borel Y
    haveI : BorelSpace Y := ⟨rfl⟩
    ∃ (e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x)
      (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
      (u : (x : Y) → TangentSpace (𝓡 3) x) (q : MonopoleFloer.Field Y → MonopoleFloer.Field Y),
      IsFloerDatum o s he u q ∧ ¬ HasFlatConnection he u := by
  let _ : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  obtain ⟨e, he, u, hu, ho, hs, hus, hθ, h1, hkd⟩ := h
  have hflat := not_hasFlatConnection he ho hus hu.2.1 hθ h1 fun h0 => hk (by simpa [h0] using hkd)
  let D : SliceDatum :=
    { Slice := Y
      frame := e
      isLocalFrameOn := he
      field := u
      contMDiff_field := hus
      field_ne_zero := hu.2.1
      perturbation := _
      isTame := isTame_exactPerturbation (contMDiff_const (c := 0)) }
  obtain ⟨q, hq, hq'⟩ := D.exists_isAdmissiblePerturbation hflat
  exact ⟨e, he, u, q, ⟨ho, ⟨hu, hs⟩, hus, hq, hq'⟩, hflat⟩

end FurtherProofs.MonopoleKnot
